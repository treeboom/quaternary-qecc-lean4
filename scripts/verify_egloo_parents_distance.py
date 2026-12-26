"""
Exact, reproducible verification of the pure minimum distances of both EGLOO 2025
quaternary parent codes directly from the Lean 4 bit-sliced matrices in
`lean/QECCProof/CodeQ4_EGLOO_Parents.lean`:

  1. `egloo_97_73_8`  ([[97, 73, 8]]_4): exact verification that d_pure(S) >= 8
     (zero nonzero centralizer vectors of Pauli weight <= 7).
  2. `egloo_51_25_10` ([[51, 25, 10]]_4): exact verification that d_pure(S) >= 10
     (zero nonzero centralizer vectors of Pauli weight <= 9).

Method — Balanced Circular Split Meet-in-the-Middle (exact, zero false negatives):
  Lemma (Balanced Circular Split): Let n = 2M + 1 be odd and S subset Z_n satisfy
  1 <= |S| <= 2m + 1. Then there exists x in S such that
      |S cap {x+1, ..., x+M}| <= m   AND   |S cap {x+M+1, ..., x+2M}| <= m  (mod n).
  Proof: For |S| = 1 the claim is trivial (0 <= m remaining points in each half).
  If |S| = 2k + 1 >= 3 is odd, order S cyclically as x_0, ..., x_{2k} and let
  D(i) = (x_{i+k} - x_i) mod n be the k-step clockwise arc length. Since
  D(i) + gap(x_{i+k}, x_{i+k+1}) + D(i+k+1) = n = 2M + 1 and gap >= 1, we have
  D(i) + D(i+k+1) <= 2M for every i in Z_{2k+1}. Thus no two adjacent vertices in
  the odd cycle (i, i+k+1) (gcd(k+1, 2k+1) = 1) can both satisfy D >= M + 1.
  Hence at least k + 1 vertices satisfy D(i) <= M, forcing an adjacent pair
  (i, i+k+1) with D(i) <= M and D(i+k+1) <= M, which gives exactly k <= m points
  in each open half-circle of x_i. If |S| = 2k is even, drop any y in S to get an
  odd set S' of size 2k - 1, pick x in S' subset S with k - 1 points per half,
  and reinsert y to obtain <= k <= m points per half. Q.E.D.

  Because both Lean parent codes are F_16-linear and invariant under cyclic
  (n = 97, c = 1) or F_16-constacyclic (n = 51, c = w^6) shift — explicitly verified
  here directly on the Lean binary check matrices — any centralizer vector of
  weight <= 2m + 1 can be shifted and F_16^x-scaled so that u_0 = 1 and both halves
  {1..M} and {M+1..2M} have Pauli weight <= m:
      syn(u_{1..M}) XOR syn(u_{M+1..2M}) == syn(e_0).

  Using multi-pass radix-bucketed exact sorted binary search in Numba (8 passes for
  n = 51, peak RAM < 1 GB), we exhaustively check every possible match with zero
  hash-table collisions or approximations, preceded by positive calibration tests
  (including real weight-5 codewords on `parent_91_79_5` and planted boundary-weight
  vectors at weight 7 on n = 97 and weight 9 on n = 51).
"""
import re
import time
from pathlib import Path
import numpy as np
from numba import njit, prange

ROOT = Path(__file__).resolve().parent.parent
LEAN_EGLOO = ROOT / "lean" / "QECCProof" / "CodeQ4_EGLOO_Parents.lean"
LEAN_P91 = ROOT / "lean" / "QECCProof" / "CodeQ4_Parent91.lean"

# Exact F_4 and F_16 tables matching QECCProof/StabilizerQ4.lean and CodeQ4_Parent91.lean
MUL4 = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]], dtype=np.int32)
TR4 = np.array([0, 0, 1, 1], dtype=np.int32)
F4_TO_16 = np.array([0, 1, 6, 7], dtype=np.int32)


def mul16(a: int, b: int) -> int:
    res = 0
    for _ in range(4):
        if b & 1:
            res ^= a
        a <<= 1
        if a & 16:
            a ^= 0x13  # w^4 + w + 1
        b >>= 1
    return res


def pow16(a: int, e: int) -> int:
    r = 1
    for _ in range(e):
        r = mul16(r, a)
    return r


def tr16_2(a: int) -> int:
    a2 = mul16(a, a)
    a4 = mul16(a2, a2)
    a8 = mul16(a4, a4)
    return (a ^ a2 ^ a4 ^ a8) & 1


def enc16(hx: int, hz: int) -> int:
    return int(F4_TO_16[hx]) ^ mul16(2, int(F4_TO_16[hz]))


# Map u = enc16(vx, vz)^4 in 0..15 back to (vx, vz) in F_4 x F_4
U_TO_VXZ = {}
for vx in range(4):
    for vz in range(4):
        u = pow16(enc16(vx, vz), 4)
        U_TO_VXZ[u] = (vx, vz)
assert len(U_TO_VXZ) == 16

# Verify exact Hermitian trace bridge matches Lean's `symp_eq_f16Tr2` on all 256 pairs
for hx in range(4):
    for hz in range(4):
        for vx in range(4):
            for vz in range(4):
                lhs = int(TR4[MUL4[hx, vz] ^ MUL4[hz, vx]])
                rhs = tr16_2(mul16(enc16(hx, hz), pow16(enc16(vx, vz), 4)))
                assert lhs == rhs


# ---------------------------------------------------------------------------
# 1. Exact parser for Lean balanced `cond (Nat.ble i.val ...)` definitions
# ---------------------------------------------------------------------------

def eval_lean_bst(expr: str, val: int) -> int:
    """Evaluate a Lean `cond (Nat.ble <var> k) t e` balanced tree expression."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        # Check if outer parens match
        depth = 0
        matched = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    matched = False
                    break
        if matched:
            s = s[1:-1].strip()
        else:
            break
    if s.isdigit():
        return int(s)
    assert s.startswith("cond "), f"Unexpected token: {s[:40]}"
    rest = s[5:].strip()
    # Parse three top-level S-expr / atom arguments: cond_expr, then_expr, else_expr
    args = []
    i = 0
    L = len(rest)
    while i < L:
        while i < L and rest[i].isspace():
            i += 1
        if i >= L:
            break
        if rest[i] == "(":
            start = i
            depth = 0
            while i < L:
                if rest[i] == "(":
                    depth += 1
                elif rest[i] == ")":
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
                i += 1
            args.append(rest[start:i])
        else:
            start = i
            while i < L and not rest[i].isspace():
                i += 1
            args.append(rest[start:i])
    assert len(args) == 3, f"Expected 3 args in cond, got {len(args)}"
    m = re.match(r"^\(\s*Nat\.ble\s+\S+\s+(\d+)\s*\)$", args[0].strip())
    assert m is not None, f"Unexpected Nat.ble expr: {args[0]}"
    k = int(m.group(1))
    return eval_lean_bst(args[1] if val <= k else args[2], val)


def load_lean_bitsliced_code(lean_path: Path, prefix: str, n: int, r: int):
    """Parse exact `[Hx | Hz]` matrix from Lean `mkBitSlicedCode` bit-plane defs."""
    src = lean_path.read_text(encoding="utf-8")
    planes = {}
    for suf in ("x0", "x1", "z0", "z1"):
        pat = rf"^def\s+{re.escape(prefix)}_{suf}\s*\([^)]*\)\s*:\s*Nat\s*:=\s*(.+)$"
        m = re.search(pat, src, re.MULTILINE)
        assert m is not None, f"Could not find {prefix}_{suf} in {lean_path}"
        expr = m.group(1).strip()
        planes[suf] = [eval_lean_bst(expr, i) for i in range(r)]
    Hx = np.zeros((r, n), dtype=np.int32)
    Hz = np.zeros((r, n), dtype=np.int32)
    for i in range(r):
        x0, x1, z0, z1 = planes["x0"][i], planes["x1"][i], planes["z0"][i], planes["z1"][i]
        for j in range(n):
            Hx[i, j] = ((x0 >> j) & 1) | (((x1 >> j) & 1) << 1)
            Hz[i, j] = ((z0 >> j) & 1) | (((z1 >> j) & 1) << 1)
    return Hx, Hz


# ---------------------------------------------------------------------------
# 2. Direct binary-rank & (consta)cyclic symmetry verification on Lean matrix
# ---------------------------------------------------------------------------

def rref_mod2_u64(rows_bits: np.ndarray):
    """Binary RREF over F_2 on a 2D uint8 matrix; returns (basis_rows, pivot_cols)."""
    A = rows_bits.copy().astype(np.uint8) & 1
    m, ncols = A.shape
    pivs = []
    row = 0
    for col in range(ncols):
        piv = -1
        for i in range(row, m):
            if A[i, col]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        for i in range(m):
            if i != row and A[i, col]:
                A[i] ^= A[row]
        pivs.append(col)
        row += 1
    return A[:row], pivs


def in_rowspace_mod2(vec: np.ndarray, R: np.ndarray, pivs) -> bool:
    w = vec.copy().astype(np.uint8) & 1
    for pi, pc in enumerate(pivs):
        if w[pc]:
            w ^= R[pi]
    return not np.any(w)


def to_f16_bits(Hx: np.ndarray, Hz: np.ndarray) -> np.ndarray:
    """Represent each stabilizer row in F_16^n as 4n binary bits (matching enc16)."""
    r, n = Hx.shape
    B = np.zeros((r, 4 * n), dtype=np.uint8)
    for i in range(r):
        for j in range(n):
            val = enc16(int(Hx[i, j]), int(Hz[i, j]))
            for bit in range(4):
                B[i, 4 * j + bit] = (val >> bit) & 1
    return B


def verify_code_and_symmetry(name: str, Hx: np.ndarray, Hz: np.ndarray, const_f16: int):
    """
    Verify directly on the parsed Lean matrix `[Hx | Hz]`:
      1. Exact trace-symplectic commutativity and full F_2-rank r.
      2. Exact F_16-linearity (closure under scalar multiplication by w = 2 in F_16).
      3. Exact invariance under F_16-constacyclic shift:
         sigma(h_0, ..., h_{n-1}) = (const_f16 * h_{n-1}, h_0, ..., h_{n-2}).
    Returns the 1-ququart syndrome lookup table `syn[j, u]` (shape (n, 16), uint64)
    where `u in 0..15` indexes the Hermitian-dual coordinate `u = enc16(vx, vz)^4`.
    """
    r, n = Hx.shape
    assert r <= 64, "Syndromes must fit in uint64"

    # 1. Commutativity
    for i in range(r):
        for k in range(i + 1, r):
            s = 0
            for j in range(n):
                s ^= int(TR4[MUL4[Hx[i, j], Hz[k, j]] ^ MUL4[Hz[i, j], Hx[k, j]]])
            assert s == 0, f"{name}: non-commuting rows ({i}, {k})"

    # 2. Full F_2 rank in F_16-bit representation
    B = to_f16_bits(Hx, Hz)
    R, pivs = rref_mod2_u64(B)
    assert len(pivs) == r, f"{name}: rank {len(pivs)} != {r}"

    # 3. Closure under multiplication by primitive w = 2 in F_16 (implies full F_16-linearity)
    for i in range(r):
        scaled = np.zeros(4 * n, dtype=np.uint8)
        for j in range(n):
            v = mul16(2, enc16(int(Hx[i, j]), int(Hz[i, j])))
            for bit in range(4):
                scaled[4 * j + bit] = (v >> bit) & 1
        assert in_rowspace_mod2(scaled, R, pivs), f"{name}: not F_16-linear on row {i}"

    # 4. Closure under constacyclic shift sigma(h) = (const_f16 * h_{n-1}, h_0, ..., h_{n-2})
    for i in range(r):
        shifted = np.zeros(4 * n, dtype=np.uint8)
        h_last = mul16(const_f16, enc16(int(Hx[i, n - 1]), int(Hz[i, n - 1])))
        for bit in range(4):
            shifted[bit] = (h_last >> bit) & 1
        for j in range(1, n):
            v = enc16(int(Hx[i, j - 1]), int(Hz[i, j - 1]))
            for bit in range(4):
                shifted[4 * j + bit] = (v >> bit) & 1
        assert in_rowspace_mod2(shifted, R, pivs), f"{name}: not constacyclic (c={const_f16}) on row {i}"

    # 5. Build exact r-bit syndrome table syn[j, u] directly from Lean [Hx | Hz]
    syn = np.zeros((n, 16), dtype=np.uint64)
    for j in range(n):
        for u in range(1, 16):
            vx, vz = U_TO_VXZ[u]
            s_val = np.uint64(0)
            for i in range(r):
                bit = int(TR4[MUL4[Hx[i, j], vz] ^ MUL4[Hz[i, j], vx]])
                if bit:
                    s_val |= np.uint64(1) << np.uint64(i)
            syn[j, u] = s_val

    print(f"  [{name}] Lean matrix parsed: {r}x{n}, commuting=OK, fullRank={r}=OK, "
          f"F_16-linear=OK, constacyclic(c={const_f16})=OK")
    return syn


# ---------------------------------------------------------------------------
# 3. Exact Multi-Pass Radix-Bucketed Numba MITM Engine (m = 2, 3, 4)
# ---------------------------------------------------------------------------

@njit(inline="always")
def bsearch_u64(arr, lo, hi, target):
    """Exact binary search for `target` in sorted slice `arr[lo:hi]`."""
    l = lo
    r = hi
    while l < r:
        mid = (l + r) >> 1
        v = arr[mid]
        if v == target:
            return True
        elif v < target:
            l = mid + 1
        else:
            r = mid
    return False


@njit(parallel=True)
def mitm_half_m2(syn_L: np.ndarray, syn_R: np.ndarray, target_xor: np.uint64) -> int:
    """
    Exact check whether any u_L (wt <= 2 on syn_L) and u_R (wt <= 2 on syn_R)
    satisfy syn(u_L) ^ syn(u_R) == target_xor. Used for calibration on n = 91 (wt <= 5).
    """
    M = syn_L.shape[0]
    total = 1 + 15 * M + 225 * (M * (M - 1) // 2)
    arr = np.empty(total, dtype=np.uint64)
    pos = 0
    arr[pos] = np.uint64(0)
    pos += 1
    for i in range(M):
        for a in range(1, 16):
            arr[pos] = syn_L[i, a]
            pos += 1
    for i in range(M):
        for j in range(i + 1, M):
            for a in range(1, 16):
                sa = syn_L[i, a]
                for b in range(1, 16):
                    arr[pos] = sa ^ syn_L[j, b]
                    pos += 1
    arr.sort()

    # Query all weight <= 2 on syn_R
    base_hits = 1 if bsearch_u64(arr, 0, total, target_xor) else 0
    per_i = np.zeros(M, dtype=np.int64)
    for i in prange(M):
        lhits = 0
        for a in range(1, 16):
            if bsearch_u64(arr, 0, total, syn_R[i, a] ^ target_xor):
                lhits += 1
        for j in range(i + 1, M):
            for a in range(1, 16):
                sa = syn_R[i, a] ^ target_xor
                for b in range(1, 16):
                    if bsearch_u64(arr, 0, total, sa ^ syn_R[j, b]):
                        lhits += 1
        per_i[i] = lhits
    return base_hits + int(per_i.sum())


@njit(parallel=True)
def _count_m3_buckets(syn_L: np.ndarray, shift_b: np.uint64, n_buckets: int) -> np.ndarray:
    """Per-i0 bucket counts for weight <= 3 on syn_L (parallel across M + 1 tasks)."""
    M = syn_L.shape[0]
    counts = np.zeros((M + 1, n_buckets), dtype=np.int64)
    # Task M handles weight 0, 1, 2
    counts[M, 0] += 1
    for i in range(M):
        for a in range(1, 16):
            counts[M, syn_L[i, a] >> shift_b] += 1
    for i in range(M):
        for j in range(i + 1, M):
            for a in range(1, 16):
                sa = syn_L[i, a]
                for b in range(1, 16):
                    counts[M, (sa ^ syn_L[j, b]) >> shift_b] += 1
    # Tasks 0..M-1 handle weight 3 with first coordinate i
    for i in prange(M):
        row = counts[i]
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for a in range(1, 16):
                    sa = syn_L[i, a]
                    for b in range(1, 16):
                        sab = sa ^ syn_L[j, b]
                        for c in range(1, 16):
                            row[(sab ^ syn_L[k, c]) >> shift_b] += 1
    return counts


@njit(parallel=True)
def _fill_m3_buckets(syn_L: np.ndarray, shift_b: np.uint64, offsets: np.ndarray, table: np.ndarray):
    M = syn_L.shape[0]
    # Task M handles weight 0, 1, 2
    curM = offsets[M].copy()
    b0 = np.uint64(0)
    table[curM[b0]] = np.uint64(0)
    curM[b0] += 1
    for i in range(M):
        for a in range(1, 16):
            s = syn_L[i, a]
            bk = s >> shift_b
            table[curM[bk]] = s
            curM[bk] += 1
    for i in range(M):
        for j in range(i + 1, M):
            for a in range(1, 16):
                sa = syn_L[i, a]
                for b in range(1, 16):
                    s = sa ^ syn_L[j, b]
                    bk = s >> shift_b
                    table[curM[bk]] = s
                    curM[bk] += 1
    # Tasks 0..M-1 handle weight 3 with first coordinate i
    for i in prange(M):
        cur = offsets[i].copy()
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for a in range(1, 16):
                    sa = syn_L[i, a]
                    for b in range(1, 16):
                        sab = sa ^ syn_L[j, b]
                        for c in range(1, 16):
                            s = sab ^ syn_L[k, c]
                            bk = s >> shift_b
                            table[cur[bk]] = s
                            cur[bk] += 1


@njit(parallel=True)
def _sort_buckets(table: np.ndarray, b_starts: np.ndarray, n_buckets: int):
    for bk in prange(n_buckets):
        lo = b_starts[bk]
        hi = b_starts[bk + 1]
        if hi - lo > 1:
            table[lo:hi].sort()


@njit(parallel=True)
def _query_m3_buckets(syn_R: np.ndarray, target_xor: np.uint64, shift_b: np.uint64,
                      b_starts: np.ndarray, table: np.ndarray) -> int:
    """Count Right vectors whose required syndrome appears in `table` (hits == 0 iff zero pairs)."""
    M = syn_R.shape[0]
    hits = 0
    # Weight 0
    s0 = target_xor
    bk0 = s0 >> shift_b
    if bsearch_u64(table, b_starts[bk0], b_starts[bk0 + 1], s0):
        hits += 1
    # Weight 1 and 2
    for i in range(M):
        for a in range(1, 16):
            s = syn_R[i, a] ^ target_xor
            bk = s >> shift_b
            if bsearch_u64(table, b_starts[bk], b_starts[bk + 1], s):
                hits += 1
    for i in range(M):
        for j in range(i + 1, M):
            for a in range(1, 16):
                sa = syn_R[i, a] ^ target_xor
                for b in range(1, 16):
                    s = sa ^ syn_R[j, b]
                    bk = s >> shift_b
                    if bsearch_u64(table, b_starts[bk], b_starts[bk + 1], s):
                        hits += 1
    # Weight 3 in parallel across i
    per_i = np.zeros(M, dtype=np.int64)
    for i in prange(M):
        lhits = 0
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for a in range(1, 16):
                    sa = syn_R[i, a] ^ target_xor
                    for b in range(1, 16):
                        sab = sa ^ syn_R[j, b]
                        for c in range(1, 16):
                            s = sab ^ syn_R[k, c]
                            bk = s >> shift_b
                            if bsearch_u64(table, b_starts[bk], b_starts[bk + 1], s):
                                lhits += 1
        per_i[i] = lhits
    return hits + int(per_i.sum())


def mitm_half_m3(syn_L: np.ndarray, syn_R: np.ndarray, target_xor: np.uint64, r_bits: int) -> int:
    """Exact 256-bucket parallel MITM for m = 3 (covers total weight <= 7 on odd n = 2M + 1)."""
    n_buckets = 256
    shift_b = np.uint64(r_bits - 8)
    counts = _count_m3_buckets(syn_L, shift_b, n_buckets)
    b_totals = counts.sum(axis=0)
    b_starts = np.zeros(n_buckets + 1, dtype=np.int64)
    b_starts[1:] = np.cumsum(b_totals)
    total = int(b_starts[-1])
    offsets = np.zeros_like(counts)
    for bk in range(n_buckets):
        acc = b_starts[bk]
        for t in range(counts.shape[0]):
            offsets[t, bk] = acc
            acc += counts[t, bk]
    table = np.empty(total, dtype=np.uint64)
    _fill_m3_buckets(syn_L, shift_b, offsets, table)
    _sort_buckets(table, b_starts, n_buckets)
    return int(_query_m3_buckets(syn_R, target_xor, shift_b, b_starts, table))


# --- Multi-pass exact radix-bucketed MITM for m = 4 (n = 51, M = 25, 648M per side) ---

@njit(parallel=True)
def _count_m4_pass(syn_L: np.ndarray, shift_pass: np.uint64, pass_id: np.uint64,
                   shift_sub: np.uint64, sub_mask: np.uint64, n_sub: int) -> np.ndarray:
    """Count Left syndromes of weight <= 4 whose top pass-bits equal `pass_id`."""
    M = syn_L.shape[0]
    counts = np.zeros((M + 1, n_sub), dtype=np.int64)
    # Task M handles weights 0, 1, 2, 3
    if (np.uint64(0) >> shift_pass) == pass_id:
        counts[M, 0] += 1
    for i in range(M):
        for a in range(1, 16):
            s = syn_L[i, a]
            if (s >> shift_pass) == pass_id:
                counts[M, (s >> shift_sub) & sub_mask] += 1
    for i in range(M):
        for j in range(i + 1, M):
            for a in range(1, 16):
                sa = syn_L[i, a]
                for b in range(1, 16):
                    s = sa ^ syn_L[j, b]
                    if (s >> shift_pass) == pass_id:
                        counts[M, (s >> shift_sub) & sub_mask] += 1
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for a in range(1, 16):
                    sa = syn_L[i, a]
                    for b in range(1, 16):
                        sab = sa ^ syn_L[j, b]
                        for c in range(1, 16):
                            s = sab ^ syn_L[k, c]
                            if (s >> shift_pass) == pass_id:
                                counts[M, (s >> shift_sub) & sub_mask] += 1
    # Tasks 0..M-1 handle weight 4 in parallel across first index i
    for i in prange(M):
        row = counts[i]
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for l in range(k + 1, M):
                    for a in range(1, 16):
                        sa = syn_L[i, a]
                        for b in range(1, 16):
                            sab = sa ^ syn_L[j, b]
                            for c in range(1, 16):
                                sabc = sab ^ syn_L[k, c]
                                for d in range(1, 16):
                                    s = sabc ^ syn_L[l, d]
                                    if (s >> shift_pass) == pass_id:
                                        row[(s >> shift_sub) & sub_mask] += 1
    return counts


@njit(parallel=True)
def _fill_m4_pass(syn_L: np.ndarray, shift_pass: np.uint64, pass_id: np.uint64,
                  shift_sub: np.uint64, sub_mask: np.uint64,
                  offsets: np.ndarray, table: np.ndarray):
    M = syn_L.shape[0]
    curM = offsets[M].copy()
    if (np.uint64(0) >> shift_pass) == pass_id:
        table[curM[0]] = np.uint64(0)
        curM[0] += 1
    for i in range(M):
        for a in range(1, 16):
            s = syn_L[i, a]
            if (s >> shift_pass) == pass_id:
                bk = (s >> shift_sub) & sub_mask
                table[curM[bk]] = s
                curM[bk] += 1
    for i in range(M):
        for j in range(i + 1, M):
            for a in range(1, 16):
                sa = syn_L[i, a]
                for b in range(1, 16):
                    s = sa ^ syn_L[j, b]
                    if (s >> shift_pass) == pass_id:
                        bk = (s >> shift_sub) & sub_mask
                        table[curM[bk]] = s
                        curM[bk] += 1
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for a in range(1, 16):
                    sa = syn_L[i, a]
                    for b in range(1, 16):
                        sab = sa ^ syn_L[j, b]
                        for c in range(1, 16):
                            s = sab ^ syn_L[k, c]
                            if (s >> shift_pass) == pass_id:
                                bk = (s >> shift_sub) & sub_mask
                                table[curM[bk]] = s
                                curM[bk] += 1
    for i in prange(M):
        cur = offsets[i].copy()
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for l in range(k + 1, M):
                    for a in range(1, 16):
                        sa = syn_L[i, a]
                        for b in range(1, 16):
                            sab = sa ^ syn_L[j, b]
                            for c in range(1, 16):
                                sabc = sab ^ syn_L[k, c]
                                for d in range(1, 16):
                                    s = sabc ^ syn_L[l, d]
                                    if (s >> shift_pass) == pass_id:
                                        bk = (s >> shift_sub) & sub_mask
                                        table[cur[bk]] = s
                                        cur[bk] += 1


@njit(parallel=True)
def _query_m4_pass(syn_R: np.ndarray, target_xor: np.uint64,
                   shift_pass: np.uint64, pass_id: np.uint64,
                   shift_sub: np.uint64, sub_mask: np.uint64,
                   b_starts: np.ndarray, table: np.ndarray) -> int:
    """Count Right vectors matching `table` in this pass (hits == 0 iff zero pairs exist)."""
    M = syn_R.shape[0]
    hits = 0
    # Weight 0
    if (target_xor >> shift_pass) == pass_id:
        bk = (target_xor >> shift_sub) & sub_mask
        if bsearch_u64(table, b_starts[bk], b_starts[bk + 1], target_xor):
            hits += 1
    # Weight 1, 2, 3
    for i in range(M):
        for a in range(1, 16):
            s = syn_R[i, a] ^ target_xor
            if (s >> shift_pass) == pass_id:
                bk = (s >> shift_sub) & sub_mask
                if bsearch_u64(table, b_starts[bk], b_starts[bk + 1], s):
                    hits += 1
    for i in range(M):
        for j in range(i + 1, M):
            for a in range(1, 16):
                sa = syn_R[i, a] ^ target_xor
                for b in range(1, 16):
                    s = sa ^ syn_R[j, b]
                    if (s >> shift_pass) == pass_id:
                        bk = (s >> shift_sub) & sub_mask
                        if bsearch_u64(table, b_starts[bk], b_starts[bk + 1], s):
                            hits += 1
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for a in range(1, 16):
                    sa = syn_R[i, a] ^ target_xor
                    for b in range(1, 16):
                        sab = sa ^ syn_R[j, b]
                        for c in range(1, 16):
                            s = sab ^ syn_R[k, c]
                            if (s >> shift_pass) == pass_id:
                                bk = (s >> shift_sub) & sub_mask
                                if bsearch_u64(table, b_starts[bk], b_starts[bk + 1], s):
                                    hits += 1
    # Weight 4 in parallel
    per_i = np.zeros(M, dtype=np.int64)
    for i in prange(M):
        lhits = 0
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                for l in range(k + 1, M):
                    for a in range(1, 16):
                        sa = syn_R[i, a] ^ target_xor
                        for b in range(1, 16):
                            sab = sa ^ syn_R[j, b]
                            for c in range(1, 16):
                                sabc = sab ^ syn_R[k, c]
                                for d in range(1, 16):
                                    s = sabc ^ syn_R[l, d]
                                    if (s >> shift_pass) == pass_id:
                                        bk = (s >> shift_sub) & sub_mask
                                        if bsearch_u64(table, b_starts[bk], b_starts[bk + 1], s):
                                            lhits += 1
        per_i[i] = lhits
    return hits + int(per_i.sum())


def mitm_half_m4(syn_L: np.ndarray, syn_R: np.ndarray, target_xor: np.uint64,
                 r_bits: int, pass_bits: int = 3, verbose: bool = True) -> tuple:
    """
    Exact multi-pass radix-bucketed MITM for m = 4 (covers total weight <= 9 on odd n = 2M + 1).
    With pass_bits = 3 (8 passes), peak RAM is ~650 MB (81M uint64 entries per pass)
    and every one of the 648,236,626 Left syndromes is checked with zero loss.
    """
    n_passes = 1 << pass_bits
    sub_bits = 8
    n_sub = 1 << sub_bits
    shift_pass = np.uint64(r_bits - pass_bits)
    shift_sub = np.uint64(r_bits - pass_bits - sub_bits)
    sub_mask = np.uint64(n_sub - 1)
    total_hits = 0
    total_stored = 0
    t_all = time.time()
    for pid in range(n_passes):
        t0 = time.time()
        counts = _count_m4_pass(syn_L, shift_pass, np.uint64(pid), shift_sub, sub_mask, n_sub)
        b_totals = counts.sum(axis=0)
        b_starts = np.zeros(n_sub + 1, dtype=np.int64)
        b_starts[1:] = np.cumsum(b_totals)
        sz = int(b_starts[-1])
        total_stored += sz
        offsets = np.zeros_like(counts)
        for bk in range(n_sub):
            acc = b_starts[bk]
            for t in range(counts.shape[0]):
                offsets[t, bk] = acc
                acc += counts[t, bk]
        table = np.empty(sz, dtype=np.uint64)
        _fill_m4_pass(syn_L, shift_pass, np.uint64(pid), shift_sub, sub_mask, offsets, table)
        _sort_buckets(table, b_starts, n_sub)
        phits = int(_query_m4_pass(syn_R, target_xor, shift_pass, np.uint64(pid),
                                   shift_sub, sub_mask, b_starts, table))
        total_hits += phits
        if verbose:
            print(f"    pass {pid + 1}/{n_passes}: stored {sz:,} Left syndromes, hits={phits} ({time.time() - t0:.2f}s)")
    # Verify exact partition completeness!
    M = syn_L.shape[0]
    expected = (
        1
        + 15 * M
        + 225 * (M * (M - 1) // 2)
        + 3375 * (M * (M - 1) * (M - 2) // 6)
        + 50625 * (M * (M - 1) * (M - 2) * (M - 3) // 24)
    )
    assert total_stored == expected, f"Partition mismatch: {total_stored} != {expected}"
    if verbose:
        print(f"    partition completeness verified: {total_stored:,} / {expected:,} exact ({time.time() - t_all:.2f}s)")
    return total_hits, total_stored


# ---------------------------------------------------------------------------
# 4. Positive Calibration Tests (real codewords & planted boundary vectors)
# ---------------------------------------------------------------------------

def run_calibration_tests(syn97: np.ndarray, syn51: np.ndarray):
    print("\n=== Calibration Self-Tests (Positive & Negative Controls) ===")
    # Test 1: Real constacyclic code `parent_91_79_5` (d_pure = 5 exact!)
    # In `CodeQ4_Parent91.lean`, the centralizer shifts with constant w^3 (u -> (w^3 u_{90}, u_0..u_{89})),
    # so the stabilizer rowspace shifts with inverse constant w^{-3} = w^{12} = 15 in F_16.
    # With n = 91 = 2*45 + 1, m = 2 covers weight <= 5 => MUST find real weight-5 centralizer vectors!
    Hx91, Hz91 = load_lean_bitsliced_code(LEAN_P91, "parent_91_79_5", 91, 24)
    syn91 = verify_code_and_symmetry("parent_91_79_5 (calibration)", Hx91, Hz91, pow16(2, 12))
    t0 = time.time()
    hits91 = mitm_half_m2(syn91[1:46], syn91[46:91], syn91[0, 1])
    assert hits91 > 0, "Calibration FAILED: should find real weight-5 codewords in [[91,79,5]]_4!"
    print(f"  [PASS] Real code [[91,79,5]]_4 at m=2 (wt<=5): found {hits91:,} real weight-5 centralizer hits ({time.time()-t0:.2f}s)")

    # Test 2: Planted exact weight-7 vector on `egloo_97_73_8` (wt 7 = 1 + 3 + 3)
    # Note: for a random target syndrome in a 48-bit space, birthday collisions yield
    # ~58.6M^2 / 2^48 ~= 12.2 expected hits (including the exact planted vector!).
    planted97 = [(0, 1), (20, 5), (40, 11), (45, 9), (57, 3), (62, 14), (80, 7)]
    t97 = np.uint64(0)
    for pos, coeff in planted97:
        t97 ^= syn97[pos, coeff]
    hits_p97 = mitm_half_m3(syn97[1:49], syn97[49:97], syn97[0, 1] ^ t97, 48)
    assert hits_p97 >= 1, "Calibration FAILED: missed planted weight-7 vector on n=97!"
    print(f"  [PASS] Planted weight-7 boundary test on [[97,73,8]]_4: detected (hits={hits_p97}, random-coset exp ~12.2)")

    # Test 3: Planted exact weight-9 vector on `egloo_51_25_10` (wt 9 = 1 + 4 + 4)
    # Note: 1/8 of the 52-bit space (77.7M Left x 77.7M Right into 2^49) gives ~10.7 expected coset hits.
    planted51 = [(0, 1), (3, 4), (9, 13), (17, 2), (25, 15), (26, 6), (33, 8), (41, 11), (50, 9)]
    t51 = np.uint64(0)
    for pos, coeff in planted51:
        t51 ^= syn51[pos, coeff]
    left_syn = syn51[3, 4] ^ syn51[9, 13] ^ syn51[17, 2] ^ syn51[25, 15]
    right_syn = syn51[26, 6] ^ syn51[33, 8] ^ syn51[41, 11] ^ syn51[50, 9]
    assert (left_syn ^ right_syn ^ syn51[0, 1] ^ t51) == 0
    pid = int(left_syn >> np.uint64(52 - 3))
    counts = _count_m4_pass(syn51[1:26], np.uint64(49), np.uint64(pid), np.uint64(41), np.uint64(255), 256)
    b_totals = counts.sum(axis=0)
    b_starts = np.zeros(257, dtype=np.int64)
    b_starts[1:] = np.cumsum(b_totals)
    offsets = np.zeros_like(counts)
    for bk in range(256):
        acc = b_starts[bk]
        for t in range(counts.shape[0]):
            offsets[t, bk] = acc
            acc += counts[t, bk]
    table = np.empty(int(b_starts[-1]), dtype=np.uint64)
    _fill_m4_pass(syn51[1:26], np.uint64(49), np.uint64(pid), np.uint64(41), np.uint64(255), offsets, table)
    _sort_buckets(table, b_starts, 256)
    bk_l = int((left_syn >> np.uint64(41)) & np.uint64(255))
    assert bsearch_u64(table, b_starts[bk_l], b_starts[bk_l + 1], left_syn), "Planted Left syndrome missing!"
    hits_p51 = int(_query_m4_pass(syn51[26:51], syn51[0, 1] ^ t51,
                                  np.uint64(49), np.uint64(pid), np.uint64(41), np.uint64(255),
                                  b_starts, table))
    assert hits_p51 >= 1, "Calibration FAILED: missed planted weight-9 vector on n=51!"
    print(f"  [PASS] Planted weight-9 boundary test on [[51,25,10]]_4: exact Left match + detected in pass {pid+1}/8 (hits={hits_p51}, random-coset exp ~10.7)")


def main():
    print("=== Loading Exact Lean 4 Bit-Sliced Matrices from CodeQ4_EGLOO_Parents.lean ===")
    Hx97, Hz97 = load_lean_bitsliced_code(LEAN_EGLOO, "egloo_97_73_8", 97, 48)
    syn97 = verify_code_and_symmetry("egloo_97_73_8", Hx97, Hz97, 1)

    Hx51, Hz51 = load_lean_bitsliced_code(LEAN_EGLOO, "egloo_51_25_10", 51, 52)
    syn51 = verify_code_and_symmetry("egloo_51_25_10", Hx51, Hz51, pow16(2, 6))

    run_calibration_tests(syn97, syn51)

    print("\n=== Exact Verification 1: `egloo_97_73_8` (d_pure >= 8; checking ALL weights <= 7) ===")
    t0 = time.time()
    hits97 = mitm_half_m3(syn97[1:49], syn97[49:97], syn97[0, 1], 48)
    dt97 = time.time() - t0
    print(f"  Result: hits = {hits97} (58,628,521 Left x 58,628,521 Right exact checked in {dt97:.2f}s)")
    assert hits97 == 0, f"UNEXPECTED weight-<=7 centralizer vector in egloo_97_73_8 ({hits97} hits)!"
    print("  [CERTIFIED] `egloo_97_73_8`: ZERO nonzero centralizer vectors of weight <= 7 => d_pure >= 8!")

    print("\n=== Exact Verification 2: `egloo_51_25_10` (d_pure >= 10; checking ALL weights <= 9) ===")
    t0 = time.time()
    hits51, stored51 = mitm_half_m4(syn51[1:26], syn51[26:51], syn51[0, 1], 52, pass_bits=3, verbose=True)
    dt51 = time.time() - t0
    print(f"  Result: hits = {hits51} ({stored51:,} Left x {stored51:,} Right exact checked in {dt51:.2f}s)")
    assert hits51 == 0, f"UNEXPECTED weight-<=9 centralizer vector in egloo_51_25_10 ({hits51} hits)!"
    print("  [CERTIFIED] `egloo_51_25_10`: ZERO nonzero centralizer vectors of weight <= 9 => d_pure >= 10!")


if __name__ == "__main__":
    main()
