"""
Generate standalone pure-kernel Lean 4 modules for both EGLOO 2025 parents and all
13 punctured children:
  - CodeQ4_EGLOO_Parents.lean:
      * `egloo_51_25_10` (`[[51, 25, 10]]_4`): commuting, fullRank, UNCONDITIONAL
        `d_min(S) >= 15 > 10` (via GF(256) Vandermonde), and `isDistanceGe 10 -> isPureDistanceGe 10`!
      * `egloo_97_73_8` (`[[97, 73, 8]]_4`): commuting, fullRank, UNCONDITIONAL
        `d_min(S) >= 40 >> 8` (via exact symbolic R12 = F_16[t]/(Q(t)) CommRing +
        39 consecutive cyclic roots of g(x) + 96 explicit unit inverses), and
        `isDistanceGe 8 -> isPureDistanceGe 8`!
  - CodeQ4_Records_EGLOO.lean:
      * All 13 punctured children (11 from `[[97, 73, 8]]_4` + 2 from `[[51, 25, 10]]_4`):
        UNCONDITIONAL `eq_puncture`, `commuting`, `fullRank`, PLUS `parent.isDistanceGe d_p -> child.isPureDistanceGe d`!

ZERO sorry, ZERO native_decide, ZERO Mathlib.
"""
import json
import re
import urllib.request
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean" / "QECCProof"
Q4_DIR = ROOT / "results" / "q4_records"

TOK4 = {"0": 0, "1": 1, "a": 2, "a^2": 3}
MUL4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]


def mul16(a: int, b: int) -> int:
    r = 0
    for _ in range(4):
        if b & 1: r ^= a
        a <<= 1
        if a & 16: a ^= 0x13
        b >>= 1
    return r


POW16 = [1]
for _ in range(14):
    POW16.append(mul16(POW16[-1], 2))
INV16 = [0] + [POW16[(15 - POW16.index(x)) % 15] for x in range(1, 16)]
F4_16 = [0, 1, POW16[5], POW16[10]]


def mul256(a: int, b: int) -> int:
    r = 0
    for _ in range(8):
        if b & 1: r ^= a
        a <<= 1
        if a & 256: a ^= 0x11D
        b >>= 1
    return r


def pow256(a: int, e: int) -> int:
    r = 1
    while e:
        if e & 1: r = mul256(r, a)
        a = mul256(a, a)
        e >>= 1
    return r


POW256 = [1]
for _ in range(254):
    POW256.append(mul256(POW256[-1], 2))


Q97 = [1, 13, 13, 13, 2, 8, 3, 8, 2, 13, 13, 13, 1]


def r12_add(a, b):
    return [a[i] ^ b[i] for i in range(12)]


def r12_scale(c, a):
    return [mul16(c, a[i]) for i in range(12)]


def r12_shift(a):
    top = a[11]
    res = [0] * 12
    for i in range(11):
        res[i + 1] = a[i]
    for i in range(12):
        res[i] ^= mul16(top, Q97[i])
    return res


def r12_mul(a, b):
    acc = [0] * 12
    cur = list(b)
    for k in range(12):
        if a[k]:
            acc = r12_add(acc, r12_scale(a[k], cur))
        cur = r12_shift(cur)
    return acc


def r12_pow(a, e):
    res = [1] + [0] * 11
    b = list(a)
    while e:
        if e & 1:
            res = r12_mul(res, b)
        b = r12_mul(b, b)
        e >>= 1
    return res


def p_trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def p_divmod(a, b):
    a = list(a); p_trim(a); b = list(b); p_trim(b)
    db = len(b) - 1; ib = INV16[b[-1]]
    q = [0] * max(0, len(a) - db)
    while len(a) >= len(b):
        c = mul16(a[-1], ib)
        sh = len(a) - len(b)
        q[sh] = c
        for j in range(len(b)):
            a[sh + j] ^= mul16(c, b[j])
        p_trim(a)
    return p_trim(q), a


def p_gcd(a, b):
    while b:
        _, r = p_divmod(a, b)
        a, b = b, r
    if a:
        inv = INV16[a[-1]]
        a = [mul16(x, inv) for x in a]
    return a


def p_egcd_inv(a, mod):
    old_r, r = list(a), list(mod)
    old_s, s = [1], []
    while r:
        q, rem = p_divmod(old_r, r)
        old_r, r = r, rem
        qs = []
        if q and s:
            qs = [0] * (len(q) + len(s) - 1)
            for i, qi in enumerate(q):
                for j, sj in enumerate(s):
                    qs[i + j] ^= mul16(qi, sj)
            p_trim(qs)
        n = max(len(old_s), len(qs))
        ns = p_trim([(old_s[i] if i < len(old_s) else 0) ^ (qs[i] if i < len(qs) else 0) for i in range(n)])
        old_s, s = s, ns
    inv = INV16[old_r[-1]]
    res = [mul16(x, inv) for x in old_s]
    return res + [0] * (12 - len(res))


def fetch_parent(n: int, k: int):
    url = f"https://www.codetables.de/QECC/QECC.php?q=16&n={n}&k={k}"
    html = urllib.request.urlopen(url, timeout=25).read().decode("latin1", errors="ignore")
    txt = re.sub(r"<[^>]+>", " ", html)
    txt = re.sub(r"\s+", " ", txt)
    pos = txt.find("stabilizer matrix:")
    rows = re.findall(r"\[([^\[\]]+)\]", txt[pos + len("stabilizer matrix:") :])
    Hx, Hz = [], []
    for row in rows:
        if "|" not in row:
            continue
        l, r = row.split("|")
        lt, rt = l.strip().split(), r.strip().split()
        if len(lt) != n or len(rt) != n:
            continue
        Hx.append([TOK4[t] for t in lt])
        Hz.append([TOK4[t] for t in rt])
    return np.array(Hx, dtype=np.int32), np.array(Hz, dtype=np.int32)


def mat_to_bits(Hx: np.ndarray, Hz: np.ndarray):
    r, n = Hx.shape
    x0, x1, z0, z1 = [], [], [], []
    for i in range(r):
        mx0 = mx1 = mz0 = mz1 = 0
        for j in range(n):
            vx, vz = int(Hx[i, j]), int(Hz[i, j])
            if vx & 1: mx0 |= (1 << j)
            if vx & 2: mx1 |= (1 << j)
            if vz & 1: mz0 |= (1 << j)
            if vz & 2: mz1 |= (1 << j)
        x0.append(mx0); x1.append(mx1); z0.append(mz0); z1.append(mz1)
    return x0, x1, z0, z1


def to_bin_matrix(Hx: np.ndarray, Hz: np.ndarray) -> np.ndarray:
    r, n = Hx.shape
    B = np.zeros((r, 4 * n), dtype=np.uint8)
    for i in range(r):
        for j in range(n):
            B[i, 4 * j + 0] = int(Hx[i, j]) & 1
            B[i, 4 * j + 1] = (int(Hx[i, j]) >> 1) & 1
            B[i, 4 * j + 2] = int(Hz[i, j]) & 1
            B[i, 4 * j + 3] = (int(Hz[i, j]) >> 1) & 1
    return B


def compute_rank_cert(Hx: np.ndarray, Hz: np.ndarray):
    B = to_bin_matrix(Hx, Hz)
    r, cols = B.shape
    A = B.copy()
    pivs = []
    row = 0
    for col in range(cols):
        piv = -1
        for i in range(row, r):
            if A[i, col]:
                piv = i
                break
        if piv == -1:
            continue
        A[[row, piv]] = A[[piv, row]]
        for i in range(r):
            if i != row and A[i, col]:
                A[i] ^= A[row]
        pivs.append(col)
        row += 1
        if row == r:
            break
    assert len(pivs) == r
    M = B[:, pivs].copy()
    aug = np.hstack([M, np.eye(r, dtype=np.uint8)])
    for i in range(r):
        piv = next(k for k in range(i, r) if aug[k, i])
        aug[[i, piv]] = aug[[piv, i]]
        for k in range(r):
            if k != i and aug[k, i]:
                aug[k] ^= aug[i]
    Minv = aug[:, r:]
    assert np.array_equal((M @ Minv) % 2, np.eye(r, dtype=np.uint8))
    hrm = [sum(int(M[i, k]) << k for k in range(r)) for i in range(r)]
    icm = [sum(int(Minv[k, j]) << k for k in range(r)) for j in range(r)]
    return pivs, hrm, icm


def pack_nat_array(vals: list[int], bits: int) -> int:
    acc = 0
    for idx, v in enumerate(vals):
        assert 0 <= v < (1 << bits)
        acc |= v << (bits * idx)
    return acc


def bst_ble_nat(var: str, vals: list[int], lo: int = 0, hi: int | None = None) -> str:
    if hi is None:
        hi = len(vals)
    if hi - lo == 1:
        return str(int(vals[lo]))
    mid = (lo + hi) // 2
    return f"(cond (Nat.ble {var} {mid - 1}) {bst_ble_nat(var, vals, lo, mid)} {bst_ble_nat(var, vals, mid, hi)})"


def bst_ble_str(var: str, items: list[str], lo: int = 0, hi: int | None = None) -> str:
    if hi is None:
        hi = len(items)
    if hi - lo == 1:
        return items[lo]
    mid = (lo + hi) // 2
    return f"(cond (Nat.ble {var} {mid - 1}) {bst_ble_str(var, items, lo, mid)} {bst_ble_str(var, items, mid, hi)})"


def fmt_match_fn(name: str, dom_type: str, vals: list[int]) -> str:
    return f"def {name} (i : {dom_type}) : Nat := {bst_ble_nat('i.val', vals)}"


def fmt_2d_nat(name: str, d1: str, d2: str, mat: list[list[int]]) -> str:
    lines = []
    row_calls = []
    for bi, row in enumerate(mat):
        rname = f"{name}_r{bi}"
        lines.append(f"private def {rname} (j : Nat) : Nat := {bst_ble_nat('j', row)}")
        row_calls.append(f"({rname} j.val)")
    lines.append(f"def {name} (b : {d1}) (j : {d2}) : Nat := {bst_ble_str('b.val', row_calls)}")
    return "\n".join(lines)


def fmt_vec12_table(name: str, dom_type: str, vecs: list[list[int]]) -> str:
    items = []
    for v in vecs:
        fields = ", ".join(f"mkF16 {int(c)}" for c in v)
        items.append(f"⟨{fields}⟩")
    return f"def {name} (j : {dom_type}) : Vec12 := {bst_ble_str('j.val', items)}"


def fmt_piv_match(name: str, r: int, n: int, pivs: list[int]) -> str:
    items = [f"(⟨{p // 4}, by decide⟩, ⟨{p % 4}, by decide⟩)" for p in pivs]
    return f"def {name} (k : Fin {r}) : Fin {n} × Fin 4 := {bst_ble_str('k.val', items)}"


def main():
    # --- 1. [[51, 25, 10]]_4 data ---
    Hx51, Hz51 = fetch_parent(51, 25)
    assert Hx51.shape == (52, 51)
    x0_51, x1_51, z0_51, z1_51 = mat_to_bits(Hx51, Hz51)
    piv51, hrm51, icm51 = compute_rank_cert(Hx51, Hz51)
    piv51_packed = pack_nat_array(piv51, 9)

    H51_16 = np.zeros((52, 51), dtype=np.int32)
    for i in range(52):
        for j in range(51):
            H51_16[i, j] = F4_16[int(Hx51[i, j])] ^ mul16(2, F4_16[int(Hz51[i, j])])
    M13 = H51_16[[4 * b for b in range(13)]]
    for b in range(13):
        for k, sc in enumerate([1, 2, 4, 8]):
            assert all(H51_16[4 * b + k, j] == mul16(sc, int(M13[b, j])) for j in range(51))

    w16_256 = 152
    emb16_256 = [0] + [pow256(w16_256, POW16.index(x)) for x in range(1, 16)]
    # Find r0
    roots51 = []
    for x in range(1, 256):
        ok = True
        for b in range(13):
            acc = 0; xp = 1
            for j in range(51):
                c = emb16_256[int(M13[b, j])]
                if c: acc ^= mul256(c, xp)
                xp = mul256(xp, x)
            if acc != 0: ok = False; break
        if ok: roots51.append(x)
    assert len(roots51) == 38
    r0 = roots51[0]
    zeta51 = POW256[5]
    b_inv_51 = pow(5, -1, 51)
    s51_vec = [pow256(mul256(r0, pow256(zeta51, (b_inv_51 * 5) % 51)), j) for j in range(51)]
    a51_vec = [pow256(zeta51, (b_inv_51 * j) % 51) for j in range(51)]
    a51_pow_tbl = [[pow256(a51_vec[j], t) for j in range(51)] for t in range(14)]
    for t in range(14):
        for b in range(13):
            acc = 0
            for j in range(51):
                c = emb16_256[int(M13[b, j])]
                if c: acc ^= mul256(mul256(c, s51_vec[j]), a51_pow_tbl[t][j])
            assert acc == 0

    # Factor M13 = C51 * Toeplitz(g51) over F_16 (deg g51 = 38, 13x13 C51) for 34x faster Vandermonde check!
    g51 = p_trim([int(x) for x in M13[0]])
    for b in range(1, 13):
        g51 = p_gcd(g51, p_trim([int(x) for x in M13[b]]))
    assert len(g51) == 39, f"Expected deg 38 g51, got len {len(g51)}"
    C51 = np.zeros((13, 13), dtype=np.int32)
    for b in range(13):
        q, rem = p_divmod([int(x) for x in M13[b]], g51)
        assert rem == []
        for k, coeff in enumerate(q):
            C51[b, k] = coeff
    for t in range(14):
        acc = 0
        for u in range(39):
            c = emb16_256[int(g51[u])]
            if c: acc ^= mul256(mul256(c, s51_vec[u]), a51_pow_tbl[t][u])
        assert acc == 0
    c51_list = [[int(C51[b, k]) for k in range(13)] for b in range(13)]

    # --- 2. [[97, 73, 8]]_4 data ---
    Hx97, Hz97 = fetch_parent(97, 73)
    assert Hx97.shape == (48, 97)
    x0_97, x1_97, z0_97, z1_97 = mat_to_bits(Hx97, Hz97)
    piv97, hrm97, icm97 = compute_rank_cert(Hx97, Hz97)

    H97_16 = np.zeros((48, 97), dtype=np.int32)
    for i in range(48):
        for j in range(97):
            H97_16[i, j] = F4_16[int(Hx97[i, j])] ^ mul16(2, F4_16[int(Hz97[i, j])])
    M12 = H97_16[[4 * b for b in range(12)]]
    for b in range(12):
        for k, sc in enumerate([1, 2, 4, 8]):
            assert all(H97_16[4 * b + k, j] == mul16(sc, int(M12[b, j])) for j in range(97))

    g97 = [1] + [0] * 96 + [1]
    for b in range(12):
        g97 = p_gcd(g97, p_trim([int(x) for x in M12[b]]))
    assert len(g97) == 86
    C97 = np.zeros((12, 12), dtype=np.int32)
    for b in range(12):
        q, rem = p_divmod([int(x) for x in M12[b]], g97)
        assert rem == []
        for k, coeff in enumerate(q):
            C97[b, k] = coeff

    t_r12 = [0, 1] + [0] * 10
    b_inv_97 = pow(3, -1, 97)
    zeta97 = r12_pow(t_r12, b_inv_97)
    alpha97 = [r12_pow(zeta97, j) for j in range(97)]
    one12 = [1] + [0] * 11
    inv_diff97 = [p_egcd_inv(p_trim(r12_add(alpha97[k], one12)), Q97) for k in range(1, 97)]
    for k in range(1, 97):
        assert r12_mul(r12_add(alpha97[k], one12), inv_diff97[k - 1]) == one12
    for m in range(39):
        acc = [0] * 12
        for j in range(86):
            if g97[j]:
                acc = r12_add(acc, r12_scale(g97[j], alpha97[(j * (78 + m)) % 97]))
        assert acc == [0] * 12

    emb_arms = " ".join(f"| {'_' if i == 15 else i} => {v}" for i, v in enumerate(emb16_256))
    q97_arms = " ".join(f"| {'_' if i == 11 else i} => ⟨{Q97[i]}, by decide⟩" for i in range(12))
    m13_list = [[int(M13[b, j]) for j in range(51)] for b in range(13)]
    m12_list = [[int(M12[b, j]) for j in range(97)] for b in range(12)]
    c97_list = [[int(C97[b, k]) for k in range(12)] for b in range(12)]

    parents_lean = f"""/-
  QECCProof/CodeQ4_EGLOO_Parents.lean
  Standalone (Mathlib-free) pure-kernel formalization of the two EGLOO 2025
  quaternary parent codes:
    1. `egloo_51_25_10` (`[[51, 25, 10]]_4`):
         - `egloo_51_25_10_commuting`, `egloo_51_25_10_fullRank`
         - `egloo_51_25_10_dual_wt_ge_15` (UNCONDITIONAL `d_min(S) >= 15 > 10` via GF(256) Vandermonde!)
         - `egloo_51_25_10_pure_of_dist` (`isDistanceGe 10 -> isPureDistanceGe 10`)
    2. `egloo_97_73_8` (`[[97, 73, 8]]_4`):
         - `egloo_97_73_8_commuting`, `egloo_97_73_8_fullRank`
         - Exact symbolic CommRing `R12 = F_16[t]/(Q(t))` (deg 12, zero brute-force ring checks!)
         - `egloo_97_73_8_dual_wt_ge_40` (UNCONDITIONAL `d_min(S) >= 40 >> 8` via 39 consecutive cyclic roots!)
         - `egloo_97_73_8_pure_of_dist` (`isDistanceGe 8 -> isPureDistanceGe 8`)

  ZERO sorry, ZERO native_decide, ZERO Mathlib.
-/
import QECCProof.CodeQ4_Parent91
import QECCProof.MacWilliamsLP

namespace QECCProof.EGLOO

open QECCProof.Q4
open QECCProof.Q4.Fast
open QECCProof.Q4.FastWide
open QECCProof.GF256
open QECCProof.P91

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem enc16_add : ∀ x1 z1 x2 z2 : F4,
    enc16 (f4Add x1 x2) (f4Add z1 z2) = f16Add (enc16 x1 z1) (enc16 x2 z2) := by decide

theorem enc16_zero_zero : enc16 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide

theorem enc16_combine {{N r : Nat}} (S : Q4StabCode N r) (c : Fin r → Bool) (j : Fin N) :
    enc16 ((S.combine c).vx j) ((S.combine c).vz j) =
      (List.finRange r).foldl
        (fun acc i => if c i then f16Add acc (enc16 (S.hx i j) (S.hz i j)) else acc) ⟨0, by decide⟩ := by
  unfold Q4StabCode.combine
  dsimp only
  generalize List.finRange r = l
  have hgen : ∀ (m : List (Fin r)) (ax az : F4),
      enc16 (m.foldl (fun acc i => if c i then f4Add acc (S.hx i j) else acc) ax)
            (m.foldl (fun acc i => if c i then f4Add acc (S.hz i j) else acc) az) =
      m.foldl (fun acc i => if c i then f16Add acc (enc16 (S.hx i j) (S.hz i j)) else acc) (enc16 ax az) := by
    intro m
    induction m with
    | nil => intro ax az; rfl
    | cons a tl ih =>
      intro ax az
      simp only [List.foldl_cons]
      cases c a with
      | false => exact ih ax az
      | true => simp only [↓reduceIte]; rw [ih, enc16_add]
  exact hgen l ⟨0, by decide⟩ ⟨0, by decide⟩

/-! ### 1. Parent `[[51, 25, 10]]_4` and Unconditional `d_min(S) >= 15 > 10` -/

@[inline] def mkF16 (n : Nat) : F16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
@[inline] def mkF256 (n : Nat) : F256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩

{fmt_match_fn("egloo_51_25_10_x0", "Fin 52", x0_51)}
{fmt_match_fn("egloo_51_25_10_x1", "Fin 52", x1_51)}
{fmt_match_fn("egloo_51_25_10_z0", "Fin 52", z0_51)}
{fmt_match_fn("egloo_51_25_10_z1", "Fin 52", z1_51)}
def egloo_51_25_10 : Q4StabCode 51 52 :=
  mkBitSlicedCode 51 52 egloo_51_25_10_x0 egloo_51_25_10_x1 egloo_51_25_10_z0 egloo_51_25_10_z1
{fmt_piv_match("egloo_51_25_10_pivCols", 52, 51, piv51)}
{fmt_match_fn("egloo_51_25_10_hRowMask", "Fin 52", hrm51)}
{fmt_match_fn("egloo_51_25_10_invColMask", "Fin 52", icm51)}

theorem egloo_51_25_10_commuting : egloo_51_25_10.commuting :=
  commuting_of_fastCommCheck128 (by decide) egloo_51_25_10_x0 egloo_51_25_10_x1 egloo_51_25_10_z0 egloo_51_25_10_z1 (by decide)

theorem egloo_51_25_10_fullRank : egloo_51_25_10.fullRank :=
  fullRank_of_fastRankCheck (by decide) egloo_51_25_10 egloo_51_25_10_pivCols egloo_51_25_10_hRowMask egloo_51_25_10_invColMask (by decide)

{fmt_match_fn("emb16To256Nat", "F16", emb16_256)}
@[inline] def emb16To256 (x : F16) : F256 := mkF256 (emb16To256Nat x)

theorem emb16To256_zero : emb16To256 ⟨0, by decide⟩ = 0 := by decide
theorem emb16To256_add : ∀ a b : F16, emb16To256 (f16Add a b) = f256Add (emb16To256 a) (emb16To256 b) := by decide
theorem emb16To256_mul : ∀ a b : F16, emb16To256 (f16Mul a b) = f256Mul (emb16To256 a) (emb16To256 b) := by decide
theorem emb16To256_eq_zero : ∀ a : F16, emb16To256 a = 0 ↔ a = ⟨0, by decide⟩ := by decide

{fmt_2d_nat("m13Nat", "Fin 13", "Fin 51", m13_list)}
@[inline] def M13 (b : Fin 13) (j : Fin 51) : F16 := mkF16 (m13Nat b j)

{fmt_2d_nat("c51Nat", "Fin 13", "Fin 13", c51_list)}
@[inline] def C51 (b k : Fin 13) : F16 := mkF16 (c51Nat b k)

{fmt_match_fn("g51CoeffNat", "Fin 39", g51)}
@[inline] def g51Coeff (u : Fin 39) : F16 := mkF16 (g51CoeffNat u)

@[inline] def g51Shift (k : Fin 13) (j : Fin 51) : F16 :=
  if h1 : k.val ≤ j.val then
    if h2 : j.val - k.val < 39 then g51Coeff ⟨j.val - k.val, h2⟩ else ⟨0, by decide⟩
  else ⟨0, by decide⟩

theorem egloo51_enc_eq_M13 : ∀ (b : Fin 13) (k : Fin 4) (j : Fin 51),
    enc16 (egloo_51_25_10.hx ⟨4 * b.val + k.val, by omega⟩ j)
          (egloo_51_25_10.hz ⟨4 * b.val + k.val, by omega⟩ j) =
      f16Mul (scale4 k) (M13 b j) := by decide

theorem m13_eq_C51_g51 : ∀ (b : Fin 13) (j : Fin 51),
    M13 b j = (List.finRange 13).foldl (fun acc k => f16Add acc (f16Mul (C51 b k) (g51Shift k j))) ⟨0, by decide⟩ := by decide

{fmt_match_fn("s51Nat", "Fin 51", s51_vec)}
@[inline] def s51 (j : Fin 51) : F256 := mkF256 (s51Nat j)

{fmt_match_fn("a51Nat", "Fin 51", a51_vec)}
@[inline] def a51 (j : Fin 51) : F256 := mkF256 (a51Nat j)

{fmt_2d_nat("a51PowNat", "Fin 14", "Fin 51", a51_pow_tbl)}
@[inline] def a51PowTbl (t : Fin 14) (j : Fin 51) : F256 := mkF256 (a51PowNat t j)

theorem s51_ne_zero : ∀ j : Fin 51, s51 j ≠ 0 := by decide
theorem a51_ne_zero : ∀ j : Fin 51, a51 j ≠ 0 := by decide
theorem a51_inj : ∀ i j : Fin 51, a51 i = a51 j → i = j := by decide
theorem s51_zero : s51 ⟨0, by decide⟩ = 1 := by decide
theorem s51_step : ∀ j : Fin 50, s51 ⟨j.val + 1, by omega⟩ = f256Mul (s51 ⟨j.val, by omega⟩) (s51 ⟨1, by decide⟩) := by decide
theorem a51_zero : a51 ⟨0, by decide⟩ = 1 := by decide
theorem a51_step : ∀ j : Fin 50, a51 ⟨j.val + 1, by omega⟩ = f256Mul (a51 ⟨j.val, by omega⟩) (a51 ⟨1, by decide⟩) := by decide
theorem a51PowTbl_zero : ∀ j : Fin 51, a51PowTbl ⟨0, by decide⟩ j = 1 := by decide
theorem a51PowTbl_step : ∀ (t : Fin 13) (j : Fin 51),
    a51PowTbl ⟨t.val + 1, by omega⟩ j = f256Mul (a51PowTbl ⟨t.val, by omega⟩ j) (a51 j) := by decide

theorem a51PowTbl_eq_f256Pow (t : Fin 14) (j : Fin 51) :
    a51PowTbl t j = f256Pow (a51 j) t.val := by
  rcases t with ⟨tv, hlt⟩
  induction tv with
  | zero => exact a51PowTbl_zero j
  | succ k ih =>
    have hstep := a51PowTbl_step ⟨k, by omega⟩ j
    rw [hstep, ih (by omega)]; rfl

theorem s51_eq_pow (j : Fin 51) : s51 j = f256Pow (s51 ⟨1, by decide⟩) j.val := by
  rcases j with ⟨jv, hlt⟩
  induction jv with
  | zero => exact s51_zero
  | succ k ih => rw [s51_step ⟨k, by omega⟩, ih (by omega)]; rfl

theorem a51_eq_pow (j : Fin 51) : a51 j = f256Pow (a51 ⟨1, by decide⟩) j.val := by
  rcases j with ⟨jv, hlt⟩
  induction jv with
  | zero => exact a51_zero
  | succ k ih => rw [a51_step ⟨k, by omega⟩, ih (by omega)]; rfl

theorem f256Pow_add (x : F256) (m n : Nat) : f256Pow x (m + n) = f256Mul (f256Pow x m) (f256Pow x n) := by
  induction n with
  | zero => exact (f256Mul_one (f256Pow x m)).symm
  | succ n ih =>
    change f256Mul (f256Pow x (m + n)) x = f256Mul (f256Pow x m) (f256Mul (f256Pow x n) x)
    rw [ih, f256Mul_assoc]

theorem f256Pow_mul_base (x y : F256) (e : Nat) : f256Pow (f256Mul x y) e = f256Mul (f256Pow x e) (f256Pow y e) := by
  induction e with
  | zero => exact (f256Mul_one 1).symm
  | succ k ih =>
    unfold f256Pow; rw [ih]
    rw [f256Mul_assoc (f256Pow x k), ← f256Mul_assoc (f256Pow y k) x y, f256Mul_comm (f256Pow y k) x,
        f256Mul_assoc x (f256Pow y k) y, ← f256Mul_assoc (f256Pow x k) x]

/-- SINGLE-POLYNOMIAL 14-ROOT CHECK FOR `[[51, 25, 10]]_4` (ONLY 546 `f256Mul`s — 34x faster than checking all 13 rows!). -/
theorem g51_vandermonde_zero : ∀ t : Fin 14,
    (List.finRange 39).foldl
      (fun acc u => f256Add acc (f256Mul (f256Mul (emb16To256 (g51Coeff u)) (s51 ⟨u.val, by omega⟩)) (a51PowTbl t ⟨u.val, by omega⟩))) 0 = 0 := by decide

theorem g51Shift_vandermonde_zero (k : Fin 13) (t : Fin 14) :
    (List.finRange 51).foldl
      (fun acc j => f256Add acc (f256Mul (f256Mul (emb16To256 (g51Shift k j)) (s51 j)) (a51PowTbl t j))) 0 = 0 := by
  have hfil : ∀ j ∈ List.finRange 51,
      ((k.val ≤ j.val) && (j.val - k.val < 39)) = false →
      f256Mul (f256Mul (emb16To256 (g51Shift k j)) (s51 j)) (a51PowTbl t j) = 0 := by
    intro j _ hf
    unfold g51Shift
    by_cases h1 : k.val ≤ j.val
    · by_cases h2 : j.val - k.val < 39
      · simp [h1, h2] at hf
      · simp only [h1, h2, ↓reduceDIte, emb16To256_zero, f256Zero_mul]
    · simp only [h1, ↓reduceDIte, emb16To256_zero, f256Zero_mul]
  have hfold_fil : ∀ (l : List (Fin 51)) (p : Fin 51 → Bool) (f : Fin 51 → F256),
      (∀ x ∈ l, p x = false → f x = 0) →
      l.foldl (fun acc x => f256Add acc (f x)) 0 = (l.filter p).foldl (fun acc x => f256Add acc (f x)) 0 := by
    intro l p f hz
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldl_cons, List.filter_cons]
      cases hp : p a with
      | false => rw [hz a (List.Mem.head _) hp, f256Add_zero]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (fun x hx => hz x (List.Mem.tail _ hx))
      | true =>
        simp only [↓reduceIte, List.foldl_cons, f256Zero_add]
        rw [foldl_f256Add_init tl f, foldl_f256Add_init (tl.filter p) f, ih (fun x hx => hz x (List.Mem.tail _ hx))]
  rw [hfold_fil _ (fun j => (k.val ≤ j.val) && (j.val - k.val < 39)) _ hfil]
  have hlist_eq : (List.finRange 51).filter (fun j => (k.val ≤ j.val) && (j.val - k.val < 39)) =
      (List.finRange 39).map (fun u : Fin 39 => (⟨k.val + u.val, by omega⟩ : Fin 51)) :=
    (by decide : ∀ k : Fin 13, (List.finRange 51).filter (fun j => (k.val ≤ j.val) && (j.val - k.val < 39)) =
      (List.finRange 39).map (fun u : Fin 39 => (⟨k.val + u.val, by omega⟩ : Fin 51))) k
  rw [hlist_eq, List.foldl_map]
  let fac : F256 := f256Mul (s51 ⟨k.val, by omega⟩) (a51PowTbl t ⟨k.val, by omega⟩)
  have hterm : ∀ u ∈ List.finRange 39,
      f256Mul (f256Mul (emb16To256 (g51Shift k ⟨k.val + u.val, by omega⟩)) (s51 ⟨k.val + u.val, by omega⟩)) (a51PowTbl t ⟨k.val + u.val, by omega⟩) =
      f256Mul fac (f256Mul (f256Mul (emb16To256 (g51Coeff u)) (s51 ⟨u.val, by omega⟩)) (a51PowTbl t ⟨u.val, by omega⟩)) := by
    intro u _
    have h1 : k.val ≤ k.val + u.val := by omega
    have h2 : k.val + u.val - k.val < 39 := by have := u.isLt; omega
    have hg : g51Shift k ⟨k.val + u.val, by omega⟩ = g51Coeff u := by
      unfold g51Shift; simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (Nat.add_sub_cancel_left k.val u.val)
    have hs_add : s51 ⟨k.val + u.val, by omega⟩ = f256Mul (s51 ⟨k.val, by omega⟩) (s51 ⟨u.val, by omega⟩) := by
      rw [s51_eq_pow ⟨k.val + u.val, by omega⟩, s51_eq_pow ⟨k.val, by omega⟩, s51_eq_pow ⟨u.val, by omega⟩]
      exact f256Pow_add _ k.val u.val
    have ha_add : a51PowTbl t ⟨k.val + u.val, by omega⟩ = f256Mul (a51PowTbl t ⟨k.val, by omega⟩) (a51PowTbl t ⟨u.val, by omega⟩) := by
      rw [a51PowTbl_eq_f256Pow, a51PowTbl_eq_f256Pow, a51PowTbl_eq_f256Pow]
      have ha1 : a51 ⟨k.val + u.val, by omega⟩ = f256Mul (a51 ⟨k.val, by omega⟩) (a51 ⟨u.val, by omega⟩) := by
        rw [a51_eq_pow ⟨k.val + u.val, by omega⟩, a51_eq_pow ⟨k.val, by omega⟩, a51_eq_pow ⟨u.val, by omega⟩]
        exact f256Pow_add _ k.val u.val
      rw [ha1, f256Pow_mul_base]
    rw [hg, hs_add, ha_add]
    dsimp only [fac]
    generalize emb16To256 (g51Coeff u) = E
    generalize s51 ⟨k.val, by omega⟩ = Sk
    generalize s51 ⟨u.val, by omega⟩ = Su
    generalize a51PowTbl t ⟨k.val, by omega⟩ = Ak
    generalize a51PowTbl t ⟨u.val, by omega⟩ = Au
    rw [← f256Mul_assoc E Sk Su, f256Mul_comm E Sk, f256Mul_assoc Sk E Su,
        f256Mul_assoc Sk (f256Mul E Su) (f256Mul Ak Au),
        ← f256Mul_assoc (f256Mul E Su) Ak Au, f256Mul_comm (f256Mul E Su) Ak,
        f256Mul_assoc Ak (f256Mul E Su) Au, ← f256Mul_assoc Sk Ak]
  rw [foldl_f256Add_congr _ _ _ hterm, ← foldl_f256Mul_left, g51_vandermonde_zero t, f256Mul_zero]

theorem m13_vandermonde_zero (b : Fin 13) (t : Fin 14) :
    (List.finRange 51).foldl
      (fun acc j => f256Add acc (f256Mul (f256Mul (emb16To256 (M13 b j)) (s51 j)) (a51PowTbl t j))) 0 = 0 := by
  have hstep : ∀ j ∈ List.finRange 51,
      f256Mul (f256Mul (emb16To256 (M13 b j)) (s51 j)) (a51PowTbl t j) =
      (List.finRange 13).foldl (fun acc k => f256Add acc
        (f256Mul (emb16To256 (C51 b k)) (f256Mul (f256Mul (emb16To256 (g51Shift k j)) (s51 j)) (a51PowTbl t j)))) 0 := by
    intro j _
    rw [m13_eq_C51_g51 b j]
    have hfold : ∀ (l : List (Fin 13)) (acc0 : F16),
        f256Mul (f256Mul (emb16To256 (l.foldl (fun acc k => f16Add acc (f16Mul (C51 b k) (g51Shift k j))) acc0)) (s51 j)) (a51PowTbl t j) =
        l.foldl (fun acc k => f256Add acc
          (f256Mul (emb16To256 (C51 b k)) (f256Mul (f256Mul (emb16To256 (g51Shift k j)) (s51 j)) (a51PowTbl t j))))
          (f256Mul (f256Mul (emb16To256 acc0) (s51 j)) (a51PowTbl t j)) := by
      intro l
      induction l with
      | nil => intro acc0; rfl
      | cons a tl ih =>
        intro acc0
        simp only [List.foldl_cons]
        rw [ih, emb16To256_add, emb16To256_mul, f256Add_mul, f256Add_mul,
            f256Mul_assoc (emb16To256 (C51 b a)) (emb16To256 (g51Shift a j)) (s51 j),
            f256Mul_assoc (emb16To256 (C51 b a)) _ (a51PowTbl t j)]
    have h := hfold (List.finRange 13) ⟨0, by decide⟩
    rw [emb16To256_zero, f256Zero_mul, f256Zero_mul] at h
    exact h
  have hswap : ∀ (l1 : List (Fin 51)) (l2 : List (Fin 13)) (f : Fin 51 → Fin 13 → F256),
      l1.foldl (fun acc j => f256Add acc (l2.foldl (fun acc2 k => f256Add acc2 (f j k)) 0)) 0 =
      l2.foldl (fun acc2 k => f256Add acc2 (l1.foldl (fun acc j => f256Add acc (f j k)) 0)) 0 := by
    intro l1 l2 f
    induction l1 with
    | nil =>
      simp only [List.foldl_nil]
      have hz : ∀ m : List (Fin 13), m.foldl (fun acc (_ : Fin 13) => f256Add acc 0) 0 = 0 := by
        intro m; induction m with | nil => rfl | cons _ tl iht => rw [List.foldl_cons, f256Add_zero]; exact iht
      exact (hz l2).symm
    | cons a tl ih =>
      simp only [List.foldl_cons, f256Zero_add]
      rw [foldl_f256Add_init tl, ih]
      have hadd : ∀ (m : List (Fin 13)) (g1 g2 : Fin 13 → F256),
          f256Add (m.foldl (fun acc k => f256Add acc (g1 k)) 0)
                  (m.foldl (fun acc k => f256Add acc (g2 k)) 0) =
          m.foldl (fun acc k => f256Add acc (f256Add (g1 k) (g2 k))) 0 := by
        intro m g1 g2
        induction m with
        | nil => exact f256Add_zero 0
        | cons x rs ihr =>
          simp only [List.foldl_cons, f256Zero_add]
          rw [foldl_f256Add_init rs g1, foldl_f256Add_init rs g2, foldl_f256Add_init rs (fun k => f256Add (g1 k) (g2 k)), ← ihr]
          have h4 : ∀ A B C D : F256, f256Add (f256Add A B) (f256Add C D) = f256Add (f256Add A C) (f256Add B D) := by
            intro A B C D; rw [f256Add_assoc, f256Add_assoc]; congr 1
            rw [← f256Add_assoc B C D, f256Add_comm B C, f256Add_assoc]
          exact h4 _ _ _ _
      rw [hadd]
      apply foldl_f256Add_congr; intro k _
      exact (foldl_f256Add_init tl (fun j => f j k) (f a k)).symm
  rw [foldl_f256Add_congr _ _ _ hstep, hswap]
  have hzero13 : ∀ m : List (Fin 13),
      (∀ k ∈ m, (List.finRange 51).foldl (fun acc j => f256Add acc (f256Mul (emb16To256 (C51 b k)) (f256Mul (f256Mul (emb16To256 (g51Shift k j)) (s51 j)) (a51PowTbl t j)))) 0 = 0) →
      m.foldl (fun acc k => f256Add acc ((List.finRange 51).foldl (fun acc2 j => f256Add acc2 (f256Mul (emb16To256 (C51 b k)) (f256Mul (f256Mul (emb16To256 (g51Shift k j)) (s51 j)) (a51PowTbl t j)))) 0)) 0 = 0 := by
    intro m hm
    induction m with
    | nil => rfl
    | cons a tl iht => rw [List.foldl_cons, hm a (List.Mem.head _), f256Add_zero]; exact iht (fun k hk => hm k (List.Mem.tail _ hk))
  apply hzero13; intro k _
  rw [← foldl_f256Mul_left, g51Shift_vandermonde_zero k t, f256Mul_zero]

theorem egloo51_row_vandermonde_zero (i : Fin 52) (t : Fin 14) :
    (List.finRange 51).foldl
      (fun acc j => f256Add acc (f256Mul (f256Mul (emb16To256 (enc16 (egloo_51_25_10.hx i j) (egloo_51_25_10.hz i j))) (s51 j)) (f256Pow (a51 j) t.val))) 0 = 0 := by
  let b : Fin 13 := ⟨i.val / 4, by omega⟩
  let k : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hi_eq : i = ⟨4 * b.val + k.val, by omega⟩ := Fin.ext (by dsimp [b, k]; omega)
  have hcongr : ∀ j ∈ List.finRange 51,
      f256Mul (f256Mul (emb16To256 (enc16 (egloo_51_25_10.hx i j) (egloo_51_25_10.hz i j))) (s51 j)) (f256Pow (a51 j) t.val) =
      f256Mul (emb16To256 (scale4 k)) (f256Mul (f256Mul (emb16To256 (M13 b j)) (s51 j)) (a51PowTbl t j)) := by
    intro j _
    rw [hi_eq, egloo51_enc_eq_M13 b k j, emb16To256_mul, ← a51PowTbl_eq_f256Pow t j]
    rw [f256Mul_assoc (emb16To256 (scale4 k)) (emb16To256 (M13 b j)) (s51 j),
        f256Mul_assoc (emb16To256 (scale4 k)) (f256Mul (emb16To256 (M13 b j)) (s51 j)) (a51PowTbl t j)]
  rw [foldl_f256Add_congr _ _ _ hcongr, ← foldl_f256Mul_left, m13_vandermonde_zero b t, f256Mul_zero]

/-- UNCONDITIONAL DUAL-DISTANCE BOUND: Every nonzero stabilizer codeword in `[[51, 25, 10]]_4`
    has symplectic weight `>= 15 > 10`! -/
theorem egloo_51_25_10_dual_wt_ge_15 (c : Fin 52 → Bool) (hnz : (egloo_51_25_10.combine c).isNonzero) :
    15 ≤ q4Weight (egloo_51_25_10.combine c) := by
  let u := egloo_51_25_10.combine c
  let w : Fin 51 → F256 := fun j => f256Mul (emb16To256 (enc16 (u.vx j) (u.vz j))) (s51 j)
  have hpow : ∀ m, m < 15 - 1 →
      (List.finRange 51).foldl (fun acc j => f256Add acc (f256Mul (w j) (f256Pow (a51 j) (0 + m)))) 0 = 0 := by
    intro m hm
    have h0m : 0 + m = m := Nat.zero_add m
    rw [h0m]
    let t : Fin 14 := ⟨m, by omega⟩
    have hw_eq : ∀ j : Fin 51,
        f256Mul (w j) (f256Pow (a51 j) t.val) =
        (List.finRange 52).foldl
          (fun acc i => f256Add acc (if c i then f256Mul (f256Mul (emb16To256 (enc16 (egloo_51_25_10.hx i j) (egloo_51_25_10.hz i j))) (s51 j)) (f256Pow (a51 j) t.val) else 0)) 0 := by
      intro j
      dsimp only [w, u]
      rw [enc16_combine egloo_51_25_10 c j]
      have hfold : ∀ (l : List (Fin 52)) (acc0 : F16),
          f256Mul (f256Mul (emb16To256 (l.foldl (fun acc i => if c i then f16Add acc (enc16 (egloo_51_25_10.hx i j) (egloo_51_25_10.hz i j)) else acc) acc0)) (s51 j)) (f256Pow (a51 j) t.val) =
          l.foldl (fun acc i => f256Add acc (if c i then f256Mul (f256Mul (emb16To256 (enc16 (egloo_51_25_10.hx i j) (egloo_51_25_10.hz i j))) (s51 j)) (f256Pow (a51 j) t.val) else 0))
            (f256Mul (f256Mul (emb16To256 acc0) (s51 j)) (f256Pow (a51 j) t.val)) := by
        intro l
        induction l with
        | nil => intro acc0; rfl
        | cons a tl ih =>
          intro acc0
          simp only [List.foldl_cons]
          cases c a with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, f256Add_zero]; exact ih acc0
          | true =>
            simp only [↓reduceIte]
            rw [ih, emb16To256_add, f256Add_mul, f256Add_mul]
      have h := hfold (List.finRange 52) ⟨0, by decide⟩
      rw [emb16To256_zero, f256Zero_mul, f256Zero_mul] at h
      exact h
    have hswap : ∀ (l1 : List (Fin 51)) (l2 : List (Fin 52)) (f : Fin 51 → Fin 52 → F256),
        l1.foldl (fun acc j => f256Add acc (l2.foldl (fun acc2 i => f256Add acc2 (f j i)) 0)) 0 =
        l2.foldl (fun acc2 i => f256Add acc2 (l1.foldl (fun acc j => f256Add acc (f j i)) 0)) 0 := by
      intro l1 l2 f
      induction l1 with
      | nil =>
        simp only [List.foldl_nil]
        have hz : ∀ m : List (Fin 52), m.foldl (fun acc (_ : Fin 52) => f256Add acc 0) 0 = 0 := by
          intro m; induction m with | nil => rfl | cons _ tl iht => rw [List.foldl_cons, f256Add_zero]; exact iht
        exact (hz l2).symm
      | cons a tl ih =>
        simp only [List.foldl_cons, f256Zero_add]
        rw [foldl_f256Add_init tl, ih]
        have hadd : ∀ (m : List (Fin 52)) (g1 g2 : Fin 52 → F256),
            f256Add (m.foldl (fun acc i => f256Add acc (g1 i)) 0)
                    (m.foldl (fun acc i => f256Add acc (g2 i)) 0) =
            m.foldl (fun acc i => f256Add acc (f256Add (g1 i) (g2 i))) 0 := by
          intro m g1 g2
          induction m with
          | nil => exact f256Add_zero 0
          | cons b rs ihr =>
            simp only [List.foldl_cons, f256Zero_add]
            rw [foldl_f256Add_init rs g1, foldl_f256Add_init rs g2, foldl_f256Add_init rs (fun i => f256Add (g1 i) (g2 i)), ← ihr]
            have h4 : ∀ A B C D : F256, f256Add (f256Add A B) (f256Add C D) = f256Add (f256Add A C) (f256Add B D) := by
              intro A B C D; rw [f256Add_assoc, f256Add_assoc]; congr 1
              rw [← f256Add_assoc B C D, f256Add_comm B C, f256Add_assoc]
            exact h4 _ _ _ _
        rw [hadd]
        apply foldl_f256Add_congr; intro i _
        exact (foldl_f256Add_init tl (fun j => f j i) (f a i)).symm
    rw [foldl_f256Add_congr _ _ _ (fun j _ => hw_eq j), hswap]
    have hzero_list : ∀ m : List (Fin 52),
        (∀ i ∈ m, (List.finRange 51).foldl (fun acc j => f256Add acc (if c i then f256Mul (f256Mul (emb16To256 (enc16 (egloo_51_25_10.hx i j) (egloo_51_25_10.hz i j))) (s51 j)) (f256Pow (a51 j) t.val) else 0)) 0 = 0) →
        m.foldl (fun acc i => f256Add acc ((List.finRange 51).foldl (fun acc2 j => f256Add acc2 (if c i then f256Mul (f256Mul (emb16To256 (enc16 (egloo_51_25_10.hx i j) (egloo_51_25_10.hz i j))) (s51 j)) (f256Pow (a51 j) t.val) else 0)) 0)) 0 = 0 := by
      intro m hm
      induction m with
      | nil => rfl
      | cons a tl iht =>
        rw [List.foldl_cons, hm a (List.Mem.head _), f256Add_zero]
        exact iht (fun i hi => hm i (List.Mem.tail _ hi))
    apply hzero_list; intro i _
    cases c i with
    | true => exact egloo51_row_vandermonde_zero i t
    | false =>
      have hz51 : ∀ m : List (Fin 51), m.foldl (fun acc (_ : Fin 51) => f256Add acc 0) 0 = 0 := by
        intro m; induction m with | nil => rfl | cons _ tl iht => rw [List.foldl_cons, f256Add_zero]; exact iht
      exact hz51 _
  have hwnz : ∃ j0 : Fin 51, w j0 ≠ 0 := by
    rcases hnz with ⟨j0, hj0⟩
    refine ⟨j0, fun h0 => ?_⟩
    rcases f256_no_zero_div _ _ h0 with h1 | h2
    · have he := (enc16_eq_zero _ _).mp ((emb16To256_eq_zero _).mp h1)
      rcases hj0 with hx | hz
      · exact hx he.1
      · exact hz he.2
    · exact s51_ne_zero j0 h2
  have hge := gf256_shifted_vandermonde_weight_ge a51 a51_inj a51_ne_zero w 0 15 hpow hwnz
  have hfeq : (fun j : Fin 51 => w j != 0) = (fun j : Fin 51 => !u.isZeroAt j) := by
    funext j
    cases h : (w j != 0) with
    | false =>
      have hw0 : w j = 0 := by
        cases hq : (w j == 0) with
        | true => exact beq_iff_eq.mp hq
        | false => simp [bne, hq] at h
      rcases f256_no_zero_div _ _ hw0 with h1 | h2
      · have he := (enc16_eq_zero _ _).mp ((emb16To256_eq_zero _).mp h1)
        unfold Q4Vec.isZeroAt; rw [he.1, he.2]; rfl
      · exact absurd h2 (s51_ne_zero j)
    | true =>
      have hwn : w j ≠ 0 := bne_iff_ne.mp h
      unfold Q4Vec.isZeroAt
      cases hx : (u.vx j == ⟨0, by decide⟩) <;> cases hz : (u.vz j == ⟨0, by decide⟩) <;> try rfl
      exfalso; apply hwn
      have hx0 : u.vx j = ⟨0, by decide⟩ := beq_iff_eq.mp hx
      have hz0 : u.vz j = ⟨0, by decide⟩ := beq_iff_eq.mp hz
      dsimp only [w]; rw [hx0, hz0, enc16_zero_zero, emb16To256_zero, f256Zero_mul]
  unfold q4Weight; rw [← hfeq]; exact hge

/-- Purity reduction for `[[51, 25, 10]]_4`: general distance `>= 10` implies PURE distance `>= 10`! -/
theorem egloo_51_25_10_pure_of_dist (hdist : egloo_51_25_10.isDistanceGe 10) :
    egloo_51_25_10.isPureDistanceGe 10 := by
  intro v hnz hcent
  by_cases hin : egloo_51_25_10.inRowSpace v
  · rcases hin with ⟨c, rfl⟩
    have h15 := egloo_51_25_10_dual_wt_ge_15 c hnz
    omega
  · exact hdist v hcent hin

/-! ### 2. Exact Symbolic CommRing `R12 = F_16[t]/(Q(t))` and `[[97, 73, 8]]_4` `d_min(S) >= 40` -/

{fmt_match_fn("egloo_97_73_8_x0", "Fin 48", x0_97)}
{fmt_match_fn("egloo_97_73_8_x1", "Fin 48", x1_97)}
{fmt_match_fn("egloo_97_73_8_z0", "Fin 48", z0_97)}
{fmt_match_fn("egloo_97_73_8_z1", "Fin 48", z1_97)}
def egloo_97_73_8 : Q4StabCode 97 48 :=
  mkBitSlicedCode 97 48 egloo_97_73_8_x0 egloo_97_73_8_x1 egloo_97_73_8_z0 egloo_97_73_8_z1
{fmt_piv_match("egloo_97_73_8_pivCols", 48, 97, piv97)}
{fmt_match_fn("egloo_97_73_8_hRowMask", "Fin 48", hrm97)}
{fmt_match_fn("egloo_97_73_8_invColMask", "Fin 48", icm97)}

theorem egloo_97_73_8_commuting : egloo_97_73_8.commuting :=
  commuting_of_fastCommCheck128 (by decide) egloo_97_73_8_x0 egloo_97_73_8_x1 egloo_97_73_8_z0 egloo_97_73_8_z1 (by decide)

theorem egloo_97_73_8_fullRank : egloo_97_73_8.fullRank :=
  fullRank_of_fastRankCheck (by decide) egloo_97_73_8 egloo_97_73_8_pivCols egloo_97_73_8_hRowMask egloo_97_73_8_invColMask (by decide)

/-- Quotient ring `R12 = F_16[t]/(Q(t))` represented as `Fin 12 -> F16`. -/
abbrev R12 := Fin 12 → F16

@[inline] def q97Coeff (i : Fin 12) : F16 := match i.val with {q97_arms}

def r12Zero : R12 := fun _ => ⟨0, by decide⟩
def r12One : R12 := fun i => if i.val == 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
def r12Add (a b : R12) : R12 := fun i => f16Add (a i) (b i)
def r12Scale (c : F16) (a : R12) : R12 := fun i => f16Mul c (a i)
def r12Embed (c : F16) : R12 := r12Scale c r12One

/-- Multiplication by `t` modulo monic degree-12 `Q97(t)`. -/
def r12Shift (a : R12) : R12 :=
  let top := a ⟨11, by decide⟩
  fun i =>
    let prev := match i.val with
      | 0 => ⟨0, by decide⟩
      | k + 1 => a ⟨k % 12, Nat.mod_lt _ (by decide)⟩
    f16Add prev (f16Mul top (q97Coeff i))

def r12ShiftPow : Nat → R12 → R12
  | 0, a => a
  | k + 1, a => r12Shift (r12ShiftPow k a)

/-- Full polynomial multiplication in `R12 = F_16[t]/(Q97(t))`. -/
def r12Mul (a b : R12) : R12 :=
  (List.finRange 12).foldl (fun acc k => r12Add acc (r12Scale (a k) (r12ShiftPow k.val b))) r12Zero

def r12Pow (a : R12) : Nat → R12
  | 0 => r12One
  | k + 1 => r12Mul (r12Pow a k) a

theorem r12One_ne_zero : r12One ≠ r12Zero := by
  intro h
  have h0 := congrFun h ⟨0, by decide⟩
  exact absurd h0 (by decide)

theorem r12Add_comm (a b : R12) : r12Add a b = r12Add b a := funext (fun i => f16Add_comm (a i) (b i))
theorem r12Add_assoc (a b c : R12) : r12Add (r12Add a b) c = r12Add a (r12Add b c) := funext (fun i => f16Add_assoc (a i) (b i) (c i))
theorem r12Add_zero (a : R12) : r12Add a r12Zero = a := funext (fun i => f16Add_zero (a i))
theorem r12Zero_add (a : R12) : r12Add r12Zero a = a := funext (fun i => f16Zero_add (a i))
theorem r12Add_self (a : R12) : r12Add a a = r12Zero := funext (fun i => f16Add_self (a i))

theorem r12Scale_zero (a : R12) : r12Scale ⟨0, by decide⟩ a = r12Zero := funext (fun i => f16Zero_mul (a i))
theorem r12Scale_one (a : R12) : r12Scale ⟨1, by decide⟩ a = a := funext (fun i => f16One_mul (a i))
theorem r12Scale_r12Zero (c : F16) : r12Scale c r12Zero = r12Zero := funext (fun _ => f16Mul_zero c)
theorem r12Scale_add (c : F16) (a b : R12) : r12Scale c (r12Add a b) = r12Add (r12Scale c a) (r12Scale c b) :=
  funext (fun i => f16Mul_add c (a i) (b i))
theorem r12Add_scale (c1 c2 : F16) (a : R12) : r12Scale (f16Add c1 c2) a = r12Add (r12Scale c1 a) (r12Scale c2 a) :=
  funext (fun i => f16Add_mul c1 c2 (a i))
theorem r12Scale_scale (c1 c2 : F16) (a : R12) : r12Scale c1 (r12Scale c2 a) = r12Scale (f16Mul c1 c2) a :=
  funext (fun i => (f16Mul_assoc c1 c2 (a i)).symm)

theorem r12Shift_zero : r12Shift r12Zero = r12Zero := by
  funext i; rcases i with ⟨iv, hlt⟩; unfold r12Shift r12Zero
  cases iv with
  | zero => dsimp only; rw [f16Zero_mul, f16Add_zero]
  | succ k => dsimp only; rw [f16Zero_mul, f16Add_zero]

theorem r12Shift_add (a b : R12) : r12Shift (r12Add a b) = r12Add (r12Shift a) (r12Shift b) := by
  funext i; rcases i with ⟨iv, hlt⟩; unfold r12Shift r12Add
  cases iv with
  | zero => dsimp only; rw [f16Zero_add, f16Zero_add, f16Zero_add, f16Add_mul]
  | succ k => dsimp only; rw [f16Add_mul, f16Add_4]

theorem r12Shift_scale (c : F16) (a : R12) : r12Shift (r12Scale c a) = r12Scale c (r12Shift a) := by
  funext i; rcases i with ⟨iv, hlt⟩; unfold r12Shift r12Scale
  cases iv with
  | zero => dsimp only; rw [f16Zero_add, f16Zero_add, f16Mul_assoc]
  | succ k => dsimp only; rw [f16Mul_add, f16Mul_assoc]

theorem r12ShiftPow_zero (k : Nat) : r12ShiftPow k r12Zero = r12Zero := by
  induction k with | zero => rfl | succ k ih => unfold r12ShiftPow; rw [ih, r12Shift_zero]

theorem r12ShiftPow_add (k : Nat) (a b : R12) : r12ShiftPow k (r12Add a b) = r12Add (r12ShiftPow k a) (r12ShiftPow k b) := by
  induction k with | zero => rfl | succ k ih => unfold r12ShiftPow; rw [ih, r12Shift_add]

theorem r12ShiftPow_scale (k : Nat) (c : F16) (a : R12) : r12ShiftPow k (r12Scale c a) = r12Scale c (r12ShiftPow k a) := by
  induction k with | zero => rfl | succ k ih => unfold r12ShiftPow; rw [ih, r12Shift_scale]

theorem r12ShiftPow_shiftPow (k m : Nat) (a : R12) : r12ShiftPow k (r12ShiftPow m a) = r12ShiftPow (k + m) a := by
  induction k with
  | zero => simp [r12ShiftPow]
  | succ k ih =>
    unfold r12ShiftPow
    have h : k + 1 + m = (k + m) + 1 := by omega
    rw [ih, h]

theorem foldl_r12Add_init {{α : Type}} (l : List α) (f : α → R12) (init : R12) :
    l.foldl (fun acc x => r12Add acc (f x)) init = r12Add init (l.foldl (fun acc x => r12Add acc (f x)) r12Zero) := by
  induction l generalizing init with
  | nil => exact (r12Add_zero init).symm
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (r12Add init (f a)), ih (r12Add r12Zero (f a)), r12Zero_add, r12Add_assoc]

theorem foldl_r12Add_congr {{α : Type}} (l : List α) (f g : α → R12) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => r12Add acc (f x)) r12Zero = l.foldl (fun acc x => r12Add acc (g x)) r12Zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.Mem.head _)]
    rw [foldl_r12Add_init t f, foldl_r12Add_init t g, ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_r12Add_add {{α : Type}} (l : List α) (f g : α → R12) :
    l.foldl (fun acc x => r12Add acc (r12Add (f x) (g x))) r12Zero =
      r12Add (l.foldl (fun acc x => r12Add acc (f x)) r12Zero)
             (l.foldl (fun acc x => r12Add acc (g x)) r12Zero) := by
  induction l with
  | nil => exact (r12Add_zero r12Zero).symm
  | cons a t ih =>
    simp only [List.foldl_cons, r12Zero_add]
    rw [foldl_r12Add_init t (fun x => r12Add (f x) (g x)), foldl_r12Add_init t f, foldl_r12Add_init t g, ih]
    rw [r12Add_assoc, r12Add_assoc]; congr 1
    rw [← r12Add_assoc (g a), r12Add_comm (g a), r12Add_assoc]

theorem foldl_r12Add_scale {{α : Type}} (l : List α) (c : F16) (f : α → R12) :
    r12Scale c (l.foldl (fun acc x => r12Add acc (f x)) r12Zero) =
      l.foldl (fun acc x => r12Add acc (r12Scale c (f x))) r12Zero := by
  induction l with
  | nil => exact r12Scale_r12Zero c
  | cons a t ih =>
    simp only [List.foldl_cons, r12Zero_add]
    rw [foldl_r12Add_init t f, foldl_r12Add_init t (fun x => r12Scale c (f x)), r12Scale_add, ih]

theorem foldl_r12Add_shiftPow {{α : Type}} (l : List α) (k : Nat) (f : α → R12) :
    r12ShiftPow k (l.foldl (fun acc x => r12Add acc (f x)) r12Zero) =
      l.foldl (fun acc x => r12Add acc (r12ShiftPow k (f x))) r12Zero := by
  induction l with
  | nil => exact r12ShiftPow_zero k
  | cons a t ih =>
    simp only [List.foldl_cons, r12Zero_add]
    rw [foldl_r12Add_init t f, foldl_r12Add_init t (fun x => r12ShiftPow k (f x)), r12ShiftPow_add, ih]

theorem foldl_r12Add_swap {{α β : Type}} (l1 : List α) (l2 : List β) (f : α → β → R12) :
    l1.foldl (fun acc x => r12Add acc (l2.foldl (fun acc2 y => r12Add acc2 (f x y)) r12Zero)) r12Zero =
    l2.foldl (fun acc2 y => r12Add acc2 (l1.foldl (fun acc x => r12Add acc (f x y)) r12Zero)) r12Zero := by
  induction l1 with
  | nil =>
    simp only [List.foldl_nil]
    have hz : ∀ m : List β, m.foldl (fun acc (_ : β) => r12Add acc r12Zero) r12Zero = r12Zero := by
      intro m; induction m with | nil => rfl | cons _ tl iht => rw [List.foldl_cons, r12Add_zero]; exact iht
    exact (hz l2).symm
  | cons a t ih =>
    simp only [List.foldl_cons, r12Zero_add]
    rw [foldl_r12Add_init t, ih, ← foldl_r12Add_add]
    apply foldl_r12Add_congr; intro y _
    exact (foldl_r12Add_init t (fun x => f x y) (f a y)).symm

theorem foldl_r12Add_zero {{α : Type}} (l : List α) (f : α → R12) (h : ∀ x ∈ l, f x = r12Zero) :
    l.foldl (fun acc x => r12Add acc (f x)) r12Zero = r12Zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons, h a (List.Mem.head _), r12Add_zero]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

theorem foldl_r12Add_single {{α : Type}} [DecidableEq α] (l : List α) (f : α → R12) (a0 : α)
    (hmem : a0 ∈ l) (hnd : l.Nodup) (hzero : ∀ x ∈ l, x ≠ a0 → f x = r12Zero) :
    l.foldl (fun acc x => r12Add acc (f x)) r12Zero = f a0 := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.foldl_cons, r12Zero_add]
    by_cases ha : a = a0
    · subst ha
      rw [foldl_r12Add_init t f]
      have ht0 : t.foldl (fun acc x => r12Add acc (f x)) r12Zero = r12Zero :=
        foldl_r12Add_zero t f (fun x hx => hzero x (List.Mem.tail _ hx) (fun heq => hnd'.1 (heq ▸ hx)))
      rw [ht0, r12Add_zero]
    · have ha0 : f a = r12Zero := hzero a (List.Mem.head _) ha
      rw [ha0]
      have hmem' : a0 ∈ t := by cases hmem with | head => exact absurd rfl ha | tail _ h => exact h
      exact ih hmem' hnd'.2 (fun x hx => hzero x (List.Mem.tail _ hx))

/-- Basis expansion `r12ShiftPow k r12One` for `k < 12` is the standard basis vector `e_k`! -/
theorem r12ShiftPow_one_basis : ∀ (k i : Fin 12),
    r12ShiftPow k.val r12One i = if i == k then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by decide

theorem r12_eq_mul_one (a : R12) : r12Mul a r12One = a := by
  funext i
  unfold r12Mul
  have hval : ∀ (l : List (Fin 12)) (f : Fin 12 → R12),
      (l.foldl (fun acc k => r12Add acc (f k)) r12Zero) i =
      l.foldl (fun acc k => f16Add acc (f k i)) ⟨0, by decide⟩ := by
    intro l f
    have hgen : ∀ (m : List (Fin 12)) (init : R12),
        (m.foldl (fun acc k => r12Add acc (f k)) init) i =
        m.foldl (fun acc k => f16Add acc (f k i)) (init i) := by
      intro m; induction m with | nil => intro _; rfl | cons x tl ih => intro init; exact ih (r12Add init (f x))
    exact hgen l r12Zero
  rw [hval]
  have hsingle : ∀ (l : List (Fin 12)), l.Nodup → i ∈ l →
      l.foldl (fun acc k => f16Add acc (r12Scale (a k) (r12ShiftPow k.val r12One) i)) ⟨0, by decide⟩ = a i := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons x tl ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, f16Zero_add]
      unfold r12Scale
      rw [r12ShiftPow_one_basis x i]
      by_cases hix : i = x
      · subst hix; simp only [beq_self_eq_true, ↓reduceIte, f16Mul_one]
        rw [foldl_f16Add_init tl]
        have ht0 : tl.foldl (fun acc k => f16Add acc (f16Mul (a k) (r12ShiftPow k.val r12One i))) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
          apply foldl_f16Add_zero; intro k hk
          rw [r12ShiftPow_one_basis k i]
          have hne : i ≠ k := fun h => hnd'.1 (h ▸ hk)
          simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
          exact f16Mul_zero (a k)
        rw [ht0, f16Add_zero]
      · simp only [beq_eq_false_iff_ne.mpr hix, Bool.false_eq_true, ↓reduceIte, f16Mul_zero]
        have hmem' : i ∈ tl := by cases hmem with | head => exact absurd rfl hix | tail _ h => exact h
        exact ih hnd'.2 hmem'
  exact hsingle (List.finRange 12) (List.nodup_finRange 12) (List.mem_finRange i)

/-- Every `a : R12` is `r12Mul a r12One` => `r12Mul_comm` follows SYMBOLICALLY in 8 lines! -/
theorem r12Mul_comm (a b : R12) : r12Mul a b = r12Mul b a := by
  have hL : r12Mul a b =
      (List.finRange 12).foldl (fun acc k => r12Add acc
        ((List.finRange 12).foldl (fun acc2 m => r12Add acc2
          (r12Scale (f16Mul (a k) (b m)) (r12ShiftPow (k.val + m.val) r12One))) r12Zero)) r12Zero := by
    unfold r12Mul
    conv => lhs; arg 1; ext acc k; rw [← r12_eq_mul_one b]; unfold r12Mul
    apply foldl_r12Add_congr; intro k _
    rw [foldl_r12Add_shiftPow, foldl_r12Add_scale]
    apply foldl_r12Add_congr; intro m _
    rw [r12ShiftPow_scale, r12Scale_scale, r12ShiftPow_shiftPow]
  have hR : r12Mul b a =
      (List.finRange 12).foldl (fun acc m => r12Add acc
        ((List.finRange 12).foldl (fun acc2 k => r12Add acc2
          (r12Scale (f16Mul (a k) (b m)) (r12ShiftPow (k.val + m.val) r12One))) r12Zero)) r12Zero := by
    unfold r12Mul
    conv => lhs; arg 1; ext acc m; rw [← r12_eq_mul_one a]; unfold r12Mul
    apply foldl_r12Add_congr; intro m _
    rw [foldl_r12Add_shiftPow, foldl_r12Add_scale]
    apply foldl_r12Add_congr; intro k _
    rw [r12ShiftPow_scale, r12Scale_scale, r12ShiftPow_shiftPow, f16Mul_comm (b m) (a k), Nat.add_comm m.val k.val]
  rw [hL, hR, foldl_r12Add_swap]

theorem r12Mul_one (a : R12) : r12Mul a r12One = a := r12_eq_mul_one a
theorem r12One_mul (a : R12) : r12Mul r12One a = a := by rw [r12Mul_comm, r12Mul_one]

theorem r12Mul_zero (a : R12) : r12Mul a r12Zero = r12Zero := by
  unfold r12Mul
  apply foldl_r12Add_zero; intro k _
  rw [r12ShiftPow_zero, r12Scale_r12Zero]

theorem r12Zero_mul (a : R12) : r12Mul r12Zero a = r12Zero := by rw [r12Mul_comm, r12Mul_zero]

theorem r12Mul_add (a b c : R12) : r12Mul a (r12Add b c) = r12Add (r12Mul a b) (r12Mul a c) := by
  unfold r12Mul
  rw [← foldl_r12Add_add]
  apply foldl_r12Add_congr; intro k _
  rw [r12ShiftPow_add, r12Scale_add]

theorem r12Add_mul (a b c : R12) : r12Mul (r12Add a b) c = r12Add (r12Mul a c) (r12Mul b c) := by
  rw [r12Mul_comm, r12Mul_add, r12Mul_comm c a, r12Mul_comm c b]

theorem r12Scale_mul (c : F16) (a b : R12) : r12Mul (r12Scale c a) b = r12Scale c (r12Mul a b) := by
  unfold r12Mul
  rw [foldl_r12Add_scale]
  apply foldl_r12Add_congr; intro k _
  change r12Scale (f16Mul c (a k)) _ = _
  rw [r12Scale_scale]

theorem r12Shift_mul_right (a b : R12) : r12Shift (r12Mul a b) = r12Mul a (r12Shift b) := by
  unfold r12Mul
  have h1 := foldl_r12Add_shiftPow (List.finRange 12) 1 (fun k => r12Scale (a k) (r12ShiftPow k.val b))
  dsimp only [r12ShiftPow] at h1
  rw [h1]
  apply foldl_r12Add_congr; intro k _
  rw [r12Shift_scale]
  congr 1
  exact (r12ShiftPow_shiftPow k.val 1 b).symm

theorem r12Shift_mul_left (a b : R12) : r12Mul (r12Shift a) b = r12Shift (r12Mul a b) := by
  rw [r12Mul_comm (r12Shift a) b, ← r12Shift_mul_right b a, r12Mul_comm b a]

theorem r12ShiftPow_mul_left (k : Nat) (a b : R12) : r12Mul (r12ShiftPow k a) b = r12ShiftPow k (r12Mul a b) := by
  induction k with
  | zero => rfl
  | succ k ih => unfold r12ShiftPow; rw [r12Shift_mul_left, ih]

/-- ZERO-BRUTE-FORCE SYMBOLIC ASSOCIATIVITY OF `R12 = F_16[t]/(Q97(t))`! -/
theorem r12Mul_assoc (a b c : R12) : r12Mul (r12Mul a b) c = r12Mul a (r12Mul b c) := by
  unfold r12Mul
  have hfold_mul : ∀ (l : List (Fin 12)) (f : Fin 12 → R12),
      r12Mul (l.foldl (fun acc k => r12Add acc (f k)) r12Zero) c =
      l.foldl (fun acc k => r12Add acc (r12Mul (f k) c)) r12Zero := by
    intro l f
    induction l with
    | nil => exact r12Zero_mul c
    | cons x tl ih =>
      simp only [List.foldl_cons, r12Zero_add]
      rw [foldl_r12Add_init tl f, foldl_r12Add_init tl (fun k => r12Mul (f k) c), r12Add_mul, ih]
  change r12Mul ((List.finRange 12).foldl (fun acc k => r12Add acc (r12Scale (a k) (r12ShiftPow k.val b))) r12Zero) c =
         (List.finRange 12).foldl (fun acc k => r12Add acc (r12Scale (a k) (r12ShiftPow k.val (r12Mul b c)))) r12Zero
  rw [hfold_mul]
  apply foldl_r12Add_congr; intro k _
  rw [r12Scale_mul, r12ShiftPow_mul_left]

theorem r12Embed_mul_cancel (c : F16) (hc : c ≠ ⟨0, by decide⟩) :
    r12Mul (r12Embed (f16Inv c)) (r12Embed c) = r12One := by
  unfold r12Embed
  rw [r12Scale_mul, r12Mul_comm, r12Scale_mul, r12Mul_one, r12Scale_scale, f16Mul_inv_cancel c hc, r12Scale_one]

/-- Helper: multiplying by an invertible unit in `R12` preserves non-zeroness. -/
theorem r12_unit_mul_ne_zero {{u v x : R12}} (hinv : r12Mul v u = r12One) (hx : x ≠ r12Zero) :
    r12Mul u x ≠ r12Zero := by
  intro h0
  apply hx
  have h1 := congrArg (r12Mul v) h0
  rw [← r12Mul_assoc, hinv, r12One_mul, r12Mul_zero] at h1
  exact h1

/-! ### 3. Monic Vanishing Polynomials over `R12` and 39-Root Bound `d_min(S) >= 40` -/

def polyEvalR12 : List R12 → R12 → R12
  | [], _ => r12Zero
  | c :: cs, x => r12Add c (r12Mul x (polyEvalR12 cs x))

def polyMulLinR12 (r : R12) (p : List R12) : List R12 :=
  let rec go (prev : R12) : List R12 → List R12
    | [] => [prev]
    | c :: cs => r12Add prev (r12Mul r c) :: go c cs
  go r12Zero p

theorem polyMulLinR12_len (r : R12) (p : List R12) : (polyMulLinR12 r p).length = p.length + 1 := by
  unfold polyMulLinR12
  have hgo : ∀ (prev : R12) (l : List R12), (polyMulLinR12.go r prev l).length = l.length + 1 := by
    intro prev l
    induction l generalizing prev with
    | nil => rfl
    | cons c cs ih => unfold polyMulLinR12.go; simp [ih]
  exact hgo r12Zero p

theorem polyEvalR12_mulLin (r : R12) (p : List R12) (x : R12) :
    polyEvalR12 (polyMulLinR12 r p) x = r12Mul (r12Add x r) (polyEvalR12 p x) := by
  unfold polyMulLinR12
  have hgo : ∀ (prev : R12) (l : List R12),
      polyEvalR12 (polyMulLinR12.go r prev l) x = r12Add prev (r12Mul (r12Add x r) (polyEvalR12 l x)) := by
    intro prev l
    induction l generalizing prev with
    | nil =>
      simp only [polyMulLinR12.go, polyEvalR12]
      rw [r12Mul_zero, r12Mul_zero, r12Add_zero]
    | cons c cs ih =>
      unfold polyMulLinR12.go polyEvalR12
      rw [ih c, r12Mul_add x c, r12Mul_add (r12Add x r) c, r12Add_mul x r c]
      rw [r12Add_assoc prev (r12Mul r c)]
      apply congrArg (r12Add prev)
      rw [← r12Add_assoc (r12Mul r c) (r12Mul x c), r12Add_comm (r12Mul r c) (r12Mul x c)]
      apply congrArg (r12Add (r12Add (r12Mul x c) (r12Mul r c)))
      rw [← r12Mul_assoc x (r12Add x r) (polyEvalR12 cs x), r12Mul_comm x (r12Add x r),
          r12Mul_assoc (r12Add x r) x (polyEvalR12 cs x)]
  rw [hgo r12Zero p, r12Zero_add]

def vanishPolyR12 : List R12 → List R12
  | [] => [r12One]
  | r :: rs => polyMulLinR12 r (vanishPolyR12 rs)

theorem vanishPolyR12_len : ∀ rs : List R12, (vanishPolyR12 rs).length = rs.length + 1
  | [] => rfl
  | r :: rs => by unfold vanishPolyR12; rw [polyMulLinR12_len, vanishPolyR12_len rs]; rfl

theorem vanishPolyR12_eval_zero_of_mem : ∀ (rs : List R12) (x : R12),
    x ∈ rs → polyEvalR12 (vanishPolyR12 rs) x = r12Zero
  | [], _, h => by cases h
  | r :: rs, x, h => by
    unfold vanishPolyR12
    rw [polyEvalR12_mulLin]
    cases h with
    | head => rw [r12Add_self, r12Zero_mul]
    | tail _ hmem => rw [vanishPolyR12_eval_zero_of_mem rs x hmem, r12Mul_zero]

theorem polyEvalR12_sum {{N : Nat}} (α : Fin N → R12) (c : Fin N → R12) (lo : Nat) :
    ∀ (p : List R12),
      (∀ m, m < p.length →
        (List.finRange N).foldl (fun acc j => r12Add acc (r12Mul (c j) (r12Pow (α j) (lo + m)))) r12Zero = r12Zero) →
      (List.finRange N).foldl (fun acc j => r12Add acc (r12Mul (c j) (r12Mul (r12Pow (α j) lo) (polyEvalR12 p (α j))))) r12Zero = r12Zero
  | [], _ => by
    apply foldl_r12Add_zero; intro j _
    unfold polyEvalR12; rw [r12Mul_zero, r12Mul_zero]
  | a :: cs, hpow => by
    have hsplit : ∀ j ∈ List.finRange N,
        r12Mul (c j) (r12Mul (r12Pow (α j) lo) (polyEvalR12 (a :: cs) (α j))) =
        r12Add (r12Mul a (r12Mul (c j) (r12Pow (α j) (lo + 0))))
               (r12Mul (c j) (r12Mul (r12Pow (α j) (lo + 1)) (polyEvalR12 cs (α j)))) := by
      intro j _
      change r12Mul (c j) (r12Mul (r12Pow (α j) lo) (r12Add a (r12Mul (α j) (polyEvalR12 cs (α j))))) = _
      rw [r12Mul_add (r12Pow (α j) lo) a (r12Mul (α j) (polyEvalR12 cs (α j))),
          r12Mul_add (c j)]
      have h1 : r12Mul (c j) (r12Mul (r12Pow (α j) lo) a) =
                r12Mul a (r12Mul (c j) (r12Pow (α j) (lo + 0))) := by
        rw [Nat.add_zero lo, r12Mul_comm (r12Pow (α j) lo) a, ← r12Mul_assoc (c j) a (r12Pow (α j) lo),
            r12Mul_comm (c j) a, r12Mul_assoc a (c j) (r12Pow (α j) lo)]
      have h2 : r12Mul (c j) (r12Mul (r12Pow (α j) lo) (r12Mul (α j) (polyEvalR12 cs (α j)))) =
                r12Mul (c j) (r12Mul (r12Pow (α j) (lo + 1)) (polyEvalR12 cs (α j))) := by
        apply congrArg (r12Mul (c j))
        rw [← r12Mul_assoc (r12Pow (α j) lo) (α j) (polyEvalR12 cs (α j))]
        rfl
      rw [h1, h2]
    rw [foldl_r12Add_congr _ _ _ hsplit, foldl_r12Add_add]
    have h0 : (List.finRange N).foldl (fun acc j => r12Add acc (r12Mul a (r12Mul (c j) (r12Pow (α j) (lo + 0))))) r12Zero = r12Zero := by
      have hpull : ∀ (l : List (Fin N)) (f : Fin N → R12),
          l.foldl (fun acc j => r12Add acc (r12Mul a (f j))) r12Zero =
          r12Mul a (l.foldl (fun acc j => r12Add acc (f j)) r12Zero) := by
        intro l f
        induction l with
        | nil => exact (r12Mul_zero a).symm
        | cons x tl ih =>
          simp only [List.foldl_cons, r12Zero_add]
          rw [foldl_r12Add_init tl (fun j => r12Mul a (f j)), foldl_r12Add_init tl f, ih, r12Mul_add a]
      rw [hpull, hpow 0 (by simp), r12Mul_zero]
    have htail := polyEvalR12_sum α c (lo + 1) cs (fun m hm => by
      have heq : lo + 1 + m = lo + (m + 1) := by omega
      rw [heq]; exact hpow (m + 1) (by simp; omega))
    rw [h0, htail, r12Add_zero]

/-! ### 4. Strict O(12) `Vec12` Evaluator, Length-97 Roots `alpha97`, and 96 Unit Inverses -/

/-- Strict 12-field structure for O(12) `shift` and O(144) `mul` in the Lean kernel (avoids exponential closure re-evaluation!). -/
structure Vec12 where
  v0 : F16
  v1 : F16
  v2 : F16
  v3 : F16
  v4 : F16
  v5 : F16
  v6 : F16
  v7 : F16
  v8 : F16
  v9 : F16
  v10 : F16
  v11 : F16
  deriving DecidableEq

@[inline] def Vec12.get (v : Vec12) (i : Fin 12) : F16 :=
  match i.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4 | 5 => v.v5
  | 6 => v.v6 | 7 => v.v7 | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | _ => v.v11

def Vec12.zero : Vec12 :=
  ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩

def Vec12.one : Vec12 :=
  ⟨mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩

@[inline] def Vec12.add (a b : Vec12) : Vec12 :=
  ⟨f16Add a.v0 b.v0, f16Add a.v1 b.v1, f16Add a.v2 b.v2, f16Add a.v3 b.v3,
   f16Add a.v4 b.v4, f16Add a.v5 b.v5, f16Add a.v6 b.v6, f16Add a.v7 b.v7,
   f16Add a.v8 b.v8, f16Add a.v9 b.v9, f16Add a.v10 b.v10, f16Add a.v11 b.v11⟩

@[inline] def Vec12.scale (c : F16) (a : Vec12) : Vec12 :=
  ⟨f16Mul c a.v0, f16Mul c a.v1, f16Mul c a.v2, f16Mul c a.v3,
   f16Mul c a.v4, f16Mul c a.v5, f16Mul c a.v6, f16Mul c a.v7,
   f16Mul c a.v8, f16Mul c a.v9, f16Mul c a.v10, f16Mul c a.v11⟩

@[inline] def Vec12.shift (a : Vec12) : Vec12 :=
  let t := a.v11
  ⟨f16Mul t (q97Coeff ⟨0, by decide⟩),
   f16Add a.v0 (f16Mul t (q97Coeff ⟨1, by decide⟩)),
   f16Add a.v1 (f16Mul t (q97Coeff ⟨2, by decide⟩)),
   f16Add a.v2 (f16Mul t (q97Coeff ⟨3, by decide⟩)),
   f16Add a.v3 (f16Mul t (q97Coeff ⟨4, by decide⟩)),
   f16Add a.v4 (f16Mul t (q97Coeff ⟨5, by decide⟩)),
   f16Add a.v5 (f16Mul t (q97Coeff ⟨6, by decide⟩)),
   f16Add a.v6 (f16Mul t (q97Coeff ⟨7, by decide⟩)),
   f16Add a.v7 (f16Mul t (q97Coeff ⟨8, by decide⟩)),
   f16Add a.v8 (f16Mul t (q97Coeff ⟨9, by decide⟩)),
   f16Add a.v9 (f16Mul t (q97Coeff ⟨10, by decide⟩)),
   f16Add a.v10 (f16Mul t (q97Coeff ⟨11, by decide⟩))⟩

def Vec12.mul (a b : Vec12) : Vec12 :=
  let b0 := b
  let b1 := b0.shift
  let b2 := b1.shift
  let b3 := b2.shift
  let b4 := b3.shift
  let b5 := b4.shift
  let b6 := b5.shift
  let b7 := b6.shift
  let b8 := b7.shift
  let b9 := b8.shift
  let b10 := b9.shift
  let b11 := b10.shift
  let s0 := Vec12.add Vec12.zero (Vec12.scale a.v0 b0)
  let s1 := Vec12.add s0 (Vec12.scale a.v1 b1)
  let s2 := Vec12.add s1 (Vec12.scale a.v2 b2)
  let s3 := Vec12.add s2 (Vec12.scale a.v3 b3)
  let s4 := Vec12.add s3 (Vec12.scale a.v4 b4)
  let s5 := Vec12.add s4 (Vec12.scale a.v5 b5)
  let s6 := Vec12.add s5 (Vec12.scale a.v6 b6)
  let s7 := Vec12.add s6 (Vec12.scale a.v7 b7)
  let s8 := Vec12.add s7 (Vec12.scale a.v8 b8)
  let s9 := Vec12.add s8 (Vec12.scale a.v9 b9)
  let s10 := Vec12.add s9 (Vec12.scale a.v10 b10)
  Vec12.add s10 (Vec12.scale a.v11 b11)

theorem Vec12.get_zero : Vec12.zero.get = r12Zero := by
  funext i; revert i; decide

theorem Vec12.get_one : Vec12.one.get = r12One := by
  funext i; revert i; decide

theorem Vec12.get_add (a b : Vec12) : (Vec12.add a b).get = r12Add a.get b.get := by
  funext i; rcases i with ⟨iv, hlt⟩
  match iv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | n + 12 => omega

theorem Vec12.get_scale (c : F16) (a : Vec12) : (Vec12.scale c a).get = r12Scale c a.get := by
  funext i; rcases i with ⟨iv, hlt⟩
  match iv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | n + 12 => omega

theorem Vec12.get_shift (a : Vec12) : a.shift.get = r12Shift a.get := by
  funext i; rcases i with ⟨iv, hlt⟩
  match iv with
  | 0 => exact (f16Zero_add (f16Mul a.v11 (q97Coeff ⟨0, by decide⟩))).symm
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | n + 12 => omega

theorem Vec12.get_mul (a b : Vec12) : (Vec12.mul a b).get = r12Mul a.get b.get := by
  have hfr : List.finRange 12 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by decide
  unfold Vec12.mul r12Mul
  rw [hfr]
  simp only [List.foldl_cons, List.foldl_nil, Vec12.get_add, Vec12.get_scale, Vec12.get_shift, Vec12.get_zero]
  rfl

{fmt_vec12_table("alpha97Vec", "Fin 97", alpha97)}
def alpha97 (j : Fin 97) : R12 := (alpha97Vec j).get

{fmt_vec12_table("invDiff97Vec", "Fin 96", inv_diff97)}
def invDiff97 (k : Fin 96) : R12 := (invDiff97Vec k).get

theorem alpha97_zero_vec : alpha97Vec ⟨0, by decide⟩ = Vec12.one := by decide
theorem alpha97_step_vec : ∀ j : Fin 96,
    Vec12.mul (alpha97Vec ⟨j.val, by omega⟩) (alpha97Vec ⟨1, by decide⟩) = alpha97Vec ⟨j.val + 1, by omega⟩ := by decide
theorem alpha97_wrap_vec :
    Vec12.mul (alpha97Vec ⟨96, by decide⟩) (alpha97Vec ⟨1, by decide⟩) = Vec12.one := by decide
theorem invDiff97_spec_vec : ∀ k : Fin 96,
    Vec12.mul (invDiff97Vec k) (Vec12.add (alpha97Vec ⟨k.val + 1, by omega⟩) Vec12.one) = Vec12.one := by decide

theorem alpha97_zero_eq : alpha97 ⟨0, by decide⟩ = r12One := by
  unfold alpha97; rw [alpha97_zero_vec, Vec12.get_one]
theorem alpha97_step_eq (j : Fin 96) :
    r12Mul (alpha97 ⟨j.val, by omega⟩) (alpha97 ⟨1, by decide⟩) = alpha97 ⟨j.val + 1, by omega⟩ := by
  unfold alpha97; rw [← Vec12.get_mul, alpha97_step_vec j]
theorem alpha97_wrap_eq : r12Mul (alpha97 ⟨96, by decide⟩) (alpha97 ⟨1, by decide⟩) = r12One := by
  unfold alpha97; rw [← Vec12.get_mul, alpha97_wrap_vec, Vec12.get_one]
theorem invDiff97_spec_eq (k : Fin 96) :
    r12Mul (invDiff97 k) (r12Add (alpha97 ⟨k.val + 1, by omega⟩) r12One) = r12One := by
  unfold invDiff97 alpha97
  rw [← Vec12.get_one, ← Vec12.get_add, ← Vec12.get_mul, invDiff97_spec_vec k]

theorem alpha97_pow1 (e : Nat) :
    r12Pow (alpha97 ⟨1, by decide⟩) e = alpha97 ⟨e % 97, Nat.mod_lt _ (by decide)⟩ := by
  induction e with
  | zero => exact alpha97_zero_eq.symm
  | succ k ih =>
    unfold r12Pow
    rw [ih]
    by_cases hlt : k % 97 < 96
    · have hm : (k + 1) % 97 = k % 97 + 1 := by omega
      have hidx : (⟨(k + 1) % 97, Nat.mod_lt _ (by decide)⟩ : Fin 97) = ⟨k % 97 + 1, by omega⟩ := Fin.ext hm
      rw [hidx]
      exact alpha97_step_eq ⟨k % 97, hlt⟩
    · have h96 : k % 97 = 96 := by omega
      have h0 : (k + 1) % 97 = 0 := by omega
      have hidx1 : (⟨k % 97, Nat.mod_lt _ (by decide)⟩ : Fin 97) = ⟨96, by decide⟩ := Fin.ext h96
      have hidx2 : (⟨(k + 1) % 97, Nat.mod_lt _ (by decide)⟩ : Fin 97) = ⟨0, by decide⟩ := Fin.ext h0
      rw [hidx1, hidx2, alpha97_wrap_eq, alpha97_zero_eq]

theorem r12Pow_add (a : R12) (m n : Nat) : r12Pow a (m + n) = r12Mul (r12Pow a m) (r12Pow a n) := by
  induction n with
  | zero => exact (r12Mul_one (r12Pow a m)).symm
  | succ n ih =>
    change r12Mul (r12Pow a (m + n)) a = r12Mul (r12Pow a m) (r12Mul (r12Pow a n) a)
    rw [ih, r12Mul_assoc (r12Pow a m) (r12Pow a n) a]

theorem r12Pow_mul (a : R12) (m n : Nat) : r12Pow (r12Pow a m) n = r12Pow a (m * n) := by
  induction n with
  | zero => simp [r12Pow]
  | succ n ih =>
    change r12Mul (r12Pow (r12Pow a m) n) (r12Pow a m) = _
    rw [ih, ← r12Pow_add]
    exact congrArg (r12Pow a) (Nat.mul_succ m n).symm

theorem alpha97_mul (i j : Fin 97) :
    r12Mul (alpha97 i) (alpha97 j) = alpha97 ⟨(i.val + j.val) % 97, Nat.mod_lt _ (by decide)⟩ := by
  have hi : alpha97 i = r12Pow (alpha97 ⟨1, by decide⟩) i.val := by
    rw [alpha97_pow1]; congr 1; exact Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt i.isLt).symm)
  have hj : alpha97 j = r12Pow (alpha97 ⟨1, by decide⟩) j.val := by
    rw [alpha97_pow1]; congr 1; exact Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt j.isLt).symm)
  rw [hi, hj, ← r12Pow_add, alpha97_pow1]

theorem alpha97_pow (j : Fin 97) (e : Nat) :
    r12Pow (alpha97 j) e = alpha97 ⟨(j.val * e) % 97, Nat.mod_lt _ (by decide)⟩ := by
  have hj : alpha97 j = r12Pow (alpha97 ⟨1, by decide⟩) j.val := by
    rw [alpha97_pow1]; congr 1; exact Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt j.isLt).symm)
  rw [hj, r12Pow_mul, alpha97_pow1]

theorem alpha97_unit (j : Fin 97) :
    ∃ v : R12, r12Mul v (alpha97 j) = r12One := by
  refine ⟨alpha97 ⟨(97 - j.val) % 97, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [alpha97_mul]
  have h0 : ((97 - j.val) % 97 + j.val) % 97 = 0 := by have := j.isLt; omega
  have hidx : (⟨((97 - j.val) % 97 + j.val) % 97, Nat.mod_lt _ (by decide)⟩ : Fin 97) = ⟨0, by decide⟩ := Fin.ext h0
  rw [hidx, alpha97_zero_eq]

theorem alpha97_diff_unit (j1 j2 : Fin 97) (hne : j1 ≠ j2) :
    ∃ v : R12, r12Mul v (r12Add (alpha97 j1) (alpha97 j2)) = r12One := by
  let d := (j1.val + 97 - j2.val) % 97
  have hd_pos : 1 ≤ d := by
    have h1 := j1.isLt; have h2 := j2.isLt
    have hne_v : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
    dsimp [d]; omega
  have hd_lt : d < 97 := Nat.mod_lt _ (by decide)
  let k : Fin 96 := ⟨d - 1, by omega⟩
  let inv2 := alpha97 ⟨(97 - j2.val) % 97, Nat.mod_lt _ (by decide)⟩
  refine ⟨r12Mul (invDiff97 k) inv2, ?_⟩
  have hmul_j2 : r12Mul inv2 (alpha97 j2) = r12One := by
    rw [alpha97_mul]
    have h0 : ((97 - j2.val) % 97 + j2.val) % 97 = 0 := by have := j2.isLt; omega
    have hidx : (⟨((97 - j2.val) % 97 + j2.val) % 97, Nat.mod_lt _ (by decide)⟩ : Fin 97) = ⟨0, by decide⟩ := Fin.ext h0
    rw [hidx, alpha97_zero_eq]
  have hmul_j1 : r12Mul inv2 (alpha97 j1) = alpha97 ⟨k.val + 1, by omega⟩ := by
    rw [alpha97_mul]
    have h1 := j1.isLt; have h2 := j2.isLt
    have hm : ((97 - j2.val) % 97 + j1.val) % 97 = k.val + 1 := by dsimp [k, d]; omega
    exact congrArg alpha97 (Fin.ext hm)
  rw [r12Mul_assoc (invDiff97 k) inv2, r12Mul_add inv2 (alpha97 j1) (alpha97 j2), hmul_j1, hmul_j2]
  exact invDiff97_spec_eq k

/-- General shifted Vandermonde weight bound over `R12` using explicit units! -/
theorem r12_alpha97_weight_ge (c : Fin 97 → F16) (lo d : Nat)
    (hpow : ∀ m, m < d - 1 →
      (List.finRange 97).foldl (fun acc j => r12Add acc (r12Scale (c j) (r12Pow (alpha97 j) (lo + m)))) r12Zero = r12Zero)
    (hnz : ∃ j0 : Fin 97, c j0 ≠ ⟨0, by decide⟩) :
    d ≤ ((List.finRange 97).filter (fun j => c j != ⟨0, by decide⟩)).length := by
  by_cases hle : d ≤ ((List.finRange 97).filter (fun j => c j != ⟨0, by decide⟩)).length
  · exact hle
  · exfalso
    rcases hnz with ⟨j0, hj0_nz⟩
    let supp := (List.finRange 97).filter (fun j => c j != ⟨0, by decide⟩)
    have hj0_mem : j0 ∈ supp := List.mem_filter.mpr ⟨List.mem_finRange j0, bne_iff_ne.mpr hj0_nz⟩
    have hsupp_nodup : supp.Nodup := (List.nodup_finRange 97).filter _
    let others := supp.erase j0
    have hsupp_lt : supp.length < d := Nat.lt_of_not_ge hle
    have hlen_others : others.length + 1 = supp.length := by
      change (supp.erase j0).length + 1 = supp.length
      rw [List.length_erase_of_mem hj0_mem]
      have hpos : 0 < supp.length := List.length_pos_of_mem hj0_mem
      omega
    let roots := others.map alpha97
    let p := vanishPolyR12 roots
    have hp_len : p.length ≤ d - 1 := by
      change (vanishPolyR12 (others.map alpha97)).length ≤ d - 1
      rw [vanishPolyR12_len, List.length_map]; omega
    have hpow_emb : ∀ m, m < p.length →
        (List.finRange 97).foldl (fun acc j => r12Add acc (r12Mul (r12Embed (c j)) (r12Pow (alpha97 j) (lo + m)))) r12Zero = r12Zero := by
      intro m hm
      have hcongr : ∀ j ∈ List.finRange 97,
          r12Mul (r12Embed (c j)) (r12Pow (alpha97 j) (lo + m)) = r12Scale (c j) (r12Pow (alpha97 j) (lo + m)) := by
        intro j _; unfold r12Embed; rw [r12Scale_mul, r12One_mul]
      rw [foldl_r12Add_congr _ _ _ hcongr]
      exact hpow m (Nat.lt_of_lt_of_le hm hp_len)
    have hsum0 := polyEvalR12_sum alpha97 (fun j => r12Embed (c j)) lo p hpow_emb
    have hsingle : (List.finRange 97).foldl (fun acc j => r12Add acc (r12Mul (r12Embed (c j)) (r12Mul (r12Pow (alpha97 j) lo) (polyEvalR12 p (alpha97 j))))) r12Zero =
        r12Mul (r12Embed (c j0)) (r12Mul (r12Pow (alpha97 j0) lo) (polyEvalR12 p (alpha97 j0))) := by
      apply foldl_r12Add_single (List.finRange 97) _ j0 (List.mem_finRange j0) (List.nodup_finRange 97)
      intro j _ hjne
      by_cases hcj : c j = ⟨0, by decide⟩
      · rw [hcj]; unfold r12Embed; rw [r12Scale_zero, r12Zero_mul]
      · have hj_supp : j ∈ supp := List.mem_filter.mpr ⟨List.mem_finRange j, bne_iff_ne.mpr hcj⟩
        have hj_others : j ∈ others := (mem_erase_iff_nodup hsupp_nodup).mpr ⟨hjne, hj_supp⟩
        have hj_root : alpha97 j ∈ roots := List.mem_map.mpr ⟨j, hj_others, rfl⟩
        rw [vanishPolyR12_eval_zero_of_mem roots (alpha97 j) hj_root, r12Mul_zero, r12Mul_zero]
    rw [hsingle] at hsum0
    -- Show polyEvalR12 p (alpha97 j0) != r12Zero because every factor (alpha97 j0 + alpha97 j) is a UNIT!
    have hp_nz : polyEvalR12 p (alpha97 j0) ≠ r12Zero := by
      have hgen : ∀ (l : List (Fin 97)), (∀ j ∈ l, j ≠ j0) →
          polyEvalR12 (vanishPolyR12 (l.map alpha97)) (alpha97 j0) ≠ r12Zero := by
        intro l hl
        induction l with
        | nil =>
          simp only [List.map_nil, vanishPolyR12, polyEvalR12]
          rw [r12Mul_zero, r12Add_zero]; exact r12One_ne_zero
        | cons j tl ih =>
          simp only [List.map_cons, vanishPolyR12, polyEvalR12_mulLin]
          rcases alpha97_diff_unit j0 j (hl j (List.Mem.head _)).symm with ⟨v, hv⟩
          exact r12_unit_mul_ne_zero hv (ih (fun x hx => hl x (List.Mem.tail _ hx)))
      exact hgen others (fun j hj => ((mem_erase_iff_nodup hsupp_nodup).mp hj).1)
    have hpow_nz : r12Mul (r12Pow (alpha97 j0) lo) (polyEvalR12 p (alpha97 j0)) ≠ r12Zero := by
      rw [alpha97_pow]
      rcases alpha97_unit ⟨(j0.val * lo) % 97, Nat.mod_lt _ (by decide)⟩ with ⟨v, hv⟩
      exact r12_unit_mul_ne_zero hv hp_nz
    exact r12_unit_mul_ne_zero (r12Embed_mul_cancel (c j0) hj0_nz) hpow_nz hsum0

/-- Cyclic generator polynomial `g97(x)` (deg 85), coefficient matrix `C97` (12 x 12), and `M12` (12 x 97). -/
{fmt_2d_nat("m12Nat", "Fin 12", "Fin 97", m12_list)}
@[inline] def M12 (b : Fin 12) (j : Fin 97) : F16 := mkF16 (m12Nat b j)

{fmt_2d_nat("c97Nat", "Fin 12", "Fin 12", c97_list)}
@[inline] def C97 (b k : Fin 12) : F16 := mkF16 (c97Nat b k)

{fmt_match_fn("g97CoeffNat", "Fin 86", g97)}
@[inline] def g97Coeff (j : Fin 86) : F16 := mkF16 (g97CoeffNat j)

@[inline] def g97Shift (k : Fin 12) (j : Fin 97) : F16 :=
  if h1 : k.val ≤ j.val then
    if h2 : j.val - k.val < 86 then g97Coeff ⟨j.val - k.val, h2⟩ else ⟨0, by decide⟩
  else ⟨0, by decide⟩

theorem egloo97_enc_eq_M12 : ∀ (b : Fin 12) (k : Fin 4) (j : Fin 97),
    enc16 (egloo_97_73_8.hx ⟨4 * b.val + k.val, by omega⟩ j)
          (egloo_97_73_8.hz ⟨4 * b.val + k.val, by omega⟩ j) =
      f16Mul (scale4 k) (M12 b j) := by decide

theorem m12_eq_C97_g97 : ∀ (b : Fin 12) (j : Fin 97),
    M12 b j = (List.finRange 12).foldl (fun acc k => f16Add acc (f16Mul (C97 b k) (g97Shift k j))) ⟨0, by decide⟩ := by decide

/-- SINGLE-POLYNOMIAL 39-ROOT CHECK IN STRICT `Vec12` (ONLY 39 EVALUATIONS OF `g97`!):
    `g97(alpha97^(78 + m)) = 0` for ALL `m = 0..38`! -/
theorem g97_eval_zero_39_vec : ∀ (m : Fin 39),
    (List.finRange 86).foldl
      (fun acc j => Vec12.add acc (Vec12.scale (g97Coeff j) (alpha97Vec ⟨(j.val * (78 + m.val)) % 97, Nat.mod_lt _ (by decide)⟩)))
      Vec12.zero = Vec12.zero := by decide

theorem g97_eval_zero_39 (m : Fin 39) :
    (List.finRange 86).foldl
      (fun acc j => r12Add acc (r12Scale (g97Coeff j) (alpha97 ⟨(j.val * (78 + m.val)) % 97, Nat.mod_lt _ (by decide)⟩)))
      r12Zero = r12Zero := by
  have hfold : ∀ (l : List (Fin 86)) (init : Vec12),
      (l.foldl (fun acc j => Vec12.add acc (Vec12.scale (g97Coeff j) (alpha97Vec ⟨(j.val * (78 + m.val)) % 97, Nat.mod_lt _ (by decide)⟩))) init).get =
      l.foldl (fun acc j => r12Add acc (r12Scale (g97Coeff j) (alpha97 ⟨(j.val * (78 + m.val)) % 97, Nat.mod_lt _ (by decide)⟩))) init.get := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, Vec12.get_add, Vec12.get_scale]
      rfl
  have h0 := congrArg Vec12.get (g97_eval_zero_39_vec m)
  rw [hfold, Vec12.get_zero] at h0
  exact h0

theorem g97Shift_eval_zero (k : Fin 12) (m : Fin 39) :
    (List.finRange 97).foldl
      (fun acc j => r12Add acc (r12Scale (g97Shift k j) (r12Pow (alpha97 j) (78 + m.val)))) r12Zero = r12Zero := by
  -- Shift index j = k + t for t in 0..85: sum_j g97Shift k j * alpha97(j)^e = alpha97(k)^e * g97(alpha97^e) = 0!
  have hfil : ∀ j ∈ List.finRange 97,
      ((k.val ≤ j.val) && (j.val - k.val < 86)) = false →
      r12Scale (g97Shift k j) (r12Pow (alpha97 j) (78 + m.val)) = r12Zero := by
    intro j _ hf
    unfold g97Shift
    by_cases h1 : k.val ≤ j.val
    · by_cases h2 : j.val - k.val < 86
      · simp [h1, h2] at hf
      · simp only [h1, h2, ↓reduceDIte]; exact r12Scale_zero _
    · simp only [h1, ↓reduceDIte]; exact r12Scale_zero _
  have hfold_fil : ∀ (l : List (Fin 97)) (p : Fin 97 → Bool) (f : Fin 97 → R12),
      (∀ x ∈ l, p x = false → f x = r12Zero) →
      l.foldl (fun acc x => r12Add acc (f x)) r12Zero = (l.filter p).foldl (fun acc x => r12Add acc (f x)) r12Zero := by
    intro l p f hz
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldl_cons, List.filter_cons]
      cases hp : p a with
      | false => rw [hz a (List.Mem.head _) hp, r12Add_zero]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (fun x hx => hz x (List.Mem.tail _ hx))
      | true =>
        simp only [↓reduceIte, List.foldl_cons, r12Zero_add]
        rw [foldl_r12Add_init tl f, foldl_r12Add_init (tl.filter p) f, ih (fun x hx => hz x (List.Mem.tail _ hx))]
  rw [hfold_fil _ (fun j => (k.val ≤ j.val) && (j.val - k.val < 86)) _ hfil]
  have hlist_eq : (List.finRange 97).filter (fun j => (k.val ≤ j.val) && (j.val - k.val < 86)) =
      (List.finRange 86).map (fun t : Fin 86 => (⟨k.val + t.val, by omega⟩ : Fin 97)) :=
    (by decide : ∀ k : Fin 12, (List.finRange 97).filter (fun j => (k.val ≤ j.val) && (j.val - k.val < 86)) =
      (List.finRange 86).map (fun t : Fin 86 => (⟨k.val + t.val, by omega⟩ : Fin 97))) k
  rw [hlist_eq, List.foldl_map]
  have hterm : ∀ t ∈ List.finRange 86,
      r12Scale (g97Shift k ⟨k.val + t.val, by omega⟩) (r12Pow (alpha97 ⟨k.val + t.val, by omega⟩) (78 + m.val)) =
      r12Mul (alpha97 ⟨(k.val * (78 + m.val)) % 97, Nat.mod_lt _ (by decide)⟩)
             (r12Scale (g97Coeff t) (alpha97 ⟨(t.val * (78 + m.val)) % 97, Nat.mod_lt _ (by decide)⟩)) := by
    intro t _
    have h1 : k.val ≤ k.val + t.val := by omega
    have h2 : k.val + t.val - k.val < 86 := by have := t.isLt; omega
    have hg : g97Shift k ⟨k.val + t.val, by omega⟩ = g97Coeff t := by
      unfold g97Shift; simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [hg, alpha97_pow, r12Mul_comm, r12Scale_mul, r12Mul_comm (alpha97 _), alpha97_mul]
    apply congrArg (r12Scale (g97Coeff t))
    apply congrArg alpha97
    exact Fin.ext (by
      dsimp only
      have hmul : (k.val + t.val) * (78 + m.val) = k.val * (78 + m.val) + t.val * (78 + m.val) := Nat.add_mul _ _ _
      rw [hmul, Nat.add_mod])
  rw [foldl_r12Add_congr _ _ _ hterm]
  have hpull : ∀ (l : List (Fin 86)) (a : R12) (f : Fin 86 → R12),
      l.foldl (fun acc t => r12Add acc (r12Mul a (f t))) r12Zero =
      r12Mul a (l.foldl (fun acc t => r12Add acc (f t)) r12Zero) := by
    intro l a f
    induction l with
    | nil => exact (r12Mul_zero a).symm
    | cons x tl ih =>
      simp only [List.foldl_cons, r12Zero_add]
      rw [foldl_r12Add_init tl (fun t => r12Mul a (f t)), foldl_r12Add_init tl f, ih, r12Mul_add a]
  rw [hpull, g97_eval_zero_39 m, r12Mul_zero]

theorem egloo97_row_vandermonde_zero (i : Fin 48) (m : Fin 39) :
    (List.finRange 97).foldl
      (fun acc j => r12Add acc (r12Scale (enc16 (egloo_97_73_8.hx i j) (egloo_97_73_8.hz i j)) (r12Pow (alpha97 j) (78 + m.val)))) r12Zero = r12Zero := by
  let b : Fin 12 := ⟨i.val / 4, by omega⟩
  let s : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hi_eq : i = ⟨4 * b.val + s.val, by omega⟩ := Fin.ext (by dsimp [b, s]; omega)
  have hstep : ∀ j ∈ List.finRange 97,
      r12Scale (enc16 (egloo_97_73_8.hx i j) (egloo_97_73_8.hz i j)) (r12Pow (alpha97 j) (78 + m.val)) =
      r12Scale (scale4 s) ((List.finRange 12).foldl
        (fun acc k => r12Add acc (r12Scale (C97 b k) (r12Scale (g97Shift k j) (r12Pow (alpha97 j) (78 + m.val))))) r12Zero) := by
    intro j _
    rw [hi_eq, egloo97_enc_eq_M12 b s j, ← r12Scale_scale, m12_eq_C97_g97 b j]
    apply congrArg (r12Scale (scale4 s))
    have hfold_sc : ∀ (l : List (Fin 12)) (v : R12) (f : Fin 12 → F16),
        r12Scale (l.foldl (fun acc k => f16Add acc (f k)) ⟨0, by decide⟩) v =
        l.foldl (fun acc k => r12Add acc (r12Scale (f k) v)) r12Zero := by
      intro l v f
      induction l with
      | nil => exact r12Scale_zero v
      | cons a tl ih =>
        simp only [List.foldl_cons, f16Zero_add, r12Zero_add]
        rw [foldl_f16Add_init tl f, foldl_r12Add_init tl (fun k => r12Scale (f k) v), r12Add_scale, ih]
    rw [hfold_sc]
    apply foldl_r12Add_congr; intro k _
    rw [r12Scale_scale]
  rw [foldl_r12Add_congr _ _ _ hstep, ← foldl_r12Add_scale, foldl_r12Add_swap]
  have h0 : (List.finRange 12).foldl (fun acc k => r12Add acc ((List.finRange 97).foldl
      (fun acc2 j => r12Add acc2 (r12Scale (C97 b k) (r12Scale (g97Shift k j) (r12Pow (alpha97 j) (78 + m.val))))) r12Zero)) r12Zero = r12Zero := by
    apply foldl_r12Add_zero; intro k _
    rw [← foldl_r12Add_scale, g97Shift_eval_zero k m, r12Scale_r12Zero]
  rw [h0, r12Scale_r12Zero]

/-- UNCONDITIONAL DUAL-DISTANCE BOUND: Every nonzero stabilizer codeword in `[[97, 73, 8]]_4`
    has symplectic weight `>= 40 >> 8`! -/
theorem egloo_97_73_8_dual_wt_ge_40 (c : Fin 48 → Bool) (hnz : (egloo_97_73_8.combine c).isNonzero) :
    40 ≤ q4Weight (egloo_97_73_8.combine c) := by
  let u := egloo_97_73_8.combine c
  let w : Fin 97 → F16 := fun j => enc16 (u.vx j) (u.vz j)
  have hpow : ∀ m, m < 40 - 1 →
      (List.finRange 97).foldl (fun acc j => r12Add acc (r12Scale (w j) (r12Pow (alpha97 j) (78 + m)))) r12Zero = r12Zero := by
    intro m hm
    let m39 : Fin 39 := ⟨m, by omega⟩
    have hw_eq : ∀ j ∈ List.finRange 97,
        r12Scale (w j) (r12Pow (alpha97 j) (78 + m39.val)) =
        (List.finRange 48).foldl
          (fun acc i => r12Add acc (if c i then r12Scale (enc16 (egloo_97_73_8.hx i j) (egloo_97_73_8.hz i j)) (r12Pow (alpha97 j) (78 + m39.val)) else r12Zero)) r12Zero := by
      intro j _
      dsimp only [w, u]
      rw [enc16_combine egloo_97_73_8 c j]
      have hfold : ∀ (l : List (Fin 48)) (acc0 : F16),
          r12Scale (l.foldl (fun acc i => if c i then f16Add acc (enc16 (egloo_97_73_8.hx i j) (egloo_97_73_8.hz i j)) else acc) acc0) (r12Pow (alpha97 j) (78 + m39.val)) =
          l.foldl (fun acc i => r12Add acc (if c i then r12Scale (enc16 (egloo_97_73_8.hx i j) (egloo_97_73_8.hz i j)) (r12Pow (alpha97 j) (78 + m39.val)) else r12Zero))
            (r12Scale acc0 (r12Pow (alpha97 j) (78 + m39.val))) := by
        intro l
        induction l with
        | nil => intro acc0; rfl
        | cons a tl ih =>
          intro acc0
          simp only [List.foldl_cons]
          cases c a with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, r12Add_zero]; exact ih acc0
          | true => simp only [↓reduceIte]; rw [ih, r12Add_scale]
      have h := hfold (List.finRange 48) ⟨0, by decide⟩
      rw [r12Scale_zero] at h
      exact h
    rw [foldl_r12Add_congr _ _ _ hw_eq, foldl_r12Add_swap]
    apply foldl_r12Add_zero; intro i _
    cases c i with
    | true => exact egloo97_row_vandermonde_zero i m39
    | false => exact foldl_r12Add_zero _ _ (fun _ _ => rfl)
  have hwnz : ∃ j0 : Fin 97, w j0 ≠ ⟨0, by decide⟩ := by
    rcases hnz with ⟨j0, hj0⟩
    refine ⟨j0, fun h0 => ?_⟩
    have he := (enc16_eq_zero _ _).mp h0
    rcases hj0 with hx | hz
    · exact hx he.1
    · exact hz he.2
  have hge := r12_alpha97_weight_ge w 78 40 hpow hwnz
  have hfeq : (fun j : Fin 97 => w j != ⟨0, by decide⟩) = (fun j : Fin 97 => !u.isZeroAt j) := by
    funext j
    have haux : ∀ vx vz : F4, (enc16 vx vz != ⟨0, by decide⟩) = !((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩)) := by decide
    exact haux (u.vx j) (u.vz j)
  unfold q4Weight; rw [← hfeq]; exact hge

/-- Purity reduction for `[[97, 73, 8]]_4`: general distance `>= 8` implies PURE distance `>= 8`! -/
theorem egloo_97_73_8_pure_of_dist (hdist : egloo_97_73_8.isDistanceGe 8) :
    egloo_97_73_8.isPureDistanceGe 8 := by
  intro v hnz hcent
  by_cases hin : egloo_97_73_8.inRowSpace v
  · rcases hin with ⟨c, rfl⟩
    have h40 := egloo_97_73_8_dual_wt_ge_40 c hnz
    omega
  · exact hdist v hcent hin

end QECCProof.EGLOO
"""
    (LEAN_DIR / "CodeQ4_EGLOO_Parents.lean").write_text(parents_lean, encoding="utf-8")
    print("Wrote CodeQ4_EGLOO_Parents.lean!")

    # --- 3. Emit ALL 13 punctured children into CodeQ4_Records_EGLOO.lean ---
    manifest = json.loads((ROOT / "results" / "conformal_q4_manifest.json").read_text(encoding="utf-8"))
    parent_info = {
        "[[51, 25, 10]]_4": ("egloo_51_25_10", 51, 10, Hx51, Hz51),
        "[[97, 73, 8]]_4": ("egloo_97_73_8", 97, 8, Hx97, Hz97),
    }
    entries = [e for e in manifest["q4_direct_codes"] if e["parent"] in parent_info]
    assert len(entries) == 13

    lines = [
        "/-",
        "  QECCProof/CodeQ4_Records_EGLOO.lean",
        "  All 13 punctured quaternary codes from the two EGLOO 2025 parents",
        "  `[[97, 73, 8]]_4` (11 codes) and `[[51, 25, 10]]_4` (2 codes).",
        "  Every code has UNCONDITIONAL `eq_puncture`, `commuting`, and `fullRank`,",
        "  plus pure distance `>= d` reduced purely to the parent's general distance",
        "  (`egloo_97_73_8.isDistanceGe 8` or `egloo_51_25_10.isDistanceGe 10`) via",
        "  the kernel-proved dual-distance bounds `d_min(S) >= 40` and `d_min(S) >= 15`.",
        "  ZERO sorry, ZERO native_decide, ZERO Mathlib.",
        "-/",
        "import QECCProof.CodeQ4_EGLOO_Parents",
        "",
        "namespace QECCProof.EGLOO.Records",
        "",
        "open QECCProof.Q4",
        "open QECCProof.Q4.Fast",
        "open QECCProof.Q4.FastWide",
        "open QECCProof.EGLOO",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 8000000",
        "",
        "@[inline] def unpackSuppN (N : Nat) (hN : 0 < N) (packed : Nat) (j : Nat) : Fin N :=",
        "  ⟨((packed >>> (7 * j)) % 128) % N, Nat.mod_lt _ hN⟩",
        "",
        "@[inline] def unpackF4_E (packed : Nat) (j : Nat) : F4 :=",
        "  ⟨(packed >>> (2 * j)) % 4, Nat.mod_lt _ (by decide)⟩",
        "",
        "@[inline] def unpackPivCol (n : Nat) (hn : 0 < n) (packed : Nat) (k : Nat) : Fin n × Fin 4 :=",
        "  let v := (packed >>> (9 * k)) % 512",
        "  (⟨(v >>> 2) % n, Nat.mod_lt _ hn⟩, ⟨v % 4, Nat.mod_lt _ (by decide)⟩)",
        "",
    ]

    for entry in entries:
        m, kc, d = entry["n"], entry["k"], entry["new_d"]
        r2 = 2 * (m - kc)
        par_name, par_n, par_d, pHx, pHz = parent_info[entry["parent"]]
        rec = json.loads((Q4_DIR / f"qecc_q4_n{m}_k{kc}_d{d}_pure.json").read_text(encoding="utf-8"))
        supp = rec["support"]
        mu = rec["mu_on_support"]
        cHx = np.array(rec["Hx"], dtype=np.int32)
        cHz = np.array(rec["Hz"], dtype=np.int32)
        for i in range(r2):
            for idx, j in enumerate(supp):
                assert MUL4[mu[idx]][int(pHx[i, j])] == int(cHx[i, idx])
                assert MUL4[mu[idx]][int(pHz[i, j])] == int(cHz[i, idx])
        cx0, cx1, cz0, cz1 = mat_to_bits(cHx, cHz)
        cpivs, chrm, cicm = compute_rank_cert(cHx, cHz)
        supp_packed = pack_nat_array(supp, 7)
        mu_packed = pack_nat_array(mu, 2)
        cpiv_packed = pack_nat_array(cpivs, 9)
        cname = f"code_{m}_{kc}_{d}"
        lines.append(f"/-! ### [[{m}, {kc}, {d}]]_4 (from {entry['parent']}) -/")
        lines.append(f"def {cname}_supp (j : Fin {m}) : Fin {par_n} := unpackSuppN {par_n} (by decide) {supp_packed} j.val")
        lines.append(f"def {cname}_mu (j : Fin {m}) : F4 := unpackF4_E {mu_packed} j.val")
        lines.append(fmt_match_fn(f"{cname}_x0", f"Fin {r2}", cx0))
        lines.append(fmt_match_fn(f"{cname}_x1", f"Fin {r2}", cx1))
        lines.append(fmt_match_fn(f"{cname}_z0", f"Fin {r2}", cz0))
        lines.append(fmt_match_fn(f"{cname}_z1", f"Fin {r2}", cz1))
        lines.append(f"def {cname} : Q4StabCode {m} {r2} := mkBitSlicedCode {m} {r2} {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1")
        lines.append(f"def {cname}_pivCols (k : Fin {r2}) : Fin {m} × Fin 4 := unpackPivCol {m} (by decide) {cpiv_packed} k.val")
        lines.append(fmt_match_fn(f"{cname}_hRowMask", f"Fin {r2}", chrm))
        lines.append(fmt_match_fn(f"{cname}_invColMask", f"Fin {r2}", cicm))
        lines.append(f"theorem {cname}_eq_puncture : {cname} = {par_name}.conformalPuncture {cname}_supp {cname}_mu :=")
        lines.append(f"  eq_conformalPuncture_of_check {par_name} {cname}_supp {cname}_mu {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1 (by decide)")
        lines.append(f"theorem {cname}_commuting : {cname}.commuting :=")
        lines.append(f"  commuting_of_fastCommCheck128 (by decide) {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1 (by decide)")
        lines.append(f"theorem {cname}_fullRank : {cname}.fullRank :=")
        lines.append(f"  fullRank_of_fastRankCheck (by decide) {cname} {cname}_pivCols {cname}_hRowMask {cname}_invColMask (by decide)")
        lines.append(f"theorem {cname}_pure_d (hpar : {par_name}.isDistanceGe {par_d}) : {cname}.isPureDistanceGe {d} := by")
        lines.append(f"  rw [{cname}_eq_puncture]")
        lines.append(f"  exact {par_name}.conformal_puncture_pure_distance {cname}_supp {cname}_mu")
        lines.append(f"    (inj_of_check {cname}_supp (by decide)) (muNz_of_check {cname}_mu (by decide)) ({par_name}_pure_of_dist hpar)")
        lines.append("")

    lines.append("end QECCProof.EGLOO.Records")
    (LEAN_DIR / "CodeQ4_Records_EGLOO.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote CodeQ4_Records_EGLOO.lean ({len(entries)} codes, {4 * len(entries)} theorems)!")


if __name__ == "__main__":
    main()
