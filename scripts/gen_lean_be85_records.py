"""
Generate standalone pure-kernel Lean 4 modules for:
  - FastVandermonde256.lean  (8 x 8 bit-sliced GF(256) Vandermonde table for m = 4..11)
  - CodeQ4_BE85_Parents.lean (all 3 length-85 Bierbrauer-Edel parents: d = 7, 8, 9)
  - CodeQ4_BE85_D7.lean      (all 20 pure d = 7 codes from [[85, 65, 7]]_4)
  - CodeQ4_BE85_D8_D9.lean   (all 29 pure d = 8..9 codes from [[85, 61, 8]]_4, [[85, 57, 9]]_4)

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
POLY256 = 0x11D


def mul256(a: int, b: int) -> int:
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        a <<= 1
        if a & 256:
            a ^= POLY256
        b >>= 1
    return r


def pow256(a: int, e: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = mul256(r, a)
        a = mul256(a, a)
        e >>= 1
    return r


POWS256 = [1]
for _ in range(254):
    POWS256.append(mul256(POWS256[-1], 2))

GF4_IN_256 = [0, 1, POWS256[85], POWS256[170]]
BETA85 = POWS256[68]
ALPHA85 = [POWS256[(3 * j) % 255] for j in range(85)]


def tr256_4(x: int) -> int:
    s = x ^ pow256(x, 4) ^ pow256(x, 16) ^ pow256(x, 64)
    return GF4_IN_256.index(s)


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
    """Find r pivot columns and exact binary right-inverse over GF(2)."""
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
    assert len(pivs) == r, f"Rank drop: {len(pivs)} != {r}"
    # Invert submatrix M = B[:, pivs] over GF(2)
    M = B[:, pivs].copy()
    aug = np.hstack([M, np.eye(r, dtype=np.uint8)])
    for col in range(r):
        piv = next(i for i in range(col, r) if aug[i, col])
        aug[[col, piv]] = aug[[piv, col]]
        for i in range(r):
            if i != col and aug[i, col]:
                aug[i] ^= aug[col]
    inv = aug[:, r:]
    assert np.array_equal((M.astype(np.int32) @ inv.astype(np.int32)) % 2, np.eye(r, dtype=np.int32))
    # Pack hRowMask[i] and invColMask[m]
    h_row_masks = []
    for i in range(r):
        mask = 0
        for k in range(r):
            if M[i, k]:
                mask |= (1 << k)
        h_row_masks.append(mask)
    inv_col_masks = []
    for m in range(r):
        mask = 0
        for k in range(r):
            if inv[k, m]:
                mask |= (1 << k)
        inv_col_masks.append(mask)
    return pivs, h_row_masks, inv_col_masks


def solve_gf2_combo(B: np.ndarray, target: np.ndarray) -> int:
    """Solve c * B = target over GF(2), return bitmask of c."""
    r, cols = B.shape
    # Row-reduce B^T | target^T
    A = np.hstack([B.T.copy(), target.reshape(-1, 1).copy()])
    piv_rows = []
    row = 0
    for col in range(r):
        piv = -1
        for i in range(row, cols):
            if A[i, col]:
                piv = i
                break
        assert piv != -1, f"Column {col} not pivot!"
        A[[row, piv]] = A[[piv, row]]
        for i in range(cols):
            if i != row and A[i, col]:
                A[i] ^= A[row]
        piv_rows.append(row)
        row += 1
    assert not np.any(A[r:, r]), "Target not in rowspace!"
    mask = 0
    for i in range(r):
        if A[i, r]:
            mask |= (1 << i)
    # Verify exact match!
    chk = np.zeros(cols, dtype=np.uint8)
    for i in range(r):
        if (mask >> i) & 1:
            chk ^= B[i]
    assert np.array_equal(chk, target)
    return mask


def pack_nat_array(vals, bits_per_elem):
    p = 0
    for j, v in enumerate(vals):
        p |= int(v) << (bits_per_elem * j)
    return p


def fmt_match_fn(name: str, arg_ty: str, vals: list[int], ret_ty: str = "Nat") -> str:
    arms = []
    n = len(vals)
    for i, v in enumerate(vals):
        pat = "_" if i == n - 1 else str(i)
        arms.append(f"| {pat} => {v}")
    return f"def {name} (i : {arg_ty}) : {ret_ty} := match i.val with " + " ".join(arms)


def emit_fast_vandermonde_256():
    # Powers m = 4..11 (8 powers: idx 0..7 corresponds to power 4 + idx)
    pow_packed = []
    vx0_tbl, vx1_tbl, vz0_tbl, vz1_tbl = [], [], [], []
    for idx in range(8):
        m = 4 + idx
        vals = [pow256(a, m) for a in ALPHA85]
        pow_packed.append(pack_nat_array(vals, 8))
        rx0, rx1, rz0, rz1 = [], [], [], []
        for e in range(8):
            u = 1 << e
            ub = mul256(u, BETA85)
            mx0 = mx1 = mz0 = mz1 = 0
            for j, am in enumerate(vals):
                tx = tr256_4(mul256(u, am))
                tz = tr256_4(mul256(ub, am))
                if tx & 1: mx0 |= (1 << j)
                if tx & 2: mx1 |= (1 << j)
                if tz & 1: mz0 |= (1 << j)
                if tz & 2: mz1 |= (1 << j)
            rx0.append(mx0); rx1.append(mx1); rz0.append(mz0); rz1.append(mz1)
        vx0_tbl.append(rx0); vx1_tbl.append(rx1); vz0_tbl.append(rz0); vz1_tbl.append(rz1)

    def fmt_2d(name, tbl):
        lines = [f"def {name} (m : Fin 8) (e : Fin 8) : Nat :=", "  match m.val with"]
        for i, row in enumerate(tbl):
            mp = "_" if i == 7 else str(i)
            arms = " ".join(f"| {'_' if e == 7 else e} => {v}" for e, v in enumerate(row))
            lines.append(f"  | {mp} => match e.val with {arms}")
        return "\n".join(lines)

    pow_arms = " ".join(f"| {'_' if i == 7 else i} => {v}" for i, v in enumerate(pow_packed))
    code = f"""/-
  QECCProof/FastVandermonde256.lean
  Precomputed 8 x 8 bit-sliced GF(256) Vandermonde target rows for length-85
  Bierbrauer-Edel parents (powers m = 4..11), proved ONCE equivalent to
  `vandermondeRow256 alpha85 (4 + m) e` via a 1-step power table.
  ZERO sorry, ZERO native_decide, ZERO Mathlib.
-/
import QECCProof.FastCheckQ4Wide

namespace QECCProof.Q4.FastWide

open QECCProof.Q4
open QECCProof.Q4.Fast
open QECCProof.GF256

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def alpha85PowPacked (m : Fin 8) : Nat :=
  match m.val with {pow_arms}

@[inline] def alpha85PowTbl (m : Fin 8) (j : Fin 85) : F256 :=
  ⟨((alpha85PowPacked m) / (2 ^ (8 * j.val))) % 256, Nat.mod_lt _ (by decide)⟩

theorem alpha85PowTbl_zero : ∀ j : Fin 85, alpha85PowTbl ⟨0, by decide⟩ j = f256Pow (alpha85 j) 4 := by decide
theorem alpha85PowTbl_step : ∀ (m : Fin 7) (j : Fin 85),
    alpha85PowTbl ⟨m.val + 1, by omega⟩ j = f256Mul (alpha85PowTbl ⟨m.val, by omega⟩ j) (alpha85 j) := by decide

theorem alpha85PowTbl_eq_f256Pow (m : Fin 8) (j : Fin 85) :
    alpha85PowTbl m j = f256Pow (alpha85 j) (4 + m.val) := by
  rcases m with ⟨mv, hlt⟩
  induction mv with
  | zero => exact alpha85PowTbl_zero j
  | succ k ih =>
    have hstep := alpha85PowTbl_step ⟨k, by omega⟩ j
    have heq : 4 + (k + 1) = (4 + k) + 1 := by omega
    rw [hstep, ih (by omega), heq]; rfl

{fmt_2d("vTgt256X0", vx0_tbl)}

{fmt_2d("vTgt256X1", vx1_tbl)}

{fmt_2d("vTgt256Z0", vz0_tbl)}

{fmt_2d("vTgt256Z1", vz1_tbl)}

theorem testBit_eq_div_mod_256 (x j : Nat) : x.testBit j = (((x / 2 ^ j) % 2) == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  by_cases h : (x / 2 ^ j) % 2 = 1 <;> simp [h]

theorem vTgt256X_eq_tbl : ∀ (m : Fin 8) (e : Fin 8) (j : Fin 85),
    mkF4Bits (((vTgt256X0 m e / 2 ^ j.val) % 2) == 1) (((vTgt256X1 m e / 2 ^ j.val) % 2) == 1) =
      f256Tr4 (f256Mul (basis256 e) (alpha85PowTbl m j)) := by decide

theorem vTgt256Z_eq_tbl : ∀ (m : Fin 8) (e : Fin 8) (j : Fin 85),
    mkF4Bits (((vTgt256Z0 m e / 2 ^ j.val) % 2) == 1) (((vTgt256Z1 m e / 2 ^ j.val) % 2) == 1) =
      f256Tr4 (f256Mul (f256Mul (basis256 e) beta85) (alpha85PowTbl m j)) := by decide

/-- Instant O(1) bit-sliced GF(256) Vandermonde check for length-85 parents with window `lo..lo+d-2 subset 4..11`. -/
def instantVandermonde256Check {{r : Nat}} (x0 x1 z0 z1 : Fin r → Nat) (lo d : Nat)
    (hlo : 4 ≤ lo) (hhi : lo + (d - 1) ≤ 12)
    (coeffs : Fin (d - 1) → Fin 8 → UInt64) : Bool :=
  (List.finRange (d - 1)).all (fun m =>
    let m8 : Fin 8 := ⟨lo - 4 + m.val, by omega⟩
    (List.finRange 8).all (fun e =>
      (xorRows256 (coeffs m e) x0 == vTgt256X0 m8 e) &&
      (xorRows256 (coeffs m e) x1 == vTgt256X1 m8 e) &&
      (xorRows256 (coeffs m e) z0 == vTgt256Z0 m8 e) &&
      (xorRows256 (coeffs m e) z1 == vTgt256Z1 m8 e)))

theorem pure_distance_of_instantVandermonde256Check {{r lo d : Nat}}
    (hlo : 4 ≤ lo) (hhi : lo + (d - 1) ≤ 12)
    (x0 x1 z0 z1 : Fin r → Nat) (coeffs : Fin (d - 1) → Fin 8 → UInt64)
    (h : instantVandermonde256Check x0 x1 z0 z1 lo d hlo hhi coeffs = true) :
    (mkBitSlicedCode 85 r x0 x1 z0 z1).isPureDistanceGe d := by
  apply pure_distance_of_fastVandermonde256Check (lo := lo) alpha85 alpha85_inj alpha85_ne_zero x0 x1 z0 z1 coeffs
  unfold fastVandermonde256Check
  rw [List.all_eq_true]; intro m _
  rw [List.all_eq_true]; intro e _
  rw [List.all_eq_true]; intro j _
  unfold instantVandermonde256Check at h
  rw [List.all_eq_true] at h
  have hm := h m (List.mem_finRange m)
  rw [List.all_eq_true] at hm
  have he := hm e (List.mem_finRange e)
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  let m8 : Fin 8 := ⟨lo - 4 + m.val, by omega⟩
  rw [he.1.1.1, he.1.1.2, he.1.2, he.2]
  rw [testBit_eq_div_mod_256, testBit_eq_div_mod_256, testBit_eq_div_mod_256, testBit_eq_div_mod_256]
  rw [vTgt256X_eq_tbl m8 e j, vTgt256Z_eq_tbl m8 e j, alpha85PowTbl_eq_f256Pow m8 j]
  have hm_eq : 4 + m8.val = lo + m.val := by simp [m8]; omega
  rw [hm_eq]; simp [vandermondeRow256]

end QECCProof.Q4.FastWide
"""
    (LEAN_DIR / "FastVandermonde256.lean").write_text(code, encoding="utf-8")
    print("Wrote FastVandermonde256.lean!")
    return vx0_tbl, vx1_tbl, vz0_tbl, vz1_tbl


def emit_be85_parents_and_children():
    emit_fast_vandermonde_256()

    parents_spec = [
        ("be85_d7", 65, 7, 6),  # r2 = 40, lo = 6..11 (6 powers -> d >= 7)
        ("be85_d8", 61, 8, 5),  # r2 = 48, lo = 5..11 (7 powers -> d >= 8)
        ("be85_d9", 57, 9, 4),  # r2 = 56, lo = 4..11 (8 powers -> d >= 9)
    ]

    parent_mats = {}
    par_lines = [
        "/-",
        "  QECCProof/CodeQ4_BE85_Parents.lean",
        "  Unconditional pure-kernel Lean 4 certification of all 3 length-85",
        "  Bierbrauer-Edel quaternary parent codes: [[85,65,7]]_4, [[85,61,8]]_4, [[85,57,9]]_4.",
        "  Each parent is certified commuting, full F_2-rank, and pure distance >= d",
        "  via the GF(256) Shifted Extended Lagrange-Vandermonde Pure-Distance Theorem.",
        "  ZERO sorry, ZERO native_decide, ZERO Mathlib.",
        "-/",
        "import QECCProof.FastVandermonde256",
        "",
        "namespace QECCProof.BE85",
        "",
        "open QECCProof.Q4",
        "open QECCProof.Q4.Fast",
        "open QECCProof.Q4.FastWide",
        "open QECCProof.GF256",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 8000000",
        "",
        "@[inline] def unpackPivCol85 (packed : Nat) (k : Nat) : Fin 85 × Fin 4 :=",
        "  let v := (packed >>> (9 * k)) % 512",
        "  (⟨(v >>> 2) % 85, Nat.mod_lt _ (by decide)⟩, ⟨v % 4, Nat.mod_lt _ (by decide)⟩)",
        "",
    ]

    for name, k, d, lo in parents_spec:
        r2 = 2 * (85 - k)
        Hx, Hz = fetch_parent(85, k)
        assert Hx.shape == (r2, 85)
        parent_mats[f"[[85, {k}, {d}]]_4"] = (name, Hx, Hz)
        x0, x1, z0, z1 = mat_to_bits(Hx, Hz)
        pivs, hrm, icm = compute_rank_cert(Hx, Hz)
        piv_packed = pack_nat_array(pivs, 9)

        # Solve Vandermonde rowspace combinations for m = lo..lo+d-2, e = 0..7!
        B = to_bin_matrix(Hx, Hz)
        coeff_tbl = []
        for dm in range(d - 1):
            m = lo + dm
            row_masks = []
            for e in range(8):
                u = 1 << e
                ub = mul256(u, BETA85)
                tgt = np.zeros(4 * 85, dtype=np.uint8)
                for j, a in enumerate(ALPHA85):
                    am = pow256(a, m)
                    tx = tr256_4(mul256(u, am))
                    tz = tr256_4(mul256(ub, am))
                    tgt[4 * j + 0] = tx & 1
                    tgt[4 * j + 1] = (tx >> 1) & 1
                    tgt[4 * j + 2] = tz & 1
                    tgt[4 * j + 3] = (tz >> 1) & 1
                row_masks.append(solve_gf2_combo(B, tgt))
            coeff_tbl.append(row_masks)

        par_lines.append(f"/-! ### [[85, {k}, {d}]]_4 (r = {r2}, window m = {lo}..{lo+d-2}) -/")
        par_lines.append(fmt_match_fn(f"{name}_x0", f"Fin {r2}", x0))
        par_lines.append(fmt_match_fn(f"{name}_x1", f"Fin {r2}", x1))
        par_lines.append(fmt_match_fn(f"{name}_z0", f"Fin {r2}", z0))
        par_lines.append(fmt_match_fn(f"{name}_z1", f"Fin {r2}", z1))
        par_lines.append(f"def {name} : Q4StabCode 85 {r2} := mkBitSlicedCode 85 {r2} {name}_x0 {name}_x1 {name}_z0 {name}_z1")
        par_lines.append(f"def {name}_pivCols (k : Fin {r2}) : Fin 85 × Fin 4 := unpackPivCol85 {piv_packed} k.val")
        par_lines.append(fmt_match_fn(f"{name}_hRowMask", f"Fin {r2}", hrm))
        par_lines.append(fmt_match_fn(f"{name}_invColMask", f"Fin {r2}", icm))
        par_lines.append(f"def {name}_vCoeffs (m : Fin {d - 1}) (e : Fin 8) : UInt64 :=")
        par_lines.append("  match m.val with")
        for dm, rmasks in enumerate(coeff_tbl):
            mp = "_" if dm == d - 2 else str(dm)
            arms = " ".join(f"| {'_' if e == 7 else e} => {v}" for e, v in enumerate(rmasks))
            par_lines.append(f"  | {mp} => match e.val with {arms}")
        par_lines.append(f"theorem {name}_commuting : {name}.commuting :=")
        par_lines.append(f"  commuting_of_fastCommCheck128 (by decide) {name}_x0 {name}_x1 {name}_z0 {name}_z1 (by decide)")
        par_lines.append(f"theorem {name}_fullRank : {name}.fullRank :=")
        par_lines.append(f"  fullRank_of_fastRankCheck (by decide) {name} {name}_pivCols {name}_hRowMask {name}_invColMask (by decide)")
        par_lines.append(f"theorem {name}_pure_d : {name}.isPureDistanceGe {d} :=")
        par_lines.append(f"  pure_distance_of_instantVandermonde256Check (lo := {lo}) (d := {d}) (by decide) (by decide) {name}_x0 {name}_x1 {name}_z0 {name}_z1 {name}_vCoeffs (by decide)")
        par_lines.append("")

    par_lines.append("end QECCProof.BE85")
    (LEAN_DIR / "CodeQ4_BE85_Parents.lean").write_text("\n".join(par_lines) + "\n", encoding="utf-8")
    print("Wrote CodeQ4_BE85_Parents.lean!")

    # Now emit ALL 49 children from BE85 parents across two parallel-friendly files:
    #   CodeQ4_BE85_D7.lean (20 codes from [[85,65,7]]_4)
    #   CodeQ4_BE85_D8_D9.lean (17 + 12 = 29 codes from [[85,61,8]]_4, [[85,57,9]]_4)
    manifest = json.loads((ROOT / "results" / "conformal_q4_manifest.json").read_text(encoding="utf-8"))
    be85_entries = [e for e in manifest["q4_direct_codes"] if e["parent"] in parent_mats]
    print(f"Found {len(be85_entries)} BE85 punctured children in manifest!")

    d7_entries = [e for e in be85_entries if e["new_d"] == 7]
    d89_entries = [e for e in be85_entries if e["new_d"] in (8, 9)]
    assert len(d7_entries) == 20 and len(d89_entries) == 29

    def emit_children_file(filename: str, ns_suffix: str, desc: str, entries: list[dict]):
        lines = [
            "/-",
            f"  QECCProof/{filename}",
            f"  {desc}",
            "  Every code is pure-kernel certified in Lean 4 with commuting, full F_2-rank,",
            "  and pure distance >= d via the Conformal-Symplectic GF(4)-Multiplier Puncture",
            "  Master Theorem + GF(256) Extended Lagrange-Vandermonde Parent Certification.",
            "  ZERO sorry, ZERO native_decide, ZERO Mathlib.",
            "-/",
            "import QECCProof.CodeQ4_BE85_Parents",
            "",
            f"namespace QECCProof.BE85.{ns_suffix}",
            "",
            "open QECCProof.Q4",
            "open QECCProof.Q4.Fast",
            "open QECCProof.Q4.FastWide",
            "open QECCProof.GF256",
            "open QECCProof.BE85",
            "",
            "set_option maxRecDepth 20000",
            "set_option maxHeartbeats 8000000",
            "",
            "@[inline] def unpackSupp85 (packed : Nat) (j : Nat) : Fin 85 :=",
            "  ⟨((packed >>> (7 * j)) % 128) % 85, Nat.mod_lt _ (by decide)⟩",
            "",
            "@[inline] def unpackF4_85 (packed : Nat) (j : Nat) : F4 :=",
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
            par_name, pHx, pHz = parent_mats[entry["parent"]]
            rec = json.loads((Q4_DIR / f"qecc_q4_n{m}_k{kc}_d{d}_pure.json").read_text(encoding="utf-8"))
            supp = rec["support"]
            mu = rec["mu_on_support"]
            cHx = np.array(rec["Hx"], dtype=np.int32)
            cHz = np.array(rec["Hz"], dtype=np.int32)
            # Double-check bit-for-bit conformal puncture match!
            for i in range(r2):
                for idx, j in enumerate(supp):
                    assert MUL4[mu[idx]][int(pHx[i, j])] == int(cHx[i, idx])
                    assert MUL4[mu[idx]][int(pHz[i, j])] == int(cHz[i, idx])
            x0, x1, z0, z1 = mat_to_bits(cHx, cHz)
            pivs, hrm, icm = compute_rank_cert(cHx, cHz)
            supp_packed = pack_nat_array(supp, 7)
            mu_packed = pack_nat_array(mu, 2)
            piv_packed = pack_nat_array(pivs, 9)
            cname = f"code_{m}_{kc}_{d}"
            lines.append(f"/-! ### [[{m}, {kc}, {d}]]_4 (from {entry['parent']}) -/")
            lines.append(f"def {cname}_supp (j : Fin {m}) : Fin 85 := unpackSupp85 {supp_packed} j.val")
            lines.append(f"def {cname}_mu (j : Fin {m}) : F4 := unpackF4_85 {mu_packed} j.val")
            lines.append(fmt_match_fn(f"{cname}_x0", f"Fin {r2}", x0))
            lines.append(fmt_match_fn(f"{cname}_x1", f"Fin {r2}", x1))
            lines.append(fmt_match_fn(f"{cname}_z0", f"Fin {r2}", z0))
            lines.append(fmt_match_fn(f"{cname}_z1", f"Fin {r2}", z1))
            lines.append(f"def {cname} : Q4StabCode {m} {r2} := mkBitSlicedCode {m} {r2} {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1")
            lines.append(f"def {cname}_pivCols (k : Fin {r2}) : Fin {m} × Fin 4 := unpackPivCol {m} (by decide) {piv_packed} k.val")
            lines.append(fmt_match_fn(f"{cname}_hRowMask", f"Fin {r2}", hrm))
            lines.append(fmt_match_fn(f"{cname}_invColMask", f"Fin {r2}", icm))
            lines.append(f"theorem {cname}_eq_puncture : {cname} = {par_name}.conformalPuncture {cname}_supp {cname}_mu :=")
            lines.append(f"  eq_conformalPuncture_of_check {par_name} {cname}_supp {cname}_mu {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1 (by decide)")
            lines.append(f"theorem {cname}_commuting : {cname}.commuting :=")
            lines.append(f"  commuting_of_fastCommCheck128 (by decide) {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1 (by decide)")
            lines.append(f"theorem {cname}_fullRank : {cname}.fullRank :=")
            lines.append(f"  fullRank_of_fastRankCheck (by decide) {cname} {cname}_pivCols {cname}_hRowMask {cname}_invColMask (by decide)")
            lines.append(f"theorem {cname}_pure_d : {cname}.isPureDistanceGe {d} := by")
            lines.append(f"  rw [{cname}_eq_puncture]")
            lines.append(f"  exact {par_name}.conformal_puncture_pure_distance {cname}_supp {cname}_mu")
            lines.append(f"    (inj_of_check {cname}_supp (by decide)) (muNz_of_check {cname}_mu (by decide)) {par_name}_pure_d")
            lines.append("")
        lines.append(f"end QECCProof.BE85.{ns_suffix}")
        (LEAN_DIR / filename).write_text("\n".join(lines) + "\n", encoding="utf-8")
        print(f"Wrote {filename} ({len(entries)} codes, {4 * len(entries)} theorems)!")

    emit_children_file("CodeQ4_BE85_D7.lean", "D7", "All 20 pure d=7 quaternary codes from [[85, 65, 7]]_4", d7_entries)
    emit_children_file("CodeQ4_BE85_D8_D9.lean", "D8_D9", "All 29 pure d=8 and d=9 quaternary codes from [[85, 61, 8]]_4 and [[85, 57, 9]]_4", d89_entries)


if __name__ == "__main__":
    emit_be85_parents_and_children()
