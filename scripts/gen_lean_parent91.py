"""
Generate standalone pure-kernel Lean 4 modules for:
  - CodeQ4_Parent91.lean     ([[91, 79, 5]]_4 parent with UNCONDITIONAL d_pure >= 5
                              via F_16 constacyclic shift + 30 P_{j1} sorted projective-ray
                              certificates in P^3(F_16), ZERO bitshifts, ~2-4s kernel build!)
  - CodeQ4_Records_P91.lean  (all 29 pure d = 5 punctured children from [[91, 79, 5]]_4,
                              116 unconditional theorems!)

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
        if b & 1:
            r ^= a
        a <<= 1
        if a & 16:
            a ^= 0x13
        b >>= 1
    return r


POW16 = [1]
for _ in range(14):
    POW16.append(mul16(POW16[-1], 2))
INV16 = [0] + [POW16[(15 - POW16.index(x)) % 15] for x in range(1, 16)]
F4_16 = [0, 1, POW16[5], POW16[10]]


def rref16(M: np.ndarray):
    A = M.copy()
    r, c = A.shape
    pivs = []
    row = 0
    for col in range(c):
        p = next((i for i in range(row, r) if A[i, col] != 0), -1)
        if p == -1:
            continue
        A[[row, p]] = A[[p, row]]
        inv = INV16[int(A[row, col])]
        for j in range(c):
            A[row, j] = mul16(int(A[row, j]), inv)
        for i in range(r):
            if i != row and A[i, col] != 0:
                f = int(A[i, col])
                for j in range(c):
                    A[i, j] ^= mul16(f, int(A[row, j]))
        pivs.append(col)
        row += 1
    return A[:row], pivs


def matmul16(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    m, k = A.shape
    _, n = B.shape
    C = np.zeros((m, n), dtype=np.int32)
    for i in range(m):
        for j in range(n):
            s = 0
            for t in range(k):
                s ^= mul16(int(A[i, t]), int(B[t, j]))
            C[i, j] = s
    return C


def proj_tag_py(w) -> int:
    if w[0] != 0:
        inv = INV16[int(w[0])]
        return 1 + mul16(int(w[1]), inv) + 16 * mul16(int(w[2]), inv) + 256 * mul16(int(w[3]), inv)
    if w[1] != 0:
        inv = INV16[int(w[1])]
        return 4097 + mul16(int(w[2]), inv) + 16 * mul16(int(w[3]), inv)
    if w[2] != 0:
        inv = INV16[int(w[2])]
        return 4353 + mul16(int(w[3]), inv)
    if w[3] != 0:
        return 0
    return 4369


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
    for i, row in enumerate(mat):
        rname = f"{name}_r{i}"
        lines.append(f"private def {rname} (j : Nat) : Nat := {bst_ble_nat('j', row)}")
        row_calls.append(f"({rname} b.val)")
    lines.append(f"def {name} (a : {d1}) (b : {d2}) : Nat := {bst_ble_str('a.val', row_calls)}")
    return "\n".join(lines)


def main():
    Hx, Hz = fetch_parent(91, 79)
    assert Hx.shape == (24, 91)
    x0, x1, z0, z1 = mat_to_bits(Hx, Hz)
    pivs, hrm, icm = compute_rank_cert(Hx, Hz)
    piv_packed = pack_nat_array(pivs, 9)

    H16 = np.zeros((24, 91), dtype=np.int32)
    for i in range(24):
        for j in range(91):
            H16[i, j] = F4_16[int(Hx[i, j])] ^ mul16(2, F4_16[int(Hz[i, j])])
    M6 = H16[[0, 4, 8, 12, 16, 20]]  # 6 x 91

    LSh = np.zeros_like(M6)
    LSh[:, :-1] = M6[:, 1:]
    for i in range(6):
        LSh[i, 90] = mul16(8, int(M6[i, 0]))
    A = LSh[:, :6]
    assert np.array_equal(LSh, matmul16(A, M6))

    m6_mat = [[int(M6[b, j]) for j in range(91)] for b in range(6)]
    a_mat = [[int(A[b, k]) for k in range(6)] for b in range(6)]
    f16_add_mat = [[a ^ b for b in range(16)] for a in range(16)]
    f16_mul_mat = [[mul16(a, b) for b in range(16)] for a in range(16)]
    piv_arms = " ".join(
        f"| {'_' if i == 23 else i} => (⟨{p // 4}, by decide⟩, ⟨{p % 4}, by decide⟩)"
        for i, p in enumerate(pivs)
    )

    # Compute 30 projection matrices P_{j1} (4 x 6 over F_16) + sorted active columns + inverse rank map!
    p30_flat_mat = []
    sorted_cols_mat = []  # 30 x 89 (values in 0..90)
    sorted_tags_mat = []  # 30 x 89 (values in 0..4368)
    rank_cols_mat = []    # 30 x 91 (values in 0..88)
    for j1 in range(1, 31):
        R, ps = rref16(np.vstack([M6[:, 0], M6[:, j1]]))
        assert len(ps) == 2
        free = [c for c in range(6) if c not in ps]
        P = np.zeros((4, 6), dtype=np.int32)
        for ri, f in enumerate(free):
            P[ri, f] = 1
            for pi, pc in enumerate(ps):
                P[ri, pc] = int(R[pi, f])
        W = matmul16(P, M6)
        assert np.all(W[:, 0] == 0) and np.all(W[:, j1] == 0)
        p30_flat_mat.append([int(P[ri, ci]) for ri in range(4) for ci in range(6)])

        active = [j for j in range(1, 91) if j != j1]
        assert len(active) == 89
        tagged = sorted((proj_tag_py(W[:, j]), j) for j in active)
        for k in range(88):
            assert tagged[k][0] < tagged[k + 1][0]
        assert tagged[88][0] < 4369
        scols = [j for _, j in tagged]
        stags = [t for t, _ in tagged]
        ranks = [0] * 91
        for rk, j in enumerate(scols):
            ranks[j] = rk
        sorted_cols_mat.append(scols)
        sorted_tags_mat.append(stags)
        rank_cols_mat.append(ranks)

    parent_lean = f"""/-
  QECCProof/CodeQ4_Parent91.lean
  Standalone (Mathlib-free) pure-kernel formalization of the length-91 constacyclic
  quaternary parent `[[91, 79, 5]]_4`, including:
    - `parent_91_79_5_commuting` (128-bit GMP bit-sliced check)
    - `parent_91_79_5_fullRank`  (64-bit GMP binary right-inverse certificate)
    - `parent_91_79_5_pure_d`    (UNCONDITIONAL `d_pure >= 5` via F_16 constacyclic
      symmetry + 30 explicit 4x6 F_16 sorted projective-ray certificates in P^3(F_16)!)

  ZERO sorry, ZERO native_decide, ZERO Mathlib.
-/
import QECCProof.FastCheckQ4Wide

namespace QECCProof.P91

open QECCProof.Q4
open QECCProof.Q4.Fast
open QECCProof.Q4.FastWide

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-! ### 1. Finite Field GF(16) = F_2[w]/(w^4 + w + 1) and Hermitian Trace Bridge -/

abbrev F16 := Fin 16

{fmt_2d_nat("f16AddNat", "F16", "F16", f16_add_mat)}

@[inline] def f16Add (a b : F16) : F16 :=
  ⟨(f16AddNat a b) % 16, Nat.mod_lt _ (by decide)⟩

{fmt_2d_nat("f16MulNat", "F16", "F16", f16_mul_mat)}

@[inline] def f16Mul (a b : F16) : F16 :=
  ⟨(f16MulNat a b) % 16, Nat.mod_lt _ (by decide)⟩

@[inline] def f16Inv (a : F16) : F16 :=
  match a.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨9, by decide⟩ | 3 => ⟨14, by decide⟩
  | 4 => ⟨13, by decide⟩ | 5 => ⟨11, by decide⟩ | 6 => ⟨7, by decide⟩ | 7 => ⟨6, by decide⟩
  | 8 => ⟨15, by decide⟩ | 9 => ⟨2, by decide⟩ | 10 => ⟨12, by decide⟩ | 11 => ⟨5, by decide⟩
  | 12 => ⟨10, by decide⟩ | 13 => ⟨4, by decide⟩ | 14 => ⟨3, by decide⟩ | _ => ⟨8, by decide⟩

@[inline] def f16Conj (a : F16) : F16 :=
  let a2 := f16Mul a a
  f16Mul a2 a2

@[inline] def f16Tr2 (a : F16) : Bool :=
  let a2 := f16Mul a a
  let a4 := f16Mul a2 a2
  let a8 := f16Mul a4 a4
  ((f16Add (f16Add a a2) (f16Add a4 a8)).val % 2) == 1

@[inline] def f4To16 (x : F4) : F16 :=
  match x.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨6, by decide⟩ | _ => ⟨7, by decide⟩

@[inline] def enc16 (hx hz : F4) : F16 :=
  f16Add (f4To16 hx) (f16Mul ⟨2, by decide⟩ (f4To16 hz))

theorem f16Add_comm : ∀ a b : F16, f16Add a b = f16Add b a := by decide
theorem f16Add_assoc : ∀ a b c : F16, f16Add (f16Add a b) c = f16Add a (f16Add b c) := by decide
theorem f16Add_zero : ∀ a : F16, f16Add a ⟨0, by decide⟩ = a := by decide
theorem f16Zero_add : ∀ a : F16, f16Add ⟨0, by decide⟩ a = a := by decide
theorem f16Add_self : ∀ a : F16, f16Add a a = ⟨0, by decide⟩ := by decide
theorem f16Mul_comm : ∀ a b : F16, f16Mul a b = f16Mul b a := by decide
theorem f16Mul_assoc : ∀ a b c : F16, f16Mul (f16Mul a b) c = f16Mul a (f16Mul b c) := by decide
theorem f16Mul_zero : ∀ a : F16, f16Mul a ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
theorem f16Zero_mul : ∀ a : F16, f16Mul ⟨0, by decide⟩ a = ⟨0, by decide⟩ := by decide
theorem f16Mul_one : ∀ a : F16, f16Mul a ⟨1, by decide⟩ = a := by decide
theorem f16One_mul : ∀ a : F16, f16Mul ⟨1, by decide⟩ a = a := by decide
theorem f16Mul_add : ∀ a b c : F16, f16Mul a (f16Add b c) = f16Add (f16Mul a b) (f16Mul a c) := by decide
theorem f16Add_mul (a b c : F16) : f16Mul (f16Add a b) c = f16Add (f16Mul a c) (f16Mul b c) := by
  rw [f16Mul_comm, f16Mul_add, f16Mul_comm c a, f16Mul_comm c b]
theorem f16Add_4 (A B C D : F16) :
    f16Add (f16Add A B) (f16Add C D) = f16Add (f16Add A C) (f16Add B D) := by
  rw [f16Add_assoc, f16Add_assoc]; congr 1
  rw [← f16Add_assoc B C D, f16Add_comm B C, f16Add_assoc C B D]
theorem f16Inv_mul : ∀ a b : F16, a ≠ ⟨0, by decide⟩ → b ≠ ⟨0, by decide⟩ →
    f16Inv (f16Mul a b) = f16Mul (f16Inv a) (f16Inv b) := by decide
theorem f16Mul_inv_cancel : ∀ a : F16, a ≠ ⟨0, by decide⟩ → f16Mul (f16Inv a) a = ⟨1, by decide⟩ := by decide
theorem f16Mul_eq_zero : ∀ a b : F16, f16Mul a b = ⟨0, by decide⟩ ↔ a = ⟨0, by decide⟩ ∨ b = ⟨0, by decide⟩ := by decide
theorem f16Conj_eq_zero : ∀ a : F16, f16Conj a = ⟨0, by decide⟩ ↔ a = ⟨0, by decide⟩ := by decide
theorem f16Tr2_zero : f16Tr2 ⟨0, by decide⟩ = false := by decide
theorem f16Tr2_add : ∀ a b : F16, f16Tr2 (f16Add a b) = xor (f16Tr2 a) (f16Tr2 b) := by decide
theorem enc16_eq_zero : ∀ hx hz : F4, enc16 hx hz = ⟨0, by decide⟩ ↔ hx = ⟨0, by decide⟩ ∧ hz = ⟨0, by decide⟩ := by decide
theorem symp_eq_f16Tr2 : ∀ hx hz vx vz : F4,
    f4Tr (f4Add (f4Mul hx vz) (f4Mul hz vx)) = f16Tr2 (f16Mul (enc16 hx hz) (f16Conj (enc16 vx vz))) := by decide

theorem foldl_f16Add_init {{α : Type}} (l : List α) (f : α → F16) (init : F16) :
    l.foldl (fun acc x => f16Add acc (f x)) init = f16Add init (l.foldl (fun acc x => f16Add acc (f x)) ⟨0, by decide⟩) := by
  induction l generalizing init with
  | nil => exact (f16Add_zero init).symm
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (f16Add init (f a)), ih (f16Add ⟨0, by decide⟩ (f a)), f16Zero_add, f16Add_assoc]

theorem foldl_f16Add_congr {{α : Type}} (l : List α) (f g : α → F16) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => f16Add acc (f x)) ⟨0, by decide⟩ = l.foldl (fun acc x => f16Add acc (g x)) ⟨0, by decide⟩ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.Mem.head _)]
    rw [foldl_f16Add_init t f, foldl_f16Add_init t g, ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_f16Add_mul_left {{α : Type}} (l : List α) (c : F16) (f : α → F16) :
    l.foldl (fun acc x => f16Add acc (f16Mul c (f x))) ⟨0, by decide⟩ =
      f16Mul c (l.foldl (fun acc x => f16Add acc (f x)) ⟨0, by decide⟩) := by
  induction l with
  | nil => exact (f16Mul_zero c).symm
  | cons a t ih =>
    simp only [List.foldl_cons, f16Zero_add]
    rw [foldl_f16Add_init t (fun x => f16Mul c (f x)), foldl_f16Add_init t f, ih, f16Mul_add]

theorem foldl_f16Add_tr2 {{α : Type}} (l : List α) (f : α → F16) :
    f16Tr2 (l.foldl (fun acc x => f16Add acc (f x)) ⟨0, by decide⟩) =
      l.foldl (fun acc x => xor acc (f16Tr2 (f x))) false := by
  induction l with
  | nil => exact f16Tr2_zero
  | cons a t ih =>
    simp only [List.foldl_cons, f16Zero_add, xor_false_l]
    rw [foldl_f16Add_init t f, foldl_xor_init t (fun x => f16Tr2 (f x)), f16Tr2_add, ih]

theorem foldl_f16Add_swap {{α β : Type}} (l1 : List α) (l2 : List β) (f : α → β → F16) :
    l1.foldl (fun acc x => f16Add acc (l2.foldl (fun acc2 y => f16Add acc2 (f x y)) ⟨0, by decide⟩)) ⟨0, by decide⟩ =
    l2.foldl (fun acc2 y => f16Add acc2 (l1.foldl (fun acc x => f16Add acc (f x y)) ⟨0, by decide⟩)) ⟨0, by decide⟩ := by
  induction l1 with
  | nil =>
    simp only [List.foldl_nil]
    have h0 : ∀ m : List β, m.foldl (fun acc (_ : β) => f16Add acc ⟨0, by decide⟩) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      intro m; induction m with
      | nil => rfl
      | cons _ tl iht =>
        rw [List.foldl_cons, f16Add_zero]; exact iht
    exact (h0 l2).symm
  | cons a t ih =>
    simp only [List.foldl_cons, f16Zero_add]
    rw [foldl_f16Add_init t, ih]
    have hadd : ∀ (m : List β) (g1 g2 : β → F16),
        f16Add (m.foldl (fun acc y => f16Add acc (g1 y)) ⟨0, by decide⟩)
               (m.foldl (fun acc y => f16Add acc (g2 y)) ⟨0, by decide⟩) =
        m.foldl (fun acc y => f16Add acc (f16Add (g1 y) (g2 y))) ⟨0, by decide⟩ := by
      intro m g1 g2
      induction m with
      | nil => exact f16Add_zero _
      | cons b tl ihl =>
        simp only [List.foldl_cons, f16Zero_add]
        rw [foldl_f16Add_init tl g1, foldl_f16Add_init tl g2, foldl_f16Add_init tl (fun y => f16Add (g1 y) (g2 y)), ← ihl]
        exact f16Add_4 _ _ _ _
    rw [hadd]
    apply foldl_f16Add_congr
    intro y _
    exact (foldl_f16Add_init t (fun x => f x y) (f a y)).symm

theorem foldl_f16Add_filter {{α : Type}} (l : List α) (p : α → Bool) (f : α → F16)
    (hzero : ∀ x ∈ l, p x = false → f x = ⟨0, by decide⟩) :
    l.foldl (fun acc x => f16Add acc (f x)) ⟨0, by decide⟩ =
      (l.filter p).foldl (fun acc x => f16Add acc (f x)) ⟨0, by decide⟩ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p a with
    | false =>
      have hfa := hzero a (List.Mem.head _) hp
      simp only [hfa, f16Add_zero, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hzero x (List.Mem.tail _ hx))
    | true =>
      simp only [↓reduceIte, List.foldl_cons, f16Zero_add]
      rw [foldl_f16Add_init t f, foldl_f16Add_init (t.filter p) f, ih (fun x hx => hzero x (List.Mem.tail _ hx))]

theorem foldl_f16Add_zero {{α : Type}} (l : List α) (f : α → F16) (h : ∀ x ∈ l, f x = ⟨0, by decide⟩) :
    l.foldl (fun acc x => f16Add acc (f x)) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.Mem.head _), f16Add_zero]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

/-! ### 2. Parent Code `[[91, 79, 5]]_4` and its 6 x 91 GF(16) Check Matrix -/

@[inline] def unpackPivCol91 (packed : Nat) (k : Nat) : Fin 91 × Fin 4 :=
  let v := (packed >>> (9 * k)) % 512
  (⟨(v >>> 2) % 91, Nat.mod_lt _ (by decide)⟩, ⟨v % 4, Nat.mod_lt _ (by decide)⟩)

{fmt_match_fn("parent_91_79_5_x0", "Fin 24", x0)}
{fmt_match_fn("parent_91_79_5_x1", "Fin 24", x1)}
{fmt_match_fn("parent_91_79_5_z0", "Fin 24", z0)}
{fmt_match_fn("parent_91_79_5_z1", "Fin 24", z1)}
def parent_91_79_5 : Q4StabCode 91 24 :=
  mkBitSlicedCode 91 24 parent_91_79_5_x0 parent_91_79_5_x1 parent_91_79_5_z0 parent_91_79_5_z1
def parent_91_79_5_pivCols (k : Fin 24) : Fin 91 × Fin 4 := match k.val with {piv_arms}
{fmt_match_fn("parent_91_79_5_hRowMask", "Fin 24", hrm)}
{fmt_match_fn("parent_91_79_5_invColMask", "Fin 24", icm)}

theorem parent_91_79_5_commuting : parent_91_79_5.commuting :=
  commuting_of_fastCommCheck128 (by decide) parent_91_79_5_x0 parent_91_79_5_x1 parent_91_79_5_z0 parent_91_79_5_z1 (by decide)

theorem parent_91_79_5_fullRank : parent_91_79_5.fullRank :=
  fullRank_of_fastRankCheck (by decide) parent_91_79_5 parent_91_79_5_pivCols parent_91_79_5_hRowMask parent_91_79_5_invColMask (by decide)

{fmt_2d_nat("m6Nat", "Fin 6", "Fin 91", m6_mat)}

@[inline] def M6 (b : Fin 6) (j : Fin 91) : F16 :=
  ⟨(m6Nat b j) % 16, Nat.mod_lt _ (by decide)⟩

{fmt_2d_nat("shiftANat", "Fin 6", "Fin 6", a_mat)}

@[inline] def shiftA (b k : Fin 6) : F16 :=
  ⟨(shiftANat b k) % 16, Nat.mod_lt _ (by decide)⟩

@[inline] def scale4 (k : Fin 4) : F16 :=
  match k.val with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨4, by decide⟩ | _ => ⟨8, by decide⟩

theorem f16_eq_zero_of_tr2_scale4 : ∀ s : F16,
    (∀ k : Fin 4, f16Tr2 (f16Mul (scale4 k) s) = false) → s = ⟨0, by decide⟩ := by decide

theorem parent91_enc_eq_M6 : ∀ (b : Fin 6) (k : Fin 4) (j : Fin 91),
    enc16 (parent_91_79_5.hx ⟨4 * b.val + k.val, by omega⟩ j)
          (parent_91_79_5.hz ⟨4 * b.val + k.val, by omega⟩ j) =
      f16Mul (scale4 k) (M6 b j) := by decide

theorem m6_col0_row0 : M6 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide

def m6Dot (b : Fin 6) (u : Fin 91 → F16) : F16 :=
  (List.finRange 91).foldl (fun acc j => f16Add acc (f16Mul (M6 b j) (u j))) ⟨0, by decide⟩

theorem m6Dot_eq_zero_of_cent (v : Q4Vec 91) (hcent : parent_91_79_5.isCentralizer v) :
    ∀ b : Fin 6, m6Dot b (fun j => f16Conj (enc16 (v.vx j) (v.vz j))) = ⟨0, by decide⟩ := by
  intro b
  have hrow : ∀ k : Fin 4,
      f16Tr2 (f16Mul (scale4 k) (m6Dot b (fun j => f16Conj (enc16 (v.vx j) (v.vz j))))) = false := by
    intro k
    have h := hcent ⟨4 * b.val + k.val, by omega⟩
    unfold m6Dot; rw [← foldl_f16Add_mul_left, foldl_f16Add_tr2]
    unfold q4Symp foldXorFin Q4StabCode.row at h
    have hcongr : (List.finRange 91).foldl (fun acc j => xor acc (f16Tr2 (f16Mul (scale4 k) (f16Mul (M6 b j) (f16Conj (enc16 (v.vx j) (v.vz j))))))) false =
        (List.finRange 91).foldl (fun acc j => xor acc (f4Tr (f4Add (f4Mul (parent_91_79_5.hx ⟨4 * b.val + k.val, by omega⟩ j) (v.vz j))
                                                                    (f4Mul (parent_91_79_5.hz ⟨4 * b.val + k.val, by omega⟩ j) (v.vx j))))) false := by
      apply foldl_xor_congr; intro j _
      rw [← f16Mul_assoc (scale4 k) (M6 b j), ← parent91_enc_eq_M6 b k j, ← symp_eq_f16Tr2]
    rw [hcongr]; exact h
  exact f16_eq_zero_of_tr2_scale4 _ hrow

/-! ### 3. Constacyclic Shift Invariance of `M6` -/

theorem m6_left_shift_eq : ∀ (b : Fin 6) (j : Fin 91),
    (if h : j.val < 90 then M6 b ⟨j.val + 1, by omega⟩ else f16Mul ⟨8, by decide⟩ (M6 b ⟨0, by decide⟩)) =
      (List.finRange 6).foldl (fun acc k => f16Add acc (f16Mul (shiftA b k) (M6 k j))) ⟨0, by decide⟩ := by decide

/-- Constacyclic right-shift on `Fin 91 -> F16` (constant `c = 8 = w^3`, preserving `M6 * u = 0` and weight). -/
def shift16 (u : Fin 91 → F16) : Fin 91 → F16 :=
  fun j => if h : j.val = 0 then f16Mul ⟨8, by decide⟩ (u ⟨90, by decide⟩) else u ⟨j.val - 1, by omega⟩

theorem shift16_ker (u : Fin 91 → F16) (hker : ∀ b : Fin 6, m6Dot b u = ⟨0, by decide⟩) :
    ∀ b : Fin 6, m6Dot b (shift16 u) = ⟨0, by decide⟩ := by
  intro b
  have hshift_sum : ∀ f : Fin 91 → F16,
      (List.finRange 91).foldl (fun acc j => f16Add acc (f j)) ⟨0, by decide⟩ =
      (List.finRange 91).foldl (fun acc i => f16Add acc (f ⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩)) ⟨0, by decide⟩ := by
    intro f
    have hsplit1 : List.finRange 91 = ⟨0, by decide⟩ :: (List.finRange 90).map (fun i => ⟨i.val + 1, by omega⟩) := by decide
    have hsplit2 : (List.finRange 91).map (fun i : Fin 91 => (⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91)) =
        (List.finRange 90).map (fun i => ⟨i.val + 1, by omega⟩) ++ [⟨0, by decide⟩] := by decide
    have h1 : (List.finRange 91).foldl (fun acc j => f16Add acc (f j)) ⟨0, by decide⟩ =
        f16Add (f ⟨0, by decide⟩) (((List.finRange 90).map (fun i => ⟨i.val + 1, by omega⟩)).foldl (fun acc j => f16Add acc (f j)) ⟨0, by decide⟩) := by
      rw [hsplit1, List.foldl_cons, f16Zero_add, foldl_f16Add_init]
    have h2 : (List.finRange 91).foldl (fun acc i => f16Add acc (f ⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩)) ⟨0, by decide⟩ =
        f16Add (((List.finRange 90).map (fun i => ⟨i.val + 1, by omega⟩)).foldl (fun acc j => f16Add acc (f j)) ⟨0, by decide⟩) (f ⟨0, by decide⟩) := by
      have hmap : (List.finRange 91).foldl (fun acc i => f16Add acc (f ⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩)) ⟨0, by decide⟩ =
          ((List.finRange 91).map (fun i : Fin 91 => (⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91))).foldl (fun acc j => f16Add acc (f j)) ⟨0, by decide⟩ := by
        rw [List.foldl_map]
      rw [hmap, hsplit2, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h1, h2, f16Add_comm]
  unfold m6Dot
  rw [hshift_sum]
  have hcongr : ∀ i ∈ List.finRange 91,
      f16Mul (M6 b ⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩) (shift16 u ⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩) =
      (List.finRange 6).foldl (fun acc k => f16Add acc (f16Mul (shiftA b k) (f16Mul (M6 k i) (u i)))) ⟨0, by decide⟩ := by
    intro i _
    have hlsh := m6_left_shift_eq b i
    have hmul_rhs :
        f16Mul ((List.finRange 6).foldl (fun acc k => f16Add acc (f16Mul (shiftA b k) (M6 k i))) ⟨0, by decide⟩) (u i) =
        (List.finRange 6).foldl (fun acc k => f16Add acc (f16Mul (shiftA b k) (f16Mul (M6 k i) (u i)))) ⟨0, by decide⟩ := by
      rw [f16Mul_comm, ← foldl_f16Add_mul_left]
      apply foldl_f16Add_congr; intro k _
      rw [f16Mul_comm (u i) (f16Mul (shiftA b k) (M6 k i)), f16Mul_assoc (shiftA b k) (M6 k i) (u i)]
    rw [← hmul_rhs, ← hlsh]
    by_cases hlt : i.val < 90
    · have hmod : (i.val + 1) % 91 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hidx : (⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = ⟨i.val + 1, by omega⟩ := Fin.ext hmod
      rw [hidx]
      simp only [hlt, ↓reduceDIte, shift16]
      have hne0 : i.val + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      have hsub : (⟨i.val + 1 - 1, by omega⟩ : Fin 91) = i := Fin.ext (Nat.add_sub_cancel i.val 1)
      rw [hsub]
    · have hi90 : i.val = 90 := by have := i.isLt; omega
      have hidx : (⟨(i.val + 1) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = ⟨0, by decide⟩ := Fin.ext (by dsimp; rw [hi90])
      have hi_eq : i = ⟨90, by decide⟩ := Fin.ext hi90
      rw [hidx]
      simp only [hlt, ↓reduceDIte, shift16]
      rw [hi_eq]
      rw [f16Mul_comm (M6 b ⟨0, by decide⟩) (f16Mul ⟨8, by decide⟩ (u ⟨90, by decide⟩)),
          f16Mul_assoc ⟨8, by decide⟩ (u ⟨90, by decide⟩) (M6 b ⟨0, by decide⟩),
          f16Mul_comm (u ⟨90, by decide⟩) (M6 b ⟨0, by decide⟩),
          ← f16Mul_assoc ⟨8, by decide⟩ (M6 b ⟨0, by decide⟩) (u ⟨90, by decide⟩)]
  rw [foldl_f16Add_congr _ _ _ hcongr, foldl_f16Add_swap]
  apply foldl_f16Add_zero
  intro k _
  rw [foldl_f16Add_mul_left]
  change f16Mul (shiftA b k) (m6Dot k u) = ⟨0, by decide⟩
  rw [hker k, f16Mul_zero]

def shiftPow : Nat → (Fin 91 → F16) → (Fin 91 → F16)
  | 0, u => u
  | k + 1, u => shift16 (shiftPow k u)

theorem shiftPow_ker (k : Nat) (u : Fin 91 → F16) (hker : ∀ b : Fin 6, m6Dot b u = ⟨0, by decide⟩) :
    ∀ b : Fin 6, m6Dot b (shiftPow k u) = ⟨0, by decide⟩ := by
  induction k with
  | zero => exact hker
  | succ k ih => exact shift16_ker (shiftPow k u) ih

theorem shift16_ne_zero_iff (u : Fin 91 → F16) (j : Fin 91) :
    shift16 u j ≠ ⟨0, by decide⟩ ↔ u ⟨(j.val + 90) % 91, Nat.mod_lt _ (by decide)⟩ ≠ ⟨0, by decide⟩ := by
  unfold shift16
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceDIte]
    have hidx : (⟨(0 + 90) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = ⟨90, by decide⟩ := Fin.ext rfl
    rw [hidx]
    constructor
    · intro hne heq; rw [heq, f16Mul_zero] at hne; exact hne rfl
    · intro hne heq
      rcases (f16Mul_eq_zero _ _).mp heq with h8 | hu
      · exact absurd h8 (by decide)
      · exact hne hu
  · simp only [h0, ↓reduceDIte]
    have hj := j.isLt
    have hidx : (⟨(j.val + 90) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = ⟨j.val - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]

theorem shiftPow_ne_zero_iff (k : Nat) (u : Fin 91 → F16) (j : Fin 91) :
    shiftPow k u j ≠ ⟨0, by decide⟩ ↔
      u ⟨(j.val + 91 - k % 91) % 91, Nat.mod_lt _ (by decide)⟩ ≠ ⟨0, by decide⟩ := by
  induction k generalizing j with
  | zero =>
    have hj := j.isLt
    have hidx : (⟨(j.val + 91 - 0 % 91) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = j :=
      Fin.ext (by simp [Nat.mod_eq_of_lt hj])
    rw [hidx]; rfl
  | succ k ih =>
    unfold shiftPow
    rw [shift16_ne_zero_iff, ih]
    have hmod : ((j.val + 90) % 91 + 91 - k % 91) % 91 = (j.val + 91 - (k + 1) % 91) % 91 := by
      have hj := j.isLt
      omega
    have hidx : (⟨((j.val + 90) % 91 + 91 - k % 91) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) =
        ⟨(j.val + 91 - (k + 1) % 91) % 91, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod
    rw [hidx]

/-! ### 4. 30 Sorted Projective-Ray Certificates in P^3(F_16) (`j1 = 1..30`) -/

{fmt_2d_nat("p30Nat", "Fin 30", "Fin 24", p30_flat_mat)}

@[inline] def P30 (g : Fin 30) (r : Fin 4) (c : Fin 6) : F16 :=
  ⟨(p30Nat g ⟨6 * r.val + c.val, by omega⟩) % 16, Nat.mod_lt _ (by decide)⟩

/-- Projected column `W g j = P_(g+1) * M6[:, j] in F16^4`. -/
def projCol (g : Fin 30) (j : Fin 91) (r : Fin 4) : F16 :=
  (List.finRange 6).foldl (fun acc b => f16Add acc (f16Mul (P30 g r b) (M6 b j))) ⟨0, by decide⟩

theorem projCol_zero : ∀ (g : Fin 30) (r : Fin 4),
    projCol g ⟨0, by decide⟩ r = ⟨0, by decide⟩ := by decide

theorem projCol_gap : ∀ (g : Fin 30) (r : Fin 4),
    projCol g ⟨g.val + 1, by omega⟩ r = ⟨0, by decide⟩ := by decide

/-- Canonical projective tag in `0..4368` for a nonzero vector `w in F16^4` (`4369` for zero). -/
def projTag (w0 w1 w2 w3 : F16) : Nat :=
  if w0 != ⟨0, by decide⟩ then
    let inv := f16Inv w0
    1 + (f16Mul w1 inv).val + 16 * (f16Mul w2 inv).val + 256 * (f16Mul w3 inv).val
  else if w1 != ⟨0, by decide⟩ then
    let inv := f16Inv w1
    4097 + (f16Mul w2 inv).val + 16 * (f16Mul w3 inv).val
  else if w2 != ⟨0, by decide⟩ then
    let inv := f16Inv w2
    4353 + (f16Mul w3 inv).val
  else if w3 != ⟨0, by decide⟩ then 0
  else 4369

theorem projTag_scale (c : F16) (hc : c ≠ ⟨0, by decide⟩) (w0 w1 w2 w3 : F16) :
    projTag (f16Mul c w0) (f16Mul c w1) (f16Mul c w2) (f16Mul c w3) = projTag w0 w1 w2 w3 := by
  have hmul_ne : ∀ x : F16, (f16Mul c x != ⟨0, by decide⟩) = (x != ⟨0, by decide⟩) := by
    have haux : ∀ c x : F16, c ≠ ⟨0, by decide⟩ → (f16Mul c x != ⟨0, by decide⟩) = (x != ⟨0, by decide⟩) := by decide
    exact fun x => haux c x hc
  have hratio : ∀ a b : F16, a ≠ ⟨0, by decide⟩ →
      f16Mul (f16Mul c b) (f16Inv (f16Mul c a)) = f16Mul b (f16Inv a) := by
    intro a b ha
    rw [f16Inv_mul c a hc ha, f16Mul_comm c b, f16Mul_assoc, ← f16Mul_assoc c (f16Inv c),
        f16Mul_comm c (f16Inv c), f16Mul_inv_cancel c hc, f16One_mul]
  unfold projTag
  rw [hmul_ne w0, hmul_ne w1, hmul_ne w2, hmul_ne w3]
  by_cases h0 : w0 ≠ ⟨0, by decide⟩
  · have hb0 : (w0 != ⟨0, by decide⟩) = true := bne_iff_ne.mpr h0
    simp only [hb0, ↓reduceIte, hratio w0 w1 h0, hratio w0 w2 h0, hratio w0 w3 h0]
  · have hw0 : w0 = ⟨0, by decide⟩ := Classical.byContradiction h0
    subst hw0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : w1 ≠ ⟨0, by decide⟩
    · have hb1 : (w1 != ⟨0, by decide⟩) = true := bne_iff_ne.mpr h1
      simp only [hb1, ↓reduceIte, hratio w1 w2 h1, hratio w1 w3 h1]
    · have hw1 : w1 = ⟨0, by decide⟩ := Classical.byContradiction h1
      subst hw1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : w2 ≠ ⟨0, by decide⟩
      · have hb2 : (w2 != ⟨0, by decide⟩) = true := bne_iff_ne.mpr h2
        simp only [hb2, ↓reduceIte, hratio w2 w3 h2]
      · have hw2 : w2 = ⟨0, by decide⟩ := Classical.byContradiction h2
        subst hw2
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem projTag_eq_4369_iff (w0 w1 w2 w3 : F16) :
    projTag w0 w1 w2 w3 = 4369 ↔
      w0 = ⟨0, by decide⟩ ∧ w1 = ⟨0, by decide⟩ ∧ w2 = ⟨0, by decide⟩ ∧ w3 = ⟨0, by decide⟩ := by
  unfold projTag
  by_cases h0 : w0 = ⟨0, by decide⟩
  · subst h0; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : w1 = ⟨0, by decide⟩
    · subst h1; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : w2 = ⟨0, by decide⟩
      · subst h2; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : w3 = ⟨0, by decide⟩
        · subst h3; simp
        · have hb3 : (w3 != ⟨0, by decide⟩) = true := bne_iff_ne.mpr h3
          simp only [hb3, ↓reduceIte]
          constructor
          · intro h; omega
          · intro h; exact absurd h.2.2.2 h3
      · have hb2 : (w2 != ⟨0, by decide⟩) = true := bne_iff_ne.mpr h2
        simp only [hb2, ↓reduceIte]
        constructor
        · intro h; have := (f16Mul w3 (f16Inv w2)).isLt; omega
        · intro h; exact absurd h.2.2.1 h2
    · have hb1 : (w1 != ⟨0, by decide⟩) = true := bne_iff_ne.mpr h1
      simp only [hb1, ↓reduceIte]
      constructor
      · intro h; have := (f16Mul w2 (f16Inv w1)).isLt; have := (f16Mul w3 (f16Inv w1)).isLt; omega
      · intro h; exact absurd h.2.1 h1
  · have hb0 : (w0 != ⟨0, by decide⟩) = true := bne_iff_ne.mpr h0
    simp only [hb0, ↓reduceIte]
    constructor
    · intro h; have := (f16Mul w1 (f16Inv w0)).isLt; have := (f16Mul w2 (f16Inv w0)).isLt; have := (f16Mul w3 (f16Inv w0)).isLt; omega
    · intro h; exact absurd h.1 h0

def projColTag (g : Fin 30) (j : Fin 91) : Nat :=
  projTag (projCol g j ⟨0, by decide⟩) (projCol g j ⟨1, by decide⟩)
          (projCol g j ⟨2, by decide⟩) (projCol g j ⟨3, by decide⟩)

{fmt_2d_nat("sortedColNat", "Fin 30", "Fin 89", sorted_cols_mat)}
{fmt_2d_nat("sortedTagNat", "Fin 30", "Fin 89", sorted_tags_mat)}
{fmt_2d_nat("rankColNat", "Fin 30", "Fin 91", rank_cols_mat)}

@[inline] def sortedCol (g : Fin 30) (k : Fin 89) : Fin 91 :=
  ⟨(sortedColNat g k) % 91, Nat.mod_lt _ (by decide)⟩

@[inline] def rankCol (g : Fin 30) (j : Fin 91) : Fin 89 :=
  ⟨(rankColNat g j) % 89, Nat.mod_lt _ (by decide)⟩

/-- O(1)-lookup sorted certificate: compute `projColTag` ONLY ONCE per `(g, k)` via `sortedTagNat`! -/
theorem sortedTag_eq : ∀ (g : Fin 30) (k : Fin 89),
    projColTag g (sortedCol g k) = sortedTagNat g k := by decide

theorem sortedTag_strict : ∀ (g : Fin 30) (k : Fin 88),
    sortedTagNat g ⟨k.val, by omega⟩ < sortedTagNat g ⟨k.val + 1, by omega⟩ := by decide

theorem sortedCol_strict (g : Fin 30) (k : Fin 88) :
    projColTag g (sortedCol g ⟨k.val, by omega⟩) < projColTag g (sortedCol g ⟨k.val + 1, by omega⟩) := by
  rw [sortedTag_eq, sortedTag_eq]
  exact sortedTag_strict g k

theorem sortedCol_top_lt (g : Fin 30) :
    projColTag g (sortedCol g ⟨88, by decide⟩) < 4369 := by
  rw [sortedTag_eq]
  have h : ∀ g : Fin 30, sortedTagNat g ⟨88, by decide⟩ < 4369 := by decide
  exact h g

theorem sortedCol_rankCol : ∀ (g : Fin 30) (j : Fin 91),
    j.val ≠ 0 → j.val ≠ g.val + 1 → sortedCol g (rankCol g j) = j := by decide

theorem sortedCol_mono (g : Fin 30) : ∀ (k1 k2 : Fin 89), k1.val < k2.val →
    projColTag g (sortedCol g k1) < projColTag g (sortedCol g k2) := by
  intro k1 k2 hlt
  rcases k2 with ⟨v2, hv2⟩
  induction v2 with
  | zero => dsimp only at hlt; omega
  | succ m ih =>
    dsimp only at hlt
    by_cases h1 : k1.val = m
    · have hk1 : k1 = ⟨m, by omega⟩ := Fin.ext h1
      rw [hk1]
      exact sortedCol_strict g ⟨m, by omega⟩
    · have hlt' : k1.val < m := by omega
      have hstep := sortedCol_strict g ⟨m, by omega⟩
      exact Nat.lt_trans (ih (by omega) hlt') hstep

theorem projColTag_nonzero (g : Fin 30) (j : Fin 91) (hj0 : j.val ≠ 0) (hjg : j.val ≠ g.val + 1) :
    projColTag g j < 4369 := by
  rw [← sortedCol_rankCol g j hj0 hjg]
  by_cases hk : (rankCol g j).val = 88
  · have heq : rankCol g j = ⟨88, by decide⟩ := Fin.ext hk
    rw [heq]; exact sortedCol_top_lt g
  · have hlt : (rankCol g j).val < 88 := by have := (rankCol g j).isLt; omega
    exact Nat.lt_trans (sortedCol_mono g (rankCol g j) ⟨88, by decide⟩ hlt) (sortedCol_top_lt g)

theorem projColTag_inj (g : Fin 30) (j1 j2 : Fin 91)
    (h10 : j1.val ≠ 0) (h1g : j1.val ≠ g.val + 1)
    (h20 : j2.val ≠ 0) (h2g : j2.val ≠ g.val + 1)
    (htag : projColTag g j1 = projColTag g j2) : j1 = j2 := by
  rw [← sortedCol_rankCol g j1 h10 h1g, ← sortedCol_rankCol g j2 h20 h2g] at htag ⊢
  have hrk : rankCol g j1 = rankCol g j2 := by
    by_cases hlt : (rankCol g j1).val < (rankCol g j2).val
    · have := sortedCol_mono g _ _ hlt; omega
    · by_cases hgt : (rankCol g j2).val < (rankCol g j1).val
      · have := sortedCol_mono g _ _ hgt; omega
      · exact Fin.ext (by omega)
  rw [hrk]

/-- Applying `P_(g+1)` to a kernel vector `u` gives `sum_j projCol g j r * u j = 0` for all `r : Fin 4`. -/
theorem projCol_dot_zero (g : Fin 30) (u : Fin 91 → F16)
    (hker : ∀ b : Fin 6, m6Dot b u = ⟨0, by decide⟩) (r : Fin 4) :
    (List.finRange 91).foldl (fun acc j => f16Add acc (f16Mul (projCol g j r) (u j))) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  have hstep : ∀ j ∈ List.finRange 91,
      f16Mul (projCol g j r) (u j) =
      (List.finRange 6).foldl (fun acc b => f16Add acc (f16Mul (P30 g r b) (f16Mul (M6 b j) (u j)))) ⟨0, by decide⟩ := by
    intro j _
    unfold projCol
    rw [f16Mul_comm, ← foldl_f16Add_mul_left]
    apply foldl_f16Add_congr; intro b _
    rw [f16Mul_comm (u j) (f16Mul (P30 g r b) (M6 b j)), f16Mul_assoc (P30 g r b) (M6 b j) (u j)]
  rw [foldl_f16Add_congr _ _ _ hstep, foldl_f16Add_swap]
  apply foldl_f16Add_zero; intro b _
  rw [foldl_f16Add_mul_left]
  change f16Mul (P30 g r b) (m6Dot b u) = ⟨0, by decide⟩
  rw [hker b, f16Mul_zero]

/-! ### 5. Unconditional `d_pure >= 5` Proof for `[[91, 79, 5]]_4` -/

theorem kill_one_active (g : Fin 30) (u : Fin 91 → F16)
    (hker : ∀ b : Fin 6, m6Dot b u = ⟨0, by decide⟩)
    (j : Fin 91) (hj0 : j.val ≠ 0) (hjg : j.val ≠ g.val + 1) (huj : u j ≠ ⟨0, by decide⟩)
    (hsupp : ∀ i : Fin 91, u i ≠ ⟨0, by decide⟩ → i.val = 0 ∨ i.val = g.val + 1 ∨ i = j) : False := by
  have hall0 : ∀ r : Fin 4, projCol g j r = ⟨0, by decide⟩ := by
    intro r
    have hdot := projCol_dot_zero g u hker r
    rw [foldl_f16Add_filter _ (fun i => i == j) _ (fun i _ hne => by
      have hne' : i ≠ j := fun heq => by rw [heq] at hne; simp at hne
      by_cases hui : u i = ⟨0, by decide⟩
      · rw [hui, f16Mul_zero]
      · rcases hsupp i hui with h0 | hg | hij
        · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h0
          rw [hi0, projCol_zero, f16Zero_mul]
        · have hig : i = ⟨g.val + 1, by omega⟩ := Fin.ext hg
          rw [hig, projCol_gap, f16Zero_mul]
        · exact absurd hij hne')] at hdot
    have hfil : (List.finRange 91).filter (fun i => i == j) = [j] := by
      have hgen : ∀ (l : List (Fin 91)), l.Nodup → j ∈ l → l.filter (fun i => i == j) = [j] := by
        intro l hnd hmem
        induction l with
        | nil => cases hmem
        | cons a tl ih =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.filter_cons]
          by_cases ha : a = j
          · subst ha; simp only [beq_self_eq_true, ↓reduceIte]
            have htl : tl.filter (fun i => i == a) = [] := by
              have hnot : ∀ m : List (Fin 91), a ∉ m → m.filter (fun i => i == a) = [] := by
                intro m hm; induction m with
                | nil => rfl
                | cons b rest ihm =>
                  simp only [List.filter_cons]
                  have hba : b ≠ a := fun heq => hm (heq ▸ List.Mem.head _)
                  simp [beq_eq_false_iff_ne.mpr hba, ihm (fun h => hm (List.Mem.tail _ h))]
              exact hnot tl hnd'.1
            rw [htl]
          · simp only [beq_eq_false_iff_ne.mpr ha, Bool.false_eq_true, ↓reduceIte]
            have hmem' : j ∈ tl := by cases hmem with | head => exact absurd rfl ha | tail _ h => exact h
            exact ih hnd'.2 hmem'
      exact hgen _ (List.nodup_finRange 91) (List.mem_finRange j)
    rw [hfil, List.foldl_cons, List.foldl_nil, f16Zero_add] at hdot
    rcases (f16Mul_eq_zero _ _).mp hdot with h1 | h2
    · exact h1
    · exact absurd h2 huj
  have hlt := projColTag_nonzero g j hj0 hjg
  have h4369 : projColTag g j = 4369 :=
    (projTag_eq_4369_iff _ _ _ _).mpr ⟨hall0 ⟨0, by decide⟩, hall0 ⟨1, by decide⟩, hall0 ⟨2, by decide⟩, hall0 ⟨3, by decide⟩⟩
  omega

theorem kill_two_active (g : Fin 30) (u : Fin 91 → F16)
    (hker : ∀ b : Fin 6, m6Dot b u = ⟨0, by decide⟩)
    (j1 j2 : Fin 91) (hne : j1 ≠ j2)
    (h10 : j1.val ≠ 0) (h1g : j1.val ≠ g.val + 1) (hu1 : u j1 ≠ ⟨0, by decide⟩)
    (h20 : j2.val ≠ 0) (h2g : j2.val ≠ g.val + 1) (hu2 : u j2 ≠ ⟨0, by decide⟩)
    (hsupp : ∀ i : Fin 91, u i ≠ ⟨0, by decide⟩ → i.val = 0 ∨ i.val = g.val + 1 ∨ i = j1 ∨ i = j2) : False := by
  have hcol : ∀ r : Fin 4, f16Mul (u j1) (projCol g j1 r) = f16Mul (u j2) (projCol g j2 r) := by
    intro r
    have hdot := projCol_dot_zero g u hker r
    rw [foldl_f16Add_filter _ (fun i => (i == j1) || (i == j2)) _ (fun i _ hf => by
      have hne1 : i ≠ j1 := fun h => by subst h; simp at hf
      have hne2 : i ≠ j2 := fun h => by subst h; simp at hf
      by_cases hui : u i = ⟨0, by decide⟩
      · rw [hui, f16Mul_zero]
      · rcases hsupp i hui with h0 | hg | h1 | h2
        · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h0; rw [hi0, projCol_zero, f16Zero_mul]
        · have hig : i = ⟨g.val + 1, by omega⟩ := Fin.ext hg; rw [hig, projCol_gap, f16Zero_mul]
        · exact absurd h1 hne1
        · exact absurd h2 hne2)] at hdot
    have hfil : ∀ (l : List (Fin 91)), l.Nodup → j1 ∈ l → j2 ∈ l →
        l.filter (fun i => (i == j1) || (i == j2)) = [j1, j2] ∨
        l.filter (fun i => (i == j1) || (i == j2)) = [j2, j1] := by
      intro l hnd hm1 hm2
      induction l with
      | nil => cases hm1
      | cons a tl ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.filter_cons]
        have hrest_one : ∀ (x : Fin 91) (m : List (Fin 91)), m.Nodup → x ∈ m → ∀ y : Fin 91, y ∉ m →
            m.filter (fun i => (i == x) || (i == y)) = [x] ∧ m.filter (fun i => (i == y) || (i == x)) = [x] := by
          intro x m hmnd hxm y hym
          induction m with
          | nil => cases hxm
          | cons b rest ihm =>
            have hbnd := List.nodup_cons.mp hmnd
            have hby : b ≠ y := fun h => hym (h ▸ List.Mem.head _)
            have hym' : y ∉ rest := fun h => hym (List.Mem.tail _ h)
            simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hby, Bool.or_false, Bool.false_or]
            by_cases hbx : b = x
            · subst hbx; simp only [beq_self_eq_true, ↓reduceIte]
              have hnil : ∀ (k : List (Fin 91)), b ∉ k → y ∉ k →
                  k.filter (fun i => (i == b) || (i == y)) = [] ∧ k.filter (fun i => (i == y) || (i == b)) = [] := by
                intro k hkb hky
                induction k with
                | nil => exact ⟨rfl, rfl⟩
                | cons c rs ihk =>
                  have hcb : c ≠ b := fun h => hkb (h ▸ List.Mem.head _)
                  have hcy : c ≠ y := fun h => hky (h ▸ List.Mem.head _)
                  have hr := ihk (fun h => hkb (List.Mem.tail _ h)) (fun h => hky (List.Mem.tail _ h))
                  simp [beq_eq_false_iff_ne.mpr hcb, beq_eq_false_iff_ne.mpr hcy, hr.1, hr.2]
              have hr := hnil rest hbnd.1 hym'
              exact ⟨by rw [hr.1], by rw [hr.2]⟩
            · simp only [beq_eq_false_iff_ne.mpr hbx, Bool.false_eq_true, ↓reduceIte]
              have hxm' : x ∈ rest := by cases hxm with | head => exact absurd rfl hbx | tail _ h => exact h
              exact ihm hbnd.2 hxm' hym'
        by_cases ha1 : a = j1
        · subst ha1
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          have hm2' : j2 ∈ tl := by cases hm2 with | head => exact absurd rfl hne | tail _ h => exact h
          exact Or.inl (by rw [(hrest_one j2 tl hnd'.2 hm2' a hnd'.1).2])
        · by_cases ha2 : a = j2
          · subst ha2
            simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
            have hm1' : j1 ∈ tl := by cases hm1 with | head => exact absurd rfl hne.symm | tail _ h => exact h
            exact Or.inr (by rw [(hrest_one j1 tl hnd'.2 hm1' a hnd'.1).1])
          · simp only [beq_eq_false_iff_ne.mpr ha1, beq_eq_false_iff_ne.mpr ha2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            have hm1' : j1 ∈ tl := by cases hm1 with | head => exact absurd rfl ha1 | tail _ h => exact h
            have hm2' : j2 ∈ tl := by cases hm2 with | head => exact absurd rfl ha2 | tail _ h => exact h
            exact ih hnd'.2 hm1' hm2'
    have hsum0 : f16Add (f16Mul (u j1) (projCol g j1 r)) (f16Mul (u j2) (projCol g j2 r)) = ⟨0, by decide⟩ := by
      rcases hfil (List.finRange 91) (List.nodup_finRange 91) (List.mem_finRange j1) (List.mem_finRange j2) with hf | hf
      · rw [hf, List.foldl_cons, List.foldl_cons, List.foldl_nil, f16Zero_add] at hdot
        rw [f16Mul_comm (u j1), f16Mul_comm (u j2)]; exact hdot
      · rw [hf, List.foldl_cons, List.foldl_cons, List.foldl_nil, f16Zero_add] at hdot
        rw [f16Mul_comm (u j1), f16Mul_comm (u j2), f16Add_comm]; exact hdot
    have heq := congrArg (fun x => f16Add (f16Mul (u j2) (projCol g j2 r)) x) hsum0
    change f16Add (f16Mul (u j2) (projCol g j2 r)) (f16Add (f16Mul (u j1) (projCol g j1 r)) (f16Mul (u j2) (projCol g j2 r))) =
           f16Add (f16Mul (u j2) (projCol g j2 r)) ⟨0, by decide⟩ at heq
    rw [f16Add_comm (f16Mul (u j1) _), ← f16Add_assoc, f16Add_self, f16Zero_add, f16Add_zero] at heq
    exact heq
  have htag : projColTag g j1 = projColTag g j2 := by
    unfold projColTag
    rw [← projTag_scale (u j1) hu1,
        hcol ⟨0, by decide⟩, hcol ⟨1, by decide⟩, hcol ⟨2, by decide⟩, hcol ⟨3, by decide⟩,
        projTag_scale (u j2) hu2]
  exact hne (projColTag_inj g j1 j2 h10 h1g h20 h2g htag)

/-- Unconditional pure distance `>= 5` for `[[91, 79, 5]]_4`! -/
theorem parent_91_79_5_pure_d : parent_91_79_5.isPureDistanceGe 5 := by
  intro v hnz hcent
  let u : Fin 91 → F16 := fun j => f16Conj (enc16 (v.vx j) (v.vz j))
  have hker : ∀ b : Fin 6, m6Dot b u = ⟨0, by decide⟩ := m6Dot_eq_zero_of_cent v hcent
  have hunz_iff : ∀ j : Fin 91, (u j != ⟨0, by decide⟩) = !(v.isZeroAt j) := by
    intro j
    have haux : ∀ vx vz : F4, (f16Conj (enc16 vx vz) != ⟨0, by decide⟩) = !((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩)) := by decide
    exact haux (v.vx j) (v.vz j)
  let supp := (List.finRange 91).filter (fun j => u j != ⟨0, by decide⟩)
  have hwt : q4Weight v = supp.length := by
    unfold q4Weight
    have hfeq : (fun j : Fin 91 => !v.isZeroAt j) = (fun j => u j != ⟨0, by decide⟩) := funext (fun j => (hunz_iff j).symm)
    rw [hfeq]
  have hmem_supp : ∀ j : Fin 91, j ∈ supp ↔ u j ≠ ⟨0, by decide⟩ := by
    intro j
    simp only [supp, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
  have hsort : supp.Pairwise (fun a b => a.val < b.val) := by
    have hfr : (List.finRange 91).Pairwise (fun a b => a.val < b.val) := by decide
    exact hfr.filter _
  have hsh_supp : ∀ (s : Nat) (j : Fin 91),
      shiftPow s u j ≠ ⟨0, by decide⟩ →
      ∃ x ∈ supp, j.val = (x.val + s) % 91 := by
    intro s j hj
    rw [shiftPow_ne_zero_iff] at hj
    refine ⟨⟨(j.val + 91 - s % 91) % 91, Nat.mod_lt _ (by decide)⟩, (hmem_supp _).mpr hj, ?_⟩
    have hjlt := j.isLt
    dsimp only; omega
  have hsh_nz : ∀ (s : Nat) (x : Fin 91), x ∈ supp →
      shiftPow s u ⟨(x.val + s) % 91, Nat.mod_lt _ (by decide)⟩ ≠ ⟨0, by decide⟩ := by
    intro s x hx
    rw [shiftPow_ne_zero_iff]
    have hxlt := x.isLt
    have heq : (⟨((x.val + s) % 91 + 91 - s % 91) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = x :=
      Fin.ext (by dsimp; omega)
    rw [heq]; exact (hmem_supp x).mp hx
  rw [hwt]
  exact Classical.byContradiction (fun hlt5 => by
    have hle4 : supp.length ≤ 4 := by omega
    cases hsupp_eq : supp with
    | nil =>
      rcases hnz with ⟨j, hj⟩
      have huj : u j ≠ ⟨0, by decide⟩ := by
        intro h0
        have he := (enc16_eq_zero _ _).mp ((f16Conj_eq_zero _).mp h0)
        rcases hj with h1 | h2
        · exact h1 he.1
        · exact h2 he.2
      have hmem := (hmem_supp j).mpr huj
      rw [hsupp_eq] at hmem; cases hmem
    | cons a rest1 =>
      cases rest1 with
      | nil =>
        let s := 91 - a.val
        let u' := shiftPow s u
        have hker' := shiftPow_ker s u hker
        have hu0 : u' ⟨0, by decide⟩ ≠ ⟨0, by decide⟩ := by
          have ha : a ∈ supp := by rw [hsupp_eq]; exact List.Mem.head _
          have h := hsh_nz s a ha
          have h0 : (a.val + s) % 91 = 0 := by have := a.isLt; omega
          have heq : (⟨(a.val + s) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = ⟨0, by decide⟩ := Fin.ext h0
          rw [heq] at h; exact h
        have hdot0 := hker' ⟨0, by decide⟩
        unfold m6Dot at hdot0
        rw [foldl_f16Add_filter _ (fun i : Fin 91 => i == (⟨0, by decide⟩ : Fin 91)) _ (fun i _ hne => by
          have hne0 : i.val ≠ 0 := fun h => by
            have : i = ⟨0, by decide⟩ := Fin.ext h; rw [this] at hne; simp at hne
          by_cases hui : shiftPow s u i = ⟨0, by decide⟩
          · rw [hui, f16Mul_zero]
          · rcases hsh_supp s i hui with ⟨x, hx, hix⟩
            rw [hsupp_eq] at hx
            have hxa : x = a := by cases hx with | head => rfl | tail _ h => cases h
            have halt := a.isLt
            rw [hxa] at hix
            have : i.val = 0 := by omega
            exact absurd this hne0)] at hdot0
        have hfil0 : (List.finRange 91).filter (fun i : Fin 91 => i == (⟨0, by decide⟩ : Fin 91)) = [⟨0, by decide⟩] := by decide
        rw [hfil0, List.foldl_cons, List.foldl_nil, f16Zero_add, m6_col0_row0, f16One_mul] at hdot0
        exact hu0 hdot0
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          rw [hsupp_eq] at hsort
          have hab : a.val < b.val := (List.pairwise_cons.mp hsort).1 b (List.Mem.head _)
          have hblt := b.isLt
          let s := 91 - a.val
          let u' := shiftPow s u
          let j : Fin 91 := ⟨b.val - a.val, by omega⟩
          let g : Fin 30 := if j.val == 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
          have hjg : j.val ≠ g.val + 1 := by
            dsimp only [g]; cases h1 : (j.val == 1)
            · simp only [Bool.false_eq_true, ↓reduceIte]; have := beq_eq_false_iff_ne.mp h1; omega
            · simp only [↓reduceIte]; have := beq_iff_eq.mp h1; omega
          have hj_eq : (b.val + s) % 91 = j.val := by dsimp only [s, j]; omega
          have huj : u' j ≠ ⟨0, by decide⟩ := by
            have hb : b ∈ supp := by rw [hsupp_eq]; exact List.Mem.tail _ (List.Mem.head _)
            have h := hsh_nz s b hb
            have heq : (⟨(b.val + s) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = j := Fin.ext hj_eq
            rw [heq] at h; exact h
          exact kill_one_active g u' (shiftPow_ker s u hker) j (by dsimp [j]; omega) hjg huj (fun i hi => by
            rcases hsh_supp s i hi with ⟨x, hx, hix⟩
            rw [hsupp_eq] at hx
            cases hx with
            | head => left; dsimp [s] at hix; omega
            | tail _ hx2 =>
              cases hx2 with
              | head => right; right; exact Fin.ext (by rw [hix, hj_eq])
              | tail _ h => cases h)
        | cons c rest3 =>
          cases rest3 with
          | nil =>
            rw [hsupp_eq] at hsort
            have h1 := List.pairwise_cons.mp hsort
            have h2 := List.pairwise_cons.mp h1.2
            have hab : a.val < b.val := h1.1 b (List.Mem.head _)
            have hbc : b.val < c.val := h2.1 c (List.Mem.head _)
            have hclt := c.isLt
            have hmod_lt : ∀ x y : Nat, x < 91 → y < 91 →
                (x + (91 - y)) % 91 = if y ≤ x then x - y else x + 91 - y := by
              intro x y hx hy
              by_cases h : y ≤ x
              · simp only [h, ↓reduceIte]; omega
              · simp only [h, ↓reduceIte]; omega
            have hrun3 : ∀ (x0 x1 x2 : Fin 91) (gap pos2 : Nat),
                x0 ∈ supp → x1 ∈ supp → x2 ∈ supp →
                (∀ x ∈ supp, x = x0 ∨ x = x1 ∨ x = x2) →
                (x1.val + (91 - x0.val)) % 91 = gap →
                (x2.val + (91 - x0.val)) % 91 = pos2 →
                1 ≤ gap → gap ≤ 30 → pos2 < 91 → pos2 ≠ 0 → pos2 ≠ gap → False := by
              intro x0 x1 x2 gap pos2 _ _ hx2 hall hgap hpos2 hg1 hg30 hp2lt hp0 hpg
              let s := 91 - x0.val
              let u' := shiftPow s u
              let g : Fin 30 := ⟨gap - 1, by omega⟩
              let j2 : Fin 91 := ⟨pos2, hp2lt⟩
              have huj2 : u' j2 ≠ ⟨0, by decide⟩ := by
                have h := hsh_nz s x2 hx2
                have heq : (⟨(x2.val + s) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = j2 := Fin.ext hpos2
                rw [heq] at h; exact h
              exact kill_one_active g u' (shiftPow_ker s u hker) j2 hp0 (by dsimp [g, j2]; omega) huj2 (fun i hi => by
                rcases hsh_supp s i hi with ⟨x, hx, hix⟩
                have hx0 := x0.isLt
                rcases hall x hx with rfl | rfl | rfl
                · left; dsimp [s] at hix; omega
                · right; left; dsimp [s, g] at hix ⊢; rw [hgap] at hix; omega
                · right; right; exact Fin.ext (by dsimp [j2]; rw [hix, hpos2]))
            have ha : a ∈ supp := by rw [hsupp_eq]; simp
            have hb : b ∈ supp := by rw [hsupp_eq]; simp
            have hc : c ∈ supp := by rw [hsupp_eq]; simp
            have hall_abc : ∀ x ∈ supp, x = a ∨ x = b ∨ x = c := by rw [hsupp_eq]; intro x hx; simp at hx; exact hx
            have halt := a.isLt; have hblt := b.isLt
            by_cases hg0 : b.val - a.val ≤ 30
            · exact hrun3 a b c (b.val - a.val) (c.val - a.val) ha hb hc hall_abc
                (by rw [hmod_lt _ _ hblt halt]; exact ite_eq_left (by omega))
                (by rw [hmod_lt _ _ hclt halt]; exact ite_eq_left (by omega))
                (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hg1 : c.val - b.val ≤ 30
              · exact hrun3 b c a (c.val - b.val) (a.val + 91 - b.val) hb hc ha
                  (fun x hx => by rcases hall_abc x hx with h | h | h <;> simp [h])
                  (by rw [hmod_lt _ _ hclt hblt]; exact ite_eq_left (by omega))
                  (by rw [hmod_lt _ _ halt hblt]; exact ite_eq_right (fun h => by omega))
                  (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact hrun3 c a b (a.val + 91 - c.val) (b.val + 91 - c.val) hc ha hb
                  (fun x hx => by rcases hall_abc x hx with h | h | h <;> simp [h])
                  (by rw [hmod_lt _ _ halt hclt]; exact ite_eq_right (fun h => by omega))
                  (by rw [hmod_lt _ _ hblt hclt]; exact ite_eq_right (fun h => by omega))
                  (by omega) (by omega) (by omega) (by omega) (by omega)
          | cons d rest4 =>
            cases rest4 with
            | nil =>
              rw [hsupp_eq] at hsort
              have h1 := List.pairwise_cons.mp hsort
              have h2 := List.pairwise_cons.mp h1.2
              have h3 := List.pairwise_cons.mp h2.2
              have hab : a.val < b.val := h1.1 b (List.Mem.head _)
              have hbc : b.val < c.val := h2.1 c (List.Mem.head _)
              have hcd : c.val < d.val := h3.1 d (List.Mem.head _)
              have halt := a.isLt; have hblt := b.isLt; have hclt := c.isLt; have hdlt := d.isLt
              have hmod_lt : ∀ x y : Nat, x < 91 → y < 91 →
                  (x + (91 - y)) % 91 = if y ≤ x then x - y else x + 91 - y := by
                intro x y hx hy
                by_cases h : y ≤ x
                · simp only [h, ↓reduceIte]; omega
                · simp only [h, ↓reduceIte]; omega
              have hrun4 : ∀ (x0 x1 x2 x3 : Fin 91) (gap p2 p3 : Nat),
                  x0 ∈ supp → x1 ∈ supp → x2 ∈ supp → x3 ∈ supp →
                  (∀ x ∈ supp, x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3) →
                  (x1.val + (91 - x0.val)) % 91 = gap →
                  (x2.val + (91 - x0.val)) % 91 = p2 →
                  (x3.val + (91 - x0.val)) % 91 = p3 →
                  1 ≤ gap → gap ≤ 30 → p2 < 91 → p3 < 91 →
                  p2 ≠ p3 → p2 ≠ 0 → p2 ≠ gap → p3 ≠ 0 → p3 ≠ gap → False := by
                intro x0 x1 x2 x3 gap p2 p3 _ _ hx2 hx3 hall hgap hp2 hp3 hg1 hg30 hp2lt hp3lt hne23 hp20 hp2g hp30 hp3g
                let s := 91 - x0.val
                let u' := shiftPow s u
                let g : Fin 30 := ⟨gap - 1, by omega⟩
                let j2 : Fin 91 := ⟨p2, hp2lt⟩
                let j3 : Fin 91 := ⟨p3, hp3lt⟩
                have huj2 : u' j2 ≠ ⟨0, by decide⟩ := by
                  have h := hsh_nz s x2 hx2
                  have heq : (⟨(x2.val + s) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = j2 := Fin.ext hp2
                  rw [heq] at h; exact h
                have huj3 : u' j3 ≠ ⟨0, by decide⟩ := by
                  have h := hsh_nz s x3 hx3
                  have heq : (⟨(x3.val + s) % 91, Nat.mod_lt _ (by decide)⟩ : Fin 91) = j3 := Fin.ext hp3
                  rw [heq] at h; exact h
                exact kill_two_active g u' (shiftPow_ker s u hker) j2 j3
                  (fun h => hne23 (congrArg Fin.val h))
                  hp20 (by dsimp [g, j2]; omega) huj2
                  hp30 (by dsimp [g, j3]; omega) huj3
                  (fun i hi => by
                    rcases hsh_supp s i hi with ⟨x, hx, hix⟩
                    have hx0 := x0.isLt
                    rcases hall x hx with rfl | rfl | rfl | rfl
                    · left; dsimp [s] at hix; omega
                    · right; left; dsimp [s, g] at hix ⊢; rw [hgap] at hix; omega
                    · right; right; left; exact Fin.ext (by dsimp [j2]; rw [hix, hp2])
                    · right; right; right; exact Fin.ext (by dsimp [j3]; rw [hix, hp3]))
              have ha : a ∈ supp := by rw [hsupp_eq]; simp
              have hb : b ∈ supp := by rw [hsupp_eq]; simp
              have hc : c ∈ supp := by rw [hsupp_eq]; simp
              have hd : d ∈ supp := by rw [hsupp_eq]; simp
              have hall4 : ∀ x ∈ supp, x = a ∨ x = b ∨ x = c ∨ x = d := by rw [hsupp_eq]; intro x hx; simp at hx; exact hx
              by_cases hg0 : b.val - a.val ≤ 30
              · exact hrun4 a b c d (b.val - a.val) (c.val - a.val) (d.val - a.val) ha hb hc hd hall4
                  (by rw [hmod_lt _ _ hblt halt]; exact ite_eq_left (by omega))
                  (by rw [hmod_lt _ _ hclt halt]; exact ite_eq_left (by omega))
                  (by rw [hmod_lt _ _ hdlt halt]; exact ite_eq_left (by omega))
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              · by_cases hg1 : c.val - b.val ≤ 30
                · exact hrun4 b c d a (c.val - b.val) (d.val - b.val) (a.val + 91 - b.val) hb hc hd ha
                    (fun x hx => by rcases hall4 x hx with h | h | h | h <;> simp [h])
                    (by rw [hmod_lt _ _ hclt hblt]; exact ite_eq_left (by omega))
                    (by rw [hmod_lt _ _ hdlt hblt]; exact ite_eq_left (by omega))
                    (by rw [hmod_lt _ _ halt hblt]; exact ite_eq_right (fun h => by omega))
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hg2 : d.val - c.val ≤ 30
                  · exact hrun4 c d a b (d.val - c.val) (a.val + 91 - c.val) (b.val + 91 - c.val) hc hd ha hb
                      (fun x hx => by rcases hall4 x hx with h | h | h | h <;> simp [h])
                      (by rw [hmod_lt _ _ hdlt hclt]; exact ite_eq_left (by omega))
                      (by rw [hmod_lt _ _ halt hclt]; exact ite_eq_right (fun h => by omega))
                      (by rw [hmod_lt _ _ hblt hclt]; exact ite_eq_right (fun h => by omega))
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  · exact hrun4 d a b c (a.val + 91 - d.val) (b.val + 91 - d.val) (c.val + 91 - d.val) hd ha hb hc
                      (fun x hx => by rcases hall4 x hx with h | h | h | h <;> simp [h])
                      (by rw [hmod_lt _ _ halt hdlt]; exact ite_eq_right (fun h => by omega))
                      (by rw [hmod_lt _ _ hblt hdlt]; exact ite_eq_right (fun h => by omega))
                      (by rw [hmod_lt _ _ hclt hdlt]; exact ite_eq_right (fun h => by omega))
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            | cons e rest5 =>
              rw [hsupp_eq] at hle4; simp at hle4)

end QECCProof.P91
"""
    (LEAN_DIR / "CodeQ4_Parent91.lean").write_text(parent_lean, encoding="utf-8")
    print("Wrote CodeQ4_Parent91.lean (fast match tables + sorted projective-ray cert)!")

    # Emit ALL 29 punctured children from [[91, 79, 5]]_4 into CodeQ4_Records_P91.lean
    manifest = json.loads((ROOT / "results" / "conformal_q4_manifest.json").read_text(encoding="utf-8"))
    entries = [e for e in manifest["q4_direct_codes"] if e["parent"] == "[[91, 79, 5]]_4"]
    assert len(entries) == 29

    lines = [
        "/-",
        "  QECCProof/CodeQ4_Records_P91.lean",
        "  All 29 pure d = 5 quaternary codes punctured from [[91, 79, 5]]_4.",
        "  Every code is 100% UNCONDITIONALLY pure-kernel certified in Lean 4 with",
        "  commuting, full F_2-rank, and pure distance >= 5.",
        "  ZERO sorry, ZERO native_decide, ZERO Mathlib.",
        "-/",
        "import QECCProof.CodeQ4_Parent91",
        "",
        "namespace QECCProof.P91.Records",
        "",
        "open QECCProof.Q4",
        "open QECCProof.Q4.Fast",
        "open QECCProof.Q4.FastWide",
        "open QECCProof.P91",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 8000000",
        "",
        "@[inline] def unpackSupp91 (packed : Nat) (j : Nat) : Fin 91 :=",
        "  ⟨((packed >>> (7 * j)) % 128) % 91, Nat.mod_lt _ (by decide)⟩",
        "",
        "@[inline] def unpackF4_91 (packed : Nat) (j : Nat) : F4 :=",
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
        assert r2 == 24
        rec = json.loads((Q4_DIR / f"qecc_q4_n{m}_k{kc}_d{d}_pure.json").read_text(encoding="utf-8"))
        supp = rec["support"]
        mu = rec["mu_on_support"]
        cHx = np.array(rec["Hx"], dtype=np.int32)
        cHz = np.array(rec["Hz"], dtype=np.int32)
        for i in range(r2):
            for idx, j in enumerate(supp):
                assert MUL4[mu[idx]][int(Hx[i, j])] == int(cHx[i, idx])
                assert MUL4[mu[idx]][int(Hz[i, j])] == int(cHz[i, idx])
        cx0, cx1, cz0, cz1 = mat_to_bits(cHx, cHz)
        cpivs, chrm, cicm = compute_rank_cert(cHx, cHz)
        supp_packed = pack_nat_array(supp, 7)
        mu_packed = pack_nat_array(mu, 2)
        cpiv_packed = pack_nat_array(cpivs, 9)
        cname = f"code_{m}_{kc}_{d}"
        lines.append(f"/-! ### [[{m}, {kc}, {d}]]_4 (from [[91, 79, 5]]_4) -/")
        lines.append(f"def {cname}_supp (j : Fin {m}) : Fin 91 := unpackSupp91 {supp_packed} j.val")
        lines.append(f"def {cname}_mu (j : Fin {m}) : F4 := unpackF4_91 {mu_packed} j.val")
        lines.append(fmt_match_fn(f"{cname}_x0", f"Fin {r2}", cx0))
        lines.append(fmt_match_fn(f"{cname}_x1", f"Fin {r2}", cx1))
        lines.append(fmt_match_fn(f"{cname}_z0", f"Fin {r2}", cz0))
        lines.append(fmt_match_fn(f"{cname}_z1", f"Fin {r2}", cz1))
        lines.append(f"def {cname} : Q4StabCode {m} {r2} := mkBitSlicedCode {m} {r2} {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1")
        lines.append(f"def {cname}_pivCols (k : Fin {r2}) : Fin {m} × Fin 4 := unpackPivCol {m} (by decide) {cpiv_packed} k.val")
        lines.append(fmt_match_fn(f"{cname}_hRowMask", f"Fin {r2}", chrm))
        lines.append(fmt_match_fn(f"{cname}_invColMask", f"Fin {r2}", cicm))
        lines.append(f"theorem {cname}_eq_puncture : {cname} = parent_91_79_5.conformalPuncture {cname}_supp {cname}_mu :=")
        lines.append(f"  eq_conformalPuncture_of_check parent_91_79_5 {cname}_supp {cname}_mu {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1 (by decide)")
        lines.append(f"theorem {cname}_commuting : {cname}.commuting :=")
        lines.append(f"  commuting_of_fastCommCheck128 (by decide) {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1 (by decide)")
        lines.append(f"theorem {cname}_fullRank : {cname}.fullRank :=")
        lines.append(f"  fullRank_of_fastRankCheck (by decide) {cname} {cname}_pivCols {cname}_hRowMask {cname}_invColMask (by decide)")
        lines.append(f"theorem {cname}_pure_d : {cname}.isPureDistanceGe {d} := by")
        lines.append(f"  rw [{cname}_eq_puncture]")
        lines.append(f"  exact parent_91_79_5.conformal_puncture_pure_distance {cname}_supp {cname}_mu")
        lines.append(f"    (inj_of_check {cname}_supp (by decide)) (muNz_of_check {cname}_mu (by decide)) parent_91_79_5_pure_d")
        lines.append("")

    lines.append("end QECCProof.P91.Records")
    (LEAN_DIR / "CodeQ4_Records_P91.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote CodeQ4_Records_P91.lean ({len(entries)} codes, {4 * len(entries)} theorems)!")


if __name__ == "__main__":
    main()
