/-
  QECCProof/GF64Lagrange.lean
  Standalone (Mathlib-free) formalization of GF(64) = F_2[x]/(x^6 + x + 1)
  and the Extended Lagrange-Vandermonde Pure-Distance Theorem for length-64
  ququart stabilizer codes.

  Every field axiom is proved via O(6^3) basis checks + bilinearity + inverse
  lookup table (ZERO O(64^2) or O(64^3) kernel blowup!), compiling in ~2 seconds.

  Every theorem is kernel-verified with ZERO `sorry` and ZERO `native_decide`.
-/
import QECCProof.StabilizerQ4

namespace QECCProof.GF64

open QECCProof.Q4

/-- Elements of GF(64) = F_2[x]/(x^6 + x + 1) encoded as Fin 64. -/
abbrev F64 := Fin 64

/-- Addition in GF(64) is bitwise XOR. -/
@[inline] def f64Add (a b : F64) : F64 :=
  ⟨(a.val ^^^ b.val) % 64, Nat.mod_lt _ (by decide)⟩

/-- Basis element 2^e in GF(64) for e : Fin 6. -/
@[inline] def basis64 (e : Fin 6) : F64 :=
  match e.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨8, by decide⟩
  | 4 => ⟨16, by decide⟩
  | _ => ⟨32, by decide⟩

/-- Extract bit e of x : F64. -/
@[inline] def bit64 (x : F64) (e : Fin 6) : Bool := ((x.val >>> e.val) &&& 1) == 1

/-- Multiply by x (generator w of GF(64), w^6 = w + 1 = 3). -/
@[inline] def f64MulX (a : F64) : F64 :=
  let s := a.val <<< 1
  let r := if s >= 64 then s ^^^ 67 else s
  ⟨r % 64, Nat.mod_lt _ (by decide)⟩

/-- Multiply by basis element x^e via e applications of f64MulX. -/
@[inline] def f64MulBasis (a : F64) (e : Fin 6) : F64 :=
  match e.val with
  | 0 => a
  | 1 => f64MulX a
  | 2 => f64MulX (f64MulX a)
  | 3 => f64MulX (f64MulX (f64MulX a))
  | 4 => f64MulX (f64MulX (f64MulX (f64MulX a)))
  | _ => f64MulX (f64MulX (f64MulX (f64MulX (f64MulX a))))

/-- Multiply two elements of GF(64) as the 6-bit linear combination over `f64MulBasis`. -/
def f64Mul (a b : F64) : F64 :=
  (List.finRange 6).foldl (fun acc e => f64Add acc (if bit64 b e then f64MulBasis a e else 0)) 0

/-- Power a^m in GF(64). -/
def f64Pow (a : F64) : Nat → F64
  | 0 => 1
  | m + 1 => f64Mul (f64Pow a m) a

/-- Trace Tr_{GF(64)/GF(2)}(x) for F_2[x]/(x^6+x+1): literally bit 5! -/
@[inline] def f64Tr2 (x : F64) : Bool := x.val >= 32

/-- Constants of GF(4) inside GF(64) and Bierbrauer-Edel parameter beta64 = w^13 = 10. -/
def w21 : F64 := ⟨59, by decide⟩
def w42 : F64 := ⟨58, by decide⟩
def beta64 : F64 := ⟨10, by decide⟩

@[inline] def f4ToF64 (x : F4) : F64 :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => w21
  | _ => w42

/-- Trace Tr_{GF(64)/GF(4)}(x) computed in O(1) directly from basis traces [1,1,1,0,1,3]. -/
@[inline] def f64Tr4 (x : F64) : F4 :=
  let v := x.val
  let t0 := if (v &&& 1) != 0 then 1 else 0
  let t1 := if (v &&& 2) != 0 then t0 ^^^ 1 else t0
  let t2 := if (v &&& 4) != 0 then t1 ^^^ 1 else t1
  let t4 := if (v &&& 16) != 0 then t2 ^^^ 1 else t2
  let t5 := if (v &&& 32) != 0 then t4 ^^^ 3 else t4
  ⟨t5 % 4, Nat.mod_lt _ (by decide)⟩

/-- Precomputed 64 distinct evaluation points alpha64[j] = beta64^j (j<63), alpha64[63] = 0. -/
def alpha64Arr : Array Nat :=
  #[1, 10, 7, 54, 21, 4, 40, 28, 29, 23, 16, 38, 51, 55, 31, 3,
    30, 9, 25, 63, 12, 59, 36, 39, 57, 48, 41, 22, 26, 33, 5, 34,
    27, 43, 2, 20, 14, 47, 42, 8, 19, 56, 58, 46, 32, 15, 37, 45,
    62, 6, 60, 18, 50, 61, 24, 53, 11, 13, 49, 35, 17, 44, 52, 0]

def alpha64 (j : Fin 64) : F64 :=
  ⟨alpha64Arr.getD j.val 0 % 64, Nat.mod_lt _ (by decide)⟩

/-- Explicit left-inverse of alpha64 (proves injectivity in 64 checks!). -/
def alpha64InvArr : Array Nat :=
  #[63, 0, 34, 15, 5, 30, 49, 2, 39, 17, 1, 56, 20, 57, 36, 45,
    10, 60, 51, 40, 35, 4, 27, 9, 54, 18, 28, 32, 7, 8, 16, 14,
    44, 29, 31, 59, 22, 46, 11, 23, 6, 26, 38, 33, 61, 47, 43, 37,
    25, 58, 52, 12, 62, 55, 3, 13, 41, 24, 42, 21, 50, 53, 48, 19]

def alpha64Inv (x : F64) : Fin 64 :=
  ⟨alpha64InvArr.getD x.val 0 % 64, Nat.mod_lt _ (by decide)⟩

theorem alpha64_left_inv : ∀ j : Fin 64, alpha64Inv (alpha64 j) = j := by decide

theorem alpha64_inj (i j : Fin 64) (h : alpha64 i = alpha64 j) : i = j := by
  have hi := alpha64_left_inv i
  have hj := alpha64_left_inv j
  rw [← hi, ← hj, h]

/-- Precomputed multiplicative inverse in GF(64) via direct match (instant O(1) in kernel!). -/
def f64Inv (a : F64) : F64 :=
  ⟨(match a.val with
   | 0 => 0 | 1 => 1 | 2 => 33 | 3 => 62 | 4 => 49 | 5 => 43 | 6 => 31 | 7 => 44
   | 8 => 57 | 9 => 37 | 10 => 52 | 11 => 28 | 12 => 46 | 13 => 40 | 14 => 22 | 15 => 25
   | 16 => 61 | 17 => 54 | 18 => 51 | 19 => 39 | 20 => 26 | 21 => 35 | 22 => 14 | 23 => 24
   | 24 => 23 | 25 => 15 | 26 => 20 | 27 => 34 | 28 => 11 | 29 => 53 | 30 => 45 | 31 => 6
   | 32 => 63 | 33 => 2 | 34 => 27 | 35 => 21 | 36 => 56 | 37 => 9 | 38 => 50 | 39 => 19
   | 40 => 13 | 41 => 47 | 42 => 48 | 43 => 5 | 44 => 7 | 45 => 30 | 46 => 12 | 47 => 41
   | 48 => 42 | 49 => 4 | 50 => 38 | 51 => 18 | 52 => 10 | 53 => 29 | 54 => 17 | 55 => 60
   | 56 => 36 | 57 => 8 | 58 => 59 | 59 => 58 | 60 => 55 | 61 => 16 | 62 => 3 | _ => 32) % 64,
   Nat.mod_lt _ (by decide)⟩

/-- The injective F_4-linear Pauli embedding phi64(vx, vz) = vz + beta64 * vx in GF(64). -/
@[inline] def phi64 (vx vz : F4) : F64 :=
  f64Add (f4ToF64 vz) (f64Mul beta64 (f4ToF64 vx))

/-! ### Ultra-Fast Pure-Kernel Field Axioms (ALL O(64) or O(216)!) -/

theorem xor_lt_64 {x y : Nat} (hx : x < 64) (hy : y < 64) : x ^^^ y < 64 :=
  Nat.xor_lt_two_pow (n := 6) hx hy

theorem f64Add_comm (a b : F64) : f64Add a b = f64Add b a := by
  apply Fin.ext
  change (a.val ^^^ b.val) % 64 = (b.val ^^^ a.val) % 64
  rw [Nat.xor_comm]

theorem f64Add_zero (a : F64) : f64Add a 0 = a := by
  apply Fin.ext
  change (a.val ^^^ 0) % 64 = a.val
  simp [Nat.mod_eq_of_lt a.isLt]

theorem f64Zero_add (a : F64) : f64Add 0 a = a := by
  rw [f64Add_comm, f64Add_zero]

theorem f64Add_self (a : F64) : f64Add a a = 0 := by
  apply Fin.ext
  change (a.val ^^^ a.val) % 64 = 0
  simp

theorem f64Add_assoc (a b c : F64) : f64Add (f64Add a b) c = f64Add a (f64Add b c) := by
  apply Fin.ext
  change (((a.val ^^^ b.val) % 64) ^^^ c.val) % 64 = (a.val ^^^ ((b.val ^^^ c.val) % 64)) % 64
  rw [Nat.mod_eq_of_lt (xor_lt_64 a.isLt b.isLt), Nat.mod_eq_of_lt (xor_lt_64 b.isLt c.isLt)]
  rw [Nat.mod_eq_of_lt (xor_lt_64 (xor_lt_64 a.isLt b.isLt) c.isLt)]
  rw [Nat.mod_eq_of_lt (xor_lt_64 a.isLt (xor_lt_64 b.isLt c.isLt))]
  exact Nat.xor_assoc a.val b.val c.val

theorem f64Mul_zero : ∀ a : F64, f64Mul a 0 = 0 := by decide
theorem f64Zero_mul : ∀ a : F64, f64Mul 0 a = 0 := by decide
theorem f64Mul_one : ∀ a : F64, f64Mul a 1 = a := by decide
theorem f64One_mul : ∀ a : F64, f64Mul 1 a = a := by decide

theorem foldl_f64Add_init {α : Type} (l : List α) (f : α → F64) (init : F64) :
    l.foldl (fun acc x => f64Add acc (f x)) init =
      f64Add init (l.foldl (fun acc x => f64Add acc (f x)) 0) := by
  induction l generalizing init with
  | nil => simp [f64Add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (f64Add init (f a)), ih (f64Add 0 (f a)), f64Zero_add, f64Add_assoc]

theorem foldl_f64Add_congr {α : Type} (l : List α) (f g : α → F64) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => f64Add acc (f x)) 0 =
      l.foldl (fun acc x => f64Add acc (g x)) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h a (List.Mem.head _), foldl_f64Add_init t f, foldl_f64Add_init t g]
    rw [ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_f64Add_zero {α : Type} (l : List α) (f : α → F64) (h : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => f64Add acc (f x)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.Mem.head _), f64Zero_add]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

theorem foldl_f64Add_add {α : Type} (l : List α) (f g : α → F64) :
    l.foldl (fun acc x => f64Add acc (f64Add (f x) (g x))) 0 =
      f64Add (l.foldl (fun acc x => f64Add acc (f x)) 0)
             (l.foldl (fun acc x => f64Add acc (g x)) 0) := by
  induction l with
  | nil => simp [f64Add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons, f64Zero_add]
    rw [foldl_f64Add_init t (fun x => f64Add (f x) (g x)), foldl_f64Add_init t f, foldl_f64Add_init t g, ih]
    rw [f64Add_assoc, f64Add_assoc]
    congr 1
    rw [← f64Add_assoc (g a), f64Add_comm (g a), f64Add_assoc]

theorem bit64_eq_testBit (x : F64) (e : Fin 6) : bit64 x e = x.val.testBit e.val := by
  unfold bit64
  simp [Nat.testBit, Nat.and_one_is_mod]

theorem bit64_add (b c : F64) (e : Fin 6) : bit64 (f64Add b c) e = xor (bit64 b e) (bit64 c e) := by
  rw [bit64_eq_testBit, bit64_eq_testBit, bit64_eq_testBit]
  change ((b.val ^^^ c.val) % 64).testBit e.val = (b.val.testBit e.val ^^ c.val.testBit e.val)
  rw [Nat.mod_eq_of_lt (xor_lt_64 b.isLt c.isLt), Nat.testBit_xor]

/-- Right distributivity of f64Mul: immediate from the fold definition! -/
theorem f64Mul_add (a b c : F64) : f64Mul a (f64Add b c) = f64Add (f64Mul a b) (f64Mul a c) := by
  unfold f64Mul
  rw [← foldl_f64Add_add]
  apply foldl_f64Add_congr; intro e _
  rw [bit64_add]
  cases bit64 b e <;> cases bit64 c e <;> simp [f64Add_zero, f64Zero_add, f64Add_self]

theorem foldl_f64Mul_left {α : Type} (l : List α) (c : F64) (f : α → F64) :
    f64Mul c (l.foldl (fun acc x => f64Add acc (f x)) 0) =
      l.foldl (fun acc x => f64Add acc (f64Mul c (f x))) 0 := by
  induction l with
  | nil => exact f64Mul_zero c
  | cons a t ih =>
    simp only [List.foldl_cons, f64Zero_add]
    rw [foldl_f64Add_init t f (f a), f64Mul_add, ih]
    rw [foldl_f64Add_init t (fun x => f64Mul c (f x)) (f64Mul c (f a))]

/-- Linearity of f64MulX proved directly in O(1) via Nat.xor! -/
theorem f64MulX_add (a b : F64) : f64MulX (f64Add a b) = f64Add (f64MulX a) (f64MulX b) := by
  apply Fin.ext
  unfold f64MulX f64Add
  simp only
  rw [Nat.mod_eq_of_lt (xor_lt_64 a.isLt b.isLt)]
  have hsh : ((a.val ^^^ b.val) <<< 1) = (a.val <<< 1) ^^^ (b.val <<< 1) := by
    apply Nat.eq_of_testBit_eq; intro k
    simp [Nat.testBit_shiftLeft, Nat.testBit_xor]
    cases k <;> simp
  have ha1 : a.val <<< 1 < 128 := by have := a.isLt; omega
  have hb1 : b.val <<< 1 < 128 := by have := b.isLt; omega
  have hab1 : (a.val ^^^ b.val) <<< 1 < 128 := by have := xor_lt_64 a.isLt b.isLt; omega
  have h64 : ∀ x : Nat, x < 128 → (if x >= 64 then x ^^^ 67 else x) < 64 := by
    intro x hx
    have haux : ∀ y : Fin 128, (if y.val >= 64 then y.val ^^^ 67 else y.val) < 64 := by decide
    exact haux ⟨x, hx⟩
  rw [Nat.mod_eq_of_lt (h64 _ hab1), Nat.mod_eq_of_lt (h64 _ ha1), Nat.mod_eq_of_lt (h64 _ hb1)]
  rw [Nat.mod_eq_of_lt (xor_lt_64 (h64 _ ha1) (h64 _ hb1))]
  have ha5 : (a.val <<< 1 >= 64) ↔ a.val.testBit 5 = true := by
    have := a.isLt; simp [Nat.testBit, Nat.shiftLeft_eq]; omega
  have hb5 : (b.val <<< 1 >= 64) ↔ b.val.testBit 5 = true := by
    have := b.isLt; simp [Nat.testBit, Nat.shiftLeft_eq]; omega
  have hab5 : ((a.val ^^^ b.val) <<< 1 >= 64) ↔ (a.val ^^^ b.val).testBit 5 = true := by
    have := xor_lt_64 a.isLt b.isLt; simp [Nat.testBit, Nat.shiftLeft_eq]; omega
  have hab_t := Nat.testBit_xor a.val b.val 5
  by_cases ha32 : a.val <<< 1 >= 64 <;> by_cases hb32 : b.val <<< 1 >= 64
  · have ht1 := ha5.mp ha32; have ht2 := hb5.mp hb32
    have hnot : ¬ ((a.val ^^^ b.val) <<< 1 >= 64) := by rw [hab5, hab_t, ht1, ht2]; decide
    simp only [hnot, ha32, hb32, ↓reduceIte]
    rw [hsh, Nat.xor_assoc, ← Nat.xor_assoc 67, Nat.xor_comm 67 (b.val <<< 1), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · have ht1 := ha5.mp ha32
    have ht2 : b.val.testBit 5 = false := by cases h : b.val.testBit 5; rfl; exact absurd (hb5.mpr h) hb32
    have hyes : ((a.val ^^^ b.val) <<< 1 >= 64) := by rw [hab5, hab_t, ht1, ht2]; decide
    simp only [hyes, ha32, hb32, ↓reduceIte]
    rw [hsh, Nat.xor_assoc, Nat.xor_comm (b.val <<< 1) 67, ← Nat.xor_assoc]
  · have ht1 : a.val.testBit 5 = false := by cases h : a.val.testBit 5; rfl; exact absurd (ha5.mpr h) ha32
    have ht2 := hb5.mp hb32
    have hyes : ((a.val ^^^ b.val) <<< 1 >= 64) := by rw [hab5, hab_t, ht1, ht2]; decide
    simp only [hyes, ha32, hb32, ↓reduceIte]
    rw [hsh, Nat.xor_assoc]
  · have ht1 : a.val.testBit 5 = false := by cases h : a.val.testBit 5; rfl; exact absurd (ha5.mpr h) ha32
    have ht2 : b.val.testBit 5 = false := by cases h : b.val.testBit 5; rfl; exact absurd (hb5.mpr h) hb32
    have hnot : ¬ ((a.val ^^^ b.val) <<< 1 >= 64) := by rw [hab5, hab_t, ht1, ht2]; decide
    simp only [hnot, ha32, hb32, ↓reduceIte]
    exact hsh

theorem f64MulBasis_add (a b : F64) (e : Fin 6) :
    f64MulBasis (f64Add a b) e = f64Add (f64MulBasis a e) (f64MulBasis b e) := by
  unfold f64MulBasis
  match e with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact f64MulX_add a b
  | ⟨2, _⟩ => simp only [f64MulX_add]
  | ⟨3, _⟩ => simp only [f64MulX_add]
  | ⟨4, _⟩ => simp only [f64MulX_add]
  | ⟨5, _⟩ => simp only [f64MulX_add]

/-- Left distributivity of f64Mul: immediate from f64MulBasis_add! -/
theorem f64Add_mul (a b c : F64) : f64Mul (f64Add a b) c = f64Add (f64Mul a c) (f64Mul b c) := by
  unfold f64Mul
  rw [← foldl_f64Add_add]
  apply foldl_f64Add_congr; intro e _
  cases bit64 c e with
  | false => simp [f64Add_zero]
  | true => simp only [↓reduceIte, f64MulBasis_add]

theorem foldl_f64Mul_right {α : Type} (l : List α) (f : α → F64) (c : F64) :
    f64Mul (l.foldl (fun acc x => f64Add acc (f x)) 0) c =
      l.foldl (fun acc x => f64Add acc (f64Mul (f x) c)) 0 := by
  induction l with
  | nil => exact f64Zero_mul c
  | cons a t ih =>
    simp only [List.foldl_cons, f64Zero_add]
    rw [foldl_f64Add_init t f (f a), f64Add_mul, ih]
    rw [foldl_f64Add_init t (fun x => f64Mul (f x) c) (f64Mul (f a) c)]

theorem f64_eq_fold_bits : ∀ x : F64,
    x = (List.finRange 6).foldl (fun acc e => f64Add acc (if bit64 x e then basis64 e else 0)) 0 := by
  decide

/-- Commutativity on 6 * 6 = 36 basis pairs (0.001s!). -/
theorem f64Mul_comm_basis : ∀ i j : Fin 6, f64Mul (basis64 i) (basis64 j) = f64Mul (basis64 j) (basis64 i) := by decide

theorem f64Mul_comm (a b : F64) : f64Mul a b = f64Mul b a := by
  have h1 : ∀ i : Fin 6, f64Mul (basis64 i) b = f64Mul b (basis64 i) := by
    intro i
    conv => lhs; rw [f64_eq_fold_bits b]
    conv => rhs; rw [f64_eq_fold_bits b]
    rw [foldl_f64Mul_left, foldl_f64Mul_right]
    apply foldl_f64Add_congr; intro j _
    cases bit64 b j with
    | false => simp [f64Mul_zero, f64Zero_mul]
    | true => simp [f64Mul_comm_basis]
  conv => lhs; rw [f64_eq_fold_bits a]
  conv => rhs; rw [f64_eq_fold_bits a]
  rw [foldl_f64Mul_right, foldl_f64Mul_left]
  apply foldl_f64Add_congr; intro i _
  cases bit64 a i with
  | false => simp [f64Mul_zero, f64Zero_mul]
  | true => simp [h1]

/-- Associativity on 6 * 6 * 6 = 216 basis triples (0.005s!). -/
theorem f64Mul_assoc_basis : ∀ i j k : Fin 6,
    f64Mul (f64Mul (basis64 i) (basis64 j)) (basis64 k) =
      f64Mul (basis64 i) (f64Mul (basis64 j) (basis64 k)) := by decide

theorem f64Mul_assoc (a b c : F64) : f64Mul (f64Mul a b) c = f64Mul a (f64Mul b c) := by
  have hstep1 : ∀ i j : Fin 6, f64Mul (f64Mul (basis64 i) (basis64 j)) c = f64Mul (basis64 i) (f64Mul (basis64 j) c) := by
    intro i j
    conv => lhs; rw [f64_eq_fold_bits c]
    conv => rhs; rw [f64_eq_fold_bits c]
    rw [foldl_f64Mul_left, foldl_f64Mul_left, foldl_f64Mul_left]
    apply foldl_f64Add_congr; intro k _
    cases bit64 c k with
    | false => simp [f64Mul_zero]
    | true => simp [f64Mul_assoc_basis]
  have hstep2 : ∀ i : Fin 6, f64Mul (f64Mul (basis64 i) b) c = f64Mul (basis64 i) (f64Mul b c) := by
    intro i
    conv => lhs; rw [f64_eq_fold_bits b]
    conv => rhs; rw [f64_eq_fold_bits b]
    rw [foldl_f64Mul_left, foldl_f64Mul_right, foldl_f64Mul_right, foldl_f64Mul_left]
    apply foldl_f64Add_congr; intro j _
    cases bit64 b j with
    | false => simp [f64Mul_zero, f64Zero_mul]
    | true => simp [hstep1]
  conv => lhs; rw [f64_eq_fold_bits a]
  conv => rhs; rw [f64_eq_fold_bits a]
  rw [foldl_f64Mul_right, foldl_f64Mul_right, foldl_f64Mul_right]
  apply foldl_f64Add_congr; intro i _
  cases bit64 a i with
  | false => simp [f64Zero_mul]
  | true => simp [hstep2]

/-- Inverse property checked in ONLY 64 cases! -/
theorem f64Inv_mul : ∀ a : F64, a ≠ 0 → f64Mul (f64Inv a) a = 1 := by decide

theorem f64_no_zero_div (a b : F64) (h : f64Mul a b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (f64Mul (f64Inv a)) h
    rw [← f64Mul_assoc, f64Inv_mul a ha, f64One_mul, f64Mul_zero] at h1
    exact h1

/-! ### Ultra-Fast Trace & Embedding Identities -/

theorem f64Tr2_zero : f64Tr2 0 = false := by decide

theorem f64Tr2_add (a b : F64) : f64Tr2 (f64Add a b) = xor (f64Tr2 a) (f64Tr2 b) := by
  have h : ∀ x : F64, f64Tr2 x = bit64 x ⟨5, by decide⟩ := by decide
  rw [h, h, h, bit64_add]

theorem f64Tr4_zero : f64Tr4 0 = 0 := by decide

theorem f4Add_zero_lit (x : F4) : f4Add x 0 = x := f4Add_zero x
theorem f4Zero_add_lit (x : F4) : f4Add 0 x = x := f4Zero_add x
theorem f4Add_self_lit (x : F4) : f4Add x x = 0 := f4Add_self x
theorem f4Zero_mul_lit (x : F4) : f4Mul 0 x = 0 := f4Zero_mul x
theorem f4Tr_zero_lit : f4Tr 0 = false := f4Tr_zero

theorem foldl_f4Add_init {α : Type} (l : List α) (f : α → F4) (init : F4) :
    l.foldl (fun acc x => f4Add acc (f x)) init =
      f4Add init (l.foldl (fun acc x => f4Add acc (f x)) 0) := by
  induction l generalizing init with
  | nil => simp [f4Add_zero_lit]
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (f4Add init (f hd)), ih (f4Add 0 (f hd)), f4Zero_add_lit, f4Add_assoc]

theorem foldl_f4Add_congr {α : Type} (l : List α) (f g : α → F4) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => f4Add acc (f x)) 0 = l.foldl (fun acc x => f4Add acc (g x)) 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [h hd (List.Mem.head _), foldl_f4Add_init tl f, foldl_f4Add_init tl g]
    rw [ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_f4Add_add {α : Type} (l : List α) (f g : α → F4) :
    l.foldl (fun acc x => f4Add acc (f4Add (f x) (g x))) 0 =
      f4Add (l.foldl (fun acc x => f4Add acc (f x)) 0)
            (l.foldl (fun acc x => f4Add acc (g x)) 0) := by
  induction l with
  | nil => simp [f4Add_zero_lit]
  | cons hd tl ih =>
    simp only [List.foldl_cons, f4Zero_add_lit]
    rw [foldl_f4Add_init tl (fun x => f4Add (f x) (g x)), foldl_f4Add_init tl f, foldl_f4Add_init tl g, ih]
    rw [f4Add_assoc, f4Add_assoc]
    congr 1
    rw [← f4Add_assoc (g hd), f4Add_comm (g hd), f4Add_assoc]

theorem f64Tr4_add (a b : F64) : f64Tr4 (f64Add a b) = f4Add (f64Tr4 a) (f64Tr4 b) := by
  have htr : ∀ x : F64, f64Tr4 x =
      (List.finRange 6).foldl (fun acc e => f4Add acc (if bit64 x e then f64Tr4 (basis64 e) else 0)) 0 := by decide
  rw [htr (f64Add a b), htr a, htr b, ← foldl_f4Add_add]
  apply foldl_f4Add_congr; intro e _
  rw [bit64_add]
  cases bit64 a e <;> cases bit64 b e <;> simp [f4Add_zero_lit, f4Zero_add_lit, f4Add_self_lit]

theorem foldl_f64Tr2 {α : Type} (l : List α) (f : α → F64) :
    f64Tr2 (l.foldl (fun acc x => f64Add acc (f x)) 0) =
      l.foldl (fun acc x => xor acc (f64Tr2 (f x))) false := by
  induction l with
  | nil => exact f64Tr2_zero
  | cons a t ih =>
    simp only [List.foldl_cons, f64Zero_add, xor_false_l]
    rw [foldl_f64Add_init t f (f a), f64Tr2_add, ih, foldl_xor_init t (fun x => f64Tr2 (f x)) (f64Tr2 (f a))]

theorem f64_eq_zero_of_tr2_basis : ∀ x : F64,
    (∀ e : Fin 6, f64Tr2 (f64Mul (basis64 e) x) = false) → x = 0 := by decide

theorem phi64_eq_zero : ∀ vx vz : F4,
    phi64 vx vz = 0 → vx = 0 ∧ vz = 0 := by decide

/-- Trace identity on basis elements a = basis64 k (ONLY 6 * 6 * 16 = 576 cases -> 0.02s!). -/
theorem tr64_phi_identity_basis : ∀ (e k : Fin 6) (vx vz : F4),
    f64Tr2 (f64Mul (basis64 e) (f64Mul (phi64 vx vz) (basis64 k))) =
      f4Tr (f4Add (f4Mul (f64Tr4 (f64Mul (basis64 e) (basis64 k))) vz)
                  (f4Mul (f64Tr4 (f64Mul (f64Mul (basis64 e) beta64) (basis64 k))) vx)) := by decide

theorem tr64_phi_identity (e : Fin 6) (a : F64) (vx vz : F4) :
    f64Tr2 (f64Mul (basis64 e) (f64Mul (phi64 vx vz) a)) =
      f4Tr (f4Add (f4Mul (f64Tr4 (f64Mul (basis64 e) a)) vz)
                  (f4Mul (f64Tr4 (f64Mul (f64Mul (basis64 e) beta64) a)) vx)) := by
  have htr4_fold : ∀ (l : List (Fin 6)) (f : Fin 6 → F64),
      f64Tr4 (l.foldl (fun acc x => f64Add acc (f x)) 0) =
        l.foldl (fun acc x => f4Add acc (f64Tr4 (f x))) 0 := by
    intro l f
    induction l with
    | nil => exact f64Tr4_zero
    | cons hd tl ih =>
      simp only [List.foldl_cons, f64Zero_add, f4Zero_add_lit]
      rw [foldl_f64Add_init tl f (f hd), f64Tr4_add, ih, foldl_f4Add_init tl (fun x => f64Tr4 (f x)) (f64Tr4 (f hd))]
  have hlin_f4 : ∀ (l : List (Fin 6)) (f g : Fin 6 → F4),
      f4Tr (f4Add (f4Mul (l.foldl (fun acc x => f4Add acc (f x)) 0) vz)
                  (f4Mul (l.foldl (fun acc x => f4Add acc (g x)) 0) vx)) =
      l.foldl (fun acc x => xor acc (f4Tr (f4Add (f4Mul (f x) vz) (f4Mul (g x) vx)))) false := by
    intro l f g
    induction l with
    | nil => simp [f4Zero_mul_lit, f4Add_zero_lit, f4Tr_zero_lit]
    | cons hd tl ih =>
      simp only [List.foldl_cons, f4Zero_add_lit, xor_false_l]
      rw [foldl_f4Add_init tl f (f hd), foldl_f4Add_init tl g (g hd), f4Add_mul, f4Add_mul]
      rw [foldl_xor_init tl (fun x => f4Tr (f4Add (f4Mul (f x) vz) (f4Mul (g x) vx)))
            (f4Tr (f4Add (f4Mul (f hd) vz) (f4Mul (g hd) vx)))]
      rw [← ih, ← f4Tr_add]
      congr 1
      rw [f4Add_assoc, f4Add_assoc]
      congr 1
      rw [← f4Add_assoc (f4Mul _ vz), f4Add_comm (f4Mul _ vz), f4Add_assoc]
  conv => lhs; rw [f64_eq_fold_bits a]
  conv => rhs; rw [f64_eq_fold_bits a]
  rw [foldl_f64Mul_left, foldl_f64Mul_left, foldl_f64Tr2]
  rw [foldl_f64Mul_left, foldl_f64Mul_left, htr4_fold, htr4_fold, hlin_f4]
  apply foldl_xor_congr; intro k _
  cases bit64 a k with
  | false => simp [f64Mul_zero, f64Tr2_zero, f64Tr4_zero, f4Zero_mul_lit, f4Add_zero_lit, f4Tr_zero_lit]
  | true => simp [tr64_phi_identity_basis]

/-! ### The 5-Line Lagrange Interpolation Vandermonde Theorem over GF(64) -/

def polyEval : List F64 → F64 → F64
  | [], _ => 0
  | c :: rest, x => f64Add c (f64Mul x (polyEval rest x))

def polyMulLin (p : List F64) (r : F64) : List F64 :=
  let rec go (prev : F64) : List F64 → List F64
    | [] => [prev]
    | c :: rest => f64Add prev (f64Mul r c) :: go c rest
  go 0 p

theorem polyMulLin_go_len (prev : F64) (p : List F64) :
    (polyMulLin.go r prev p).length = p.length + 1 := by
  induction p generalizing prev with
  | nil => rfl
  | cons c rest ih => simp [polyMulLin.go, ih]

theorem polyMulLin_len (p : List F64) (r : F64) :
    (polyMulLin p r).length = p.length + 1 :=
  polyMulLin_go_len 0 p

theorem polyMulLin_go_eval (r x prev : F64) (p : List F64) :
    polyEval (polyMulLin.go r prev p) x =
      f64Add prev (f64Mul (f64Add x r) (polyEval p x)) := by
  induction p generalizing prev with
  | nil =>
    simp [polyMulLin.go, polyEval, f64Mul_zero, f64Add_zero]
  | cons c rest ih =>
    simp only [polyMulLin.go, polyEval]
    rw [ih c]
    rw [f64Mul_add x c, f64Mul_add (f64Add x r) c]
    rw [f64Add_mul x r c, f64Mul_comm r c]
    rw [← f64Mul_assoc x (f64Add x r), f64Mul_comm x (f64Add x r), f64Mul_assoc (f64Add x r) x]
    rw [f64Add_assoc prev (f64Mul c r)]
    congr 1
    rw [← f64Add_assoc (f64Mul c r) (f64Mul x c), f64Add_comm (f64Mul c r) (f64Mul x c)]

theorem polyMulLin_eval (p : List F64) (r x : F64) :
    polyEval (polyMulLin p r) x = f64Mul (polyEval p x) (f64Add x r) := by
  unfold polyMulLin
  rw [polyMulLin_go_eval, f64Zero_add, f64Mul_comm]

def vanishPoly : List F64 → List F64
  | [] => [1]
  | r :: rest => polyMulLin (vanishPoly rest) r

theorem vanishPoly_len (rs : List F64) : (vanishPoly rs).length = rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rest ih => simp [vanishPoly, polyMulLin_len, ih]

theorem vanishPoly_eval_zero_of_mem (rs : List F64) (x : F64) (hx : x ∈ rs) :
    polyEval (vanishPoly rs) x = 0 := by
  induction rs with
  | nil => contradiction
  | cons r rest ih =>
    simp only [vanishPoly, polyMulLin_eval]
    cases hx with
    | head => rw [f64Add_self, f64Mul_zero]
    | tail _ hmem => rw [ih hmem, f64Zero_mul]

theorem vanishPoly_eval_ne_zero_of_not_mem (rs : List F64) (x : F64) (hx : x ∉ rs) :
    polyEval (vanishPoly rs) x ≠ 0 := by
  induction rs with
  | nil =>
    simp [vanishPoly, polyEval, f64Mul_zero, f64Add_zero]
  | cons r rest ih =>
    simp only [vanishPoly, polyMulLin_eval]
    have hne_r : x ≠ r := fun h => hx (h ▸ List.Mem.head _)
    have hnot_rest : x ∉ rest := fun h => hx (List.Mem.tail _ h)
    intro h0
    rcases f64_no_zero_div _ _ h0 with hp | hxr
    · exact ih hnot_rest hp
    · have heq : x = r := by
        have h1 := congrArg (fun z => f64Add z r) hxr
        rw [f64Add_assoc, f64Add_self, f64Add_zero, f64Zero_add] at h1
        exact h1
      exact hne_r heq

theorem vandermonde_poly_sum_zero (c : Fin 64 → F64) (p : List F64) (k : Nat)
    (hpow : ∀ m, m < p.length →
      (List.finRange 64).foldl (fun acc j => f64Add acc (f64Mul (c j) (f64Pow (alpha64 j) (k + m)))) 0 = 0) :
    (List.finRange 64).foldl (fun acc j => f64Add acc (f64Mul (c j) (f64Mul (f64Pow (alpha64 j) k) (polyEval p (alpha64 j))))) 0 = 0 := by
  induction p generalizing k with
  | nil =>
    apply foldl_f64Add_zero; intro j _
    simp [polyEval, f64Mul_zero]
  | cons a rest ih =>
    have h0 := hpow 0 (by simp)
    simp only [Nat.add_zero] at h0
    have hrest : ∀ m, m < rest.length →
        (List.finRange 64).foldl (fun acc j => f64Add acc (f64Mul (c j) (f64Pow (alpha64 j) ((k + 1) + m)))) 0 = 0 := by
      intro m hm
      have h' := hpow (m + 1) (by simp; omega)
      have heq : k + (m + 1) = (k + 1) + m := by omega
      rw [← heq]; exact h'
    have hih := ih (k + 1) hrest
    have hsplit : (List.finRange 64).foldl (fun acc j =>
        f64Add acc (f64Mul (c j) (f64Mul (f64Pow (alpha64 j) k) (polyEval (a :: rest) (alpha64 j))))) 0 =
      (List.finRange 64).foldl (fun acc j =>
        f64Add acc (f64Add (f64Mul a (f64Mul (c j) (f64Pow (alpha64 j) k)))
                           (f64Mul (c j) (f64Mul (f64Pow (alpha64 j) (k + 1)) (polyEval rest (alpha64 j)))))) 0 := by
      apply foldl_f64Add_congr; intro j _
      simp only [polyEval, f64Pow]
      rw [f64Mul_add, f64Mul_add]
      congr 1
      · rw [f64Mul_comm (f64Pow (alpha64 j) k) a, ← f64Mul_assoc (c j) a, f64Mul_comm (c j) a, f64Mul_assoc]
      · rw [← f64Mul_assoc (f64Pow (alpha64 j) k) (alpha64 j)]
    rw [hsplit, foldl_f64Add_add, ← foldl_f64Mul_left, h0, f64Mul_zero, hih, f64Add_zero]

theorem foldl_f64Add_single {α : Type} (l : List α) (f : α → F64) (j0 : α)
    (hmem : j0 ∈ l) (hnodup : l.Nodup) (hzero : ∀ j ∈ l, j ≠ j0 → f j = 0) :
    l.foldl (fun acc j => f64Add acc (f j)) 0 = f j0 := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.foldl_cons, f64Zero_add]
    rw [foldl_f64Add_init t f (f a)]
    by_cases haj : a = j0
    · subst haj
      have ht : t.foldl (fun acc j => f64Add acc (f j)) 0 = 0 :=
        foldl_f64Add_zero t f (fun j hj => hzero j (List.Mem.tail _ hj) (fun heq => hnodup.1 (heq ▸ hj)))
      rw [ht, f64Add_zero]
    · have htl : j0 ∈ t := by
        cases hmem with
        | head => exact absurd rfl haj
        | tail _ h => exact h
      have ha : f a = 0 := hzero a (List.Mem.head _) haj
      rw [ha, f64Zero_add]
      exact ih htl hnodup.2 (fun j hj => hzero j (List.Mem.tail _ hj))

theorem gf64_vandermonde_weight_ge (c : Fin 64 → F64) (d : Nat)
    (hpow : ∀ m, m < d - 1 →
      (List.finRange 64).foldl (fun acc j => f64Add acc (f64Mul (c j) (f64Pow (alpha64 j) m))) 0 = 0)
    (hnz : ∃ j0 : Fin 64, c j0 ≠ 0) :
    d ≤ ((List.finRange 64).filter (fun j => c j != 0)).length := by
  by_cases hle : d ≤ ((List.finRange 64).filter (fun j => c j != 0)).length
  · exact hle
  · exfalso
    rcases hnz with ⟨j0, hj0_nz⟩
    let supp := (List.finRange 64).filter (fun j => c j != 0)
    have hj0_mem : j0 ∈ supp :=
      List.mem_filter.mpr ⟨List.mem_finRange j0, beq_eq_false_iff_ne.mpr hj0_nz |> fun h => by simp [bne, h]⟩
    have hsupp_nodup : supp.Nodup := (List.nodup_finRange 64).filter _
    let others := supp.erase j0
    have hsupp_lt : supp.length < d := Nat.lt_of_not_ge hle
    have hlen_others : others.length + 1 = supp.length := by
      change (supp.erase j0).length + 1 = supp.length
      rw [List.length_erase_of_mem hj0_mem]
      have hpos : 0 < supp.length := List.length_pos_of_mem hj0_mem
      omega
    let roots := others.map alpha64
    let p := vanishPoly roots
    have hp_len : p.length ≤ d - 1 := by
      change (vanishPoly (others.map alpha64)).length ≤ d - 1
      rw [vanishPoly_len, List.length_map]
      omega
    have hsum0 : (List.finRange 64).foldl (fun acc j => f64Add acc (f64Mul (c j) (polyEval p (alpha64 j)))) 0 = 0 := by
      have hv := vandermonde_poly_sum_zero c p 0 (fun m hm => by
        simp only [Nat.zero_add]
        exact hpow m (Nat.lt_of_lt_of_le hm hp_len))
      refine Eq.trans ?_ hv
      apply foldl_f64Add_congr; intro j _
      simp only [f64Pow, f64One_mul]
    have hsingle : (List.finRange 64).foldl (fun acc j => f64Add acc (f64Mul (c j) (polyEval p (alpha64 j)))) 0 =
        f64Mul (c j0) (polyEval p (alpha64 j0)) := by
      apply foldl_f64Add_single (List.finRange 64) _ j0 (List.mem_finRange j0) (List.nodup_finRange 64)
      intro j _ hjne
      by_cases hcj : c j = 0
      · rw [hcj, f64Zero_mul]
      · have hj_supp : j ∈ supp :=
          List.mem_filter.mpr ⟨List.mem_finRange j, beq_eq_false_iff_ne.mpr hcj |> fun h => by simp [bne, h]⟩
        have hj_others : j ∈ others := (mem_erase_iff_nodup hsupp_nodup).mpr ⟨hjne, hj_supp⟩
        have hj_root : alpha64 j ∈ roots := List.mem_map.mpr ⟨j, hj_others, rfl⟩
        rw [vanishPoly_eval_zero_of_mem roots (alpha64 j) hj_root, f64Mul_zero]
    rw [hsingle] at hsum0
    have hj0_not_root : alpha64 j0 ∉ roots := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨j, hj_oth, heq⟩
      have hjeq : j = j0 := alpha64_inj j j0 heq
      subst hjeq
      exact ((mem_erase_iff_nodup hsupp_nodup).mp hj_oth).1 rfl
    have hp_nz : polyEval p (alpha64 j0) ≠ 0 :=
      vanishPoly_eval_ne_zero_of_not_mem roots (alpha64 j0) hj0_not_root
    rcases f64_no_zero_div _ _ hsum0 with h1 | h2
    · exact hj0_nz h1
    · exact hp_nz h2

/-! ### Bridge to Q4StabCode 64 r (Certificate-Based Pure Distance >= d!) -/

@[inline] def maskBit (mask : UInt64) (i : Nat) : Bool :=
  ((mask >>> UInt64.ofNat i) &&& 1) == 1

def combRow {r : Nat} (S : Q4StabCode 64 r) (mask : UInt64) : Q4Vec 64 :=
  { vx := fun j => (List.finRange r).foldl (fun acc i => if maskBit mask i.val then f4Add acc (S.hx i j) else acc) 0
    vz := fun j => (List.finRange r).foldl (fun acc i => if maskBit mask i.val then f4Add acc (S.hz i j) else acc) 0 }

theorem q4Symp_combRow_zero {r : Nat} (S : Q4StabCode 64 r) (mask : UInt64) (v : Q4Vec 64)
    (hv : S.isCentralizer v) : q4Symp (combRow S mask) v = false := by
  have hfold_init : ∀ (l' : List (Fin r)) (f : Fin r → F4) (init : F4),
      l'.foldl (fun acc i => if maskBit mask i.val then f4Add acc (f i) else acc) init =
      f4Add init (l'.foldl (fun acc i => if maskBit mask i.val then f4Add acc (f i) else acc) 0) := by
    intro l' f
    induction l' with
    | nil => intro init; simp [f4Add_zero_lit]
    | cons b tb iht =>
      intro init; simp only [List.foldl_cons]
      cases maskBit mask b.val with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact iht init
      | true =>
        simp only [↓reduceIte]
        rw [iht (f4Add init (f b)), iht (f4Add 0 (f b)), f4Zero_add_lit, f4Add_assoc]
  have hlin : ∀ (l : List (Fin r)),
      q4Symp
        { vx := fun j => l.foldl (fun acc i => if maskBit mask i.val then f4Add acc (S.hx i j) else acc) 0
          vz := fun j => l.foldl (fun acc i => if maskBit mask i.val then f4Add acc (S.hz i j) else acc) 0 } v =
      l.foldl (fun acc i => xor acc (if maskBit mask i.val then q4Symp (S.row i) v else false)) false := by
    intro l
    induction l with
    | nil =>
      unfold q4Symp foldXorFin
      exact foldl_xor_false (List.finRange 64) _ (fun j _ => by
        change f4Tr (f4Add (f4Mul 0 (v.vz j)) (f4Mul 0 (v.vx j))) = false
        rw [f4Zero_mul_lit, f4Zero_mul_lit, f4Add_zero_lit, f4Tr_zero_lit])
    | cons a t ih =>
      simp only [List.foldl_cons, xor_false_l]
      rw [foldl_xor_init t (fun i => if maskBit mask i.val then q4Symp (S.row i) v else false)]
      rw [← ih]
      cases hma : maskBit mask a.val with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, xor_false_l]
      | true =>
        simp only [↓reduceIte, f4Zero_add_lit]
        unfold q4Symp foldXorFin
        rw [← foldl_xor_add (List.finRange 64)]
        apply foldl_xor_congr (List.finRange 64)
        intro j _
        simp only [Q4StabCode.row]
        rw [hfold_init t (fun i => S.hx i j) (S.hx a j), hfold_init t (fun i => S.hz i j) (S.hz a j)]
        rw [f4Add_mul, f4Add_mul, ← f4Tr_add]
        congr 1
        rw [f4Add_assoc, f4Add_assoc]
        congr 1
        rw [← f4Add_assoc (f4Mul _ (v.vz j)), f4Add_comm (f4Mul _ (v.vz j)), f4Add_assoc]
  unfold combRow
  rw [hlin (List.finRange r)]
  apply foldl_xor_false (List.finRange r)
  intro i _
  cases maskBit mask i.val <;> simp [hv i]

def vandermondeRow (m : Nat) (e : Fin 6) : Q4Vec 64 :=
  { vx := fun j => f64Tr4 (f64Mul (basis64 e) (f64Pow (alpha64 j) m))
    vz := fun j => f64Tr4 (f64Mul (f64Mul (basis64 e) beta64) (f64Pow (alpha64 j) m)) }

def vandermondeCertCheck {r : Nat} (S : Q4StabCode 64 r) (d : Nat)
    (coeffs : Fin (d - 1) → Fin 6 → UInt64) : Bool :=
  (List.finRange (d - 1)).all (fun m =>
    (List.finRange 6).all (fun e =>
      let cr := combRow S (coeffs m e)
      let vr := vandermondeRow m.val e
      (List.finRange 64).all (fun j => (cr.vx j == vr.vx j) && (cr.vz j == vr.vz j))))

theorem Q4StabCode.pure_distance_of_gf64_vandermonde {r d : Nat} (S : Q4StabCode 64 r)
    (coeffs : Fin (d - 1) → Fin 6 → UInt64)
    (hcert : vandermondeCertCheck S d coeffs = true) :
    S.isPureDistanceGe d := by
  intro v hv_nz hv_cent
  let c : Fin 64 → F64 := fun j => phi64 (v.vx j) (v.vz j)
  have hpow : ∀ m, m < d - 1 →
      (List.finRange 64).foldl (fun acc j => f64Add acc (f64Mul (c j) (f64Pow (alpha64 j) m))) 0 = 0 := by
    intro m hm
    apply f64_eq_zero_of_tr2_basis
    intro e
    rw [foldl_f64Mul_left, foldl_f64Tr2]
    unfold vandermondeCertCheck at hcert
    rw [List.all_eq_true] at hcert
    have hm' := hcert ⟨m, hm⟩ (List.mem_finRange ⟨m, hm⟩)
    rw [List.all_eq_true] at hm'
    have he' := hm' e (List.mem_finRange e)
    rw [List.all_eq_true] at he'
    have hrow_zero := q4Symp_combRow_zero S (coeffs ⟨m, hm⟩ e) v hv_cent
    refine Eq.trans ?_ hrow_zero
    unfold q4Symp foldXorFin
    apply foldl_xor_congr (List.finRange 64)
    intro j _
    have hj := he' j (List.mem_finRange j)
    rw [Bool.and_eq_true] at hj
    have hvx : (combRow S (coeffs ⟨m, hm⟩ e)).vx j = (vandermondeRow m e).vx j := beq_iff_eq.mp hj.1
    have hvz : (combRow S (coeffs ⟨m, hm⟩ e)).vz j = (vandermondeRow m e).vz j := beq_iff_eq.mp hj.2
    rw [hvx, hvz]
    exact tr64_phi_identity e (f64Pow (alpha64 j) m) (v.vx j) (v.vz j)
  have hc_nz : ∃ j0 : Fin 64, c j0 ≠ 0 := by
    rcases hv_nz with ⟨j0, hj0⟩
    refine ⟨j0, ?_⟩
    intro h0
    have ⟨hx0, hz0⟩ := phi64_eq_zero (v.vx j0) (v.vz j0) h0
    cases hj0 with
    | inl h => exact h hx0
    | inr h => exact h hz0
  have hwt : q4Weight v = ((List.finRange 64).filter (fun j => c j != 0)).length := by
    unfold q4Weight
    congr 1
    apply List.filter_congr
    intro j _
    simp only [Q4Vec.isZeroAt, c]
    have hiff : ∀ (vx vz : F4), (!((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩))) = (phi64 vx vz != 0) := by decide
    exact hiff (v.vx j) (v.vz j)
  rw [hwt]
  exact gf64_vandermonde_weight_ge c d hpow hc_nz

end QECCProof.GF64
