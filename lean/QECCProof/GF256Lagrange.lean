/-
  QECCProof/GF256Lagrange.lean
  Standalone (Mathlib-free) formalization of GF(256) = F_2[w]/(w^8 + w^4 + w^3 + w^2 + 1)
  and the general Shifted Extended Lagrange-Vandermonde Pure-Distance Theorem
  over arbitrary length-N distinct nonzero evaluation points in GF(256).

  Used to prove unconditionally in the pure Lean 4 kernel:
    1. All 3 length-85 Bierbrauer-Edel parents ([[85,65,7]]_4, [[85,61,8]]_4, [[85,57,9]]_4),
       chaining via Theorem 2.2 to certify all 49 punctured children (41 novel direct codes).
    2. Exact dual-distance d_perp >= 15 of constacyclic EGLOO [[51, 25, 10]]_4.

  Every field axiom is proved via O(8^3) basis checks + bilinearity + 256-entry
  inverse lookup table (ZERO O(256^2) or O(256^3) kernel blowup!).
  Every theorem is kernel-verified with ZERO `sorry` and ZERO `native_decide`.
-/
import QECCProof.StabilizerQ4

namespace QECCProof.GF256

open QECCProof.Q4

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Elements of GF(256) = F_2[w]/(w^8 + w^4 + w^3 + w^2 + 1) encoded as Fin 256. -/
abbrev F256 := Fin 256

@[inline] def f256Add (a b : F256) : F256 :=
  ⟨(a.val ^^^ b.val) % 256, Nat.mod_lt _ (by decide)⟩

@[inline] def basis256 (e : Fin 8) : F256 :=
  match e.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨8, by decide⟩
  | 4 => ⟨16, by decide⟩
  | 5 => ⟨32, by decide⟩
  | 6 => ⟨64, by decide⟩
  | _ => ⟨128, by decide⟩

@[inline] def bit256 (x : F256) (e : Fin 8) : Bool := ((x.val >>> e.val) &&& 1) == 1

/-- Multiply by generator w of GF(256) with primitive polynomial 0x11D = 285. -/
@[inline] def f256MulX (a : F256) : F256 :=
  let s := a.val <<< 1
  let r := if s >= 256 then s ^^^ 285 else s
  ⟨r % 256, Nat.mod_lt _ (by decide)⟩

@[inline] def f256MulBasis (a : F256) (e : Fin 8) : F256 :=
  match e.val with
  | 0 => a
  | 1 => f256MulX a
  | 2 => f256MulX (f256MulX a)
  | 3 => f256MulX (f256MulX (f256MulX a))
  | 4 => f256MulX (f256MulX (f256MulX (f256MulX a)))
  | 5 => f256MulX (f256MulX (f256MulX (f256MulX (f256MulX a))))
  | 6 => f256MulX (f256MulX (f256MulX (f256MulX (f256MulX (f256MulX a)))))
  | _ => f256MulX (f256MulX (f256MulX (f256MulX (f256MulX (f256MulX (f256MulX a))))))

def f256Mul (a b : F256) : F256 :=
  (List.finRange 8).foldl (fun acc e => f256Add acc (if bit256 b e then f256MulBasis a e else 0)) 0

def f256Pow (a : F256) : Nat → F256
  | 0 => 1
  | m + 1 => f256Mul (f256Pow a m) a

/-- Absolute trace Tr_{GF(256)/GF(2)}(x) for w^8+w^4+w^3+w^2+1: literally bit 5! -/
@[inline] def f256Tr2 (x : F256) : Bool := ((x.val >>> 5) &&& 1) == 1

/-- Subfield GF(4) = {0, 1, w^85=214, w^170=215} and beta85 = w^68 = 153 in GF(16) \ GF(4). -/
def w85 : F256 := ⟨214, by decide⟩
def w170 : F256 := ⟨215, by decide⟩
def beta85 : F256 := ⟨153, by decide⟩

@[inline] def f4ToF256 (x : F4) : F256 :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => w85
  | _ => w170

/-- Trace Tr_{GF(256)/GF(4)}(x) from basis traces [0, 1, 1, 1, 1, 3, 1, 0]. -/
@[inline] def f256Tr4 (x : F256) : F4 :=
  let v := x.val
  let t1 := if (v &&& 2) != 0 then 1 else 0
  let t2 := if (v &&& 4) != 0 then t1 ^^^ 1 else t1
  let t3 := if (v &&& 8) != 0 then t2 ^^^ 1 else t2
  let t4 := if (v &&& 16) != 0 then t3 ^^^ 1 else t3
  let t5 := if (v &&& 32) != 0 then t4 ^^^ 3 else t4
  let t6 := if (v &&& 64) != 0 then t5 ^^^ 1 else t5
  ⟨t6 % 4, Nat.mod_lt _ (by decide)⟩

/-- Precomputed 85 distinct nonzero evaluation points alpha85[j] = w^(3j) in GF(256)^*. -/
def alpha85Arr : Array Nat :=
  #[1, 8, 64, 58, 205, 38, 45, 117, 143, 12, 96, 39, 37, 53, 181, 193, 70, 10, 80, 186, 185, 161, 97, 47, 101, 15, 120, 231, 107, 127, 223, 182, 217, 134, 68, 26, 208, 206, 62, 237, 59, 197, 102, 23, 184, 169, 33, 21, 168, 41, 85, 146, 228, 115, 191, 145, 252, 179, 241, 219, 150, 196, 110, 87, 130, 100, 7, 56, 221, 166, 89, 242, 195, 86, 138, 36, 61, 245, 251, 139, 44, 125, 207, 54, 173]

def alpha85 (j : Fin 85) : F256 :=
  ⟨alpha85Arr.getD j.val 0 % 256, Nat.mod_lt _ (by decide)⟩

def alpha85InvArr : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 66, 1, 0, 17, 0, 9, 0, 0, 25, 0, 0, 0, 0, 0, 47, 0, 43, 0, 0, 35, 0, 0, 0, 0, 0, 0, 46, 0, 0, 75, 12, 5, 11, 0, 49, 0, 0, 80, 6, 0, 23, 0, 0, 0, 0, 0, 13, 83, 0, 67, 0, 3, 40, 0, 76, 38, 0, 2, 0, 0, 0, 34, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 50, 73, 63, 0, 70, 0, 0, 0, 0, 0, 0, 10, 22, 0, 0, 65, 24, 42, 0, 0, 0, 0, 28, 0, 0, 62, 0, 0, 0, 0, 53, 0, 7, 0, 0, 26, 0, 0, 0, 0, 81, 0, 29, 0, 0, 64, 0, 0, 0, 33, 0, 0, 0, 74, 79, 0, 0, 0, 8, 0, 55, 51, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 69, 0, 48, 45, 0, 0, 0, 84, 0, 0, 0, 0, 0, 57, 0, 14, 31, 0, 44, 20, 19, 0, 0, 0, 0, 54, 0, 15, 0, 72, 61, 41, 0, 0, 0, 0, 0, 0, 0, 4, 37, 82, 36, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 59, 0, 68, 0, 30, 0, 0, 0, 0, 52, 0, 0, 27, 0, 0, 0, 0, 0, 39, 0, 0, 0, 58, 71, 0, 0, 77, 0, 0, 0, 0, 0, 78, 56, 0, 0, 0]

def alpha85Inv (x : F256) : Fin 85 :=
  ⟨alpha85InvArr.getD x.val 0 % 85, Nat.mod_lt _ (by decide)⟩

theorem alpha85_left_inv : ∀ j : Fin 85, alpha85Inv (alpha85 j) = j := by decide

theorem alpha85_inj (i j : Fin 85) (h : alpha85 i = alpha85 j) : i = j := by
  have hi := alpha85_left_inv i
  have hj := alpha85_left_inv j
  rw [← hi, ← hj, h]

theorem alpha85_ne_zero : ∀ j : Fin 85, alpha85 j ≠ 0 := by decide

/-- Precomputed multiplicative inverse in GF(256) via direct match (O(1) in kernel!). -/
def f256Inv (a : F256) : F256 :=
  ⟨(match a.val with
   | 0 => 0 | 1 => 1 | 2 => 142 | 3 => 244 | 4 => 71 | 5 => 167 | 6 => 122 | 7 => 186
   | 8 => 173 | 9 => 157 | 10 => 221 | 11 => 152 | 12 => 61 | 13 => 170 | 14 => 93 | 15 => 150
   | 16 => 216 | 17 => 114 | 18 => 192 | 19 => 88 | 20 => 224 | 21 => 62 | 22 => 76 | 23 => 102
   | 24 => 144 | 25 => 222 | 26 => 85 | 27 => 128 | 28 => 160 | 29 => 131 | 30 => 75 | 31 => 42
   | 32 => 108 | 33 => 237 | 34 => 57 | 35 => 81 | 36 => 96 | 37 => 86 | 38 => 44 | 39 => 138
   | 40 => 112 | 41 => 208 | 42 => 31 | 43 => 74 | 44 => 38 | 45 => 139 | 46 => 51 | 47 => 110
   | 48 => 72 | 49 => 137 | 50 => 111 | 51 => 46 | 52 => 164 | 53 => 195 | 54 => 64 | 55 => 94
   | 56 => 80 | 57 => 34 | 58 => 207 | 59 => 169 | 60 => 171 | 61 => 12 | 62 => 21 | 63 => 225
   | 64 => 54 | 65 => 95 | 66 => 248 | 67 => 213 | 68 => 146 | 69 => 78 | 70 => 166 | 71 => 4
   | 72 => 48 | 73 => 136 | 74 => 43 | 75 => 30 | 76 => 22 | 77 => 103 | 78 => 69 | 79 => 147
   | 80 => 56 | 81 => 35 | 82 => 104 | 83 => 140 | 84 => 129 | 85 => 26 | 86 => 37 | 87 => 97
   | 88 => 19 | 89 => 193 | 90 => 203 | 91 => 99 | 92 => 151 | 93 => 14 | 94 => 55 | 95 => 65
   | 96 => 36 | 97 => 87 | 98 => 202 | 99 => 91 | 100 => 185 | 101 => 196 | 102 => 23 | 103 => 77
   | 104 => 82 | 105 => 141 | 106 => 239 | 107 => 179 | 108 => 32 | 109 => 236 | 110 => 47 | 111 => 50
   | 112 => 40 | 113 => 209 | 114 => 17 | 115 => 217 | 116 => 233 | 117 => 251 | 118 => 218 | 119 => 121
   | 120 => 219 | 121 => 119 | 122 => 6 | 123 => 187 | 124 => 132 | 125 => 205 | 126 => 254 | 127 => 252
   | 128 => 27 | 129 => 84 | 130 => 161 | 131 => 29 | 132 => 124 | 133 => 204 | 134 => 228 | 135 => 176
   | 136 => 73 | 137 => 49 | 138 => 39 | 139 => 45 | 140 => 83 | 141 => 105 | 142 => 2 | 143 => 245
   | 144 => 24 | 145 => 223 | 146 => 68 | 147 => 79 | 148 => 155 | 149 => 188 | 150 => 15 | 151 => 92
   | 152 => 11 | 153 => 220 | 154 => 189 | 155 => 148 | 156 => 172 | 157 => 9 | 158 => 199 | 159 => 162
   | 160 => 28 | 161 => 130 | 162 => 159 | 163 => 198 | 164 => 52 | 165 => 194 | 166 => 70 | 167 => 5
   | 168 => 206 | 169 => 59 | 170 => 13 | 171 => 60 | 172 => 156 | 173 => 8 | 174 => 190 | 175 => 183
   | 176 => 135 | 177 => 229 | 178 => 238 | 179 => 107 | 180 => 235 | 181 => 242 | 182 => 191 | 183 => 175
   | 184 => 197 | 185 => 100 | 186 => 7 | 187 => 123 | 188 => 149 | 189 => 154 | 190 => 174 | 191 => 182
   | 192 => 18 | 193 => 89 | 194 => 165 | 195 => 53 | 196 => 101 | 197 => 184 | 198 => 163 | 199 => 158
   | 200 => 210 | 201 => 247 | 202 => 98 | 203 => 90 | 204 => 133 | 205 => 125 | 206 => 168 | 207 => 58
   | 208 => 41 | 209 => 113 | 210 => 200 | 211 => 246 | 212 => 249 | 213 => 67 | 214 => 215 | 215 => 214
   | 216 => 16 | 217 => 115 | 218 => 118 | 219 => 120 | 220 => 153 | 221 => 10 | 222 => 25 | 223 => 145
   | 224 => 20 | 225 => 63 | 226 => 230 | 227 => 240 | 228 => 134 | 229 => 177 | 230 => 226 | 231 => 241
   | 232 => 250 | 233 => 116 | 234 => 243 | 235 => 180 | 236 => 109 | 237 => 33 | 238 => 178 | 239 => 106
   | 240 => 227 | 241 => 231 | 242 => 181 | 243 => 234 | 244 => 3 | 245 => 143 | 246 => 211 | 247 => 201
   | 248 => 66 | 249 => 212 | 250 => 232 | 251 => 117 | 252 => 127 | 253 => 255 | 254 => 126 | _ => 253) % 256,
   Nat.mod_lt _ (by decide)⟩

/-- Injective F_4-linear Pauli embedding phi256(vx, vz) = vz + beta85 * vx in GF(256). -/
@[inline] def phi256 (vx vz : F4) : F256 :=
  f256Add (f4ToF256 vz) (f256Mul beta85 (f4ToF256 vx))

/-! ### Ultra-Fast Pure-Kernel Field Axioms (ALL O(256) or O(512)!) -/

theorem xor_lt_256 {x y : Nat} (hx : x < 256) (hy : y < 256) : x ^^^ y < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hy

theorem f256Add_comm (a b : F256) : f256Add a b = f256Add b a := by
  apply Fin.ext
  change (a.val ^^^ b.val) % 256 = (b.val ^^^ a.val) % 256
  rw [Nat.xor_comm]

theorem f256Add_zero (a : F256) : f256Add a 0 = a := by
  apply Fin.ext
  change (a.val ^^^ 0) % 256 = a.val
  simp [Nat.mod_eq_of_lt a.isLt]

theorem f256Zero_add (a : F256) : f256Add 0 a = a := by
  rw [f256Add_comm, f256Add_zero]

theorem f256Add_self (a : F256) : f256Add a a = 0 := by
  apply Fin.ext
  change (a.val ^^^ a.val) % 256 = 0
  simp

theorem f256Add_assoc (a b c : F256) : f256Add (f256Add a b) c = f256Add a (f256Add b c) := by
  apply Fin.ext
  change (((a.val ^^^ b.val) % 256) ^^^ c.val) % 256 = (a.val ^^^ ((b.val ^^^ c.val) % 256)) % 256
  rw [Nat.mod_eq_of_lt (xor_lt_256 a.isLt b.isLt), Nat.mod_eq_of_lt (xor_lt_256 b.isLt c.isLt)]
  rw [Nat.mod_eq_of_lt (xor_lt_256 (xor_lt_256 a.isLt b.isLt) c.isLt)]
  rw [Nat.mod_eq_of_lt (xor_lt_256 a.isLt (xor_lt_256 b.isLt c.isLt))]
  exact Nat.xor_assoc a.val b.val c.val

theorem f256Mul_zero : ∀ a : F256, f256Mul a 0 = 0 := by decide
theorem f256Zero_mul : ∀ a : F256, f256Mul 0 a = 0 := by decide
theorem f256Mul_one : ∀ a : F256, f256Mul a 1 = a := by decide
theorem f256One_mul : ∀ a : F256, f256Mul 1 a = a := by decide

theorem foldl_f256Add_init {α : Type} (l : List α) (f : α → F256) (init : F256) :
    l.foldl (fun acc x => f256Add acc (f x)) init =
      f256Add init (l.foldl (fun acc x => f256Add acc (f x)) 0) := by
  induction l generalizing init with
  | nil => simp [f256Add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (f256Add init (f a)), ih (f256Add 0 (f a)), f256Zero_add, f256Add_assoc]

theorem foldl_f256Add_congr {α : Type} (l : List α) (f g : α → F256) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => f256Add acc (f x)) 0 =
      l.foldl (fun acc x => f256Add acc (g x)) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h a (List.Mem.head _), foldl_f256Add_init t f, foldl_f256Add_init t g]
    rw [ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_f256Add_zero {α : Type} (l : List α) (f : α → F256) (h : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => f256Add acc (f x)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.Mem.head _), f256Zero_add]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

theorem foldl_f256Add_add {α : Type} (l : List α) (f g : α → F256) :
    l.foldl (fun acc x => f256Add acc (f256Add (f x) (g x))) 0 =
      f256Add (l.foldl (fun acc x => f256Add acc (f x)) 0)
              (l.foldl (fun acc x => f256Add acc (g x)) 0) := by
  induction l with
  | nil => simp [f256Add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons, f256Zero_add]
    rw [foldl_f256Add_init t (fun x => f256Add (f x) (g x)), foldl_f256Add_init t f, foldl_f256Add_init t g, ih]
    rw [f256Add_assoc, f256Add_assoc]
    congr 1
    rw [← f256Add_assoc (g a), f256Add_comm (g a), f256Add_assoc]

theorem bit256_eq_testBit (x : F256) (e : Fin 8) : bit256 x e = x.val.testBit e.val := by
  unfold bit256
  simp [Nat.testBit, Nat.and_one_is_mod]

theorem bit256_add (b c : F256) (e : Fin 8) : bit256 (f256Add b c) e = xor (bit256 b e) (bit256 c e) := by
  rw [bit256_eq_testBit, bit256_eq_testBit, bit256_eq_testBit]
  change ((b.val ^^^ c.val) % 256).testBit e.val = (b.val.testBit e.val ^^ c.val.testBit e.val)
  rw [Nat.mod_eq_of_lt (xor_lt_256 b.isLt c.isLt), Nat.testBit_xor]

theorem f256Mul_add (a b c : F256) : f256Mul a (f256Add b c) = f256Add (f256Mul a b) (f256Mul a c) := by
  unfold f256Mul
  rw [← foldl_f256Add_add]
  apply foldl_f256Add_congr; intro e _
  rw [bit256_add]
  cases bit256 b e <;> cases bit256 c e <;> simp [f256Add_zero, f256Zero_add, f256Add_self]

theorem foldl_f256Mul_left {α : Type} (l : List α) (c : F256) (f : α → F256) :
    f256Mul c (l.foldl (fun acc x => f256Add acc (f x)) 0) =
      l.foldl (fun acc x => f256Add acc (f256Mul c (f x))) 0 := by
  induction l with
  | nil => exact f256Mul_zero c
  | cons a t ih =>
    simp only [List.foldl_cons, f256Zero_add]
    rw [foldl_f256Add_init t f (f a), f256Mul_add, ih]
    rw [foldl_f256Add_init t (fun x => f256Mul c (f x)) (f256Mul c (f a))]

theorem f256MulX_add (a b : F256) : f256MulX (f256Add a b) = f256Add (f256MulX a) (f256MulX b) := by
  apply Fin.ext
  unfold f256MulX f256Add
  simp only
  rw [Nat.mod_eq_of_lt (xor_lt_256 a.isLt b.isLt)]
  have hsh : ((a.val ^^^ b.val) <<< 1) = (a.val <<< 1) ^^^ (b.val <<< 1) := by
    apply Nat.eq_of_testBit_eq; intro k
    simp [Nat.testBit_shiftLeft, Nat.testBit_xor]
    cases k <;> simp
  have ha1 : a.val <<< 1 < 512 := by have := a.isLt; omega
  have hb1 : b.val <<< 1 < 512 := by have := b.isLt; omega
  have hab1 : (a.val ^^^ b.val) <<< 1 < 512 := by have := xor_lt_256 a.isLt b.isLt; omega
  have h256 : ∀ x : Nat, x < 512 → (if x >= 256 then x ^^^ 285 else x) < 256 := by
    intro x hx
    have haux : ∀ y : Fin 512, (if y.val >= 256 then y.val ^^^ 285 else y.val) < 256 := by decide
    exact haux ⟨x, hx⟩
  rw [Nat.mod_eq_of_lt (h256 _ hab1), Nat.mod_eq_of_lt (h256 _ ha1), Nat.mod_eq_of_lt (h256 _ hb1)]
  rw [Nat.mod_eq_of_lt (xor_lt_256 (h256 _ ha1) (h256 _ hb1))]
  have ha7 : (a.val <<< 1 >= 256) ↔ a.val.testBit 7 = true := by
    have := a.isLt; simp [Nat.testBit, Nat.shiftLeft_eq]; omega
  have hb7 : (b.val <<< 1 >= 256) ↔ b.val.testBit 7 = true := by
    have := b.isLt; simp [Nat.testBit, Nat.shiftLeft_eq]; omega
  have hab7 : ((a.val ^^^ b.val) <<< 1 >= 256) ↔ (a.val ^^^ b.val).testBit 7 = true := by
    have := xor_lt_256 a.isLt b.isLt; simp [Nat.testBit, Nat.shiftLeft_eq]; omega
  have hab_t := Nat.testBit_xor a.val b.val 7
  by_cases ha128 : a.val <<< 1 >= 256 <;> by_cases hb128 : b.val <<< 1 >= 256
  · have ht1 := ha7.mp ha128; have ht2 := hb7.mp hb128
    have hnot : ¬ ((a.val ^^^ b.val) <<< 1 >= 256) := by rw [hab7, hab_t, ht1, ht2]; decide
    simp only [hnot, ha128, hb128, ↓reduceIte]
    rw [hsh, Nat.xor_assoc, ← Nat.xor_assoc 285, Nat.xor_comm 285 (b.val <<< 1), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · have ht1 := ha7.mp ha128
    have ht2 : b.val.testBit 7 = false := by cases h : b.val.testBit 7; rfl; exact absurd (hb7.mpr h) hb128
    have hyes : ((a.val ^^^ b.val) <<< 1 >= 256) := by rw [hab7, hab_t, ht1, ht2]; decide
    simp only [hyes, ha128, hb128, ↓reduceIte]
    rw [hsh, Nat.xor_assoc, Nat.xor_comm (b.val <<< 1) 285, ← Nat.xor_assoc]
  · have ht1 : a.val.testBit 7 = false := by cases h : a.val.testBit 7; rfl; exact absurd (ha7.mpr h) ha128
    have ht2 := hb7.mp hb128
    have hyes : ((a.val ^^^ b.val) <<< 1 >= 256) := by rw [hab7, hab_t, ht1, ht2]; decide
    simp only [hyes, ha128, hb128, ↓reduceIte]
    rw [hsh, Nat.xor_assoc]
  · have ht1 : a.val.testBit 7 = false := by cases h : a.val.testBit 7; rfl; exact absurd (ha7.mpr h) ha128
    have ht2 : b.val.testBit 7 = false := by cases h : b.val.testBit 7; rfl; exact absurd (hb7.mpr h) hb128
    have hnot : ¬ ((a.val ^^^ b.val) <<< 1 >= 256) := by rw [hab7, hab_t, ht1, ht2]; decide
    simp only [hnot, ha128, hb128, ↓reduceIte]
    exact hsh

theorem f256MulBasis_add (a b : F256) (e : Fin 8) :
    f256MulBasis (f256Add a b) e = f256Add (f256MulBasis a e) (f256MulBasis b e) := by
  unfold f256MulBasis
  match e with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact f256MulX_add a b
  | ⟨2, _⟩ => simp only [f256MulX_add]
  | ⟨3, _⟩ => simp only [f256MulX_add]
  | ⟨4, _⟩ => simp only [f256MulX_add]
  | ⟨5, _⟩ => simp only [f256MulX_add]
  | ⟨6, _⟩ => simp only [f256MulX_add]
  | ⟨7, _⟩ => simp only [f256MulX_add]

theorem f256Add_mul (a b c : F256) : f256Mul (f256Add a b) c = f256Add (f256Mul a c) (f256Mul b c) := by
  unfold f256Mul
  rw [← foldl_f256Add_add]
  apply foldl_f256Add_congr; intro e _
  cases bit256 c e with
  | false => simp [f256Add_zero]
  | true => simp only [↓reduceIte, f256MulBasis_add]

theorem foldl_f256Mul_right {α : Type} (l : List α) (f : α → F256) (c : F256) :
    f256Mul (l.foldl (fun acc x => f256Add acc (f x)) 0) c =
      l.foldl (fun acc x => f256Add acc (f256Mul (f x) c)) 0 := by
  induction l with
  | nil => exact f256Zero_mul c
  | cons a t ih =>
    simp only [List.foldl_cons, f256Zero_add]
    rw [foldl_f256Add_init t f (f a), f256Add_mul, ih]
    rw [foldl_f256Add_init t (fun x => f256Mul (f x) c) (f256Mul (f a) c)]

theorem f256_eq_fold_bits : ∀ x : F256,
    x = (List.finRange 8).foldl (fun acc e => f256Add acc (if bit256 x e then basis256 e else 0)) 0 := by
  decide

theorem f256Mul_comm_basis : ∀ i j : Fin 8, f256Mul (basis256 i) (basis256 j) = f256Mul (basis256 j) (basis256 i) := by decide

theorem f256Mul_comm (a b : F256) : f256Mul a b = f256Mul b a := by
  have h1 : ∀ i : Fin 8, f256Mul (basis256 i) b = f256Mul b (basis256 i) := by
    intro i
    conv => lhs; rw [f256_eq_fold_bits b]
    conv => rhs; rw [f256_eq_fold_bits b]
    rw [foldl_f256Mul_left, foldl_f256Mul_right]
    apply foldl_f256Add_congr; intro j _
    cases bit256 b j with
    | false => simp [f256Mul_zero, f256Zero_mul]
    | true => simp [f256Mul_comm_basis]
  conv => lhs; rw [f256_eq_fold_bits a]
  conv => rhs; rw [f256_eq_fold_bits a]
  rw [foldl_f256Mul_right, foldl_f256Mul_left]
  apply foldl_f256Add_congr; intro i _
  cases bit256 a i with
  | false => simp [f256Mul_zero, f256Zero_mul]
  | true => simp [h1]

theorem f256Mul_assoc_basis : ∀ i j k : Fin 8,
    f256Mul (f256Mul (basis256 i) (basis256 j)) (basis256 k) =
      f256Mul (basis256 i) (f256Mul (basis256 j) (basis256 k)) := by decide

theorem f256Mul_assoc (a b c : F256) : f256Mul (f256Mul a b) c = f256Mul a (f256Mul b c) := by
  have hstep1 : ∀ i j : Fin 8, f256Mul (f256Mul (basis256 i) (basis256 j)) c = f256Mul (basis256 i) (f256Mul (basis256 j) c) := by
    intro i j
    conv => lhs; rw [f256_eq_fold_bits c]
    conv => rhs; rw [f256_eq_fold_bits c]
    rw [foldl_f256Mul_left, foldl_f256Mul_left, foldl_f256Mul_left]
    apply foldl_f256Add_congr; intro k _
    cases bit256 c k with
    | false => simp [f256Mul_zero]
    | true => simp [f256Mul_assoc_basis]
  have hstep2 : ∀ i : Fin 8, f256Mul (f256Mul (basis256 i) b) c = f256Mul (basis256 i) (f256Mul b c) := by
    intro i
    conv => lhs; rw [f256_eq_fold_bits b]
    conv => rhs; rw [f256_eq_fold_bits b]
    rw [foldl_f256Mul_left, foldl_f256Mul_right, foldl_f256Mul_right, foldl_f256Mul_left]
    apply foldl_f256Add_congr; intro j _
    cases bit256 b j with
    | false => simp [f256Mul_zero, f256Zero_mul]
    | true => simp [hstep1]
  conv => lhs; rw [f256_eq_fold_bits a]
  conv => rhs; rw [f256_eq_fold_bits a]
  rw [foldl_f256Mul_right, foldl_f256Mul_right, foldl_f256Mul_right]
  apply foldl_f256Add_congr; intro i _
  cases bit256 a i with
  | false => simp [f256Zero_mul]
  | true => simp [hstep2]

theorem f256Inv_mul : ∀ a : F256, a ≠ 0 → f256Mul (f256Inv a) a = 1 := by decide

theorem f256_no_zero_div (a b : F256) (h : f256Mul a b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (f256Mul (f256Inv a)) h
    rw [← f256Mul_assoc, f256Inv_mul a ha, f256One_mul, f256Mul_zero] at h1
    exact h1

theorem f256Pow_ne_zero (a : F256) (ha : a ≠ 0) : ∀ k : Nat, f256Pow a k ≠ 0
  | 0 => by unfold f256Pow; decide
  | k + 1 => fun h0 => by
    rcases f256_no_zero_div _ _ h0 with h1 | h2
    · exact f256Pow_ne_zero a ha k h1
    · exact ha h2

/-! ### Trace & Embedding Identities over GF(256) -/

theorem f256Tr2_zero : f256Tr2 0 = false := by decide

theorem f256Tr2_add (a b : F256) : f256Tr2 (f256Add a b) = xor (f256Tr2 a) (f256Tr2 b) := by
  have h : ∀ x : F256, f256Tr2 x = bit256 x ⟨5, by decide⟩ := by decide
  rw [h, h, h, bit256_add]

theorem f256Tr4_zero : f256Tr4 0 = 0 := by decide

theorem f4Add_zero_lit (x : F4) : f4Add x 0 = x := f4Add_zero x
theorem f4Zero_add_lit (x : F4) : f4Add 0 x = x := f4Zero_add x
theorem f4Add_self_lit (x : F4) : f4Add x x = 0 := f4Add_self x
theorem f4Zero_mul_lit (x : F4) : f4Mul 0 x = 0 := f4Zero_mul x
theorem f4Tr_zero_lit : f4Tr 0 = false := f4Tr_zero

theorem foldl_f4Add_init_256 {α : Type} (l : List α) (f : α → F4) (init : F4) :
    l.foldl (fun acc x => f4Add acc (f x)) init =
      f4Add init (l.foldl (fun acc x => f4Add acc (f x)) 0) := by
  induction l generalizing init with
  | nil => simp [f4Add_zero_lit]
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (f4Add init (f hd)), ih (f4Add 0 (f hd)), f4Zero_add_lit, f4Add_assoc]

theorem foldl_f4Add_congr_256 {α : Type} (l : List α) (f g : α → F4) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => f4Add acc (f x)) 0 = l.foldl (fun acc x => f4Add acc (g x)) 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [h hd (List.Mem.head _), foldl_f4Add_init_256 tl f, foldl_f4Add_init_256 tl g]
    rw [ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_f4Add_add_256 {α : Type} (l : List α) (f g : α → F4) :
    l.foldl (fun acc x => f4Add acc (f4Add (f x) (g x))) 0 =
      f4Add (l.foldl (fun acc x => f4Add acc (f x)) 0)
            (l.foldl (fun acc x => f4Add acc (g x)) 0) := by
  induction l with
  | nil => simp [f4Add_zero_lit]
  | cons hd tl ih =>
    simp only [List.foldl_cons, f4Zero_add_lit]
    rw [foldl_f4Add_init_256 tl (fun x => f4Add (f x) (g x)), foldl_f4Add_init_256 tl f, foldl_f4Add_init_256 tl g, ih]
    rw [f4Add_assoc, f4Add_assoc]
    congr 1
    rw [← f4Add_assoc (g hd), f4Add_comm (g hd), f4Add_assoc]

theorem f256Tr4_add (a b : F256) : f256Tr4 (f256Add a b) = f4Add (f256Tr4 a) (f256Tr4 b) := by
  have htr : ∀ x : F256, f256Tr4 x =
      (List.finRange 8).foldl (fun acc e => f4Add acc (if bit256 x e then f256Tr4 (basis256 e) else 0)) 0 := by decide
  rw [htr (f256Add a b), htr a, htr b, ← foldl_f4Add_add_256]
  apply foldl_f4Add_congr_256; intro e _
  rw [bit256_add]
  cases bit256 a e <;> cases bit256 b e <;> simp [f4Add_zero_lit, f4Zero_add_lit, f4Add_self_lit]

theorem foldl_f256Tr2 {α : Type} (l : List α) (f : α → F256) :
    f256Tr2 (l.foldl (fun acc x => f256Add acc (f x)) 0) =
      l.foldl (fun acc x => xor acc (f256Tr2 (f x))) false := by
  induction l with
  | nil => exact f256Tr2_zero
  | cons a t ih =>
    simp only [List.foldl_cons, f256Zero_add, xor_false_l]
    rw [foldl_f256Add_init t f (f a), f256Tr2_add, ih, foldl_xor_init t (fun x => f256Tr2 (f x)) (f256Tr2 (f a))]

theorem f256_eq_zero_of_tr2_basis : ∀ x : F256,
    (∀ e : Fin 8, f256Tr2 (f256Mul (basis256 e) x) = false) → x = 0 := by decide

theorem phi256_eq_zero : ∀ vx vz : F4,
    phi256 vx vz = 0 → vx = 0 ∧ vz = 0 := by decide

theorem tr256_phi_identity_basis : ∀ (e k : Fin 8) (vx vz : F4),
    f256Tr2 (f256Mul (basis256 e) (f256Mul (phi256 vx vz) (basis256 k))) =
      f4Tr (f4Add (f4Mul (f256Tr4 (f256Mul (basis256 e) (basis256 k))) vz)
                  (f4Mul (f256Tr4 (f256Mul (f256Mul (basis256 e) beta85) (basis256 k))) vx)) := by decide

theorem tr256_phi_identity (e : Fin 8) (a : F256) (vx vz : F4) :
    f256Tr2 (f256Mul (basis256 e) (f256Mul (phi256 vx vz) a)) =
      f4Tr (f4Add (f4Mul (f256Tr4 (f256Mul (basis256 e) a)) vz)
                  (f4Mul (f256Tr4 (f256Mul (f256Mul (basis256 e) beta85) a)) vx)) := by
  have htr4_fold : ∀ (l : List (Fin 8)) (f : Fin 8 → F256),
      f256Tr4 (l.foldl (fun acc x => f256Add acc (f x)) 0) =
        l.foldl (fun acc x => f4Add acc (f256Tr4 (f x))) 0 := by
    intro l f
    induction l with
    | nil => exact f256Tr4_zero
    | cons hd tl ih =>
      simp only [List.foldl_cons, f256Zero_add, f4Zero_add_lit]
      rw [foldl_f256Add_init tl f (f hd), f256Tr4_add, ih, foldl_f4Add_init_256 tl (fun x => f256Tr4 (f x)) (f256Tr4 (f hd))]
  have hlin_f4 : ∀ (l : List (Fin 8)) (f g : Fin 8 → F4),
      f4Tr (f4Add (f4Mul (l.foldl (fun acc x => f4Add acc (f x)) 0) vz)
                  (f4Mul (l.foldl (fun acc x => f4Add acc (g x)) 0) vx)) =
      l.foldl (fun acc x => xor acc (f4Tr (f4Add (f4Mul (f x) vz) (f4Mul (g x) vx)))) false := by
    intro l f g
    induction l with
    | nil => simp [f4Zero_mul_lit, f4Add_zero_lit, f4Tr_zero_lit]
    | cons hd tl ih =>
      simp only [List.foldl_cons, f4Zero_add_lit, xor_false_l]
      rw [foldl_f4Add_init_256 tl f (f hd), foldl_f4Add_init_256 tl g (g hd), f4Add_mul, f4Add_mul]
      rw [foldl_xor_init tl (fun x => f4Tr (f4Add (f4Mul (f x) vz) (f4Mul (g x) vx)))
            (f4Tr (f4Add (f4Mul (f hd) vz) (f4Mul (g hd) vx)))]
      rw [← ih, ← f4Tr_add]
      congr 1
      rw [f4Add_assoc, f4Add_assoc]
      congr 1
      rw [← f4Add_assoc (f4Mul _ vz), f4Add_comm (f4Mul _ vz), f4Add_assoc]
  conv => lhs; rw [f256_eq_fold_bits a]
  conv => rhs; rw [f256_eq_fold_bits a]
  rw [foldl_f256Mul_left, foldl_f256Mul_left, foldl_f256Tr2]
  rw [foldl_f256Mul_left, foldl_f256Mul_left, htr4_fold, htr4_fold, hlin_f4]
  apply foldl_xor_congr; intro k _
  cases bit256 a k with
  | false => simp [f256Mul_zero, f256Tr2_zero, f256Tr4_zero, f4Zero_mul_lit, f4Add_zero_lit, f4Tr_zero_lit]
  | true => simp [tr256_phi_identity_basis]

/-! ### General Shifted Extended Lagrange-Vandermonde Theorem over GF(256) -/

def polyEval256 : List F256 → F256 → F256
  | [], _ => 0
  | c :: rest, x => f256Add c (f256Mul x (polyEval256 rest x))

def polyMulLin256 (p : List F256) (r : F256) : List F256 :=
  let rec go (prev : F256) : List F256 → List F256
    | [] => [prev]
    | c :: rest => f256Add prev (f256Mul r c) :: go c rest
  go 0 p

theorem polyMulLin256_go_len (prev : F256) (p : List F256) :
    (polyMulLin256.go r prev p).length = p.length + 1 := by
  induction p generalizing prev with
  | nil => rfl
  | cons c rest ih => simp [polyMulLin256.go, ih]

theorem polyMulLin256_len (p : List F256) (r : F256) :
    (polyMulLin256 p r).length = p.length + 1 :=
  polyMulLin256_go_len 0 p

theorem polyMulLin256_go_eval (r x prev : F256) (p : List F256) :
    polyEval256 (polyMulLin256.go r prev p) x =
      f256Add prev (f256Mul (f256Add x r) (polyEval256 p x)) := by
  induction p generalizing prev with
  | nil => simp [polyMulLin256.go, polyEval256, f256Mul_zero, f256Add_zero]
  | cons c rest ih =>
    simp only [polyMulLin256.go, polyEval256]
    rw [ih c]
    rw [f256Mul_add x c, f256Mul_add (f256Add x r) c]
    rw [f256Add_mul x r c, f256Mul_comm r c]
    rw [← f256Mul_assoc x (f256Add x r), f256Mul_comm x (f256Add x r), f256Mul_assoc (f256Add x r) x]
    rw [f256Add_assoc prev (f256Mul c r)]
    congr 1
    rw [← f256Add_assoc (f256Mul c r) (f256Mul x c), f256Add_comm (f256Mul c r) (f256Mul x c)]

theorem polyMulLin256_eval (p : List F256) (r x : F256) :
    polyEval256 (polyMulLin256 p r) x = f256Mul (polyEval256 p x) (f256Add x r) := by
  unfold polyMulLin256
  rw [polyMulLin256_go_eval, f256Zero_add, f256Mul_comm]

def vanishPoly256 : List F256 → List F256
  | [] => [1]
  | r :: rest => polyMulLin256 (vanishPoly256 rest) r

theorem vanishPoly256_len (rs : List F256) : (vanishPoly256 rs).length = rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rest ih => simp [vanishPoly256, polyMulLin256_len, ih]

theorem vanishPoly256_eval_zero_of_mem (rs : List F256) (x : F256) (hx : x ∈ rs) :
    polyEval256 (vanishPoly256 rs) x = 0 := by
  induction rs with
  | nil => contradiction
  | cons r rest ih =>
    simp only [vanishPoly256, polyMulLin256_eval]
    cases hx with
    | head => rw [f256Add_self, f256Mul_zero]
    | tail _ hmem => rw [ih hmem, f256Zero_mul]

theorem vanishPoly256_eval_ne_zero_of_not_mem (rs : List F256) (x : F256) (hx : x ∉ rs) :
    polyEval256 (vanishPoly256 rs) x ≠ 0 := by
  induction rs with
  | nil => simp [vanishPoly256, polyEval256, f256Mul_zero, f256Add_zero]
  | cons r rest ih =>
    simp only [vanishPoly256, polyMulLin256_eval]
    have hne_r : x ≠ r := fun h => hx (h ▸ List.Mem.head _)
    have hnot_rest : x ∉ rest := fun h => hx (List.Mem.tail _ h)
    intro h0
    rcases f256_no_zero_div _ _ h0 with hp | hxr
    · exact ih hnot_rest hp
    · have heq : x = r := by
        have h1 := congrArg (fun z => f256Add z r) hxr
        rw [f256Add_assoc, f256Add_self, f256Add_zero, f256Zero_add] at h1
        exact h1
      exact hne_r heq

theorem vandermonde256_poly_sum_zero {N : Nat} (α : Fin N → F256) (c : Fin N → F256) (p : List F256) (k : Nat)
    (hpow : ∀ m, m < p.length →
      (List.finRange N).foldl (fun acc j => f256Add acc (f256Mul (c j) (f256Pow (α j) (k + m)))) 0 = 0) :
    (List.finRange N).foldl (fun acc j => f256Add acc (f256Mul (c j) (f256Mul (f256Pow (α j) k) (polyEval256 p (α j))))) 0 = 0 := by
  induction p generalizing k with
  | nil =>
    apply foldl_f256Add_zero; intro j _
    simp [polyEval256, f256Mul_zero]
  | cons a rest ih =>
    have h0 := hpow 0 (by simp)
    simp only [Nat.add_zero] at h0
    have hrest : ∀ m, m < rest.length →
        (List.finRange N).foldl (fun acc j => f256Add acc (f256Mul (c j) (f256Pow (α j) ((k + 1) + m)))) 0 = 0 := by
      intro m hm
      have h' := hpow (m + 1) (by simp; omega)
      have heq : k + (m + 1) = (k + 1) + m := by omega
      rw [← heq]; exact h'
    have hih := ih (k + 1) hrest
    have hsplit : (List.finRange N).foldl (fun acc j =>
        f256Add acc (f256Mul (c j) (f256Mul (f256Pow (α j) k) (polyEval256 (a :: rest) (α j))))) 0 =
      (List.finRange N).foldl (fun acc j =>
        f256Add acc (f256Add (f256Mul a (f256Mul (c j) (f256Pow (α j) k)))
                             (f256Mul (c j) (f256Mul (f256Pow (α j) (k + 1)) (polyEval256 rest (α j)))))) 0 := by
      apply foldl_f256Add_congr; intro j _
      simp only [polyEval256, f256Pow]
      rw [f256Mul_add, f256Mul_add]
      congr 1
      · rw [f256Mul_comm (f256Pow (α j) k) a, ← f256Mul_assoc (c j) a, f256Mul_comm (c j) a, f256Mul_assoc]
      · rw [← f256Mul_assoc (f256Pow (α j) k) (α j)]
    rw [hsplit, foldl_f256Add_add, ← foldl_f256Mul_left, h0, f256Mul_zero, hih, f256Add_zero]

theorem foldl_f256Add_single {α : Type} (l : List α) (f : α → F256) (j0 : α)
    (hmem : j0 ∈ l) (hnodup : l.Nodup) (hzero : ∀ j ∈ l, j ≠ j0 → f j = 0) :
    l.foldl (fun acc j => f256Add acc (f j)) 0 = f j0 := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.foldl_cons, f256Zero_add]
    rw [foldl_f256Add_init t f (f a)]
    by_cases haj : a = j0
    · subst haj
      have ht : t.foldl (fun acc j => f256Add acc (f j)) 0 = 0 :=
        foldl_f256Add_zero t f (fun j hj => hzero j (List.Mem.tail _ hj) (fun heq => hnodup.1 (heq ▸ hj)))
      rw [ht, f256Add_zero]
    · have htl : j0 ∈ t := by
        cases hmem with
        | head => exact absurd rfl haj
        | tail _ h => exact h
      have ha : f a = 0 := hzero a (List.Mem.head _) haj
      rw [ha, f256Zero_add]
      exact ih htl hnodup.2 (fun j hj => hzero j (List.Mem.tail _ hj))

/-- GENERAL SHIFTED VANDERMONDE WEIGHT BOUND OVER GF(256). -/
theorem gf256_shifted_vandermonde_weight_ge {N : Nat} (α : Fin N → F256)
    (hinj : ∀ i j : Fin N, α i = α j → i = j)
    (hαnz : ∀ j : Fin N, α j ≠ 0)
    (c : Fin N → F256) (lo d : Nat)
    (hpow : ∀ m, m < d - 1 →
      (List.finRange N).foldl (fun acc j => f256Add acc (f256Mul (c j) (f256Pow (α j) (lo + m)))) 0 = 0)
    (hnz : ∃ j0 : Fin N, c j0 ≠ 0) :
    d ≤ ((List.finRange N).filter (fun j => c j != 0)).length := by
  by_cases hle : d ≤ ((List.finRange N).filter (fun j => c j != 0)).length
  · exact hle
  · exfalso
    rcases hnz with ⟨j0, hj0_nz⟩
    let supp := (List.finRange N).filter (fun j => c j != 0)
    have hj0_mem : j0 ∈ supp :=
      List.mem_filter.mpr ⟨List.mem_finRange j0, beq_eq_false_iff_ne.mpr hj0_nz |> fun h => by simp [bne, h]⟩
    have hsupp_nodup : supp.Nodup := (List.nodup_finRange N).filter _
    let others := supp.erase j0
    have hsupp_lt : supp.length < d := Nat.lt_of_not_ge hle
    have hlen_others : others.length + 1 = supp.length := by
      change (supp.erase j0).length + 1 = supp.length
      rw [List.length_erase_of_mem hj0_mem]
      have hpos : 0 < supp.length := List.length_pos_of_mem hj0_mem
      omega
    let roots := others.map α
    let p := vanishPoly256 roots
    have hp_len : p.length ≤ d - 1 := by
      change (vanishPoly256 (others.map α)).length ≤ d - 1
      rw [vanishPoly256_len, List.length_map]
      omega
    have hsum0 : (List.finRange N).foldl (fun acc j => f256Add acc (f256Mul (c j) (f256Mul (f256Pow (α j) lo) (polyEval256 p (α j))))) 0 = 0 :=
      vandermonde256_poly_sum_zero α c p lo (fun m hm => hpow m (Nat.lt_of_lt_of_le hm hp_len))
    have hsingle : (List.finRange N).foldl (fun acc j => f256Add acc (f256Mul (c j) (f256Mul (f256Pow (α j) lo) (polyEval256 p (α j))))) 0 =
        f256Mul (c j0) (f256Mul (f256Pow (α j0) lo) (polyEval256 p (α j0))) := by
      apply foldl_f256Add_single (List.finRange N) _ j0 (List.mem_finRange j0) (List.nodup_finRange N)
      intro j _ hjne
      by_cases hcj : c j = 0
      · rw [hcj, f256Zero_mul]
      · have hj_supp : j ∈ supp :=
          List.mem_filter.mpr ⟨List.mem_finRange j, beq_eq_false_iff_ne.mpr hcj |> fun h => by simp [bne, h]⟩
        have hj_others : j ∈ others := (mem_erase_iff_nodup hsupp_nodup).mpr ⟨hjne, hj_supp⟩
        have hj_root : α j ∈ roots := List.mem_map.mpr ⟨j, hj_others, rfl⟩
        rw [vanishPoly256_eval_zero_of_mem roots (α j) hj_root, f256Mul_zero, f256Mul_zero]
    rw [hsingle] at hsum0
    have hj0_not_root : α j0 ∉ roots := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨j, hj_oth, heq⟩
      have hjeq : j = j0 := hinj j j0 heq
      subst hjeq
      exact ((mem_erase_iff_nodup hsupp_nodup).mp hj_oth).1 rfl
    have hp_nz : polyEval256 p (α j0) ≠ 0 :=
      vanishPoly256_eval_ne_zero_of_not_mem roots (α j0) hj0_not_root
    have hpow_nz : f256Pow (α j0) lo ≠ 0 := f256Pow_ne_zero (α j0) (hαnz j0) lo
    rcases f256_no_zero_div _ _ hsum0 with h1 | h2
    · exact hj0_nz h1
    · rcases f256_no_zero_div _ _ h2 with h3 | h4
      · exact hpow_nz h3
      · exact hp_nz h4

/-! ### Bridge to Q4StabCode N r -/

@[inline] def maskBit256 (mask : UInt64) (i : Nat) : Bool :=
  ((mask >>> UInt64.ofNat i) &&& 1) == 1

def combRow256 {N r : Nat} (S : Q4StabCode N r) (mask : UInt64) : Q4Vec N :=
  { vx := fun j => (List.finRange r).foldl (fun acc i => if maskBit256 mask i.val then f4Add acc (S.hx i j) else acc) 0
    vz := fun j => (List.finRange r).foldl (fun acc i => if maskBit256 mask i.val then f4Add acc (S.hz i j) else acc) 0 }

theorem q4Symp_combRow256_zero {N r : Nat} (S : Q4StabCode N r) (mask : UInt64) (v : Q4Vec N)
    (hv : S.isCentralizer v) : q4Symp (combRow256 S mask) v = false := by
  have hfold_init : ∀ (l' : List (Fin r)) (f : Fin r → F4) (init : F4),
      l'.foldl (fun acc i => if maskBit256 mask i.val then f4Add acc (f i) else acc) init =
      f4Add init (l'.foldl (fun acc i => if maskBit256 mask i.val then f4Add acc (f i) else acc) 0) := by
    intro l' f
    induction l' with
    | nil => intro init; simp [f4Add_zero_lit]
    | cons b tb iht =>
      intro init; simp only [List.foldl_cons]
      cases maskBit256 mask b.val with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact iht init
      | true =>
        simp only [↓reduceIte]
        rw [iht (f4Add init (f b)), iht (f4Add 0 (f b)), f4Zero_add_lit, f4Add_assoc]
  have hlin : ∀ (l : List (Fin r)),
      q4Symp
        { vx := fun j => l.foldl (fun acc i => if maskBit256 mask i.val then f4Add acc (S.hx i j) else acc) 0
          vz := fun j => l.foldl (fun acc i => if maskBit256 mask i.val then f4Add acc (S.hz i j) else acc) 0 } v =
      l.foldl (fun acc i => xor acc (if maskBit256 mask i.val then q4Symp (S.row i) v else false)) false := by
    intro l
    induction l with
    | nil =>
      unfold q4Symp foldXorFin
      exact foldl_xor_false (List.finRange N) _ (fun j _ => by
        change f4Tr (f4Add (f4Mul 0 (v.vz j)) (f4Mul 0 (v.vx j))) = false
        rw [f4Zero_mul_lit, f4Zero_mul_lit, f4Add_zero_lit, f4Tr_zero_lit])
    | cons a t ih =>
      simp only [List.foldl_cons, xor_false_l]
      rw [foldl_xor_init t (fun i => if maskBit256 mask i.val then q4Symp (S.row i) v else false)]
      rw [← ih]
      cases hma : maskBit256 mask a.val with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, xor_false_l]
      | true =>
        simp only [↓reduceIte, f4Zero_add_lit]
        unfold q4Symp foldXorFin
        rw [← foldl_xor_add (List.finRange N)]
        apply foldl_xor_congr (List.finRange N)
        intro j _
        simp only [Q4StabCode.row]
        rw [hfold_init t (fun i => S.hx i j) (S.hx a j), hfold_init t (fun i => S.hz i j) (S.hz a j)]
        rw [f4Add_mul, f4Add_mul, ← f4Tr_add]
        congr 1
        rw [f4Add_assoc, f4Add_assoc]
        congr 1
        rw [← f4Add_assoc (f4Mul _ (v.vz j)), f4Add_comm (f4Mul _ (v.vz j)), f4Add_assoc]
  unfold combRow256
  rw [hlin (List.finRange r)]
  apply foldl_xor_false (List.finRange r)
  intro i _
  cases maskBit256 mask i.val <;> simp [hv i]

def vandermondeRow256 {N : Nat} (α : Fin N → F256) (m : Nat) (e : Fin 8) : Q4Vec N :=
  { vx := fun j => f256Tr4 (f256Mul (basis256 e) (f256Pow (α j) m))
    vz := fun j => f256Tr4 (f256Mul (f256Mul (basis256 e) beta85) (f256Pow (α j) m)) }

def vandermonde256CertCheck {N r : Nat} (α : Fin N → F256) (S : Q4StabCode N r) (lo d : Nat)
    (coeffs : Fin (d - 1) → Fin 8 → UInt64) : Bool :=
  (List.finRange (d - 1)).all (fun m =>
    (List.finRange 8).all (fun e =>
      let cr := combRow256 S (coeffs m e)
      let vr := vandermondeRow256 α (lo + m.val) e
      (List.finRange N).all (fun j => (cr.vx j == vr.vx j) && (cr.vz j == vr.vz j))))

theorem Q4StabCode.pure_distance_of_gf256_vandermonde {N r lo d : Nat}
    (α : Fin N → F256)
    (hinj : ∀ i j : Fin N, α i = α j → i = j)
    (hαnz : ∀ j : Fin N, α j ≠ 0)
    (S : Q4StabCode N r)
    (coeffs : Fin (d - 1) → Fin 8 → UInt64)
    (hcert : vandermonde256CertCheck α S lo d coeffs = true) :
    S.isPureDistanceGe d := by
  intro v hv_nz hv_cent
  let c : Fin N → F256 := fun j => phi256 (v.vx j) (v.vz j)
  have hpow : ∀ m, m < d - 1 →
      (List.finRange N).foldl (fun acc j => f256Add acc (f256Mul (c j) (f256Pow (α j) (lo + m)))) 0 = 0 := by
    intro m hm
    apply f256_eq_zero_of_tr2_basis
    intro e
    rw [foldl_f256Mul_left, foldl_f256Tr2]
    unfold vandermonde256CertCheck at hcert
    rw [List.all_eq_true] at hcert
    have hm' := hcert ⟨m, hm⟩ (List.mem_finRange ⟨m, hm⟩)
    rw [List.all_eq_true] at hm'
    have he' := hm' e (List.mem_finRange e)
    rw [List.all_eq_true] at he'
    have hrow_zero := q4Symp_combRow256_zero S (coeffs ⟨m, hm⟩ e) v hv_cent
    refine Eq.trans ?_ hrow_zero
    unfold q4Symp foldXorFin
    apply foldl_xor_congr (List.finRange N)
    intro j _
    have hj := he' j (List.mem_finRange j)
    rw [Bool.and_eq_true] at hj
    have hvx : (combRow256 S (coeffs ⟨m, hm⟩ e)).vx j = (vandermondeRow256 α (lo + m) e).vx j := beq_iff_eq.mp hj.1
    have hvz : (combRow256 S (coeffs ⟨m, hm⟩ e)).vz j = (vandermondeRow256 α (lo + m) e).vz j := beq_iff_eq.mp hj.2
    rw [hvx, hvz]
    exact tr256_phi_identity e (f256Pow (α j) (lo + m)) (v.vx j) (v.vz j)
  have hc_nz : ∃ j0 : Fin N, c j0 ≠ 0 := by
    rcases hv_nz with ⟨j0, hj0⟩
    refine ⟨j0, ?_⟩
    intro h0
    have ⟨hx0, hz0⟩ := phi256_eq_zero (v.vx j0) (v.vz j0) h0
    cases hj0 with
    | inl h => exact h hx0
    | inr h => exact h hz0
  have hwt : q4Weight v = ((List.finRange N).filter (fun j => c j != 0)).length := by
    unfold q4Weight
    congr 1
    apply List.filter_congr
    intro j _
    simp only [Q4Vec.isZeroAt, c]
    have hiff : ∀ (vx vz : F4), (!((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩))) = (phi256 vx vz != 0) := by decide
    exact hiff (v.vx j) (v.vz j)
  rw [hwt]
  exact gf256_shifted_vandermonde_weight_ge α hinj hαnz c lo d hpow hc_nz

end QECCProof.GF256
