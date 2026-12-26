/-
  QECCProof/FastCheckQ4Wide.lean
  128-bit GMP bit-sliced pure-kernel checkers for quaternary stabilizer codes
  of length n <= 128 (covering BE length-85, [[91,79,5]]_4, EGLOO [[97,73,8]]_4,
  and all punctured children up to length 97), plus fast bit-sliced GF(256)
  Vandermonde checkers.
  ZERO sorry, ZERO native_decide, ZERO Mathlib.
-/
import QECCProof.FastCheckQ4
import QECCProof.GF256Lagrange

namespace QECCProof.Q4.FastWide

open QECCProof.Q4
open QECCProof.Q4.Fast
open QECCProof.GF256

/-- Bit-sliced commutativity check for arbitrary length n <= 128 using `parityPow2 7`. -/
def fastCommCheck128 (n r : Nat) (x0 x1 z0 z1 : Fin r → Nat) : Bool :=
  (List.finRange r).all (fun i =>
    (x0 i < 2 ^ n) && (x1 i < 2 ^ n) && (z0 i < 2 ^ n) && (z1 i < 2 ^ n) &&
    (List.finRange r).all (fun k =>
      if i.val < k.val then
        !(parityPow2 7 (sympMask (x0 i) (x1 i) (z0 i) (z1 i) (x0 k) (x1 k) (z0 k) (z1 k)))
      else true))

theorem commuting_of_fastCommCheck128 {n r : Nat} (hn : n ≤ 128)
    (x0 x1 z0 z1 : Fin r → Nat)
    (h : fastCommCheck128 n r x0 x1 z0 z1 = true) :
    (mkBitSlicedCode n r x0 x1 z0 z1).commuting := by
  have hpair : ∀ i k : Fin r, i.val < k.val →
      q4Symp ((mkBitSlicedCode n r x0 x1 z0 z1).row i) ((mkBitSlicedCode n r x0 x1 z0 z1).row k) = false := by
    intro i k hik
    unfold fastCommCheck128 at h
    rw [List.all_eq_true] at h
    have hi := h i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have hinner := hi.2
    rw [List.all_eq_true] at hinner
    have hik_b := hinner k (List.mem_finRange k)
    simp only [hik, ↓reduceIte, Bool.not_eq_true'] at hik_b
    unfold q4Symp
    have hlt := sympMask_lt_two_pow (vx0 := x0 k) (vx1 := x1 k) (vz0 := z0 k) (vz1 := z1 k)
      hi.1.1.1.1 hi.1.1.1.2 hi.1.1.2 hi.1.2
    rw [parityPow2_eq_foldXorFin (k := 7) (by omega) _ hlt _ (fun j => by
      simp only [Q4StabCode.row, mkBitSlicedCode]
      exact (testBit_sympMask (x0 i) (x1 i) (z0 i) (z1 i) (x0 k) (x1 k) (z0 k) (z1 k) j.val).symm)]
    exact hik_b
  intro i k
  by_cases hlt : i.val < k.val
  · exact hpair i k hlt
  · by_cases hgt : k.val < i.val
    · rw [q4Symp_symm]; exact hpair k i hgt
    · have heq : i = k := Fin.ext (by omega)
      subst heq
      exact q4Symp_self _

/-- Row-XOR combiner using UInt64 mask for GF(256) Vandermonde checks. -/
def xorRows256 {r : Nat} (mask : UInt64) (rows : Fin r → Nat) : Nat :=
  (List.finRange r).foldl (fun acc i => if maskBit256 mask i.val then acc ^^^ rows i else acc) 0

theorem foldl_mkF4Bits_xor256 {r : Nat} (l : List (Fin r)) (mask : UInt64)
    (r0 r1 : Fin r → Nat) (j : Nat) (a0 a1 : Nat) :
    l.foldl (fun acc i => if maskBit256 mask i.val then f4Add acc (mkF4Bits ((r0 i).testBit j) ((r1 i).testBit j)) else acc)
            (mkF4Bits (a0.testBit j) (a1.testBit j)) =
      mkF4Bits
        ((l.foldl (fun acc i => if maskBit256 mask i.val then acc ^^^ r0 i else acc) a0).testBit j)
        ((l.foldl (fun acc i => if maskBit256 mask i.val then acc ^^^ r1 i else acc) a1).testBit j) := by
  induction l generalizing a0 a1 with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    cases maskBit256 mask hd.val with
    | false => exact ih a0 a1
    | true =>
      simp only [↓reduceIte, f4Add_mkF4Bits]
      rw [← Nat.testBit_xor a0 (r0 hd) j, ← Nat.testBit_xor a1 (r1 hd) j]
      exact ih (a0 ^^^ r0 hd) (a1 ^^^ r1 hd)

def fastVandermonde256Check {N r : Nat} (α : Fin N → F256)
    (x0 x1 z0 z1 : Fin r → Nat) (lo d : Nat)
    (coeffs : Fin (d - 1) → Fin 8 → UInt64) : Bool :=
  (List.finRange (d - 1)).all (fun m =>
    (List.finRange 8).all (fun e =>
      let rx0 := xorRows256 (coeffs m e) x0
      let rx1 := xorRows256 (coeffs m e) x1
      let rz0 := xorRows256 (coeffs m e) z0
      let rz1 := xorRows256 (coeffs m e) z1
      (List.finRange N).all (fun j =>
        let vr := vandermondeRow256 α (lo + m.val) e
        (mkF4Bits (rx0.testBit j.val) (rx1.testBit j.val) == vr.vx j) &&
        (mkF4Bits (rz0.testBit j.val) (rz1.testBit j.val) == vr.vz j))))

theorem pure_distance_of_fastVandermonde256Check {N r lo d : Nat}
    (α : Fin N → F256)
    (hinj : ∀ i j : Fin N, α i = α j → i = j)
    (hαnz : ∀ j : Fin N, α j ≠ 0)
    (x0 x1 z0 z1 : Fin r → Nat) (coeffs : Fin (d - 1) → Fin 8 → UInt64)
    (h : fastVandermonde256Check α x0 x1 z0 z1 lo d coeffs = true) :
    (mkBitSlicedCode N r x0 x1 z0 z1).isPureDistanceGe d := by
  apply QECCProof.GF256.Q4StabCode.pure_distance_of_gf256_vandermonde α hinj hαnz _ coeffs
  unfold vandermonde256CertCheck
  rw [List.all_eq_true]; intro m _
  rw [List.all_eq_true]; intro e _
  rw [List.all_eq_true]; intro j _
  unfold fastVandermonde256Check at h
  rw [List.all_eq_true] at h
  have hm := h m (List.mem_finRange m)
  rw [List.all_eq_true] at hm
  have he := hm e (List.mem_finRange e)
  rw [List.all_eq_true] at he
  have hj := he j (List.mem_finRange j)
  have hx := foldl_mkF4Bits_xor256 (List.finRange r) (coeffs m e) x0 x1 j.val 0 0
  have hz := foldl_mkF4Bits_xor256 (List.finRange r) (coeffs m e) z0 z1 j.val 0 0
  simp only [Nat.zero_testBit] at hx hz
  change ((combRow256 (mkBitSlicedCode N r x0 x1 z0 z1) (coeffs m e)).vx j == (vandermondeRow256 α (lo + m.val) e).vx j) &&
         ((combRow256 (mkBitSlicedCode N r x0 x1 z0 z1) (coeffs m e)).vz j == (vandermondeRow256 α (lo + m.val) e).vz j) = true
  unfold combRow256 mkBitSlicedCode
  simp only
  have hz0 : (0 : F4) = mkF4Bits false false := rfl
  rw [Bool.and_eq_true] at hj ⊢
  constructor
  · change (List.foldl (fun acc i => if maskBit256 (coeffs m e) i.val then f4Add acc (mkF4Bits ((x0 i).testBit j.val) ((x1 i).testBit j.val)) else acc) (0 : F4) (List.finRange r) == (vandermondeRow256 α (lo + m.val) e).vx j) = true
    rw [hz0, hx]; exact hj.1
  · change (List.foldl (fun acc i => if maskBit256 (coeffs m e) i.val then f4Add acc (mkF4Bits ((z0 i).testBit j.val) ((z1 i).testBit j.val)) else acc) (0 : F4) (List.finRange r) == (vandermondeRow256 α (lo + m.val) e).vz j) = true
    rw [hz0, hz]; exact hj.2

end QECCProof.Q4.FastWide
