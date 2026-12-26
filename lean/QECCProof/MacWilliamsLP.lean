/-
  QECCProof/MacWilliamsLP.lean
  Standalone (Mathlib-free) formalization of:
    1. General (possibly degenerate) stabilizer distance `Q4StabCode.isDistanceGe`
       and its subsumption by `Q4StabCode.isPureDistanceGe`.
    2. Structural finite sums over `Fin r -> Bool` and `Q4Vec n`.
    3. Exact MacWilliams identity for arbitrary commuting, full-rank quaternary
       stabilizer codes:
         2^r * B_i = sum_{j=0}^n K_i(j; n, 16) * A_j
       proved via elementary character orthogonality and commuting linear
       Krawtchouk step operators (O(n * d) kernel evaluation, zero binomials).
    4. Exact integer Delsarte LP infeasibility theorem: if `mu : Fin d -> Int`
       satisfies `g_0 < 0` and `forall j in 1..n, g_j <= 0`, then NO commuting,
       full-rank [[n, n - r/2, >= d]]_4 stabilizer code (pure OR degenerate) exists.

  Every theorem is kernel-verified with ZERO `sorry` and ZERO `native_decide`.
-/
import QECCProof.StabilizerQ4

namespace QECCProof.Q4

/-! ### 1. General Stabilizer Rowspace and Minimum Distance (Pure or Degenerate) -/

/-- Exact F2-linear combination of rows of `S` selected by `c : Fin r -> Bool`,
    matching the foldl definition used in `Q4StabCode.fullRank`. -/
def Q4StabCode.combine {n r : Nat} (S : Q4StabCode n r) (c : Fin r → Bool) : Q4Vec n :=
  { vx := fun j => (List.finRange r).foldl (fun acc i => if c i then f4Add acc (S.hx i j) else acc) ⟨0, by decide⟩
    vz := fun j => (List.finRange r).foldl (fun acc i => if c i then f4Add acc (S.hz i j) else acc) ⟨0, by decide⟩ }

/-- Membership in the F2-linear stabilizer subgroup S = row_F2(H). -/
def Q4StabCode.inRowSpace {n r : Nat} (S : Q4StabCode n r) (v : Q4Vec n) : Prop :=
  ∃ c : Fin r → Bool, v = S.combine c

/-- General (possibly degenerate) quantum minimum distance >= d:
    every centralizer operator in S^perp \ S has symplectic weight >= d. -/
def Q4StabCode.isDistanceGe {n r : Nat} (S : Q4StabCode n r) (d : Nat) : Prop :=
  ∀ v : Q4Vec n, S.isCentralizer v → ¬ S.inRowSpace v → d ≤ q4Weight v

/-- Equality of Q4Vec via coordinate equality. -/
theorem Q4Vec.ext_iff {n : Nat} (u v : Q4Vec n) :
    u = v ↔ (∀ j : Fin n, u.vx j = v.vx j ∧ u.vz j = v.vz j) := by
  constructor
  · intro h; subst h; intro j; exact ⟨rfl, rfl⟩
  · intro h
    cases u with
    | mk ux uz =>
      cases v with
      | mk vx vz =>
        have h1 : ux = vx := funext (fun j => (h j).1)
        have h2 : uz = vz := funext (fun j => (h j).2)
        subst h1; subst h2; rfl

/-- Decidable equality on Q4Vec n. -/
def q4VecEq {n : Nat} (u v : Q4Vec n) : Bool :=
  (List.finRange n).all (fun j => (u.vx j == v.vx j) && (u.vz j == v.vz j))

theorem q4VecEq_eq_true {n : Nat} (u v : Q4Vec n) :
    q4VecEq u v = true ↔ u = v := by
  unfold q4VecEq
  rw [List.all_eq_true, Q4Vec.ext_iff]
  constructor
  · intro h j
    have hj := h j (List.mem_finRange j)
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    exact hj
  · intro h j _
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact h j

/-- Helper: foldl of conditional f4Add shifts initial accumulator. -/
theorem foldl_f4Add_init {α : Type} (l : List α) (c : α → Bool) (f : α → F4) (init : F4) :
    l.foldl (fun acc x => if c x then f4Add acc (f x) else acc) init =
      f4Add init (l.foldl (fun acc x => if c x then f4Add acc (f x) else acc) ⟨0, by decide⟩) := by
  induction l generalizing init with
  | nil => exact (f4Add_zero init).symm
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases c a with
    | false => exact ih init
    | true =>
      simp only [↓reduceIte]
      rw [ih (f4Add init (f a)), ih (f4Add ⟨0, by decide⟩ (f a)), f4Zero_add, f4Add_assoc]

theorem foldl_f4Add_false {α : Type} (l : List α) (f : α → F4) :
    l.foldl (fun acc x => if (false : Bool) then f4Add acc (f x) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  induction l with
  | nil => rfl
  | cons _ t ih => exact ih

theorem foldl_f4Add_xor {α : Type} (l : List α) (c1 c2 : α → Bool) (f : α → F4) :
    l.foldl (fun acc x => if xor (c1 x) (c2 x) then f4Add acc (f x) else acc) ⟨0, by decide⟩ =
      f4Add (l.foldl (fun acc x => if c1 x then f4Add acc (f x) else acc) ⟨0, by decide⟩)
            (l.foldl (fun acc x => if c2 x then f4Add acc (f x) else acc) ⟨0, by decide⟩) := by
  induction l with
  | nil => exact (f4Add_zero ⟨0, by decide⟩).symm
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases h1 : c1 a <;> cases h2 : c2 a
    · exact ih
    · simp only [Bool.xor_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, f4Zero_add]
      rw [foldl_f4Add_init t (fun x => xor (c1 x) (c2 x)) f (f a),
          foldl_f4Add_init t c2 f (f a), ih,
          f4Add_comm (f a), f4Add_assoc, f4Add_comm _ (f a)]
    · simp only [Bool.xor_false, ↓reduceIte, Bool.false_eq_true, f4Zero_add]
      rw [foldl_f4Add_init t (fun x => xor (c1 x) (c2 x)) f (f a),
          foldl_f4Add_init t c1 f (f a), ih, f4Add_assoc]
    · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, f4Zero_add]
      rw [foldl_f4Add_init t c1 f (f a), foldl_f4Add_init t c2 f (f a), ih]
      -- f4Add (f4Add x A) (f4Add x B) = f4Add A B
      have hcancel : ∀ x A B : F4, f4Add (f4Add x A) (f4Add x B) = f4Add A B := by decide
      rw [hcancel]

theorem Q4StabCode.combine_false {n r : Nat} (S : Q4StabCode n r) :
    S.combine (fun _ => false) = Q4Vec.zero n := by
  rw [Q4Vec.ext_iff]
  intro j
  exact ⟨foldl_f4Add_false _ _, foldl_f4Add_false _ _⟩

theorem Q4StabCode.zero_inRowSpace {n r : Nat} (S : Q4StabCode n r) :
    S.inRowSpace (Q4Vec.zero n) :=
  ⟨fun _ => false, (S.combine_false).symm⟩

theorem Q4StabCode.isDistanceGe_of_isPureDistanceGe {n r d : Nat} (S : Q4StabCode n r)
    (hpure : S.isPureDistanceGe d) : S.isDistanceGe d := by
  intro v hcent hnotin
  have hnz : v.isNonzero := by
    by_cases h : v.isNonzero
    · exact h
    · exfalso; apply hnotin
      have hv0 : v = Q4Vec.zero n := by
        rw [Q4Vec.ext_iff]
        intro j
        by_cases hx : v.vx j = ⟨0, by decide⟩
        · by_cases hz : v.vz j = ⟨0, by decide⟩
          · exact ⟨hx, hz⟩
          · exact absurd ⟨j, Or.inr hz⟩ h
        · exact absurd ⟨j, Or.inl hx⟩ h
      rw [hv0]
      exact S.zero_inRowSpace
  exact hpure v hnz hcent

/-- Full rank implies `S.combine` is injective on `Fin r -> Bool`. -/
theorem Q4StabCode.combine_inj {n r : Nat} (S : Q4StabCode n r) (hfull : S.fullRank)
    (c1 c2 : Fin r → Bool) (heq : S.combine c1 = S.combine c2) : c1 = c2 := by
  have hzero : ∀ j : Fin n,
      (List.finRange r).foldl (fun acc i => if xor (c1 i) (c2 i) then f4Add acc (S.hx i j) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
      (List.finRange r).foldl (fun acc i => if xor (c1 i) (c2 i) then f4Add acc (S.hz i j) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
    intro j
    have hj := (Q4Vec.ext_iff _ _).mp heq j
    rw [foldl_f4Add_xor, foldl_f4Add_xor]
    constructor
    · change f4Add ((S.combine c1).vx j) ((S.combine c2).vx j) = ⟨0, by decide⟩
      rw [hj.1, f4Add_self]
    · change f4Add ((S.combine c1).vz j) ((S.combine c2).vz j) = ⟨0, by decide⟩
      rw [hj.2, f4Add_self]
  have hxor := hfull (fun i => xor (c1 i) (c2 i)) hzero
  funext i
  have hi := hxor i
  cases h1 : c1 i <;> cases h2 : c2 i <;> simp [h1, h2] at hi ⊢

/-- Linearity of `q4Symp` with respect to `S.combine`. -/
theorem q4Symp_combine_left {n r : Nat} (S : Q4StabCode n r) (c : Fin r → Bool) (v : Q4Vec n) :
    q4Symp (S.combine c) v = foldXorFin (fun i => c i && q4Symp (S.row i) v) := by
  unfold q4Symp Q4StabCode.combine Q4StabCode.row
  have hterm : ∀ j : Fin n,
      f4Tr (f4Add
        (f4Mul ((List.finRange r).foldl (fun acc i => if c i then f4Add acc (S.hx i j) else acc) ⟨0, by decide⟩) (v.vz j))
        (f4Mul ((List.finRange r).foldl (fun acc i => if c i then f4Add acc (S.hz i j) else acc) ⟨0, by decide⟩) (v.vx j))) =
      foldXorFin (fun i => c i && f4Tr (f4Add (f4Mul (S.hx i j) (v.vz j)) (f4Mul (S.hz i j) (v.vx j)))) := by
    intro j
    unfold foldXorFin
    generalize List.finRange r = l
    induction l with
    | nil =>
      simp only [List.foldl_nil]
      rw [f4Zero_mul, f4Zero_mul, f4Add_zero, f4Tr_zero]
    | cons a t ih =>
      simp only [List.foldl_cons, xor_false_l]
      cases hca : c a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        rw [foldl_xor_init t, xor_false_l]
        exact ih
      | true =>
        simp only [↓reduceIte, Bool.true_and, f4Zero_add]
        rw [foldl_f4Add_init t c (fun i => S.hx i j) (S.hx a j),
            foldl_f4Add_init t c (fun i => S.hz i j) (S.hz a j),
            foldl_xor_init t]
        rw [f4Add_mul, f4Add_mul]
        -- rearrange f4Add (f4Add A B) (f4Add C D) = f4Add (f4Add A C) (f4Add B D)
        have hrearr : ∀ A B C D : F4, f4Add (f4Add A B) (f4Add C D) = f4Add (f4Add A C) (f4Add B D) := by decide
        rw [hrearr, f4Tr_add, ih]
  unfold foldXorFin
  rw [foldl_xor_congr (List.finRange n) _ _ (fun j _ => hterm j)]
  unfold foldXorFin
  rw [foldl_xor_swap (List.finRange n) (List.finRange r)]
  apply foldl_xor_congr (List.finRange r)
  intro i _
  cases hci : c i with
  | false =>
    simp only [Bool.false_and]
    exact foldl_xor_false (List.finRange n) _ (fun _ _ => rfl)
  | true =>
    simp only [Bool.true_and]

theorem q4Symp_comm_mw {n : Nat} (u v : Q4Vec n) : q4Symp u v = q4Symp v u := by
  unfold q4Symp foldXorFin
  apply foldl_xor_congr (List.finRange n)
  intro j _
  rw [f4Add_comm, f4Mul_comm (u.vz j) (v.vx j), f4Mul_comm (u.vx j) (v.vz j)]

/-- Commuting implies every element of `S` is in `S^perp`. -/
theorem Q4StabCode.combine_isCentralizer {n r : Nat} (S : Q4StabCode n r)
    (hcomm : S.commuting) (c : Fin r → Bool) :
    S.isCentralizer (S.combine c) := by
  intro i
  rw [q4Symp_comm_mw, q4Symp_combine_left]
  unfold foldXorFin
  apply foldl_xor_false
  intro k _
  rw [hcomm k i, Bool.and_false]

/-! ### 2. Structural Finite Sums over `Fin r -> Bool` and `Q4Vec n` -/

/-- Sign character `(-1)^b` in Int. -/
@[inline] def signBool (b : Bool) : Int := if b then -1 else 1

theorem signBool_xor (a b : Bool) : signBool (xor a b) = signBool a * signBool b := by
  cases a <;> cases b <;> decide

/-- Prepend a Boolean to `Fin r -> Bool`. -/
def consBool {r : Nat} (b : Bool) (c : Fin r → Bool) : Fin (r + 1) → Bool :=
  fun i => match i with
  | ⟨0, _⟩ => b
  | ⟨k + 1, hk⟩ => c ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Sum of `f : (Fin r -> Bool) -> Int` over all `2^r` Boolean vectors. -/
def sumBoolFun : (r : Nat) → ((Fin r → Bool) → Int) → Int
  | 0, f => f (fun i => i.elim0)
  | r + 1, f => sumBoolFun r (fun c => f (consBool false c)) + sumBoolFun r (fun c => f (consBool true c))

theorem sumBoolFun_congr {r : Nat} (f g : (Fin r → Bool) → Int) (h : ∀ c, f c = g c) :
    sumBoolFun r f = sumBoolFun r g := by
  induction r with
  | zero => exact h _
  | succ r ih =>
    unfold sumBoolFun
    rw [ih _ _ (fun c => h (consBool false c)), ih _ _ (fun c => h (consBool true c))]

theorem sumBoolFun_add {r : Nat} (f g : (Fin r → Bool) → Int) :
    sumBoolFun r (fun c => f c + g c) = sumBoolFun r f + sumBoolFun r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold sumBoolFun
    rw [ih, ih]
    omega

theorem sumBoolFun_mul_const {r : Nat} (k : Int) (f : (Fin r → Bool) → Int) :
    sumBoolFun r (fun c => k * f c) = k * sumBoolFun r f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold sumBoolFun
    rw [ih, ih, Int.mul_add]

theorem sumBoolFun_nonneg {r : Nat} (f : (Fin r → Bool) → Int) (h : ∀ c, 0 ≤ f c) :
    0 ≤ sumBoolFun r f := by
  induction r with
  | zero => exact h _
  | succ r ih =>
    unfold sumBoolFun
    exact Int.add_nonneg (ih _ (fun c => h _)) (ih _ (fun c => h _))

theorem sumBoolFun_zero {r : Nat} : sumBoolFun r (fun _ => 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => unfold sumBoolFun; rw [ih]; exact Int.add_zero 0

theorem sumBoolFun_delta {r : Nat} (c0 : Fin r → Bool) (f : (Fin r → Bool) → Int) :
    sumBoolFun r (fun c => if (List.finRange r).all (fun i => c i == c0 i) then f c else 0) = f c0 := by
  induction r with
  | zero =>
    unfold sumBoolFun
    have heq : (fun i : Fin 0 => i.elim0) = c0 := funext (fun i => i.elim0)
    subst heq; rfl
  | succ r ih =>
    unfold sumBoolFun
    let tail0 : Fin r → Bool := fun i => c0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hsplit : ∀ (b : Bool) (c : Fin r → Bool),
        (List.finRange (r + 1)).all (fun i => consBool b c i == c0 i) =
        ((b == c0 ⟨0, Nat.zero_lt_succ r⟩) && (List.finRange r).all (fun i => c i == tail0 i)) := by
      intro b c
      rw [List.finRange_succ, List.all_cons, List.all_map]
      rfl
    have hcongr : ∀ b : Bool,
        sumBoolFun r (fun c => if (List.finRange (r + 1)).all (fun i => consBool b c i == c0 i) then f (consBool b c) else 0) =
        if b == c0 ⟨0, Nat.zero_lt_succ r⟩ then f (consBool b tail0) else 0 := by
      intro b
      rw [sumBoolFun_congr _ _ (fun c => by rw [hsplit b c])]
      cases hb : (b == c0 ⟨0, Nat.zero_lt_succ r⟩) with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact sumBoolFun_zero
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        exact ih tail0 (fun c => f (consBool b c))
    rw [hcongr false, hcongr true]
    have hcons_eq : consBool (c0 ⟨0, Nat.zero_lt_succ r⟩) tail0 = c0 := by
      funext i
      cases i with
      | mk val hlt =>
        cases val with
        | zero => rfl
        | succ k => rfl
    cases hc0 : c0 ⟨0, Nat.zero_lt_succ r⟩ with
    | false =>
      have hcons_f : consBool false tail0 = c0 := by rw [← hc0]; exact hcons_eq
      simp [hcons_f]
    | true =>
      have hcons_t : consBool true tail0 = c0 := by rw [← hc0]; exact hcons_eq
      simp [hcons_t]

/-- Character orthogonality over `Fin r -> Bool`:
    sum_c (-1)^{<c, b>} = 2^r if b = 0, else 0. -/
theorem sumBoolFun_char_orth {r : Nat} (b : Fin r → Bool) :
    sumBoolFun r (fun c => signBool (foldXorFin (fun i => c i && b i))) =
      if (List.finRange r).all (fun i => !b i) then ((2 ^ r : Nat) : Int) else 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold sumBoolFun
    let btail : Fin r → Bool := fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hfold : ∀ (x : Bool) (c : Fin r → Bool),
        foldXorFin (fun i => consBool x c i && b i) =
        xor (x && b ⟨0, Nat.zero_lt_succ r⟩) (foldXorFin (fun i => c i && btail i)) := by
      intro x c
      unfold foldXorFin
      rw [List.finRange_succ, List.foldl_cons, xor_false_l, foldl_xor_init]
      congr 1
      have hmap : ∀ (l : List (Fin r)),
          (l.map Fin.succ).foldl (fun acc i => xor acc (consBool x c i && b i)) false =
          l.foldl (fun acc i => xor acc (c i && btail i)) false := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl iht =>
          simp only [List.map_cons, List.foldl_cons, xor_false_l]
          rw [foldl_xor_init (tl.map Fin.succ), foldl_xor_init tl, iht]; rfl
      exact hmap (List.finRange r)
    have hpartF : sumBoolFun r (fun c => signBool (foldXorFin (fun i => consBool false c i && b i))) =
        sumBoolFun r (fun c => signBool (foldXorFin (fun i => c i && btail i))) :=
      sumBoolFun_congr _ _ (fun c => by rw [hfold false c, Bool.false_and, xor_false_l])
    have hpartT : sumBoolFun r (fun c => signBool (foldXorFin (fun i => consBool true c i && b i))) =
        signBool (b ⟨0, Nat.zero_lt_succ r⟩) * sumBoolFun r (fun c => signBool (foldXorFin (fun i => c i && btail i))) := by
      rw [← sumBoolFun_mul_const]
      exact sumBoolFun_congr _ _ (fun c => by rw [hfold true c, Bool.true_and, signBool_xor])
    rw [hpartF, hpartT, ih btail]
    have hall : (List.finRange (r + 1)).all (fun i => !b i) =
        (!b ⟨0, Nat.zero_lt_succ r⟩ && (List.finRange r).all (fun i => !btail i)) := by
      rw [List.finRange_succ, List.all_cons, List.all_map]; rfl
    rw [hall]
    cases hb0 : b ⟨0, Nat.zero_lt_succ r⟩ with
    | false =>
      have hs : signBool false = 1 := rfl
      rw [hs, Int.one_mul]
      simp only [Bool.not_false, Bool.true_and]
      cases (List.finRange r).all (fun i => !btail i) with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hpow : (2 ^ (r + 1) : Nat) = 2 ^ r + 2 ^ r := by omega
        rw [hpow, Int.natCast_add]
    | true =>
      have hs : signBool true = -1 := rfl
      rw [hs]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Prepend a single ququart Pauli `(px, pz)` to `Q4Vec n`. -/
def consQ4Vec {n : Nat} (px pz : F4) (v : Q4Vec n) : Q4Vec (n + 1) :=
  { vx := fun j => match j with
      | ⟨0, _⟩ => px
      | ⟨k + 1, hk⟩ => v.vx ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    vz := fun j => match j with
      | ⟨0, _⟩ => pz
      | ⟨k + 1, hk⟩ => v.vz ⟨k, Nat.lt_of_succ_lt_succ hk⟩ }

/-- Tail of `Q4Vec (n + 1)`. -/
def tailQ4Vec {n : Nat} (v : Q4Vec (n + 1)) : Q4Vec n :=
  { vx := fun j => v.vx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    vz := fun j => v.vz ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ }

theorem consQ4Vec_tail {n : Nat} (v : Q4Vec (n + 1)) :
    consQ4Vec (v.vx ⟨0, Nat.zero_lt_succ n⟩) (v.vz ⟨0, Nat.zero_lt_succ n⟩) (tailQ4Vec v) = v := by
  rw [Q4Vec.ext_iff]
  intro j
  cases j with
  | mk val hlt =>
    cases val with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => exact ⟨rfl, rfl⟩

theorem q4Weight_cons {n : Nat} (px pz : F4) (v : Q4Vec n) :
    q4Weight (consQ4Vec px pz v) =
      (if (px == ⟨0, by decide⟩) && (pz == ⟨0, by decide⟩) then 0 else 1) + q4Weight v := by
  unfold q4Weight
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  have hhead : (consQ4Vec px pz v).isZeroAt ⟨0, Nat.zero_lt_succ n⟩ = ((px == ⟨0, by decide⟩) && (pz == ⟨0, by decide⟩)) := rfl
  have hcomp : ((fun j => !(consQ4Vec px pz v).isZeroAt j) ∘ Fin.succ) = (fun j => !v.isZeroAt j) := rfl
  rw [hcomp]
  have hhead' : (consQ4Vec px pz v).isZeroAt 0 = ((px == ⟨0, by decide⟩) && (pz == ⟨0, by decide⟩)) := hhead
  rw [hhead']
  cases h0 : ((px == ⟨0, by decide⟩) && (pz == ⟨0, by decide⟩)) with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_map, Nat.zero_add]
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_map, Nat.add_comm]

theorem q4Symp_cons {n : Nat} (ux uz vx vz : F4) (u v : Q4Vec n) :
    q4Symp (consQ4Vec ux uz u) (consQ4Vec vx vz v) =
      xor (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))) (q4Symp u v) := by
  unfold q4Symp foldXorFin
  rw [List.finRange_succ, List.foldl_cons, xor_false_l, foldl_xor_init]
  congr 1
  have hmap : ∀ (l : List (Fin n)),
      (l.map Fin.succ).foldl (fun acc j => xor acc (f4Tr (f4Add (f4Mul ((consQ4Vec ux uz u).vx j) ((consQ4Vec vx vz v).vz j)) (f4Mul ((consQ4Vec ux uz u).vz j) ((consQ4Vec vx vz v).vx j))))) false =
      l.foldl (fun acc j => xor acc (f4Tr (f4Add (f4Mul (u.vx j) (v.vz j)) (f4Mul (u.vz j) (v.vx j))))) false := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl iht =>
      simp only [List.map_cons, List.foldl_cons, xor_false_l]
      rw [foldl_xor_init (tl.map Fin.succ), foldl_xor_init tl, iht]; rfl
  exact hmap (List.finRange n)

/-- Sum over all 4 elements of F4. -/
def sumF4 (f : F4 → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩

/-- Sum of `f : Q4Vec n -> Int` over all `16^n` ququart Pauli vectors. -/
def sumQ4Vec : (n : Nat) → (Q4Vec n → Int) → Int
  | 0, f => f (Q4Vec.zero 0)
  | n + 1, f => sumF4 (fun px => sumF4 (fun pz => sumQ4Vec n (fun v => f (consQ4Vec px pz v))))

theorem sumF4_congr (f g : F4 → Int) (h : ∀ x, f x = g x) : sumF4 f = sumF4 g := by
  unfold sumF4; rw [h, h, h, h]

theorem sumF4_add (f g : F4 → Int) : sumF4 (fun x => f x + g x) = sumF4 f + sumF4 g := by
  unfold sumF4; dsimp only; omega

theorem sumF4_mul_const (k : Int) (f : F4 → Int) : sumF4 (fun x => k * f x) = k * sumF4 f := by
  unfold sumF4; rw [Int.mul_add, Int.mul_add, Int.mul_add]

theorem sumF4_zero : sumF4 (fun _ => 0) = 0 := rfl

theorem sumQ4Vec_congr {n : Nat} (f g : Q4Vec n → Int) (h : ∀ v, f v = g v) :
    sumQ4Vec n f = sumQ4Vec n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    unfold sumQ4Vec
    apply sumF4_congr; intro px
    apply sumF4_congr; intro pz
    exact ih _ _ (fun v => h _)

theorem sumQ4Vec_add {n : Nat} (f g : Q4Vec n → Int) :
    sumQ4Vec n (fun v => f v + g v) = sumQ4Vec n f + sumQ4Vec n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumQ4Vec
    rw [← sumF4_add]
    apply sumF4_congr; intro px
    rw [← sumF4_add]
    apply sumF4_congr; intro pz
    exact ih _ _

theorem sumQ4Vec_mul_const {n : Nat} (k : Int) (f : Q4Vec n → Int) :
    sumQ4Vec n (fun v => k * f v) = k * sumQ4Vec n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumQ4Vec
    rw [← sumF4_mul_const]
    apply sumF4_congr; intro px
    rw [← sumF4_mul_const]
    apply sumF4_congr; intro pz
    exact ih _

theorem sumQ4Vec_zero {n : Nat} : sumQ4Vec n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumQ4Vec
    simp only [ih, sumF4_zero]

theorem sumQ4Vec_delta {n : Nat} (v0 : Q4Vec n) (f : Q4Vec n → Int) :
    sumQ4Vec n (fun v => if q4VecEq v v0 then f v else 0) = f v0 := by
  induction n with
  | zero =>
    unfold sumQ4Vec
    have heq : Q4Vec.zero 0 = v0 := (Q4Vec.ext_iff _ _).mpr (fun j => j.elim0)
    subst heq; rfl
  | succ n ih =>
    unfold sumQ4Vec
    have hsplit : ∀ (px pz : F4) (v : Q4Vec n),
        q4VecEq (consQ4Vec px pz v) v0 =
        ((px == v0.vx ⟨0, Nat.zero_lt_succ n⟩) && (pz == v0.vz ⟨0, Nat.zero_lt_succ n⟩) && q4VecEq v (tailQ4Vec v0)) := by
      intro px pz v
      unfold q4VecEq
      rw [List.finRange_succ, List.all_cons, List.all_map]
      rfl
    have hinner : ∀ px pz : F4,
        sumQ4Vec n (fun v => if q4VecEq (consQ4Vec px pz v) v0 then f (consQ4Vec px pz v) else 0) =
        if (px == v0.vx ⟨0, Nat.zero_lt_succ n⟩) && (pz == v0.vz ⟨0, Nat.zero_lt_succ n⟩) then
          f (consQ4Vec px pz (tailQ4Vec v0))
        else 0 := by
      intro px pz
      rw [sumQ4Vec_congr _ _ (fun v => by rw [hsplit px pz v])]
      cases h0 : ((px == v0.vx ⟨0, Nat.zero_lt_succ n⟩) && (pz == v0.vz ⟨0, Nat.zero_lt_succ n⟩)) with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact sumQ4Vec_zero
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        exact ih (tailQ4Vec v0) (fun v => f (consQ4Vec px pz v))
    have hsum4 : ∀ (x0 : F4) (g : F4 → Int),
        sumF4 (fun x => if x == x0 then g x else 0) = g x0 := by
      intro x0 g
      rcases x0 with ⟨val, hlt⟩
      match val, hlt with
      | 0, _ => unfold sumF4; simp
      | 1, _ => unfold sumF4; simp
      | 2, _ => unfold sumF4; simp
      | 3, _ => unfold sumF4; simp
    rw [sumF4_congr _ _ (fun px => sumF4_congr _ _ (fun pz => hinner px pz))]
    have hstep1 : ∀ px : F4,
        sumF4 (fun pz => if (px == v0.vx ⟨0, Nat.zero_lt_succ n⟩) && (pz == v0.vz ⟨0, Nat.zero_lt_succ n⟩) then
          f (consQ4Vec px pz (tailQ4Vec v0)) else 0) =
        if px == v0.vx ⟨0, Nat.zero_lt_succ n⟩ then
          f (consQ4Vec px (v0.vz ⟨0, Nat.zero_lt_succ n⟩) (tailQ4Vec v0)) else 0 := by
      intro px
      cases hpx : (px == v0.vx ⟨0, Nat.zero_lt_succ n⟩) with
      | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        exact hsum4 (v0.vz ⟨0, Nat.zero_lt_succ n⟩) (fun pz => f (consQ4Vec px pz (tailQ4Vec v0)))
    rw [sumF4_congr _ _ hstep1, hsum4 (v0.vx ⟨0, Nat.zero_lt_succ n⟩), consQ4Vec_tail]

/-- Swap double sum `sumBoolFun` and `sumQ4Vec`. -/
theorem sumBoolFun_sumQ4Vec_swap {r n : Nat} (f : (Fin r → Bool) → Q4Vec n → Int) :
    sumBoolFun r (fun c => sumQ4Vec n (fun v => f c v)) =
    sumQ4Vec n (fun v => sumBoolFun r (fun c => f c v)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold sumBoolFun
    rw [ih (fun c v => f (consBool false c) v), ih (fun c v => f (consBool true c) v), ← sumQ4Vec_add]

/-! ### 3. Linear-Time Commuting Krawtchouk Operators and MacWilliams Identity -/

/-- Single-ququart character sum at weight 0: always 1. -/
theorem single_ququart_char_wt0 (ux uz : F4) :
    sumF4 (fun vx => sumF4 (fun vz =>
      if (vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩) then
        signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx)))
      else 0)) = 1 := by
  revert ux uz; decide

/-- Single-ququart character sum at weight 1: 15 if (ux, uz) = (0, 0), else -1. -/
theorem single_ququart_char_wt1 (ux uz : F4) :
    sumF4 (fun vx => sumF4 (fun vz =>
      if !((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩)) then
        signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx)))
      else 0)) =
    if (ux == ⟨0, by decide⟩) && (uz == ⟨0, by decide⟩) then 15 else -1 := by
  revert ux uz; decide

/-- Linear Krawtchouk step operator for a zero coordinate:
    K_i(n+1) = K_i(n) + 15 * K_{i-1}(n). -/
def krawStepZero {d : Nat} (vec : Fin d → Int) : Fin d → Int :=
  fun i => if h : i.val = 0 then vec i else vec i + 15 * vec ⟨i.val - 1, by omega⟩

/-- Linear Krawtchouk step operator for a nonzero coordinate:
    K_i(n+1) = K_i(n) - K_{i-1}(n). -/
def krawStepOne {d : Nat} (vec : Fin d → Int) : Fin d → Int :=
  fun i => if h : i.val = 0 then vec i else vec i - vec ⟨i.val - 1, by omega⟩

/-- Key algebraic property: `krawStepZero` and `krawStepOne` commute! -/
theorem krawStepZero_krawStepOne_comm {d : Nat} (vec : Fin d → Int) :
    krawStepZero (krawStepOne vec) = krawStepOne (krawStepZero vec) := by
  funext i
  unfold krawStepZero krawStepOne
  by_cases h0 : i.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : i.val - 1 = 0
    · simp only [h1, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceDIte]; omega

/-- Iterate a function `k` times. -/
def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterOp f k x)

theorem iterOp_comm {α : Type} (f g : α → α) (hcomm : ∀ x, f (g x) = g (f x)) :
    ∀ k x, f (iterOp g k x) = iterOp g k (f x)
  | 0, _ => rfl
  | k + 1, x => by
    unfold iterOp
    rw [hcomm, iterOp_comm f g hcomm k x]

/-- Initial Krawtchouk vector at n = 0: e_0 = (1, 0, ..., 0). -/
def krawInit (d : Nat) : Fin d → Int :=
  fun i => if i.val = 0 then 1 else 0

/-- O(n * d) Krawtchouk evaluation: apply `(n - j)` zero-steps and `j` one-steps to `e_0`.
    Gives exact K_i(j; n, 16) for all `i : Fin d` and `j <= n`! -/
def krawVec (d n j : Nat) : Fin d → Int :=
  iterOp krawStepOne j (iterOp krawStepZero (n - j) (krawInit d))

theorem q4Weight_le_len {n : Nat} (v : Q4Vec n) : q4Weight v ≤ n := by
  unfold q4Weight
  have h1 := List.length_filter_le (fun j => !v.isZeroAt j) (List.finRange n)
  rw [List.length_finRange] at h1
  exact h1

/-- EXACT KRAWTCHOUK CHARACTER SUM THEOREM:
    For every `u : Q4Vec n` and every `i : Fin d`,
      sum_{v in Q4Vec n, wt(v) = i} (-1)^{<u, v>} = krawVec d n (q4Weight u) i. -/
theorem char_sum_eq_krawVec {d : Nat} : ∀ (n : Nat) (u : Q4Vec n) (i : Fin d),
    sumQ4Vec n (fun v => if q4Weight v == i.val then signBool (q4Symp u v) else 0) =
    krawVec d n (q4Weight u) i
  | 0, u, i => by
    have hwt0 : q4Weight u = 0 := rfl
    have hwt0' : q4Weight (Q4Vec.zero 0) = 0 := rfl
    have hs0 : q4Symp u (Q4Vec.zero 0) = false := rfl
    unfold sumQ4Vec krawVec
    dsimp only
    rw [hwt0, hwt0', hs0]
    simp only [Nat.sub_self, iterOp, krawInit, signBool, Bool.false_eq_true, ↓reduceIte]
    cases hi : i.val with
    | zero => simp
    | succ k => simp
  | n + 1, u, i => by
    let ux := u.vx ⟨0, Nat.zero_lt_succ n⟩
    let uz := u.vz ⟨0, Nat.zero_lt_succ n⟩
    let ut := tailQ4Vec u
    have hu_eq : u = consQ4Vec ux uz ut := (consQ4Vec_tail u).symm
    have hwt_le : q4Weight ut ≤ n := q4Weight_le_len ut
    have hwt_u : q4Weight u = (if (ux == ⟨0, by decide⟩) && (uz == ⟨0, by decide⟩) then 0 else 1) + q4Weight ut := by
      conv => lhs; rw [hu_eq]
      exact q4Weight_cons ux uz ut
    unfold sumQ4Vec
    have hstep_v : ∀ (vx vz : F4),
        sumQ4Vec n (fun vt =>
          if q4Weight (consQ4Vec vx vz vt) == i.val then signBool (q4Symp u (consQ4Vec vx vz vt)) else 0) =
        signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))) *
        (if (vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩) then
          krawVec d n (q4Weight ut) i
         else if h0 : i.val = 0 then 0 else krawVec d n (q4Weight ut) ⟨i.val - 1, by omega⟩) := by
      intro vx vz
      have hcongr : ∀ vt : Q4Vec n,
          (if q4Weight (consQ4Vec vx vz vt) == i.val then signBool (q4Symp u (consQ4Vec vx vz vt)) else 0) =
          signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))) *
          (if (vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩) then
             if q4Weight vt == i.val then signBool (q4Symp ut vt) else 0
           else if h0 : i.val = 0 then 0
           else if q4Weight vt == i.val - 1 then signBool (q4Symp ut vt) else 0) := by
        intro vt
        rw [q4Weight_cons, hu_eq, q4Symp_cons, signBool_xor]
        cases hzero : ((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩)) with
        | true =>
          simp only [↓reduceIte, Nat.zero_add]
          cases (q4Weight vt == i.val) <;> simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h0 : i.val = 0
          · have hne : (1 + q4Weight vt == i.val) = false := by
              apply beq_eq_false_iff_ne.mpr; omega
            rw [hne]; simp [h0]
          · have hiff : (1 + q4Weight vt == i.val) = (q4Weight vt == i.val - 1) := by
              cases h1 : (q4Weight vt == i.val - 1) with
              | true =>
                have := beq_iff_eq.mp h1
                exact beq_iff_eq.mpr (by omega)
              | false =>
                have := beq_eq_false_iff_ne.mp h1
                exact beq_eq_false_iff_ne.mpr (by omega)
            simp only [h0, ↓reduceDIte, hiff]
            cases (q4Weight vt == i.val - 1) <;> simp
      rw [sumQ4Vec_congr _ _ hcongr, sumQ4Vec_mul_const]
      congr 1
      cases hzero : ((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩)) with
      | true =>
        simp only [↓reduceIte]
        exact char_sum_eq_krawVec n ut i
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]; exact sumQ4Vec_zero
        · simp only [h0, ↓reduceDIte]
          exact char_sum_eq_krawVec n ut ⟨i.val - 1, by omega⟩
    rw [sumF4_congr _ _ (fun vx => sumF4_congr _ _ (fun vz => hstep_v vx vz))]
    -- Split sum over (vx, vz) into wt=0 part and wt=1 part!
    let K0 : Int := krawVec d n (q4Weight ut) i
    let K1 : Int := if h0 : i.val = 0 then 0 else krawVec d n (q4Weight ut) ⟨i.val - 1, by omega⟩
    have hsplit_f4 : ∀ (vx vz : F4),
        signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))) *
        (if (vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩) then K0 else K1) =
        K0 * (if (vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩) then
                signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))) else 0) +
        K1 * (if !((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩)) then
                signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))) else 0) := by
      intro vx vz
      cases ((vx == ⟨0, by decide⟩) && (vz == ⟨0, by decide⟩)) with
      | true => simp [Int.mul_comm]
      | false => simp [Int.mul_comm]
    rw [sumF4_congr _ _ (fun vx => sumF4_congr _ _ (fun vz => hsplit_f4 vx vz))]
    rw [sumF4_congr _ _ (fun vx => sumF4_add _ _), sumF4_add]
    rw [sumF4_congr _ _ (fun vx => sumF4_mul_const K0 _), sumF4_mul_const K0,
        sumF4_congr _ _ (fun vx => sumF4_mul_const K1 _), sumF4_mul_const K1]
    rw [single_ququart_char_wt0 ux uz, single_ququart_char_wt1 ux uz, Int.mul_one]
    -- Now match with `krawVec d (n + 1) (q4Weight u) i`!
    rw [hwt_u]
    cases hu0 : ((ux == ⟨0, by decide⟩) && (uz == ⟨0, by decide⟩)) with
    | true =>
      simp only [↓reduceIte, Nat.zero_add]
      have hsub : n + 1 - q4Weight ut = (n - q4Weight ut) + 1 := by omega
      have hstep : krawVec d (n + 1) (q4Weight ut) = krawStepZero (krawVec d n (q4Weight ut)) := by
        unfold krawVec
        rw [hsub]
        exact (iterOp_comm krawStepZero krawStepOne (fun x => krawStepZero_krawStepOne_comm x)
          (q4Weight ut) (iterOp krawStepZero (n - q4Weight ut) (krawInit d))).symm
      rw [hstep]
      unfold krawStepZero
      by_cases h0 : i.val = 0
      · simp [h0, K0, K1]
      · simp only [h0, ↓reduceDIte, K0, K1]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hadd : 1 + q4Weight ut = q4Weight ut + 1 := by omega
      have hsub : n + 1 - (q4Weight ut + 1) = n - q4Weight ut := by omega
      have hstep : krawVec d (n + 1) (q4Weight ut + 1) = krawStepOne (krawVec d n (q4Weight ut)) := by
        unfold krawVec
        rw [hsub]; rfl
      rw [hadd, hstep]
      unfold krawStepOne
      by_cases h0 : i.val = 0
      · simp [h0, K0, K1]
      · simp only [h0, ↓reduceDIte, K0, K1]; omega

/-! ### 4. Weight Enumerators `A_j`, `B_i`, MacWilliams Identity & Delsarte LP Infeasibility -/

/-- Stabilizer weight enumerator A_j = |{c in F2^r : wt(S.combine c) = j}|. -/
def stabWtEnum {n r : Nat} (S : Q4StabCode n r) (j : Nat) : Int :=
  sumBoolFun r (fun c => if q4Weight (S.combine c) == j then 1 else 0)

/-- Decidable centralizer test matching `S.isCentralizer`. -/
def Q4StabCode.isCentralizerBool {n r : Nat} (S : Q4StabCode n r) (v : Q4Vec n) : Bool :=
  (List.finRange r).all (fun i => !(q4Symp (S.row i) v))

theorem Q4StabCode.isCentralizerBool_eq_true {n r : Nat} (S : Q4StabCode n r) (v : Q4Vec n) :
    S.isCentralizerBool v = true ↔ S.isCentralizer v := by
  unfold Q4StabCode.isCentralizerBool Q4StabCode.isCentralizer
  rw [List.all_eq_true]
  constructor
  · intro h i
    have hi := h i (List.mem_finRange i)
    cases hval : q4Symp (S.row i) v with
    | false => rfl
    | true => rw [hval] at hi; contradiction
  · intro h i _
    rw [h i]; rfl

/-- Centralizer weight enumerator B_i = |{v in S^perp : wt(v) = i}|. -/
def centWtEnum {n r : Nat} (S : Q4StabCode n r) (i : Nat) : Int :=
  sumQ4Vec n (fun v => if (q4Weight v == i) && S.isCentralizerBool v then 1 else 0)

theorem stabWtEnum_nonneg {n r : Nat} (S : Q4StabCode n r) (j : Nat) : 0 ≤ stabWtEnum S j :=
  sumBoolFun_nonneg _ (fun c => by cases (q4Weight (S.combine c) == j) <;> decide)

/-- Helper: sum over j = 0..n of f j. -/
def sumRangeInt : (m : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumRangeInt m f + f m

theorem sumRangeInt_congr (m : Nat) (f g : Nat → Int) (h : ∀ j < m, f j = g j) :
    sumRangeInt m f = sumRangeInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumRangeInt
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem sumRangeInt_add (m : Nat) (f g : Nat → Int) :
    sumRangeInt m (fun j => f j + g j) = sumRangeInt m f + sumRangeInt m g := by
  induction m with
  | zero => rfl
  | succ m ih => unfold sumRangeInt; dsimp only; rw [ih]; omega

theorem sumRangeInt_mul_const (m : Nat) (k : Int) (f : Nat → Int) :
    sumRangeInt m (fun j => k * f j) = k * sumRangeInt m f := by
  induction m with
  | zero => simp [sumRangeInt]
  | succ m ih => unfold sumRangeInt; rw [ih, Int.mul_add]

theorem sumRangeInt_nonpos (m : Nat) (f : Nat → Int) (h : ∀ j < m, f j ≤ 0) :
    sumRangeInt m f ≤ 0 := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    unfold sumRangeInt
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumRangeInt_delta (m k : Nat) (hk : k < m) (f : Nat → Int) :
    sumRangeInt m (fun j => if k == j then f j else 0) = f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold sumRangeInt
    by_cases hkm : k = m
    · subst hkm
      have h0 : sumRangeInt k (fun j => if k == j then f j else 0) = 0 := by
        have hzero : ∀ t, (∀ j < t, k ≠ j) → sumRangeInt t (fun j => if k == j then f j else 0) = 0 := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t iht =>
            unfold sumRangeInt
            rw [iht (fun j hj => ht j (Nat.lt_succ_of_lt hj))]
            have hne := ht t (Nat.lt_succ_self t)
            simp [beq_eq_false_iff_ne.mpr hne]
        exact hzero k (fun j hj => Nat.ne_of_gt hj)
      rw [h0]; dsimp only; rw [beq_self_eq_true]; simp
    · have hlt : k < m := by omega
      rw [ih hlt]; dsimp only; rw [beq_eq_false_iff_ne.mpr hkm]; simp

theorem sumBoolFun_sumRange_swap {r : Nat} (m : Nat) (f : (Fin r → Bool) → Nat → Int) :
    sumBoolFun r (fun c => sumRangeInt m (fun j => f c j)) =
    sumRangeInt m (fun j => sumBoolFun r (fun c => f c j)) := by
  induction m with
  | zero => exact sumBoolFun_zero
  | succ m ih =>
    unfold sumRangeInt
    rw [sumBoolFun_add, ih]

/-- THE MACWILLIAMS IDENTITY (PURE ZERO-MATHLIB KERNEL PROOF):
    For EVERY `Q4StabCode n r` and every `i : Fin d`,
      2^r * B_i = sum_{j=0}^n K_i(j; n, 16) * A_j. -/
theorem macwilliams_identity {n r d : Nat} (S : Q4StabCode n r) (i : Fin d) :
    ((2 ^ r : Nat) : Int) * centWtEnum S i.val =
    sumRangeInt (n + 1) (fun j => krawVec d n j i * stabWtEnum S j) := by
  -- Evaluate D = sum_{c} sum_{v : wt(v)=i} (-1)^{<S.combine c, v>} in two ways!
  have hLHS :
      sumQ4Vec n (fun v => sumBoolFun r (fun c =>
        if q4Weight v == i.val then signBool (q4Symp (S.combine c) v) else 0)) =
      ((2 ^ r : Nat) : Int) * centWtEnum S i.val := by
    unfold centWtEnum
    rw [← sumQ4Vec_mul_const]
    apply sumQ4Vec_congr
    intro v
    cases hwt : (q4Weight v == i.val) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Int.mul_zero]
      exact sumBoolFun_zero
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      rw [sumBoolFun_congr _ _ (fun c => by rw [q4Symp_combine_left])]
      rw [sumBoolFun_char_orth (fun k => q4Symp (S.row k) v)]
      unfold Q4StabCode.isCentralizerBool
      cases (List.finRange r).all (fun k => !q4Symp (S.row k) v) <;> simp
  have hRHS :
      sumBoolFun r (fun c => sumQ4Vec n (fun v =>
        if q4Weight v == i.val then signBool (q4Symp (S.combine c) v) else 0)) =
      sumRangeInt (n + 1) (fun j => krawVec d n j i * stabWtEnum S j) := by
    have h1 : ∀ c : Fin r → Bool,
        sumQ4Vec n (fun v => if q4Weight v == i.val then signBool (q4Symp (S.combine c) v) else 0) =
        sumRangeInt (n + 1) (fun j =>
          if q4Weight (S.combine c) == j then krawVec d n j i else 0) := by
      intro c
      rw [char_sum_eq_krawVec n (S.combine c) i]
      symm
      exact sumRangeInt_delta (n + 1) (q4Weight (S.combine c)) (Nat.lt_succ_of_le (q4Weight_le_len _))
        (fun j => krawVec d n j i)
    rw [sumBoolFun_congr _ _ h1, sumBoolFun_sumRange_swap]
    apply sumRangeInt_congr
    intro j _
    unfold stabWtEnum
    rw [← sumBoolFun_mul_const]
    apply sumBoolFun_congr
    intro c
    cases (q4Weight (S.combine c) == j) <;> simp
  rw [← hLHS, ← hRHS, sumBoolFun_sumQ4Vec_swap]

/-- Full rank implies A_0 = 1. -/
theorem stabWtEnum_zero {n r : Nat} (S : Q4StabCode n r) (hfull : S.fullRank) :
    stabWtEnum S 0 = 1 := by
  unfold stabWtEnum
  have hzero_iff : ∀ c : Fin r → Bool,
      (q4Weight (S.combine c) == 0) = (List.finRange r).all (fun i => c i == false) := by
    intro c
    cases hall : (List.finRange r).all (fun i => c i == false) with
    | true =>
      have hc : c = fun _ => false := by
        funext i
        have hi := (List.all_eq_true.mp hall) i (List.mem_finRange i)
        exact beq_iff_eq.mp hi
      rw [hc, S.combine_false]
      apply beq_iff_eq.mpr
      unfold q4Weight Q4Vec.zero Q4Vec.isZeroAt
      have hfil : ((List.finRange n).filter (fun _ => false)) = [] := by
        induction (List.finRange n) with
        | nil => rfl
        | cons _ _ ih => exact ih
      simp [hfil]
    | false =>
      apply beq_eq_false_iff_ne.mpr
      intro hwt0
      have hc_eq_zero : S.combine c = Q4Vec.zero n := by
        rw [Q4Vec.ext_iff]
        intro j
        unfold q4Weight at hwt0
        have hnil := List.eq_nil_of_length_eq_zero hwt0
        have hnot : j ∉ (List.finRange n).filter (fun j => !(S.combine c).isZeroAt j) := by
          rw [hnil]; intro h; cases h
        have hfalse : (!(S.combine c).isZeroAt j) = false := by
          cases hiz : (S.combine c).isZeroAt j with
          | true => rfl
          | false =>
            exfalso; apply hnot
            exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hiz]⟩
        have hiz_true : (S.combine c).isZeroAt j = true := by
          cases h : (S.combine c).isZeroAt j <;> simp_all
        unfold Q4Vec.isZeroAt at hiz_true
        simp only [Bool.and_eq_true, beq_iff_eq] at hiz_true
        exact hiz_true
      have hc_eq : c = fun _ => false := S.combine_inj hfull c (fun _ => false) (by rw [hc_eq_zero, S.combine_false])
      have hall_t : (List.finRange r).all (fun i => c i == false) = true := by
        rw [List.all_eq_true]; intro i _; rw [hc_eq]; rfl
      rw [hall_t] at hall; contradiction
  rw [sumBoolFun_congr _ _ (fun c => by rw [hzero_iff c])]
  exact sumBoolFun_delta (fun _ => false) (fun _ => 1)

/-- Distance >= d implies B_i = A_i for every i < d (works for BOTH pure AND degenerate codes!). -/
theorem centWtEnum_eq_stabWtEnum {n r d : Nat} (S : Q4StabCode n r)
    (hcomm : S.commuting) (hfull : S.fullRank) (hdist : S.isDistanceGe d)
    (i : Nat) (hi : i < d) :
    centWtEnum S i = stabWtEnum S i := by
  unfold centWtEnum stabWtEnum
  -- Rewrite each centralizer indicator at weight i as sum_c (if S.combine c == v then 1 else 0)!
  have hind : ∀ v : Q4Vec n,
      (if (q4Weight v == i) && S.isCentralizerBool v then (1 : Int) else 0) =
      sumBoolFun r (fun c => if q4VecEq v (S.combine c) && (q4Weight (S.combine c) == i) then 1 else 0) := by
    intro v
    by_cases hcond : ((q4Weight v == i) && S.isCentralizerBool v) = true
    · rw [hcond]; simp only [↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hcent : S.isCentralizer v := (S.isCentralizerBool_eq_true v).mp hcond.2
      have hin : S.inRowSpace v := by
        by_cases hmem : S.inRowSpace v
        · exact hmem
        · exfalso
          have hge := hdist v hcent hmem
          omega
      rcases hin with ⟨c0, hv_eq⟩
      have hmatch : ∀ c : Fin r → Bool,
          (q4VecEq v (S.combine c) && (q4Weight (S.combine c) == i)) =
          (List.finRange r).all (fun k => c k == c0 k) := by
        intro c
        cases heq_c : (List.finRange r).all (fun k => c k == c0 k) with
        | true =>
          have hc : c = c0 := by
            funext k; exact beq_iff_eq.mp ((List.all_eq_true.mp heq_c) k (List.mem_finRange k))
          rw [hc, ← hv_eq, (q4VecEq_eq_true v v).mpr rfl, beq_iff_eq.mpr hcond.1]; rfl
        | false =>
          have hne_c : c ≠ c0 := by
            intro h; subst h
            have ht : (List.finRange r).all (fun k => c k == c k) = true := by
              rw [List.all_eq_true]; intro k _; exact beq_self_eq_true _
            rw [ht] at heq_c; contradiction
          have hne_v : v ≠ S.combine c := by
            intro heq; rw [hv_eq] at heq
            exact hne_c (S.combine_inj hfull c0 c heq).symm
          have hq : q4VecEq v (S.combine c) = false := by
            cases hq' : q4VecEq v (S.combine c) with
            | false => rfl
            | true => exact absurd ((q4VecEq_eq_true _ _).mp hq') hne_v
          rw [hq, Bool.false_and]
      rw [sumBoolFun_congr _ _ (fun c => by rw [hmatch c])]
      symm
      exact sumBoolFun_delta c0 (fun _ => 1)
    · have hfalse : ((q4Weight v == i) && S.isCentralizerBool v) = false := by
        cases h : ((q4Weight v == i) && S.isCentralizerBool v) with
        | false => rfl
        | true => exact absurd h hcond
      rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      have hall0 : ∀ c : Fin r → Bool,
          (if q4VecEq v (S.combine c) && (q4Weight (S.combine c) == i) then (1 : Int) else 0) = 0 := by
        intro c
        cases hq : q4VecEq v (S.combine c) with
        | false => simp
        | true =>
          have hv_eq : v = S.combine c := (q4VecEq_eq_true _ _).mp hq
          have hcb : S.isCentralizerBool v = true := by
            rw [hv_eq]
            exact (S.isCentralizerBool_eq_true _).mpr (S.combine_isCentralizer hcomm c)
          cases hwt : (q4Weight (S.combine c) == i) with
          | false => simp
          | true =>
            exfalso
            rw [← hv_eq] at hwt
            rw [hwt, hcb] at hfalse
            contradiction
      rw [sumBoolFun_congr _ _ hall0]
      exact sumBoolFun_zero
  rw [sumQ4Vec_congr _ _ hind, ← sumBoolFun_sumQ4Vec_swap]
  apply sumBoolFun_congr
  intro c
  cases hwt : (q4Weight (S.combine c) == i) with
  | false =>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact sumQ4Vec_zero
  | true =>
    simp only [Bool.and_true, ↓reduceIte]
    exact sumQ4Vec_delta (S.combine c) (fun _ => 1)

/-! ### 5. Exact Integer Delsarte LP Certificate Checker & Master Impossibility Theorem -/

/-- Sum over `i : Fin d` of `f i`. -/
def sumFinInt {d : Nat} (f : Fin d → Int) : Int :=
  (List.finRange d).foldl (fun acc i => acc + f i) 0

theorem foldl_add_init {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem foldl_add_zero {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => acc + f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.Mem.head _), Int.add_zero]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

theorem foldl_add_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add, h a (List.Mem.head _)]
    rw [foldl_add_init t f, foldl_add_init t g, ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_add_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_init t (fun x => f x + g x), foldl_add_init t f, foldl_add_init t g, ih]
    omega

theorem foldl_add_mul_const {α : Type} (l : List α) (k : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + k * f x) 0 = k * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_init t (fun x => k * f x), foldl_add_init t f, ih, Int.mul_add]

theorem sumFinInt_sumRange_swap {d : Nat} (m : Nat) (f : Fin d → Nat → Int) :
    sumFinInt (fun i => sumRangeInt m (fun j => f i j)) =
    sumRangeInt m (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero =>
    unfold sumFinInt sumRangeInt
    exact foldl_add_zero (List.finRange d) _ (fun _ _ => rfl)
  | succ m ih =>
    unfold sumRangeInt
    rw [← ih]
    unfold sumFinInt
    exact foldl_add_add (List.finRange d) _ _

/-- Coefficient `g_j` in the Delsarte dual identity:
    `g_j = (sum_{i < d} mu_i * K_i(j; n, 16)) - (if j < d then 2^r * mu_j else 0)`. -/
def delsarteCoeff {d : Nat} (n r : Nat) (mu : Fin d → Int) (j : Nat) : Int :=
  sumFinInt (fun i => mu i * krawVec d n j i) -
    if h : j < d then ((2 ^ r : Nat) : Int) * mu ⟨j, h⟩ else 0

/-- Decidable certificate check: `g_0 < 0` and `g_j <= 0` for all `j in 1..n`. -/
def delsarteCertCheck {d : Nat} (n r : Nat) (mu : Fin d → Int) : Bool :=
  (delsarteCoeff n r mu 0 < 0) &&
  (List.range n).all (fun k => delsarteCoeff n r mu (k + 1) ≤ 0)

theorem sumRangeInt_mu_diag {n d : Nat} (hd : d ≤ n + 1) (f : Nat → Int) (mu : Fin d → Int) :
    sumRangeInt (n + 1) (fun j => (if h : j < d then mu ⟨j, h⟩ else 0) * f j) =
    sumFinInt (fun i => mu i * f i.val) := by
  let g : Nat → Int := fun j => (if h : j < d then mu ⟨j, h⟩ else 0) * f j
  have htail : ∀ m, d ≤ m → sumRangeInt m g = sumRangeInt d g := by
    intro m hm
    induction m with
    | zero =>
      have h0 : d = 0 := by omega
      rw [h0]
    | succ m ih =>
      by_cases hdm : d ≤ m
      · change sumRangeInt m g + g m = sumRangeInt d g
        rw [ih hdm]
        have hnot : ¬ (m < d) := by omega
        have hgm : g m = 0 := by simp [g, hnot]
        rw [hgm, Int.add_zero]
      · have heq : m + 1 = d := by omega
        rw [heq]
  change sumRangeInt (n + 1) g = sumFinInt (fun i => mu i * f i.val)
  rw [htail (n + 1) hd]
  -- Now relate `sumRangeInt d g` and `sumFinInt`!
  have hgen : ∀ k (hk : k ≤ d),
      sumRangeInt k g =
      ((List.finRange d).take k).foldl (fun acc i => acc + mu i * f i.val) 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k < d := by omega
      unfold sumRangeInt
      rw [ih (Nat.le_of_lt hlt)]
      have hgk : g k = mu ⟨k, hlt⟩ * f k := by simp [g, hlt]
      rw [hgk]
      have htake : (List.finRange d).take (k + 1) = (List.finRange d).take k ++ [⟨k, hlt⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hk, Nat.min_eq_left (Nat.le_of_lt hlt)]
        · intro idx h1 h2
          by_cases hi : idx < k
          · simp [List.getElem_append_left, hi, Nat.min_eq_left (Nat.le_of_lt hlt)]
          · have : idx = k := by simp [Nat.min_eq_left hk] at h1; omega
            subst this
            simp [List.getElem_append_right, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rw [htake, List.foldl_append]
      rfl
  rw [hgen d (Nat.le_refl d)]
  have htake_all : (List.finRange d).take d = List.finRange d := by
    rw [List.take_of_length_le]; simp
  rw [htake_all]; rfl

/-- MASTER DELSARTE LP IMPOSSIBILITY THEOREM (PURE ZERO-MATHLIB KERNEL PROOF):
    If `delsarteCertCheck n r mu = true` (with `d <= n + 1`), then NO commuting,
    full-rank `Q4StabCode n r` (pure OR degenerate!) can have minimum distance >= d! -/
theorem no_q4_stab_code_of_delsarte_cert {n r d : Nat} (hd : d ≤ n + 1)
    (mu : Fin d → Int) (hcert : delsarteCertCheck n r mu = true)
    (S : Q4StabCode n r) (hcomm : S.commuting) (hfull : S.fullRank)
    (hdist : S.isDistanceGe d) : False := by
  -- 1. Evaluate sum_{i < d} mu_i * 2^r * (B_i - A_i) = 0 (since B_i = A_i for all i < d)
  have hLHS : sumFinInt (fun i => mu i * (((2 ^ r : Nat) : Int) * centWtEnum S i.val - ((2 ^ r : Nat) : Int) * stabWtEnum S i.val)) = 0 := by
    unfold sumFinInt
    apply foldl_add_zero
    intro i _
    rw [centWtEnum_eq_stabWtEnum S hcomm hfull hdist i.val i.isLt]
    omega
  -- 2. Rewrite via MacWilliams identity as sum_{j=0}^n delsarteCoeff(j) * A_j!
  have hEq :
      sumFinInt (fun i => mu i * (((2 ^ r : Nat) : Int) * centWtEnum S i.val - ((2 ^ r : Nat) : Int) * stabWtEnum S i.val)) =
      sumRangeInt (n + 1) (fun j => delsarteCoeff n r mu j * stabWtEnum S j) := by
    have hsplit :
        sumFinInt (fun i => mu i * (((2 ^ r : Nat) : Int) * centWtEnum S i.val - ((2 ^ r : Nat) : Int) * stabWtEnum S i.val)) =
        sumFinInt (fun i => mu i * (((2 ^ r : Nat) : Int) * centWtEnum S i.val)) +
        sumFinInt (fun i => -(mu i * (((2 ^ r : Nat) : Int) * stabWtEnum S i.val))) := by
      unfold sumFinInt
      rw [← foldl_add_add]
      apply foldl_add_congr; intro i _
      rw [Int.mul_sub]; omega
    rw [hsplit]
    have hpart1 :
        sumFinInt (fun i => mu i * (((2 ^ r : Nat) : Int) * centWtEnum S i.val)) =
        sumRangeInt (n + 1) (fun j => sumFinInt (fun i => mu i * krawVec d n j i) * stabWtEnum S j) := by
      have hm1 : sumFinInt (fun i => mu i * (((2 ^ r : Nat) : Int) * centWtEnum S i.val)) =
          sumFinInt (fun i => sumRangeInt (n + 1) (fun j => mu i * (krawVec d n j i * stabWtEnum S j))) := by
        unfold sumFinInt
        apply foldl_add_congr; intro i _
        rw [macwilliams_identity S i, ← sumRangeInt_mul_const]
      rw [hm1, sumFinInt_sumRange_swap]
      apply sumRangeInt_congr; intro j _
      unfold sumFinInt
      have hcomm_m : ∀ i : Fin d, mu i * (krawVec d n j i * stabWtEnum S j) = stabWtEnum S j * (mu i * krawVec d n j i) := by
        intro i; rw [← Int.mul_assoc, Int.mul_comm _ (stabWtEnum S j)]
      rw [foldl_add_congr (List.finRange d) _ _ (fun i _ => hcomm_m i),
          foldl_add_mul_const (List.finRange d) (stabWtEnum S j) (fun i => mu i * krawVec d n j i),
          Int.mul_comm]
    have hpart2 :
        sumFinInt (fun i => -(mu i * (((2 ^ r : Nat) : Int) * stabWtEnum S i.val))) =
        sumRangeInt (n + 1) (fun j => (-(if h : j < d then ((2 ^ r : Nat) : Int) * mu ⟨j, h⟩ else 0)) * stabWtEnum S j) := by
      have hrew : sumFinInt (fun i => -(mu i * (((2 ^ r : Nat) : Int) * stabWtEnum S i.val))) =
          sumFinInt (fun i => (-(((2 ^ r : Nat) : Int) * mu i)) * stabWtEnum S i.val) := by
        unfold sumFinInt; apply foldl_add_congr; intro i _
        rw [Int.neg_mul, ← Int.mul_assoc (mu i), Int.mul_comm (mu i) ((2 ^ r : Nat) : Int), Int.mul_assoc]
      rw [hrew, ← sumRangeInt_mu_diag hd (stabWtEnum S) (fun i => -(((2 ^ r : Nat) : Int) * mu i))]
      apply sumRangeInt_congr; intro j _
      by_cases h : j < d <;> simp [h]
    rw [hpart1, hpart2, ← sumRangeInt_add]
    apply sumRangeInt_congr; intro j _
    unfold delsarteCoeff
    rw [Int.sub_eq_add_neg, Int.add_mul]
  rw [hLHS] at hEq
  -- 3. Unpack certificate: g_0 < 0 and g_{k+1} <= 0 for all k < n!
  unfold delsarteCertCheck at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  have hg0 : delsarteCoeff n r mu 0 < 0 := hcert.1
  have hgj : ∀ k < n, delsarteCoeff n r mu (k + 1) ≤ 0 := fun k hk =>
    hcert.2 k (List.mem_range.mpr hk)
  -- Split sumRangeInt (n + 1) into j = 0 term plus tail j = 1..n!
  have hsplit0 : ∀ m (f : Nat → Int), sumRangeInt (m + 1) f = f 0 + sumRangeInt m (fun k => f (k + 1)) := by
    intro m f
    induction m with
    | zero => simp [sumRangeInt]
    | succ m ih =>
      change sumRangeInt (m + 1) f + f (m + 1) = f 0 + (sumRangeInt m (fun k => f (k + 1)) + f (m + 1))
      rw [ih]; omega
  rw [hsplit0 n, stabWtEnum_zero S hfull, Int.mul_one] at hEq
  have htail_le : sumRangeInt n (fun k => delsarteCoeff n r mu (k + 1) * stabWtEnum S (k + 1)) ≤ 0 := by
    apply sumRangeInt_nonpos
    intro k hk
    have hc := hgj k hk
    have ha := stabWtEnum_nonneg S (k + 1)
    exact Int.mul_nonpos_of_nonpos_of_nonneg hc ha
  omega

/-! ### 6. Fast Strict-List Krawtchouk Evaluator (`O(n * d)` Pure-Kernel `decide`) -/

def krawStepZeroList : Int → List Int → List Int
  | _, [] => []
  | prev, x :: xs => (x + 15 * prev) :: krawStepZeroList x xs

def krawStepOneList : Int → List Int → List Int
  | _, [] => []
  | prev, x :: xs => (x - prev) :: krawStepOneList x xs

def krawInitList : Nat → List Int
  | 0 => []
  | d + 1 => 1 :: List.replicate d 0

theorem krawStepZeroList_length (prev : Int) (l : List Int) :
    (krawStepZeroList prev l).length = l.length := by
  induction l generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [krawStepZeroList, ih]

theorem krawStepOneList_length (prev : Int) (l : List Int) :
    (krawStepOneList prev l).length = l.length := by
  induction l generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [krawStepOneList, ih]

theorem krawStepZeroList_getD (prev : Int) (l : List Int) (i : Nat) (hi : i < l.length) :
    (krawStepZeroList prev l).getD i 0 =
      l.getD i 0 + 15 * (if i = 0 then prev else l.getD (i - 1) 0) := by
  induction l generalizing prev i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [krawStepZeroList]
    | succ k =>
      have hk : k < xs.length := by simp at hi; omega
      simp only [krawStepZeroList, List.getD_cons_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero,
                 and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih x k hk]
      cases k with
      | zero => simp
      | succ m => simp

theorem krawStepOneList_getD (prev : Int) (l : List Int) (i : Nat) (hi : i < l.length) :
    (krawStepOneList prev l).getD i 0 =
      l.getD i 0 - (if i = 0 then prev else l.getD (i - 1) 0) := by
  induction l generalizing prev i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [krawStepOneList]
    | succ k =>
      have hk : k < xs.length := by simp at hi; omega
      simp only [krawStepOneList, List.getD_cons_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero,
                 and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih x k hk]
      cases k with
      | zero => simp
      | succ m => simp

def krawList (d n j : Nat) : List Int :=
  iterOp (krawStepOneList 0) j (iterOp (krawStepZeroList 0) (n - j) (krawInitList d))

theorem krawList_length (d n j : Nat) : (krawList d n j).length = d := by
  have h0 : (krawInitList d).length = d := by
    cases d <;> simp [krawInitList]
  have hiter0 : ∀ k l, (iterOp (krawStepZeroList 0) k l).length = l.length := by
    intro k l; induction k with
    | zero => rfl
    | succ k ih => simp [iterOp, krawStepZeroList_length, ih]
  have hiter1 : ∀ k l, (iterOp (krawStepOneList 0) k l).length = l.length := by
    intro k l; induction k with
    | zero => rfl
    | succ k ih => simp [iterOp, krawStepOneList_length, ih]
  unfold krawList
  rw [hiter1, hiter0, h0]

theorem krawList_getD_eq_krawVec (d n j : Nat) (i : Fin d) :
    (krawList d n j).getD i.val 0 = krawVec d n j i := by
  have hinit : ∀ (i : Fin d), (krawInitList d).getD i.val 0 = krawInit d i := by
    intro idx
    cases d with
    | zero => exact idx.elim0
    | succ m =>
      unfold krawInitList krawInit
      cases hval : idx.val with
      | zero => simp
      | succ k =>
        have hlt : k < m := by omega
        simp [List.getD_eq_getElem?_getD, hlt]
  have hiter0 : ∀ (k : Nat) (l : List Int) (vec : Fin d → Int),
      l.length = d → (∀ t : Fin d, l.getD t.val 0 = vec t) →
      ∀ t : Fin d, (iterOp (krawStepZeroList 0) k l).getD t.val 0 = iterOp krawStepZero k vec t := by
    intro k l vec hlen heq
    induction k with
    | zero => exact heq
    | succ k ih =>
      intro t
      unfold iterOp
      have hlenk : (iterOp (krawStepZeroList 0) k l).length = d := by
        clear ih; induction k with
        | zero => exact hlen
        | succ m ihm => simp [iterOp, krawStepZeroList_length, ihm]
      rw [krawStepZeroList_getD 0 _ t.val (by omega)]
      by_cases h0 : t.val = 0
      · change (iterOp (krawStepZeroList 0) k l).getD t.val 0 + 15 * (if t.val = 0 then 0 else _) =
          if h : t.val = 0 then iterOp krawStepZero k vec t else _
        simp only [h0, ↓reduceIte, ↓reduceDIte, Int.mul_zero, Int.add_zero]
        rw [← h0]; exact ih t
      · change (iterOp (krawStepZeroList 0) k l).getD t.val 0 + 15 * (if t.val = 0 then 0 else (iterOp (krawStepZeroList 0) k l).getD (t.val - 1) 0) =
          if h : t.val = 0 then iterOp krawStepZero k vec t else iterOp krawStepZero k vec t + 15 * iterOp krawStepZero k vec ⟨t.val - 1, by omega⟩
        simp only [h0, ↓reduceIte, ↓reduceDIte]
        rw [ih t, ih ⟨t.val - 1, by omega⟩]
  have hiter1 : ∀ (k : Nat) (l : List Int) (vec : Fin d → Int),
      l.length = d → (∀ t : Fin d, l.getD t.val 0 = vec t) →
      ∀ t : Fin d, (iterOp (krawStepOneList 0) k l).getD t.val 0 = iterOp krawStepOne k vec t := by
    intro k l vec hlen heq
    induction k with
    | zero => exact heq
    | succ k ih =>
      intro t
      unfold iterOp
      have hlenk : (iterOp (krawStepOneList 0) k l).length = d := by
        clear ih; induction k with
        | zero => exact hlen
        | succ m ihm => simp [iterOp, krawStepOneList_length, ihm]
      rw [krawStepOneList_getD 0 _ t.val (by omega)]
      by_cases h0 : t.val = 0
      · change (iterOp (krawStepOneList 0) k l).getD t.val 0 - (if t.val = 0 then 0 else _) =
          if h : t.val = 0 then iterOp krawStepOne k vec t else _
        simp only [h0, ↓reduceIte, ↓reduceDIte, Int.sub_zero]
        rw [← h0]; exact ih t
      · change (iterOp (krawStepOneList 0) k l).getD t.val 0 - (if t.val = 0 then 0 else (iterOp (krawStepOneList 0) k l).getD (t.val - 1) 0) =
          if h : t.val = 0 then iterOp krawStepOne k vec t else iterOp krawStepOne k vec t - iterOp krawStepOne k vec ⟨t.val - 1, by omega⟩
        simp only [h0, ↓reduceIte, ↓reduceDIte]
        rw [ih t, ih ⟨t.val - 1, by omega⟩]
  have hlen0 : (krawInitList d).length = d := by cases d <;> simp [krawInitList]
  have hlen_mid : (iterOp (krawStepZeroList 0) (n - j) (krawInitList d)).length = d := by
    generalize n - j = k
    induction k with
    | zero => exact hlen0
    | succ m ihm => simp [iterOp, krawStepZeroList_length, ihm]
  unfold krawList krawVec
  exact hiter1 j _ _ hlen_mid (hiter0 (n - j) _ _ hlen0 hinit) i

/-- Fast strict-list Delsarte coefficient `g_j` (strictly linear O(n * d) in kernel!). -/
def delsarteCoeffFast {d : Nat} (n r : Nat) (mu : Fin d → Int) (j : Nat) : Int :=
  let kl := krawList d n j
  sumFinInt (fun i => mu i * kl.getD i.val 0) -
    if h : j < d then ((2 ^ r : Nat) : Int) * mu ⟨j, h⟩ else 0

theorem delsarteCoeffFast_eq {d : Nat} (n r : Nat) (mu : Fin d → Int) (j : Nat) :
    delsarteCoeffFast n r mu j = delsarteCoeff n r mu j := by
  unfold delsarteCoeffFast delsarteCoeff
  dsimp only
  congr 1
  unfold sumFinInt
  apply foldl_add_congr
  intro i _
  rw [krawList_getD_eq_krawVec]

def delsarteCertCheckFast {d : Nat} (n r : Nat) (mu : Fin d → Int) : Bool :=
  (delsarteCoeffFast n r mu 0 < 0) &&
  (List.range n).all (fun k => delsarteCoeffFast n r mu (k + 1) ≤ 0)

theorem no_q4_stab_code_of_fast_delsarte_cert {n r d : Nat} (hd : d ≤ n + 1)
    (mu : Fin d → Int) (hcert : delsarteCertCheckFast n r mu = true)
    (S : Q4StabCode n r) (hcomm : S.commuting) (hfull : S.fullRank)
    (hdist : S.isDistanceGe d) : False := by
  apply no_q4_stab_code_of_delsarte_cert hd mu ?_ S hcomm hfull hdist
  unfold delsarteCertCheck delsarteCertCheckFast at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert ⊢
  constructor
  · rw [← delsarteCoeffFast_eq]; exact hcert.1
  · intro k hk; rw [← delsarteCoeffFast_eq]; exact hcert.2 k hk

end QECCProof.Q4
