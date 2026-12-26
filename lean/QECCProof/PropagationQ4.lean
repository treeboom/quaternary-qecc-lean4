/-
  QECCProof/PropagationQ4.lean
  Standalone (Mathlib-free) formalization of the three standard quaternary (q = 4)
  quantum stabilizer code propagation theorems:
    1. Subcode (`[[n, k, d]]_4 -> [[n, k - 1, d]]_4`: pure for `1 <= k <= n`;
       general for `2 <= k <= n` so the target retains `k - 1 >= 1`).
    2. Lengthening (`[[n, k, d]]_4 -> [[n + 1, k, d]]_4` for `1 <= k <= n`).
    3. Pure shortening (`[[n, k, d]]_4 (pure) -> [[n - 1, k + 1, d - 1]]_4 (pure)`
       for `2 <= n`, `k + 2 <= n`, `2 <= d`).

  Every theorem is kernel-verified with ZERO `sorry`, ZERO `native_decide`,
  and ZERO external dependencies.
-/
import QECCProof.MacWilliamsLP

namespace QECCProof.Q4

/-! ### 1. Existence Predicates and Basic Q4Vec Algebra -/

/-- Existence of a commuting, full-rank pure `[[n, k, >= d]]_4` stabilizer code
    (`r = 2*(n - k)` binary stabilizer generators; domain precondition `k <= n`). -/
def ExistsPureQ4Code (n k d : Nat) : Prop :=
  ∃ S : Q4StabCode n (2 * (n - k)), S.commuting ∧ S.fullRank ∧ S.isPureDistanceGe d

/-- Existence of a commuting, full-rank (possibly degenerate) `[[n, k, >= d]]_4`
    stabilizer code (`r = 2*(n - k)` binary stabilizer generators; domain `1 <= k <= n`).
    Note: for `k = 0` (self-dual `S = S^perp`), `isDistanceGe d` is vacuous because
    `S^perp \ S` is empty (use `ExistsPureQ4Code n 0 d` at `k = 0`), and `k > n`
    truncates `n - k = 0` in `Nat`. All propagation rules (`q4_subcode`, `q4_lengthening`,
    `q4_pure_shortening`) guard `k <= n` (and `k >= 2` / `k >= 1`), and all 385
    certified table bounds satisfy `10 <= k < n <= 95`. -/
def ExistsQ4Code (n k d : Nat) : Prop :=
  ∃ S : Q4StabCode n (2 * (n - k)), S.commuting ∧ S.fullRank ∧ S.isDistanceGe d

theorem ExistsQ4Code.of_pure {n k d : Nat} (h : ExistsPureQ4Code n k d) : ExistsQ4Code n k d := by
  rcases h with ⟨S, hcomm, hfull, hpure⟩
  exact ⟨S, hcomm, hfull, S.isDistanceGe_of_isPureDistanceGe hpure⟩

theorem ExistsPureQ4Code.mono_d {n k d1 d2 : Nat} (hle : d2 ≤ d1) (h : ExistsPureQ4Code n k d1) :
    ExistsPureQ4Code n k d2 := by
  rcases h with ⟨S, hcomm, hfull, hpure⟩
  exact ⟨S, hcomm, hfull, fun v hnz hcent => Nat.le_trans hle (hpure v hnz hcent)⟩

theorem ExistsQ4Code.mono_d {n k d1 d2 : Nat} (hle : d2 ≤ d1) (h : ExistsQ4Code n k d1) :
    ExistsQ4Code n k d2 := by
  rcases h with ⟨S, hcomm, hfull, hdist⟩
  exact ⟨S, hcomm, hfull, fun v hcent hnotin => Nat.le_trans hle (hdist v hcent hnotin)⟩

/-- Coordinatewise addition (XOR) on `Q4Vec n`. -/
def Q4Vec.add {n : Nat} (u v : Q4Vec n) : Q4Vec n :=
  { vx := fun j => f4Add (u.vx j) (v.vx j)
    vz := fun j => f4Add (u.vz j) (v.vz j) }

theorem Q4Vec.add_comm {n : Nat} (u v : Q4Vec n) : Q4Vec.add u v = Q4Vec.add v u := by
  rw [Q4Vec.ext_iff]; intro j; exact ⟨f4Add_comm _ _, f4Add_comm _ _⟩

theorem Q4Vec.add_assoc {n : Nat} (u v w : Q4Vec n) :
    Q4Vec.add (Q4Vec.add u v) w = Q4Vec.add u (Q4Vec.add v w) := by
  rw [Q4Vec.ext_iff]; intro j; exact ⟨f4Add_assoc _ _ _, f4Add_assoc _ _ _⟩

theorem Q4Vec.add_self {n : Nat} (u : Q4Vec n) : Q4Vec.add u u = Q4Vec.zero n := by
  rw [Q4Vec.ext_iff]; intro j; exact ⟨f4Add_self _, f4Add_self _⟩

theorem Q4Vec.add_zero {n : Nat} (u : Q4Vec n) : Q4Vec.add u (Q4Vec.zero n) = u := by
  rw [Q4Vec.ext_iff]; intro j; exact ⟨f4Add_zero _, f4Add_zero _⟩

theorem Q4Vec.zero_add {n : Nat} (u : Q4Vec n) : Q4Vec.add (Q4Vec.zero n) u = u := by
  rw [Q4Vec.ext_iff]; intro j; exact ⟨f4Zero_add _, f4Zero_add _⟩

theorem q4Symp_self {n : Nat} (u : Q4Vec n) : q4Symp u u = false := by
  unfold q4Symp foldXorFin
  apply foldl_xor_false
  intro j _
  rw [f4Mul_comm (u.vz j) (u.vx j), f4Add_self, f4Tr_zero]

theorem q4Symp_zero_right {n : Nat} (u : Q4Vec n) : q4Symp u (Q4Vec.zero n) = false := by
  unfold q4Symp foldXorFin
  apply foldl_xor_false
  intro j _
  change f4Tr (f4Add (f4Mul (u.vx j) ⟨0, by decide⟩) (f4Mul (u.vz j) ⟨0, by decide⟩)) = false
  rw [f4Mul_zero, f4Mul_zero, f4Add_zero, f4Tr_zero]

theorem q4Symp_add_left {n : Nat} (u1 u2 v : Q4Vec n) :
    q4Symp (Q4Vec.add u1 u2) v = xor (q4Symp u1 v) (q4Symp u2 v) := by
  unfold q4Symp foldXorFin
  rw [← foldl_xor_add]
  apply foldl_xor_congr
  intro j _
  change f4Tr (f4Add (f4Mul (f4Add (u1.vx j) (u2.vx j)) (v.vz j))
                     (f4Mul (f4Add (u1.vz j) (u2.vz j)) (v.vx j))) =
    xor (f4Tr (f4Add (f4Mul (u1.vx j) (v.vz j)) (f4Mul (u1.vz j) (v.vx j))))
        (f4Tr (f4Add (f4Mul (u2.vx j) (v.vz j)) (f4Mul (u2.vz j) (v.vx j))))
  have h : ∀ a b c d x y : F4,
      f4Tr (f4Add (f4Mul (f4Add a b) x) (f4Mul (f4Add c d) y)) =
        xor (f4Tr (f4Add (f4Mul a x) (f4Mul c y))) (f4Tr (f4Add (f4Mul b x) (f4Mul d y))) := by decide
  exact h _ _ _ _ _ _

theorem q4Symp_add_right {n : Nat} (u v1 v2 : Q4Vec n) :
    q4Symp u (Q4Vec.add v1 v2) = xor (q4Symp u v1) (q4Symp u v2) := by
  rw [q4Symp_comm_mw, q4Symp_add_left, q4Symp_comm_mw v1 u, q4Symp_comm_mw v2 u]

theorem Q4StabCode.combine_xor {n r : Nat} (S : Q4StabCode n r) (c1 c2 : Fin r → Bool) :
    S.combine (fun i => xor (c1 i) (c2 i)) = Q4Vec.add (S.combine c1) (S.combine c2) := by
  rw [Q4Vec.ext_iff]
  intro j
  exact ⟨foldl_f4Add_xor _ c1 c2 _, foldl_f4Add_xor _ c1 c2 _⟩

theorem Q4StabCode.inRowSpace_add {n r : Nat} (S : Q4StabCode n r) {u v : Q4Vec n}
    (hu : S.inRowSpace u) (hv : S.inRowSpace v) : S.inRowSpace (Q4Vec.add u v) := by
  rcases hu with ⟨c1, rfl⟩
  rcases hv with ⟨c2, rfl⟩
  exact ⟨fun i => xor (c1 i) (c2 i), (S.combine_xor c1 c2).symm⟩

theorem foldl_f4Add_indicator {α : Type} [DecidableEq α] (l : List α) (a0 : α) (f : α → F4)
    (hmem : a0 ∈ l) (hnodup : l.Nodup) :
    l.foldl (fun acc x => if (x == a0) then f4Add acc (f x) else acc) ⟨0, by decide⟩ = f a0 := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hnd := List.nodup_cons.mp hnodup
    by_cases heq : a = a0
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, f4Zero_add]
      rw [foldl_f4Add_init t]
      have h0 : t.foldl (fun acc x => if (x == a) then f4Add acc (f x) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
        have hzero : ∀ (m : List α), (a ∉ m) →
            m.foldl (fun acc x => if (x == a) then f4Add acc (f x) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
          intro m hm
          induction m with
          | nil => rfl
          | cons b tl ihl =>
            simp only [List.foldl_cons]
            have hne : b ≠ a := fun hba => hm (hba ▸ List.Mem.head _)
            have hbf : (b == a) = false := beq_eq_false_iff_ne.mpr hne
            rw [hbf]
            exact ihl (fun h => hm (List.Mem.tail _ h))
        exact hzero t hnd.1
      rw [h0, f4Add_zero]
    · have hbf : (a == a0) = false := beq_eq_false_iff_ne.mpr heq
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ht : a0 ∈ t := by
        cases hmem with
        | head => exact absurd rfl heq
        | tail _ h => exact h
      exact ih ht hnd.2

theorem Q4StabCode.combine_unit {n r : Nat} (S : Q4StabCode n r) (k : Fin r) :
    S.combine (fun i => i == k) = S.row k := by
  rw [Q4Vec.ext_iff]
  intro j
  exact ⟨foldl_f4Add_indicator (List.finRange r) k (fun i => S.hx i j) (List.mem_finRange k) (List.nodup_finRange r),
         foldl_f4Add_indicator (List.finRange r) k (fun i => S.hz i j) (List.mem_finRange k) (List.nodup_finRange r)⟩

theorem Q4StabCode.row_inRowSpace {n r : Nat} (S : Q4StabCode n r) (k : Fin r) :
    S.inRowSpace (S.row k) :=
  ⟨fun i => i == k, (S.combine_unit k).symm⟩

theorem Q4StabCode.combine_ext_zero {n r : Nat} (S : Q4StabCode n r) (hfull : S.fullRank)
    (c : Fin r → Bool) (h0 : S.combine c = Q4Vec.zero n) : ∀ i : Fin r, c i = false := by
  have heq := S.combine_inj hfull c (fun _ => false) (by rw [h0, S.combine_false])
  intro i; exact congrFun heq i

theorem Q4StabCode.isCentralizer_iff_inRowSpace {n r : Nat} (S : Q4StabCode n r) (v : Q4Vec n) :
    S.isCentralizer v ↔ ∀ u : Q4Vec n, S.inRowSpace u → q4Symp u v = false := by
  constructor
  · intro hcent u hu
    rcases hu with ⟨c, rfl⟩
    rw [q4Symp_combine_left]
    unfold foldXorFin
    apply foldl_xor_false
    intro i _
    rw [hcent i, Bool.and_false]
  · intro h i
    exact h (S.row i) (S.row_inRowSpace i)

/-! ### 2. Subcode Propagation: `[[n, k, d]]_4 -> [[n, k - 1, d]]_4` (`1 <= k <= n`) -/

/-- Exact character orthogonality over `Q4Vec n`:
    `sum_{v in Q4Vec n} (-1)^{<u, v>} = 16^n` if `u = 0`, else `0`. -/
theorem sumQ4Vec_char_orth : ∀ (n : Nat) (u : Q4Vec n),
    sumQ4Vec n (fun v => signBool (q4Symp u v)) =
      if q4VecEq u (Q4Vec.zero n) then ((16 ^ n : Nat) : Int) else 0
  | 0, u => by
    have h0 : q4VecEq u (Q4Vec.zero 0) = true := rfl
    have hs : q4Symp u (Q4Vec.zero 0) = false := rfl
    unfold sumQ4Vec; dsimp only
    rw [h0, hs]
    rfl
  | n + 1, u => by
    let ux := u.vx ⟨0, Nat.zero_lt_succ n⟩
    let uz := u.vz ⟨0, Nat.zero_lt_succ n⟩
    let ut := tailQ4Vec u
    have hu_eq : u = consQ4Vec ux uz ut := (consQ4Vec_tail u).symm
    have heq_split : q4VecEq u (Q4Vec.zero (n + 1)) =
        (((ux == ⟨0, by decide⟩) && (uz == ⟨0, by decide⟩)) && q4VecEq ut (Q4Vec.zero n)) := by
      unfold q4VecEq
      rw [List.finRange_succ, List.all_cons, List.all_map]
      rfl
    unfold sumQ4Vec
    have hinner : ∀ vx vz : F4,
        sumQ4Vec n (fun vt => signBool (q4Symp u (consQ4Vec vx vz vt))) =
          signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))) *
            (if q4VecEq ut (Q4Vec.zero n) then ((16 ^ n : Nat) : Int) else 0) := by
      intro vx vz
      rw [← sumQ4Vec_char_orth n ut, ← sumQ4Vec_mul_const]
      apply sumQ4Vec_congr
      intro vt
      rw [hu_eq, q4Symp_cons, signBool_xor]
    rw [sumF4_congr _ _ (fun vx => sumF4_congr _ _ (fun vz => hinner vx vz))]
    have hsingle : ∀ a b : F4,
        sumF4 (fun vx => sumF4 (fun vz => signBool (f4Tr (f4Add (f4Mul a vz) (f4Mul b vx))))) =
          if (a == ⟨0, by decide⟩) && (b == ⟨0, by decide⟩) then 16 else 0 := by
      decide
    let K : Int := if q4VecEq ut (Q4Vec.zero n) then ((16 ^ n : Nat) : Int) else 0
    have hpull :
        sumF4 (fun vx => sumF4 (fun vz => signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))) * K)) =
        sumF4 (fun vx => sumF4 (fun vz => signBool (f4Tr (f4Add (f4Mul ux vz) (f4Mul uz vx))))) * K := by
      rw [Int.mul_comm, ← sumF4_mul_const]
      apply sumF4_congr; intro vx
      rw [← sumF4_mul_const]
      apply sumF4_congr; intro vz
      exact Int.mul_comm _ _
    rw [hpull, hsingle ux uz, heq_split]
    cases ((ux == ⟨0, by decide⟩) && (uz == ⟨0, by decide⟩)) with
    | false => simp
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      cases hqt : q4VecEq ut (Q4Vec.zero n) with
      | false => simp [K, hqt]
      | true =>
        simp only [↓reduceIte, K, hqt]
        have hpow : (16 ^ (n + 1) : Nat) = 16 * 16 ^ n := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Int.natCast_mul]
        rfl

theorem sumQ4Vec_delta_one : ∀ (n : Nat) (u : Q4Vec n),
    sumQ4Vec n (fun v => if q4VecEq u v then 1 else 0) = 1
  | 0, u => by
    have h : q4VecEq u (Q4Vec.zero 0) = true := rfl
    unfold sumQ4Vec; dsimp only; rw [h]; rfl
  | n + 1, u => by
    let ux := u.vx ⟨0, Nat.zero_lt_succ n⟩
    let uz := u.vz ⟨0, Nat.zero_lt_succ n⟩
    let ut := tailQ4Vec u
    have hsplit : ∀ (vx vz : F4) (vt : Q4Vec n),
        q4VecEq u (consQ4Vec vx vz vt) = (((ux == vx) && (uz == vz)) && q4VecEq ut vt) := by
      intro vx vz vt
      unfold q4VecEq
      rw [List.finRange_succ, List.all_cons, List.all_map]
      rfl
    unfold sumQ4Vec
    have hinner : ∀ vx vz : F4,
        sumQ4Vec n (fun vt => if q4VecEq u (consQ4Vec vx vz vt) then 1 else 0) =
          if (ux == vx) && (uz == vz) then 1 else 0 := by
      intro vx vz
      rw [sumQ4Vec_congr _ _ (fun vt => by rw [hsplit vx vz vt])]
      cases ((ux == vx) && (uz == vz)) with
      | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact sumQ4Vec_zero
      | true => simp only [Bool.true_and, ↓reduceIte]; exact sumQ4Vec_delta_one n ut
    rw [sumF4_congr _ _ (fun vx => sumF4_congr _ _ (fun vz => hinner vx vz))]
    have h1 : ∀ a b : F4, sumF4 (fun vx => sumF4 (fun vz => if (a == vx) && (b == vz) then 1 else 0)) = 1 := by
      decide
    exact h1 ux uz

theorem sumBoolFun_const_one (r : Nat) : sumBoolFun r (fun _ => 1) = ((2 ^ r : Nat) : Int) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold sumBoolFun
    rw [ih]
    have hpow : (2 ^ (r + 1) : Nat) = 2 ^ r + 2 ^ r := by omega
    rw [hpow, Int.natCast_add]

theorem exists_pos_of_sumQ4Vec_pos : ∀ {n : Nat} (f : Q4Vec n → Int),
    0 < sumQ4Vec n f → ∃ v : Q4Vec n, 0 < f v
  | 0, f, hpos => ⟨Q4Vec.zero 0, hpos⟩
  | n + 1, f, hpos => by
    unfold sumQ4Vec at hpos
    have hex_f4 : ∀ (g : F4 → Int), 0 < sumF4 g → ∃ x : F4, 0 < g x := by
      intro g hg
      unfold sumF4 at hg
      by_cases h0 : 0 < g ⟨0, by decide⟩
      · exact ⟨⟨0, by decide⟩, h0⟩
      · by_cases h1 : 0 < g ⟨1, by decide⟩
        · exact ⟨⟨1, by decide⟩, h1⟩
        · by_cases h2 : 0 < g ⟨2, by decide⟩
          · exact ⟨⟨2, by decide⟩, h2⟩
          · exact ⟨⟨3, by decide⟩, by omega⟩
    rcases hex_f4 _ hpos with ⟨vx, hvx⟩
    rcases hex_f4 _ hvx with ⟨vz, hvz⟩
    rcases exists_pos_of_sumQ4Vec_pos (fun vt => f (consQ4Vec vx vz vt)) hvz with ⟨vt, hvt⟩
    exact ⟨consQ4Vec vx vz vt, hvt⟩

theorem sumBoolFun_nonneg_ge_one {r : Nat} (f : (Fin r → Bool) → Int)
    (hnn : ∀ c, 0 ≤ f c) (c0 : Fin r → Bool) (hge : 1 ≤ f c0) :
    1 ≤ sumBoolFun r f := by
  induction r with
  | zero =>
    unfold sumBoolFun
    have heq : (fun i : Fin 0 => i.elim0) = c0 := funext (fun i => i.elim0)
    rw [heq]; exact hge
  | succ r ih =>
    unfold sumBoolFun
    let t0 : Fin r → Bool := fun i => c0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hcons : consBool (c0 ⟨0, Nat.zero_lt_succ r⟩) t0 = c0 := by
      funext i
      cases i with
      | mk val hlt => cases val with | zero => rfl | succ k => rfl
    cases hb : c0 ⟨0, Nat.zero_lt_succ r⟩ with
    | false =>
      have h1 : 1 ≤ sumBoolFun r (fun c => f (consBool false c)) :=
        ih (fun c => f (consBool false c)) (fun c => hnn _) t0 (by rw [← hb, hcons]; exact hge)
      have h2 : 0 ≤ sumBoolFun r (fun c => f (consBool true c)) :=
        sumBoolFun_nonneg _ (fun c => hnn _)
      omega
    | true =>
      have h1 : 0 ≤ sumBoolFun r (fun c => f (consBool false c)) :=
        sumBoolFun_nonneg _ (fun c => hnn _)
      have h2 : 1 ≤ sumBoolFun r (fun c => f (consBool true c)) :=
        ih (fun c => f (consBool true c)) (fun c => hnn _) t0 (by rw [← hb, hcons]; exact hge)
      omega

/-- Cardinality of centralizer: `2^r * |S^perp| = 16^n` for any full-rank `Q4StabCode n r`. -/
theorem cent_card_eq {n r : Nat} (S : Q4StabCode n r) (hfull : S.fullRank) :
    ((2 ^ r : Nat) : Int) * sumQ4Vec n (fun v => if S.isCentralizerBool v then 1 else 0) =
      ((16 ^ n : Nat) : Int) := by
  have hLHS :
      sumQ4Vec n (fun v => sumBoolFun r (fun c => signBool (q4Symp (S.combine c) v))) =
      ((2 ^ r : Nat) : Int) * sumQ4Vec n (fun v => if S.isCentralizerBool v then 1 else 0) := by
    rw [← sumQ4Vec_mul_const]
    apply sumQ4Vec_congr
    intro v
    rw [sumBoolFun_congr _ _ (fun c => by rw [q4Symp_combine_left])]
    rw [sumBoolFun_char_orth (fun i => q4Symp (S.row i) v)]
    unfold Q4StabCode.isCentralizerBool
    cases (List.finRange r).all (fun i => !q4Symp (S.row i) v) <;> simp
  have hRHS :
      sumBoolFun r (fun c => sumQ4Vec n (fun v => signBool (q4Symp (S.combine c) v))) =
      ((16 ^ n : Nat) : Int) := by
    rw [sumBoolFun_congr _ _ (fun c => sumQ4Vec_char_orth n (S.combine c))]
    have heq_all : ∀ c : Fin r → Bool,
        q4VecEq (S.combine c) (Q4Vec.zero n) = (List.finRange r).all (fun i => c i == false) := by
      intro c
      cases h1 : q4VecEq (S.combine c) (Q4Vec.zero n) with
      | true =>
        have hz : S.combine c = Q4Vec.zero n := (q4VecEq_eq_true _ _).mp h1
        have hc := S.combine_ext_zero hfull c hz
        symm; rw [List.all_eq_true]; intro i _; rw [hc i]; rfl
      | false =>
        cases h2 : (List.finRange r).all (fun i => c i == false) with
        | false => rfl
        | true =>
          have hc : c = fun _ => false := by
            funext i
            exact beq_iff_eq.mp ((List.all_eq_true.mp h2) i (List.mem_finRange i))
          rw [hc, S.combine_false] at h1
          have ht : q4VecEq (Q4Vec.zero n) (Q4Vec.zero n) = true := (q4VecEq_eq_true _ _).mpr rfl
          rw [ht] at h1; contradiction
    rw [sumBoolFun_congr _ _ (fun c => by rw [heq_all c])]
    exact sumBoolFun_delta (fun _ => false) (fun _ => ((16 ^ n : Nat) : Int))
  rw [← hLHS, ← sumBoolFun_sumQ4Vec_swap, hRHS]

/-- Existence of a centralizer element outside the stabilizer rowspace whenever `r < 2 * n`. -/
theorem exists_centralizer_not_inRowSpace {n r : Nat} (S : Q4StabCode n r)
    (hfull : S.fullRank) (hr : r < 2 * n) :
    ∃ v : Q4Vec n, S.isCentralizer v ∧ ¬ S.inRowSpace v := by
  let cnt : Q4Vec n → Int := fun v => sumBoolFun r (fun c => if q4VecEq (S.combine c) v then 1 else 0)
  have hsum_cnt : sumQ4Vec n cnt = ((2 ^ r : Nat) : Int) := by
    change sumQ4Vec n (fun v => sumBoolFun r (fun c => if q4VecEq (S.combine c) v then 1 else 0)) = _
    rw [← sumBoolFun_sumQ4Vec_swap]
    rw [sumBoolFun_congr _ _ (fun c => sumQ4Vec_delta_one n (S.combine c))]
    exact sumBoolFun_const_one r
  have hcard := cent_card_eq S hfull
  have hpow_lt : (2 ^ r) * (2 ^ r) < 16 ^ n := by
    have h1 : (2 ^ r) * (2 ^ r) = 2 ^ (2 * r) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 16 ^ n = 2 ^ (4 * n) := by
      have h16 : (16 : Nat) = 2 ^ 4 := by decide
      rw [h16, ← Nat.pow_mul]
    rw [h1, h2]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos_cent : sumQ4Vec n cnt < sumQ4Vec n (fun v => if S.isCentralizerBool v then 1 else 0) := by
    rw [hsum_cnt]
    have h2r_pos : (0 : Int) < ((2 ^ r : Nat) : Int) := by
      exact Int.natCast_pos.mpr (Nat.two_pow_pos r)
    have hmul_lt : ((2 ^ r : Nat) : Int) * ((2 ^ r : Nat) : Int) <
        ((2 ^ r : Nat) : Int) * sumQ4Vec n (fun v => if S.isCentralizerBool v then 1 else 0) := by
      rw [hcard, ← Int.natCast_mul]
      exact Int.ofNat_lt.mpr hpow_lt
    exact Classical.byContradiction (fun hnot => by
      have hle' : sumQ4Vec n (fun v => if S.isCentralizerBool v then 1 else 0) ≤ ((2 ^ r : Nat) : Int) := by omega
      have hmul_le : ((2 ^ r : Nat) : Int) * sumQ4Vec n (fun v => if S.isCentralizerBool v then 1 else 0) ≤
          ((2 ^ r : Nat) : Int) * ((2 ^ r : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_left hle' (Int.le_of_lt h2r_pos)
      omega)
  have hdiff_pos : 0 < sumQ4Vec n (fun v => (if S.isCentralizerBool v then 1 else 0) - cnt v) := by
    have hsub : sumQ4Vec n (fun v => (if S.isCentralizerBool v then 1 else 0) + (- cnt v)) =
        sumQ4Vec n (fun v => if S.isCentralizerBool v then 1 else 0) + sumQ4Vec n (fun v => (-1) * cnt v) := by
      rw [sumQ4Vec_add]
      congr 1; apply sumQ4Vec_congr; intro v; omega
    rw [sumQ4Vec_mul_const] at hsub
    have hcongr : sumQ4Vec n (fun v => (if S.isCentralizerBool v then 1 else 0) - cnt v) =
        sumQ4Vec n (fun v => (if S.isCentralizerBool v then 1 else 0) + (- cnt v)) :=
      sumQ4Vec_congr _ _ (fun v => by omega)
    rw [hcongr, hsub]
    omega
  rcases exists_pos_of_sumQ4Vec_pos _ hdiff_pos with ⟨v, hv⟩
  have hcnt_nn : 0 ≤ cnt v :=
    sumBoolFun_nonneg _ (fun c => by cases q4VecEq (S.combine c) v <;> decide)
  have hcent_b : S.isCentralizerBool v = true := by
    cases hb : S.isCentralizerBool v with
    | true => rfl
    | false => rw [hb] at hv; simp at hv; omega
  have hnotin : ¬ S.inRowSpace v := by
    intro hin
    rcases hin with ⟨c0, hc0⟩
    have hge1 : 1 ≤ cnt v := by
      apply sumBoolFun_nonneg_ge_one _ (fun c => by cases q4VecEq (S.combine c) v <;> decide) c0
      have htrue : q4VecEq (S.combine c0) v = true := (q4VecEq_eq_true _ _).mpr hc0.symm
      rw [htrue]; decide
    rw [hcent_b] at hv; simp at hv; omega
  exact ⟨v, (S.isCentralizerBool_eq_true v).mp hcent_b, hnotin⟩

/-- Append one generator vector `g` as row `r` of `S`. -/
def Q4StabCode.appendRow {n r : Nat} (S : Q4StabCode n r) (g : Q4Vec n) : Q4StabCode n (r + 1) :=
  { hx := fun i j => if h : i.val < r then S.hx ⟨i.val, h⟩ j else g.vx j
    hz := fun i j => if h : i.val < r then S.hz ⟨i.val, h⟩ j else g.vz j }

theorem foldl_f4Add_finRange_succ_last {r : Nat} (f : Fin (r + 1) → F4) (c : Fin (r + 1) → Bool) :
    (List.finRange (r + 1)).foldl (fun acc i => if c i then f4Add acc (f i) else acc) ⟨0, by decide⟩ =
      f4Add ((List.finRange r).foldl (fun acc i => if c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then f4Add acc (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) else acc) ⟨0, by decide⟩)
            (if c ⟨r, Nat.lt_succ_self r⟩ then f ⟨r, Nat.lt_succ_self r⟩ else ⟨0, by decide⟩) := by
  have hfin : List.finRange (r + 1) = (List.finRange r).map Fin.castSucc ++ [⟨r, Nat.lt_succ_self r⟩] := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.getElem_finRange]
      by_cases hlt : idx < r
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]; rfl
      · have heq : idx = r := by simp at h1; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp
  rw [hfin, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  cases c ⟨r, Nat.lt_succ_self r⟩ with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (f4Add_zero _).symm
  | true => simp only [↓reduceIte]; rfl

theorem Q4StabCode.appendRow_combine {n r : Nat} (S : Q4StabCode n r) (g : Q4Vec n) (c : Fin (r + 1) → Bool) :
    (S.appendRow g).combine c =
      Q4Vec.add (S.combine (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (if c ⟨r, Nat.lt_succ_self r⟩ then g else Q4Vec.zero n) := by
  rw [Q4Vec.ext_iff]
  intro j
  constructor
  · change (List.finRange (r + 1)).foldl (fun acc i => if c i then f4Add acc ((S.appendRow g).hx i j) else acc) ⟨0, by decide⟩ = _
    rw [foldl_f4Add_finRange_succ_last]
    have h1 : (S.appendRow g).hx ⟨r, Nat.lt_succ_self r⟩ j = g.vx j := by
      unfold Q4StabCode.appendRow; simp
    have h2 : ∀ i : Fin r, (S.appendRow g).hx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j = S.hx i j := by
      intro i; unfold Q4StabCode.appendRow; simp [i.isLt]
    simp only [h1, h2]
    cases c ⟨r, Nat.lt_succ_self r⟩ <;> rfl
  · change (List.finRange (r + 1)).foldl (fun acc i => if c i then f4Add acc ((S.appendRow g).hz i j) else acc) ⟨0, by decide⟩ = _
    rw [foldl_f4Add_finRange_succ_last]
    have h1 : (S.appendRow g).hz ⟨r, Nat.lt_succ_self r⟩ j = g.vz j := by
      unfold Q4StabCode.appendRow; simp
    have h2 : ∀ i : Fin r, (S.appendRow g).hz ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j = S.hz i j := by
      intro i; unfold Q4StabCode.appendRow; simp [i.isLt]
    simp only [h1, h2]
    cases c ⟨r, Nat.lt_succ_self r⟩ <;> rfl

/-- Single-generator subcode step (`r -> r + 1` when `r < 2 * n`). -/
theorem subcode_step {n r : Nat} (S : Q4StabCode n r)
    (hcomm : S.commuting) (hfull : S.fullRank) (hr : r < 2 * n) :
    ∃ S' : Q4StabCode n (r + 1),
      S'.commuting ∧ S'.fullRank ∧
      (∀ v, S'.isCentralizer v → S.isCentralizer v) ∧
      (∀ v, S.inRowSpace v → S'.inRowSpace v) := by
  rcases exists_centralizer_not_inRowSpace S hfull hr with ⟨g, hg_cent, hg_notin⟩
  let S' := S.appendRow g
  have hrow_lt : ∀ i : Fin r, S'.row ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = S.row i := by
    intro i; rw [Q4Vec.ext_iff]; intro j; simp [S', Q4StabCode.appendRow, Q4StabCode.row, i.isLt]
  have hrow_last : S'.row ⟨r, Nat.lt_succ_self r⟩ = g := by
    rw [Q4Vec.ext_iff]; intro j; simp [S', Q4StabCode.appendRow, Q4StabCode.row]
  refine ⟨S', ?_, ?_, ?_, ?_⟩
  · intro i k
    have hi_lt := i.isLt
    have hk_lt := k.isLt
    by_cases hi : i.val < r <;> by_cases hk : k.val < r
    · have hi' : i = ⟨i.val, Nat.lt_succ_of_lt hi⟩ := rfl
      have hk' : k = ⟨k.val, Nat.lt_succ_of_lt hk⟩ := rfl
      rw [hi', hk', hrow_lt ⟨i.val, hi⟩, hrow_lt ⟨k.val, hk⟩]
      exact hcomm ⟨i.val, hi⟩ ⟨k.val, hk⟩
    · have hk_eq : k = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
      have hi' : i = ⟨i.val, Nat.lt_succ_of_lt hi⟩ := rfl
      rw [hi', hk_eq, hrow_lt ⟨i.val, hi⟩, hrow_last]
      exact hg_cent ⟨i.val, hi⟩
    · have hi_eq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
      have hk' : k = ⟨k.val, Nat.lt_succ_of_lt hk⟩ := rfl
      rw [hi_eq, hk', hrow_last, hrow_lt ⟨k.val, hk⟩, q4Symp_comm_mw]
      exact hg_cent ⟨k.val, hk⟩
    · have hi_eq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
      have hk_eq : k = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq, hk_eq, hrow_last]
      exact q4Symp_self g
  · intro c hc
    have h0 : S'.combine c = Q4Vec.zero n := (Q4Vec.ext_iff _ _).mpr hc
    rw [S.appendRow_combine g c] at h0
    cases hlast : c ⟨r, Nat.lt_succ_self r⟩ with
    | false =>
      rw [hlast] at h0; simp only [Bool.false_eq_true, ↓reduceIte, Q4Vec.add_zero] at h0
      have hpref := S.combine_ext_zero hfull (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) h0
      intro i
      have hi_lt := i.isLt
      by_cases hi : i.val < r
      · exact hpref ⟨i.val, hi⟩
      · have : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
        rw [this, hlast]
    | true =>
      rw [hlast] at h0; simp only [↓reduceIte] at h0
      exfalso; apply hg_notin
      refine ⟨fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
      have hadd := congrArg (fun x => Q4Vec.add (S.combine (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) x) h0
      change Q4Vec.add (S.combine (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (Q4Vec.add (S.combine (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) g) =
             Q4Vec.add (S.combine (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (Q4Vec.zero n) at hadd
      rw [← Q4Vec.add_assoc, Q4Vec.add_self, Q4Vec.zero_add, Q4Vec.add_zero] at hadd
      exact hadd
  · intro v hcent i
    rw [← hrow_lt i]
    exact hcent ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  · intro v hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨fun i => if h : i.val < r then c ⟨i.val, h⟩ else false, ?_⟩
    rw [S.appendRow_combine g]
    have hlt_false : ¬ (r < r) := Nat.lt_irrefl r
    simp only [hlt_false, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Q4Vec.add_zero]
    congr 1; funext i; simp [i.isLt]

/-- Transport helper for `Q4StabCode n r1 -> Q4StabCode n r2` along `r1 = r2`. -/
theorem exists_pure_castR {n r1 r2 d : Nat} (h : r1 = r2)
    (S : Q4StabCode n r1) (hc : S.commuting) (hf : S.fullRank) (hp : S.isPureDistanceGe d) :
    ∃ S' : Q4StabCode n r2, S'.commuting ∧ S'.fullRank ∧ S'.isPureDistanceGe d := by
  subst h; exact ⟨S, hc, hf, hp⟩

theorem exists_dist_castR {n r1 r2 d : Nat} (h : r1 = r2)
    (S : Q4StabCode n r1) (hc : S.commuting) (hf : S.fullRank) (hd : S.isDistanceGe d) :
    ∃ S' : Q4StabCode n r2, S'.commuting ∧ S'.fullRank ∧ S'.isDistanceGe d := by
  subst h; exact ⟨S, hc, hf, hd⟩

/-- SUBCODE PROPAGATION (PURE): `[[n, k, d]]_4 (pure) -> [[n, k - 1, d]]_4 (pure)` for `1 <= k <= n`. -/
theorem q4_subcode_pure {n k d : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (h : ExistsPureQ4Code n k d) : ExistsPureQ4Code n (k - 1) d := by
  rcases h with ⟨S, hcomm, hfull, hpure⟩
  have hr1 : 2 * (n - k) < 2 * n := by omega
  rcases subcode_step S hcomm hfull hr1 with ⟨S1, hc1, hf1, hcent1, _⟩
  have hr2 : 2 * (n - k) + 1 < 2 * n := by omega
  rcases subcode_step S1 hc1 hf1 hr2 with ⟨S2, hc2, hf2, hcent2, _⟩
  exact exists_pure_castR (by omega) S2 hc2 hf2 (fun v hnz hcent => hpure v hnz (hcent1 v (hcent2 v hcent)))

/-- SUBCODE PROPAGATION (GENERAL): `[[n, k, d]]_4 -> [[n, k - 1, d]]_4` for `2 <= k <= n`
    (retaining `k - 1 >= 1` so `ExistsQ4Code` never degenerates to vacuous `k = 0`). -/
theorem q4_subcode {n k d : Nat} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (h : ExistsQ4Code n k d) : ExistsQ4Code n (k - 1) d := by
  rcases h with ⟨S, hcomm, hfull, hdist⟩
  have hr1 : 2 * (n - k) < 2 * n := by omega
  rcases subcode_step S hcomm hfull hr1 with ⟨S1, hc1, hf1, hcent1, hrow1⟩
  have hr2 : 2 * (n - k) + 1 < 2 * n := by omega
  rcases subcode_step S1 hc1 hf1 hr2 with ⟨S2, hc2, hf2, hcent2, hrow2⟩
  exact exists_dist_castR (by omega) S2 hc2 hf2
    (fun v hcent hnotin => hdist v (hcent1 v (hcent2 v hcent)) (fun hin => hnotin (hrow2 v (hrow1 v hin))))

/-! ### 3. Lengthening Propagation: `[[n, k, d]]_4 -> [[n + 1, k, d]]_4` (`1 <= k <= n`) -/

/-- Prepend a single ancilla ququart stabilized by `(0, 1)` and `(0, a)` at coordinate 0. -/
def Q4StabCode.lengthen {n r : Nat} (S : Q4StabCode n r) : Q4StabCode (n + 1) (r + 2) :=
  { hx := fun i j =>
      if h : i.val < r then
        match j with
        | ⟨0, _⟩ => ⟨0, by decide⟩
        | ⟨k + 1, hk⟩ => S.hx ⟨i.val, h⟩ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      else ⟨0, by decide⟩
    hz := fun i j =>
      if h : i.val < r then
        match j with
        | ⟨0, _⟩ => ⟨0, by decide⟩
        | ⟨k + 1, hk⟩ => S.hz ⟨i.val, h⟩ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      else if i.val = r then
        match j with
        | ⟨0, _⟩ => ⟨1, by decide⟩
        | ⟨_ + 1, _⟩ => ⟨0, by decide⟩
      else
        match j with
        | ⟨0, _⟩ => ⟨2, by decide⟩
        | ⟨_ + 1, _⟩ => ⟨0, by decide⟩ }

theorem Q4StabCode.lengthen_row_lt {n r : Nat} (S : Q4StabCode n r) (i : Fin r) :
    S.lengthen.row ⟨i.val, by omega⟩ = consQ4Vec ⟨0, by decide⟩ ⟨0, by decide⟩ (S.row i) := by
  rw [Q4Vec.ext_iff]
  intro j
  cases j with
  | mk val hlt =>
    cases val with
    | zero => simp [Q4StabCode.lengthen, Q4StabCode.row, consQ4Vec, i.isLt]; exact ⟨rfl, rfl⟩
    | succ k => simp [Q4StabCode.lengthen, Q4StabCode.row, consQ4Vec, i.isLt]

theorem Q4StabCode.lengthen_row_r {n r : Nat} (S : Q4StabCode n r) :
    S.lengthen.row ⟨r, by omega⟩ = consQ4Vec ⟨0, by decide⟩ ⟨1, by decide⟩ (Q4Vec.zero n) := by
  rw [Q4Vec.ext_iff]
  intro j
  cases j with
  | mk val hlt =>
    cases val with
    | zero => simp [Q4StabCode.lengthen, Q4StabCode.row, consQ4Vec, Q4Vec.zero]; exact ⟨rfl, rfl⟩
    | succ k => simp [Q4StabCode.lengthen, Q4StabCode.row, consQ4Vec, Q4Vec.zero]

theorem Q4StabCode.lengthen_row_r1 {n r : Nat} (S : Q4StabCode n r) :
    S.lengthen.row ⟨r + 1, by omega⟩ = consQ4Vec ⟨0, by decide⟩ ⟨2, by decide⟩ (Q4Vec.zero n) := by
  rw [Q4Vec.ext_iff]
  intro j
  have hnlt : ¬ (r + 1 < r) := by omega
  cases j with
  | mk val hlt =>
    cases val with
    | zero => simp [Q4StabCode.lengthen, Q4StabCode.row, consQ4Vec, Q4Vec.zero, hnlt]; exact ⟨rfl, rfl⟩
    | succ k => simp [Q4StabCode.lengthen, Q4StabCode.row, consQ4Vec, Q4Vec.zero, hnlt]

theorem Q4StabCode.lengthen_combine {n r : Nat} (S : Q4StabCode n r) (c : Fin (r + 2) → Bool) :
    S.lengthen.combine c =
      consQ4Vec ⟨0, by decide⟩
        (f4Add (if c ⟨r, by omega⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩)
               (if c ⟨r + 1, by omega⟩ then ⟨2, by decide⟩ else ⟨0, by decide⟩))
        (S.combine (fun i => c ⟨i.val, by omega⟩)) := by
  rw [Q4Vec.ext_iff]
  intro j
  have hsplit2 : ∀ (f : Fin (r + 2) → F4),
      (List.finRange (r + 2)).foldl (fun acc i => if c i then f4Add acc (f i) else acc) ⟨0, by decide⟩ =
      f4Add ((List.finRange r).foldl (fun acc i => if c ⟨i.val, by omega⟩ then f4Add acc (f ⟨i.val, by omega⟩) else acc) ⟨0, by decide⟩)
            (f4Add (if c ⟨r, by omega⟩ then f ⟨r, by omega⟩ else ⟨0, by decide⟩)
                   (if c ⟨r + 1, by omega⟩ then f ⟨r + 1, by omega⟩ else ⟨0, by decide⟩)) := by
    intro f
    have h1 := foldl_f4Add_finRange_succ_last f c
    have h2 := foldl_f4Add_finRange_succ_last (fun i : Fin (r + 1) => f ⟨i.val, by omega⟩) (fun i : Fin (r + 1) => c ⟨i.val, by omega⟩)
    rw [h1, h2, f4Add_assoc]
  cases j with
  | mk val hlt =>
    cases val with
    | zero =>
      constructor
      · change (List.finRange (r + 2)).foldl (fun acc i => if c i then f4Add acc (S.lengthen.hx i ⟨0, hlt⟩) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩
        rw [hsplit2]
        have hlt0 : ∀ i : Fin r, S.lengthen.hx ⟨i.val, by omega⟩ ⟨0, by omega⟩ = ⟨0, by decide⟩ := by
          intro i; simp [Q4StabCode.lengthen, i.isLt]; rfl
        have hr0 : S.lengthen.hx ⟨r, by omega⟩ ⟨0, by omega⟩ = ⟨0, by decide⟩ := by simp [Q4StabCode.lengthen]
        have hr1 : S.lengthen.hx ⟨r + 1, by omega⟩ ⟨0, by omega⟩ = ⟨0, by decide⟩ := by
          have hnlt : ¬ (r + 1 < r) := by omega
          simp [Q4StabCode.lengthen, hnlt]
        have hfold0 : (List.finRange r).foldl (fun acc (i : Fin r) => if c ⟨i.val, by omega⟩ then f4Add acc ⟨0, by decide⟩ else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
          have hgen : ∀ (l : List (Fin r)), l.foldl (fun acc (i : Fin r) => if c ⟨i.val, by omega⟩ then f4Add acc ⟨0, by decide⟩ else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.foldl_cons]
              cases hc : c ⟨a.val, by omega⟩ with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
              | true =>
                have h00 : f4Add ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
                simp only [↓reduceIte, h00]; exact ih
          exact hgen _
        simp only [hlt0, hr0, hr1, hfold0]
        cases c ⟨r, by omega⟩ <;> cases c ⟨r + 1, by omega⟩ <;> decide
      · change (List.finRange (r + 2)).foldl (fun acc i => if c i then f4Add acc (S.lengthen.hz i ⟨0, hlt⟩) else acc) ⟨0, by decide⟩ = _
        rw [hsplit2]
        have hlt0 : ∀ i : Fin r, S.lengthen.hz ⟨i.val, by omega⟩ ⟨0, by omega⟩ = ⟨0, by decide⟩ := by
          intro i; simp [Q4StabCode.lengthen, i.isLt]; rfl
        have hr0 : S.lengthen.hz ⟨r, by omega⟩ ⟨0, by omega⟩ = ⟨1, by decide⟩ := by simp [Q4StabCode.lengthen]; rfl
        have hr1 : S.lengthen.hz ⟨r + 1, by omega⟩ ⟨0, by omega⟩ = ⟨2, by decide⟩ := by
          have hnlt : ¬ (r + 1 < r) := by omega
          simp [Q4StabCode.lengthen, hnlt]; rfl
        have hfold0 : (List.finRange r).foldl (fun acc (i : Fin r) => if c ⟨i.val, by omega⟩ then f4Add acc ⟨0, by decide⟩ else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
          have hgen : ∀ (l : List (Fin r)), l.foldl (fun acc (i : Fin r) => if c ⟨i.val, by omega⟩ then f4Add acc ⟨0, by decide⟩ else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.foldl_cons]
              cases hc : c ⟨a.val, by omega⟩ with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
              | true =>
                have h00 : f4Add ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
                simp only [↓reduceIte, h00]; exact ih
          exact hgen _
        simp only [hlt0, hr0, hr1, hfold0, f4Zero_add]
        rfl
    | succ k =>
      constructor
      · change (List.finRange (r + 2)).foldl (fun acc i => if c i then f4Add acc (S.lengthen.hx i ⟨k + 1, hlt⟩) else acc) ⟨0, by decide⟩ = _
        rw [hsplit2]
        have hlt1 : ∀ i : Fin r, S.lengthen.hx ⟨i.val, by omega⟩ ⟨k + 1, hlt⟩ = S.hx i ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ := by
          intro i; simp [Q4StabCode.lengthen, i.isLt]
        have hr0 : S.lengthen.hx ⟨r, by omega⟩ ⟨k + 1, hlt⟩ = ⟨0, by decide⟩ := by simp [Q4StabCode.lengthen]
        have hr1 : S.lengthen.hx ⟨r + 1, by omega⟩ ⟨k + 1, hlt⟩ = ⟨0, by decide⟩ := by
          have hnlt : ¬ (r + 1 < r) := by omega
          simp [Q4StabCode.lengthen, hnlt]
        simp only [hlt1, hr0, hr1]
        have h0 : f4Add (if c ⟨r, by omega⟩ then ⟨0, by decide⟩ else ⟨0, by decide⟩)
                        (if c ⟨r + 1, by omega⟩ then ⟨0, by decide⟩ else ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
          cases c ⟨r, by omega⟩ <;> cases c ⟨r + 1, by omega⟩ <;> decide
        rw [h0, f4Add_zero]; rfl
      · change (List.finRange (r + 2)).foldl (fun acc i => if c i then f4Add acc (S.lengthen.hz i ⟨k + 1, hlt⟩) else acc) ⟨0, by decide⟩ = _
        rw [hsplit2]
        have hlt1 : ∀ i : Fin r, S.lengthen.hz ⟨i.val, by omega⟩ ⟨k + 1, hlt⟩ = S.hz i ⟨k, Nat.lt_of_succ_lt_succ hlt⟩ := by
          intro i; simp [Q4StabCode.lengthen, i.isLt]
        have hr0 : S.lengthen.hz ⟨r, by omega⟩ ⟨k + 1, hlt⟩ = ⟨0, by decide⟩ := by simp [Q4StabCode.lengthen]
        have hr1 : S.lengthen.hz ⟨r + 1, by omega⟩ ⟨k + 1, hlt⟩ = ⟨0, by decide⟩ := by
          have hnlt : ¬ (r + 1 < r) := by omega
          simp [Q4StabCode.lengthen, hnlt]
        simp only [hlt1, hr0, hr1]
        have h0 : f4Add (if c ⟨r, by omega⟩ then ⟨0, by decide⟩ else ⟨0, by decide⟩)
                        (if c ⟨r + 1, by omega⟩ then ⟨0, by decide⟩ else ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
          cases c ⟨r, by omega⟩ <;> cases c ⟨r + 1, by omega⟩ <;> decide
        rw [h0, f4Add_zero]; rfl

theorem Q4StabCode.lengthen_commuting {n r : Nat} (S : Q4StabCode n r) (hcomm : S.commuting) :
    S.lengthen.commuting := by
  intro i k
  have hi_lt := i.isLt
  have hk_lt := k.isLt
  by_cases hi : i.val < r <;> by_cases hk : k.val < r
  · have hi' : i = ⟨i.val, by omega⟩ := rfl
    have hk' : k = ⟨k.val, by omega⟩ := rfl
    rw [hi', hk', S.lengthen_row_lt ⟨i.val, hi⟩, S.lengthen_row_lt ⟨k.val, hk⟩, q4Symp_cons]
    have h0 : f4Tr (f4Add (f4Mul ⟨0, by decide⟩ ⟨0, by decide⟩) (f4Mul ⟨0, by decide⟩ ⟨0, by decide⟩)) = false := by decide
    rw [h0, xor_false_l]
    exact hcomm ⟨i.val, hi⟩ ⟨k.val, hk⟩
  · have hi' : i = ⟨i.val, by omega⟩ := rfl
    rw [hi', S.lengthen_row_lt ⟨i.val, hi⟩]
    by_cases hkr : k.val = r
    · have hk' : k = ⟨r, by omega⟩ := Fin.ext hkr
      rw [hk', S.lengthen_row_r, q4Symp_cons, q4Symp_zero_right]; decide
    · have hk' : k = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk', S.lengthen_row_r1, q4Symp_cons, q4Symp_zero_right]; decide
  · have hk' : k = ⟨k.val, by omega⟩ := rfl
    rw [hk', S.lengthen_row_lt ⟨k.val, hk⟩, q4Symp_comm_mw]
    by_cases hir : i.val = r
    · have hi' : i = ⟨r, by omega⟩ := Fin.ext hir
      rw [hi', S.lengthen_row_r, q4Symp_cons, q4Symp_zero_right]; decide
    · have hi' : i = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi', S.lengthen_row_r1, q4Symp_cons, q4Symp_zero_right]; decide
  · by_cases hir : i.val = r <;> by_cases hkr : k.val = r
    · have hi' : i = ⟨r, by omega⟩ := Fin.ext hir
      have hk' : k = ⟨r, by omega⟩ := Fin.ext hkr
      rw [hi', hk', S.lengthen_row_r, q4Symp_cons, q4Symp_zero_right]; decide
    · have hi' : i = ⟨r, by omega⟩ := Fin.ext hir
      have hk' : k = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi', hk', S.lengthen_row_r, S.lengthen_row_r1, q4Symp_cons, q4Symp_zero_right]; decide
    · have hi' : i = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hk' : k = ⟨r, by omega⟩ := Fin.ext hkr
      rw [hi', hk', S.lengthen_row_r1, S.lengthen_row_r, q4Symp_cons, q4Symp_zero_right]; decide
    · have hi' : i = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hk' : k = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi', hk', S.lengthen_row_r1, q4Symp_cons, q4Symp_zero_right]; decide

theorem Q4StabCode.lengthen_fullRank {n r : Nat} (S : Q4StabCode n r) (hfull : S.fullRank) :
    S.lengthen.fullRank := by
  intro c hc
  have h0 : S.lengthen.combine c = Q4Vec.zero (n + 1) := (Q4Vec.ext_iff _ _).mpr hc
  rw [S.lengthen_combine c] at h0
  have hcoord0 := ((Q4Vec.ext_iff _ _).mp h0 ⟨0, Nat.zero_lt_succ n⟩).2
  change f4Add (if c ⟨r, by omega⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩)
               (if c ⟨r + 1, by omega⟩ then ⟨2, by decide⟩ else ⟨0, by decide⟩) = ⟨0, by decide⟩ at hcoord0
  have hlast : c ⟨r, by omega⟩ = false ∧ c ⟨r + 1, by omega⟩ = false := by
    cases hr0 : c ⟨r, by omega⟩ <;> cases hr1 : c ⟨r + 1, by omega⟩ <;>
      simp [hr0, hr1] at hcoord0 <;> try exact ⟨rfl, rfl⟩
    all_goals exact absurd hcoord0 (by decide)
  have htail0 : S.combine (fun i => c ⟨i.val, by omega⟩) = Q4Vec.zero n := by
    rw [Q4Vec.ext_iff]
    intro j
    exact (Q4Vec.ext_iff _ _).mp h0 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have hpref := S.combine_ext_zero hfull (fun i => c ⟨i.val, by omega⟩) htail0
  intro i
  have hi_lt := i.isLt
  by_cases hi : i.val < r
  · exact hpref ⟨i.val, hi⟩
  · by_cases hir : i.val = r
    · have : i = ⟨r, by omega⟩ := Fin.ext hir; rw [this]; exact hlast.1
    · have : i = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; exact hlast.2

theorem Q4StabCode.lengthen_isDistanceGe {n r d : Nat} (S : Q4StabCode n r)
    (hdist : S.isDistanceGe d) : S.lengthen.isDistanceGe d := by
  intro v hcent hnotin
  let vx0 := v.vx ⟨0, Nat.zero_lt_succ n⟩
  let vz0 := v.vz ⟨0, Nat.zero_lt_succ n⟩
  let vt := tailQ4Vec v
  have hv_eq : v = consQ4Vec vx0 vz0 vt := (consQ4Vec_tail v).symm
  have htr1 : f4Tr vx0 = false := by
    have hr := hcent ⟨r, by omega⟩
    rw [S.lengthen_row_r, hv_eq, q4Symp_cons, q4Symp_comm_mw, q4Symp_zero_right, xor_false_r] at hr
    have hsimp : ∀ x z : F4, f4Tr (f4Add (f4Mul ⟨0, by decide⟩ z) (f4Mul ⟨1, by decide⟩ x)) = f4Tr x := by decide
    rw [hsimp] at hr; exact hr
  have htr2 : f4Tr (f4Mul ⟨2, by decide⟩ vx0) = false := by
    have hr := hcent ⟨r + 1, by omega⟩
    rw [S.lengthen_row_r1, hv_eq, q4Symp_cons, q4Symp_comm_mw, q4Symp_zero_right, xor_false_r] at hr
    have hsimp : ∀ x z : F4, f4Tr (f4Add (f4Mul ⟨0, by decide⟩ z) (f4Mul ⟨2, by decide⟩ x)) = f4Tr (f4Mul ⟨2, by decide⟩ x) := by decide
    rw [hsimp] at hr; exact hr
  have hvx0 : vx0 = ⟨0, by decide⟩ := by
    have haux : ∀ x : F4, f4Tr x = false → f4Tr (f4Mul ⟨2, by decide⟩ x) = false → x = ⟨0, by decide⟩ := by decide
    exact haux vx0 htr1 htr2
  have ht_cent : S.isCentralizer vt := by
    intro i
    have hi := hcent ⟨i.val, by omega⟩
    rw [S.lengthen_row_lt i, hv_eq, q4Symp_cons] at hi
    have hsimp : ∀ x z : F4, f4Tr (f4Add (f4Mul ⟨0, by decide⟩ z) (f4Mul ⟨0, by decide⟩ x)) = false := by decide
    rw [hsimp, xor_false_l] at hi; exact hi
  have ht_notin : ¬ S.inRowSpace vt := by
    intro hin
    rcases hin with ⟨c, hc⟩
    apply hnotin
    let b0 : Bool := (vz0.val % 2) == 1
    let b1 : Bool := (vz0.val / 2) == 1
    refine ⟨fun i => if h : i.val < r then c ⟨i.val, h⟩ else if i.val = r then b0 else b1, ?_⟩
    rw [S.lengthen_combine]
    have hpref : (fun i : Fin r => if h : i.val < r then c ⟨i.val, h⟩ else if i.val = r then b0 else b1) = c := by
      funext i; simp [i.isLt]
    have hbr : (if h : r < r then c ⟨r, h⟩ else if r = r then b0 else b1) = b0 := by simp
    have hbr1 : (if h : r + 1 < r then c ⟨r + 1, h⟩ else if r + 1 = r then b0 else b1) = b1 := by
      have h1 : ¬ (r + 1 < r) := by omega
      simp [h1]
    rw [hpref, hbr, hbr1, ← hc]
    have hvz0 : f4Add (if b0 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
                      (if b1 then ⟨2, by decide⟩ else ⟨0, by decide⟩) = vz0 := by
      have haux : ∀ z : F4,
          f4Add (if (z.val % 2) == 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
                (if (z.val / 2) == 1 then ⟨2, by decide⟩ else ⟨0, by decide⟩) = z := by decide
      exact haux vz0
    rw [hvz0, ← hvx0, ← hv_eq]
  have hwt_vt : d ≤ q4Weight vt := hdist vt ht_cent ht_notin
  rw [hv_eq, q4Weight_cons]
  omega

/-- LENGTHENING PROPAGATION: `[[n, k, d]]_4 -> [[n + 1, k, d]]_4` for `1 <= k <= n`. -/
theorem q4_lengthening {n k d : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) (h : ExistsQ4Code n k d) :
    ExistsQ4Code (n + 1) k d := by
  have _ := hk1
  rcases h with ⟨S, hcomm, hfull, hdist⟩
  exact exists_dist_castR (by omega) S.lengthen
    (S.lengthen_commuting hcomm) (S.lengthen_fullRank hfull) (S.lengthen_isDistanceGe hdist)

/-! ### 4. Pure Shortening Propagation: `[[n, k, d]]_4 (pure) -> [[n - 1, k + 1, d - 1]]_4 (pure)` -/

/-- Single-ququart symplectic form on `F4 x F4`. -/
@[inline] def symp1 (a b : F4 × F4) : Bool :=
  f4Tr (f4Add (f4Mul a.1 b.2) (f4Mul a.2 b.1))

/-- Coordinate 0 of a length-(n+1) ququart Pauli vector. -/
@[inline] def head1 {n : Nat} (v : Q4Vec (n + 1)) : F4 × F4 :=
  (v.vx ⟨0, Nat.zero_lt_succ n⟩, v.vz ⟨0, Nat.zero_lt_succ n⟩)

/-- The 4 F2 bits of a single-ququart Pauli `(vx, vz)`. -/
@[inline] def bit4 (t : Fin 4) (p : F4 × F4) : Bool :=
  match t.val with
  | 0 => (p.1.val % 2) == 1
  | 1 => (p.1.val / 2) == 1
  | 2 => (p.2.val % 2) == 1
  | _ => (p.2.val / 2) == 1

theorem bit4_add (t : Fin 4) (a b : F4 × F4) :
    bit4 t (f4Add a.1 b.1, f4Add a.2 b.2) = xor (bit4 t a) (bit4 t b) := by
  rcases a with ⟨ax, az⟩; rcases b with ⟨bx, bz⟩
  revert t ax az bx bz; decide

theorem eq_zero_of_all_bit4_false (p : F4 × F4) :
    bit4 ⟨0, by decide⟩ p = false → bit4 ⟨1, by decide⟩ p = false →
    bit4 ⟨2, by decide⟩ p = false → bit4 ⟨3, by decide⟩ p = false →
    p = (⟨0, by decide⟩, ⟨0, by decide⟩) := by
  rcases p with ⟨px, pz⟩; revert px pz; decide

/-- All 16 single-ququart Paulis `F4 x F4`. -/
def allPauli1 : List (F4 × F4) :=
  (List.finRange 4).flatMap (fun x => (List.finRange 4).map (fun z => (x, z)))

/-- Constructive witness: any <= 3 single-ququart Paulis admit a nonzero orthogonal Pauli. -/
def findOrtho3 (p0 p1 p2 : F4 × F4) : F4 × F4 :=
  match allPauli1.find? (fun q =>
    !((q.1 == ⟨0, by decide⟩) && (q.2 == ⟨0, by decide⟩)) &&
    !symp1 p0 q && !symp1 p1 q && !symp1 p2 q) with
  | some q => q
  | none => (⟨0, by decide⟩, ⟨0, by decide⟩)

theorem findOrtho3_spec (p0 p1 p2 : F4 × F4) :
    let q := findOrtho3 p0 p1 p2
    !((q.1 == ⟨0, by decide⟩) && (q.2 == ⟨0, by decide⟩)) = true ∧
    symp1 p0 q = false ∧ symp1 p1 q = false ∧ symp1 p2 q = false := by
  rcases p0 with ⟨x0, z0⟩; rcases p1 with ⟨x1, z1⟩; rcases p2 with ⟨x2, z2⟩
  revert x0 z0 x1 z1 x2 z2; decide

/-- Constructive solver: for any 4 upper-triangular single-ququart Paulis `p0, p1, p2, p3`
    (with `bit4 k p_t = false` for `k < t` and `bit4 t p_t = true`) and any 4 target
    symplectic bits `b0, b1, b2, b3`, returns `q : F4 x F4` with `symp1 p_t q = b_t`. -/
def solveOrtho4 (p0 p1 p2 p3 : F4 × F4) (b0 b1 b2 b3 : Bool) : F4 × F4 :=
  match allPauli1.find? (fun q =>
    (symp1 p0 q == b0) && (symp1 p1 q == b1) && (symp1 p2 q == b2) && (symp1 p3 q == b3)) with
  | some q => q
  | none => (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Helper: enumerate all 16 single-ququart Paulis by index `Fin 16`. -/
@[inline] def decodeP1 (k : Fin 16) : F4 × F4 :=
  (⟨k.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 4, by omega⟩)

theorem solveOrtho4_spec_aux : ∀ (k0 : Fin 8) (k1 : Fin 4) (k2 : Fin 2) (b0 b1 b2 b3 : Bool),
    let p0 := decodeP1 ⟨2 * k0.val + 1, by omega⟩
    let p1 := decodeP1 ⟨4 * k1.val + 2, by omega⟩
    let p2 := decodeP1 ⟨8 * k2.val + 4, by omega⟩
    let p3 := decodeP1 ⟨8, by decide⟩
    let q := solveOrtho4 p0 p1 p2 p3 b0 b1 b2 b3
    symp1 p0 q = b0 ∧ symp1 p1 q = b1 ∧ symp1 p2 q = b2 ∧ symp1 p3 q = b3 := by decide

theorem solveOrtho4_spec (p0 p1 p2 p3 : F4 × F4) (b0 b1 b2 b3 : Bool)
    (h00 : bit4 ⟨0, by decide⟩ p0 = true)
    (h10 : bit4 ⟨0, by decide⟩ p1 = false) (h11 : bit4 ⟨1, by decide⟩ p1 = true)
    (h20 : bit4 ⟨0, by decide⟩ p2 = false) (h21 : bit4 ⟨1, by decide⟩ p2 = false) (h22 : bit4 ⟨2, by decide⟩ p2 = true)
    (h30 : bit4 ⟨0, by decide⟩ p3 = false) (h31 : bit4 ⟨1, by decide⟩ p3 = false)
    (h32 : bit4 ⟨2, by decide⟩ p3 = false) (h33 : bit4 ⟨3, by decide⟩ p3 = true) :
    let q := solveOrtho4 p0 p1 p2 p3 b0 b1 b2 b3
    symp1 p0 q = b0 ∧ symp1 p1 q = b1 ∧ symp1 p2 q = b2 ∧ symp1 p3 q = b3 := by
  have hp0 : ∃ k0 : Fin 8, p0 = decodeP1 ⟨2 * k0.val + 1, by omega⟩ := by
    have h : ∀ x z : F4, bit4 ⟨0, by decide⟩ (x, z) = true →
        ∃ k0 : Fin 8, (x, z) = decodeP1 ⟨2 * k0.val + 1, by omega⟩ := by decide
    exact h p0.1 p0.2 h00
  have hp1 : ∃ k1 : Fin 4, p1 = decodeP1 ⟨4 * k1.val + 2, by omega⟩ := by
    have h : ∀ x z : F4, bit4 ⟨0, by decide⟩ (x, z) = false → bit4 ⟨1, by decide⟩ (x, z) = true →
        ∃ k1 : Fin 4, (x, z) = decodeP1 ⟨4 * k1.val + 2, by omega⟩ := by decide
    exact h p1.1 p1.2 h10 h11
  have hp2 : ∃ k2 : Fin 2, p2 = decodeP1 ⟨8 * k2.val + 4, by omega⟩ := by
    have h : ∀ x z : F4, bit4 ⟨0, by decide⟩ (x, z) = false → bit4 ⟨1, by decide⟩ (x, z) = false →
        bit4 ⟨2, by decide⟩ (x, z) = true → ∃ k2 : Fin 2, (x, z) = decodeP1 ⟨8 * k2.val + 4, by omega⟩ := by decide
    exact h p2.1 p2.2 h20 h21 h22
  have hp3 : p3 = decodeP1 ⟨8, by decide⟩ := by
    have h : ∀ x z : F4, bit4 ⟨0, by decide⟩ (x, z) = false → bit4 ⟨1, by decide⟩ (x, z) = false →
        bit4 ⟨2, by decide⟩ (x, z) = false → bit4 ⟨3, by decide⟩ (x, z) = true → (x, z) = decodeP1 ⟨8, by decide⟩ := by decide
    exact h p3.1 p3.2 h30 h31 h32 h33
  rcases hp0 with ⟨k0, rfl⟩
  rcases hp1 with ⟨k1, rfl⟩
  rcases hp2 with ⟨k2, rfl⟩
  rw [hp3]
  exact solveOrtho4_spec_aux k0 k1 k2 b0 b1 b2 b3

/-- Index map skipping pivot `piv : Fin (r + 1)`. -/
def skipFin {r : Nat} (piv : Fin (r + 1)) (i : Fin r) : Fin (r + 1) :=
  if i.val < piv.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipFin_ne {r : Nat} (piv : Fin (r + 1)) (i : Fin r) : skipFin piv i ≠ piv := by
  unfold skipFin
  by_cases h : i.val < piv.val
  · simp only [h, ↓reduceIte]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · simp only [h, ↓reduceIte]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega

theorem skipFin_inj {r : Nat} (piv : Fin (r + 1)) {i1 i2 : Fin r}
    (h : skipFin piv i1 = skipFin piv i2) : i1 = i2 := by
  unfold skipFin at h
  by_cases h1 : i1.val < piv.val <;> by_cases h2 : i2.val < piv.val
  · simp only [h1, h2, ↓reduceIte] at h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
  · simp only [h1, h2, ↓reduceIte] at h; have := congrArg Fin.val h; dsimp at this; omega
  · simp only [h1, h2, ↓reduceIte] at h; have := congrArg Fin.val h; dsimp at this; omega
  · simp only [h1, h2, ↓reduceIte] at h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)

theorem exists_skipFin_of_ne {r : Nat} (piv j : Fin (r + 1)) (hne : j ≠ piv) :
    ∃ i : Fin r, skipFin piv i = j := by
  have hj_lt := j.isLt
  have hp_lt := piv.isLt
  by_cases h : j.val < piv.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    unfold skipFin; simp only [h, ↓reduceIte]
  · have hgt : piv.val < j.val := by
      have : j.val ≠ piv.val := fun heq => hne (Fin.ext heq)
      omega
    refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    unfold skipFin
    have hnot : ¬ (j.val - 1 < piv.val) := by omega
    simp only [hnot, ↓reduceIte]
    exact Fin.ext (by dsimp; omega)

/-- Single-bit Gaussian elimination step on coordinate 0 using pivot row `piv`. -/
def elimOneBit {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1)) :
    Q4StabCode (n + 1) r :=
  { hx := fun i j =>
      let idx := skipFin piv i
      if bit4 t (head1 (S.row idx)) then f4Add (S.hx idx j) (S.hx piv j) else S.hx idx j
    hz := fun i j =>
      let idx := skipFin piv i
      if bit4 t (head1 (S.row idx)) then f4Add (S.hz idx j) (S.hz piv j) else S.hz idx j }

theorem elimOneBit_row {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1)) (i : Fin r) :
    (elimOneBit S t piv).row i =
      if bit4 t (head1 (S.row (skipFin piv i))) then
        Q4Vec.add (S.row (skipFin piv i)) (S.row piv)
      else S.row (skipFin piv i) := by
  rw [Q4Vec.ext_iff]
  intro j
  cases hb : bit4 t (head1 (S.row (skipFin piv i))) <;>
    (unfold Q4StabCode.row at hb; simp [elimOneBit, Q4StabCode.row, Q4Vec.add, hb])

theorem elimOneBit_row_inRowSpace {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1)) (i : Fin r) :
    S.inRowSpace ((elimOneBit S t piv).row i) := by
  rw [elimOneBit_row]
  cases bit4 t (head1 (S.row (skipFin piv i))) with
  | false => exact S.row_inRowSpace (skipFin piv i)
  | true => exact S.inRowSpace_add (S.row_inRowSpace (skipFin piv i)) (S.row_inRowSpace piv)

theorem elimOneBit_combine_inRowSpace {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1))
    (c : Fin r → Bool) :
    S.inRowSpace ((elimOneBit S t piv).combine c) := by
  have hlin : ∀ (l : List (Fin r)),
      ∃ d : Fin (r + 1) → Bool,
        (∀ j : Fin (n + 1),
          l.foldl (fun acc i => if c i then f4Add acc ((elimOneBit S t piv).hx i j) else acc) ⟨0, by decide⟩ = (S.combine d).vx j ∧
          l.foldl (fun acc i => if c i then f4Add acc ((elimOneBit S t piv).hz i j) else acc) ⟨0, by decide⟩ = (S.combine d).vz j) := by
    intro l
    induction l with
    | nil =>
      refine ⟨fun _ => false, fun j => ?_⟩
      rw [S.combine_false]; exact ⟨rfl, rfl⟩
    | cons a tl ih =>
      rcases ih with ⟨d, hd⟩
      rcases elimOneBit_row_inRowSpace S t piv a with ⟨da, hda⟩
      cases hca : c a with
      | false =>
        refine ⟨d, fun j => ?_⟩
        simp only [List.foldl_cons, hca, Bool.false_eq_true, ↓reduceIte]
        exact hd j
      | true =>
        refine ⟨fun i => xor (da i) (d i), fun j => ?_⟩
        have hj := (Q4Vec.ext_iff _ _).mp hda j
        simp only [List.foldl_cons, hca, ↓reduceIte, f4Zero_add]
        constructor
        · rw [foldl_f4Add_init tl c (fun i => (elimOneBit S t piv).hx i j), (hd j).1, S.combine_xor]
          change f4Add (((elimOneBit S t piv).row a).vx j) _ = _
          rw [hj.1]; rfl
        · rw [foldl_f4Add_init tl c (fun i => (elimOneBit S t piv).hz i j), (hd j).2, S.combine_xor]
          change f4Add (((elimOneBit S t piv).row a).vz j) _ = _
          rw [hj.2]; rfl
  rcases hlin (List.finRange r) with ⟨d, hd⟩
  exact ⟨d, (Q4Vec.ext_iff _ _).mpr hd⟩

theorem elimOneBit_commuting {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1))
    (hcomm : S.commuting) : (elimOneBit S t piv).commuting := by
  intro i k
  rcases elimOneBit_row_inRowSpace S t piv i with ⟨ci, hci⟩
  rcases elimOneBit_row_inRowSpace S t piv k with ⟨ck, hck⟩
  rw [hci, hck]
  exact (S.isCentralizer_iff_inRowSpace _).mp (S.combine_isCentralizer hcomm ck) _ ⟨ci, rfl⟩

/-- Explicit coefficient expansion for `elimOneBit`: any combination `c` of `elimOneBit S t piv`
    equals `S.combine d` where `d (skipFin piv i) = c i` for every `i : Fin r`. -/
theorem elimOneBit_combine_exact {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1))
    (c : Fin r → Bool) :
    ∃ d : Fin (r + 1) → Bool,
      (elimOneBit S t piv).combine c = S.combine d ∧ ∀ i : Fin r, d (skipFin piv i) = c i := by
  have hlin : ∀ (l : List (Fin r)), l.Nodup →
      ∃ d : Fin (r + 1) → Bool,
        (∀ j : Fin (n + 1),
          l.foldl (fun acc i => if c i then f4Add acc ((elimOneBit S t piv).hx i j) else acc) ⟨0, by decide⟩ = (S.combine d).vx j ∧
          l.foldl (fun acc i => if c i then f4Add acc ((elimOneBit S t piv).hz i j) else acc) ⟨0, by decide⟩ = (S.combine d).vz j) ∧
        (∀ i : Fin r, d (skipFin piv i) = if i ∈ l then c i else false) := by
    intro l hnd
    induction l with
    | nil =>
      refine ⟨fun _ => false, fun j => ?_, fun i => by simp⟩
      rw [S.combine_false]; exact ⟨rfl, rfl⟩
    | cons a tl ih =>
      have hnd' := List.nodup_cons.mp hnd
      rcases ih hnd'.2 with ⟨d, hd, hskip⟩
      cases hca : c a with
      | false =>
        refine ⟨d, fun j => ?_, fun i => ?_⟩
        · simp only [List.foldl_cons, hca, Bool.false_eq_true, ↓reduceIte]
          exact hd j
        · rw [hskip i]
          by_cases hia : i = a
          · subst hia; simp [hca, hnd'.1]
          · simp [hia]
      | true =>
        let da : Fin (r + 1) → Bool := fun j =>
          (j == skipFin piv a) || (bit4 t (head1 (S.row (skipFin piv a))) && (j == piv))
        have hda : (elimOneBit S t piv).row a = S.combine da := by
          rw [elimOneBit_row]
          cases hb : bit4 t (head1 (S.row (skipFin piv a))) with
          | false =>
            have hda_eq : da = fun j => j == skipFin piv a := by
              funext j; simp [da, hb]
            rw [hda_eq, S.combine_unit]; rfl
          | true =>
            have hda_eq : da = fun j => xor (j == skipFin piv a) (j == piv) := by
              funext j
              simp only [da, hb, Bool.true_and]
              by_cases h1 : j = skipFin piv a
              · subst h1
                have hne : skipFin piv a ≠ piv := skipFin_ne piv a
                simp [beq_eq_false_iff_ne.mpr hne]
              · simp [beq_eq_false_iff_ne.mpr h1]
            rw [hda_eq, S.combine_xor, S.combine_unit, S.combine_unit]; rfl
        refine ⟨fun j => xor (da j) (d j), fun j => ?_, fun i => ?_⟩
        · have hj := (Q4Vec.ext_iff _ _).mp hda j
          simp only [List.foldl_cons, hca, ↓reduceIte, f4Zero_add]
          constructor
          · rw [foldl_f4Add_init tl c (fun i => (elimOneBit S t piv).hx i j), (hd j).1, S.combine_xor]
            change f4Add (((elimOneBit S t piv).row a).vx j) _ = _
            rw [hj.1]; rfl
          · rw [foldl_f4Add_init tl c (fun i => (elimOneBit S t piv).hz i j), (hd j).2, S.combine_xor]
            change f4Add (((elimOneBit S t piv).row a).vz j) _ = _
            rw [hj.2]; rfl
        · have hne_piv : skipFin piv i ≠ piv := skipFin_ne piv i
          have hda_i : da (skipFin piv i) = (i == a) := by
            simp only [da, beq_eq_false_iff_ne.mpr hne_piv, Bool.and_false, Bool.or_false]
            by_cases hia : i = a
            · subst hia; simp
            · have hne : skipFin piv i ≠ skipFin piv a := fun heq => hia (skipFin_inj piv heq)
              simp [beq_eq_false_iff_ne.mpr hia, beq_eq_false_iff_ne.mpr hne]
          dsimp only
          rw [hda_i, hskip i]
          by_cases hia : i = a
          · subst hia; simp [hca, hnd'.1]
          · simp [beq_eq_false_iff_ne.mpr hia, hia]
  rcases hlin (List.finRange r) (List.nodup_finRange r) with ⟨d, hd, hskip⟩
  refine ⟨d, (Q4Vec.ext_iff _ _).mpr hd, fun i => ?_⟩
  simpa [List.mem_finRange] using hskip i

theorem elimOneBit_fullRank {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1))
    (hfull : S.fullRank) : (elimOneBit S t piv).fullRank := by
  intro c hc
  have h0 : (elimOneBit S t piv).combine c = Q4Vec.zero (n + 1) := (Q4Vec.ext_iff _ _).mpr hc
  rcases elimOneBit_combine_exact S t piv c with ⟨d, hd_eq, hd_skip⟩
  rw [h0] at hd_eq
  have hd0 := S.combine_ext_zero hfull d hd_eq.symm
  intro i
  rw [← hd_skip i]
  exact hd0 (skipFin piv i)

theorem elimOneBit_bit_zero {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1))
    (hpiv : bit4 t (head1 (S.row piv)) = true) (i : Fin r) :
    bit4 t (head1 ((elimOneBit S t piv).row i)) = false := by
  rw [elimOneBit_row]
  cases hb : bit4 t (head1 (S.row (skipFin piv i))) with
  | false => exact hb
  | true =>
    change bit4 t (f4Add (head1 (S.row (skipFin piv i))).1 (head1 (S.row piv)).1,
                   f4Add (head1 (S.row (skipFin piv i))).2 (head1 (S.row piv)).2) = false
    rw [bit4_add, hb, hpiv]; rfl

theorem elimOneBit_bit_preserve {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t k : Fin 4) (piv : Fin (r + 1))
    (hpres : ∀ j : Fin (r + 1), bit4 k (head1 (S.row j)) = false) (i : Fin r) :
    bit4 k (head1 ((elimOneBit S t piv).row i)) = false := by
  rw [elimOneBit_row]
  cases bit4 t (head1 (S.row (skipFin piv i))) with
  | false => exact hpres (skipFin piv i)
  | true =>
    change bit4 k (f4Add (head1 (S.row (skipFin piv i))).1 (head1 (S.row piv)).1,
                   f4Add (head1 (S.row (skipFin piv i))).2 (head1 (S.row piv)).2) = false
    rw [bit4_add, hpres (skipFin piv i), hpres piv]; rfl

theorem elimOneBit_cent_lift {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4) (piv : Fin (r + 1))
    (v : Q4Vec (n + 1)) (hcent' : (elimOneBit S t piv).isCentralizer v)
    (hpiv : q4Symp (S.row piv) v = false) : S.isCentralizer v := by
  intro j
  by_cases hjp : j = piv
  · subst hjp; exact hpiv
  · rcases exists_skipFin_of_ne piv j hjp with ⟨i, hi⟩
    have hi_cent := hcent' i
    rw [elimOneBit_row, hi] at hi_cent
    cases hb : bit4 t (head1 (S.row j)) with
    | false => rw [hb] at hi_cent; exact hi_cent
    | true =>
      rw [hb] at hi_cent
      simp only [↓reduceIte] at hi_cent
      rw [q4Symp_add_left, hpiv, xor_false_r] at hi_cent
      exact hi_cent

/-- Helper: if `S` is pure with distance `>= 2` and every row of `S` commutes at coordinate 0
    with some nonzero `q` (equivalently `symp1 (head1 (S.row i)) q = false` for all `i`),
    contradiction! -/
theorem not_all_head1_ortho {n r d : Nat} (S : Q4StabCode (n + 1) r)
    (hd : 2 ≤ d) (hpure : S.isPureDistanceGe d)
    (q : F4 × F4) (hqnz : !((q.1 == ⟨0, by decide⟩) && (q.2 == ⟨0, by decide⟩)) = true)
    (hortho : ∀ i : Fin r, symp1 (head1 (S.row i)) q = false) : False := by
  let v : Q4Vec (n + 1) := consQ4Vec q.1 q.2 (Q4Vec.zero n)
  have hnz : v.isNonzero := by
    refine ⟨⟨0, Nat.zero_lt_succ n⟩, ?_⟩
    change q.1 ≠ ⟨0, by decide⟩ ∨ q.2 ≠ ⟨0, by decide⟩
    by_cases hx : q.1 = ⟨0, by decide⟩
    · by_cases hz : q.2 = ⟨0, by decide⟩
      · rw [hx, hz] at hqnz; simp at hqnz
      · exact Or.inr hz
    · exact Or.inl hx
  have hcent : S.isCentralizer v := by
    intro i
    have hrow_eq : S.row i = consQ4Vec ((S.row i).vx ⟨0, Nat.zero_lt_succ n⟩) ((S.row i).vz ⟨0, Nat.zero_lt_succ n⟩) (tailQ4Vec (S.row i)) :=
      (consQ4Vec_tail (S.row i)).symm
    rw [hrow_eq, q4Symp_cons, q4Symp_zero_right, xor_false_r]
    exact hortho i
  have hwt : q4Weight v = 1 := by
    rw [q4Weight_cons]
    have hz0 : q4Weight (Q4Vec.zero n) = 0 := by
      unfold q4Weight Q4Vec.zero Q4Vec.isZeroAt
      have hfil : ((List.finRange n).filter (fun _ => false)) = [] := by
        induction (List.finRange n) with | nil => rfl | cons _ _ ih => exact ih
      simp [hfil]
    rw [hz0]
    cases hb : ((q.1 == ⟨0, by decide⟩) && (q.2 == ⟨0, by decide⟩)) with
    | true => rw [hb] at hqnz; contradiction
    | false => rfl
  have hge := hpure v hnz hcent
  omega

/-- Auxiliary: if `bit4 t` vanishes on all rows of `S'`, then `head1` of every row of `S`
    (which lies in the span of `S'` and at most 3 pivots `p0, p1, p2`) is orthogonal to some nonzero `q`. -/
theorem exists_pivot_bit {n r : Nat} (S : Q4StabCode (n + 1) r) (t : Fin 4)
    (hcontra : (∀ i : Fin r, bit4 t (head1 (S.row i)) = false) → False) :
    ∃ piv : Fin r, bit4 t (head1 (S.row piv)) = true :=
  Classical.byContradiction (fun hnone =>
    hcontra (fun i =>
      match hb : bit4 t (head1 (S.row i)) with
      | false => rfl
      | true => absurd ⟨i, hb⟩ hnone))

theorem symp1_add_left (a b q : F4 × F4) :
    symp1 (f4Add a.1 b.1, f4Add a.2 b.2) q = xor (symp1 a q) (symp1 b q) := by
  rcases a with ⟨ax, az⟩; rcases b with ⟨bx, bz⟩; rcases q with ⟨qx, qz⟩
  revert ax az bx bz qx qz; decide

/-- Constructive witness: any single-ququart Pauli whose `bit4 t` is `false` is orthogonal to `e_t^perp`. -/
def bitOrtho (t : Fin 4) : F4 × F4 :=
  match t.val with
  | 0 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2 => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | _ => (⟨1, by decide⟩, ⟨0, by decide⟩)

theorem bitOrtho_spec (t : Fin 4) (p : F4 × F4) :
    !(((bitOrtho t).1 == ⟨0, by decide⟩) && ((bitOrtho t).2 == ⟨0, by decide⟩)) = true ∧
    (symp1 p (bitOrtho t) = bit4 t p) := by
  rcases p with ⟨px, pz⟩; revert t px pz; decide

/-- For any `p0` and any `p` with `bit4 0 p = false` and `bit4 1 p = false`,
    `head1(S)` is spanned by `{p0, (0,1), (0,2)}` (3 vectors!) -> `findOrtho3` kills it! -/
theorem symp1_zero_of_bits_01 (q : F4 × F4)
    (h1 : symp1 (⟨0, by decide⟩, ⟨1, by decide⟩) q = false)
    (h2 : symp1 (⟨0, by decide⟩, ⟨2, by decide⟩) q = false) :
    ∀ p : F4 × F4, bit4 ⟨0, by decide⟩ p = false → bit4 ⟨1, by decide⟩ p = false →
      symp1 p q = false := by
  have h : ∀ (qx qz px pz : F4),
      symp1 (⟨0, by decide⟩, ⟨1, by decide⟩) (qx, qz) = false →
      symp1 (⟨0, by decide⟩, ⟨2, by decide⟩) (qx, qz) = false →
      bit4 ⟨0, by decide⟩ (px, pz) = false → bit4 ⟨1, by decide⟩ (px, pz) = false →
      symp1 (px, pz) (qx, qz) = false := by decide
  exact fun p hp0 hp1 => h q.1 q.2 p.1 p.2 h1 h2 hp0 hp1

/-- If `bit4 0 = bit4 1 = bit4 2 = false`, then `p` is a multiple of `(0, 2)`! -/
theorem symp1_zero_of_bits_012 (q : F4 × F4)
    (h3 : symp1 (⟨0, by decide⟩, ⟨2, by decide⟩) q = false) :
    ∀ p : F4 × F4, bit4 ⟨0, by decide⟩ p = false → bit4 ⟨1, by decide⟩ p = false →
      bit4 ⟨2, by decide⟩ p = false → symp1 p q = false := by
  have h : ∀ (qx qz px pz : F4),
      symp1 (⟨0, by decide⟩, ⟨2, by decide⟩) (qx, qz) = false →
      bit4 ⟨0, by decide⟩ (px, pz) = false → bit4 ⟨1, by decide⟩ (px, pz) = false →
      bit4 ⟨2, by decide⟩ (px, pz) = false → symp1 (px, pz) (qx, qz) = false := by decide
  exact fun p hp0 hp1 hp2 => h q.1 q.2 p.1 p.2 h3 hp0 hp1 hp2

/-- Lift coordinate-0 orthogonality across one `elimOneBit` step. -/
theorem elimOneBit_ortho_lift {n r : Nat} (S : Q4StabCode (n + 1) (r + 1)) (t : Fin 4)
    (piv : Fin (r + 1)) (q : F4 × F4)
    (hS' : ∀ i : Fin r, symp1 (head1 ((elimOneBit S t piv).row i)) q = false)
    (hpiv : symp1 (head1 (S.row piv)) q = false) :
    ∀ j : Fin (r + 1), symp1 (head1 (S.row j)) q = false := by
  intro j
  by_cases hjp : j = piv
  · subst hjp; exact hpiv
  · rcases exists_skipFin_of_ne piv j hjp with ⟨i, hi⟩
    have hi1 := hS' i
    rw [elimOneBit_row, hi] at hi1
    cases hb : bit4 t (head1 (S.row j)) with
    | false => rw [hb] at hi1; exact hi1
    | true =>
      rw [hb] at hi1
      simp only [↓reduceIte] at hi1
      change symp1 (f4Add (head1 (S.row j)).1 (head1 (S.row piv)).1,
                    f4Add (head1 (S.row j)).2 (head1 (S.row piv)).2) q = false at hi1
      rw [symp1_add_left, hpiv, xor_false_r] at hi1
      exact hi1

/-- Drop coordinate 0 from every row of `S : Q4StabCode (n + 1) r`. -/
def Q4StabCode.dropHead {n r : Nat} (S : Q4StabCode (n + 1) r) : Q4StabCode n r :=
  { hx := fun i j => S.hx i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    hz := fun i j => S.hz i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ }

theorem Q4StabCode.dropHead_row {n r : Nat} (S : Q4StabCode (n + 1) r) (i : Fin r) :
    S.dropHead.row i = tailQ4Vec (S.row i) := rfl

theorem Q4StabCode.dropHead_combine {n r : Nat} (S : Q4StabCode (n + 1) r) (c : Fin r → Bool) :
    S.dropHead.combine c = tailQ4Vec (S.combine c) := rfl

theorem head1_combine_zero {n r : Nat} (S : Q4StabCode (n + 1) r)
    (hzero : ∀ i : Fin r, head1 (S.row i) = (⟨0, by decide⟩, ⟨0, by decide⟩))
    (c : Fin r → Bool) :
    head1 (S.combine c) = (⟨0, by decide⟩, ⟨0, by decide⟩) := by
  have hfold : ∀ (f : Fin r → F4), (∀ i, f i = ⟨0, by decide⟩) →
      (List.finRange r).foldl (fun acc i => if c i then f4Add acc (f i) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
    intro f hf
    have hgen : ∀ l : List (Fin r),
        l.foldl (fun acc i => if c i then f4Add acc (f i) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.foldl_cons, hf a]
        cases c a with
        | false => exact ih
        | true =>
          have h00 : f4Add ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
          simp only [↓reduceIte, h00]; exact ih
    exact hgen (List.finRange r)
  have hx : ∀ i : Fin r, S.hx i ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := fun i => congrArg Prod.fst (hzero i)
  have hz : ∀ i : Fin r, S.hz i ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := fun i => congrArg Prod.snd (hzero i)
  exact Prod.ext (hfold _ hx) (hfold _ hz)

/-- Core pure shortening theorem on `Q4StabCode (n + 1) (r + 4) -> Q4StabCode n r`. -/
theorem q4_pure_shortening_core {n r d : Nat} (S : Q4StabCode (n + 1) (r + 4))
    (hd : 2 ≤ d) (hcomm : S.commuting) (hfull : S.fullRank) (hpure : S.isPureDistanceGe d) :
    ∃ S' : Q4StabCode n r, S'.commuting ∧ S'.fullRank ∧ S'.isPureDistanceGe (d - 1) := by
  -- Step 0: Find pivot 0 with bit4 0 = true
  have hex0 : ∃ piv0 : Fin (r + 4), bit4 ⟨0, by decide⟩ (head1 (S.row piv0)) = true := by
    apply exists_pivot_bit S ⟨0, by decide⟩
    intro hall
    have hspec := bitOrtho_spec ⟨0, by decide⟩
    exact not_all_head1_ortho S hd hpure (bitOrtho ⟨0, by decide⟩) (hspec (⟨0, by decide⟩, ⟨0, by decide⟩)).1
      (fun i => by rw [(hspec _).2, hall i])
  rcases hex0 with ⟨piv0, hpiv0⟩
  let u0 := S.row piv0
  let S1 : Q4StabCode (n + 1) (r + 3) := elimOneBit S ⟨0, by decide⟩ piv0
  have hc1 : S1.commuting := elimOneBit_commuting S ⟨0, by decide⟩ piv0 hcomm
  have hf1 : S1.fullRank := elimOneBit_fullRank S ⟨0, by decide⟩ piv0 hfull
  have hb1_0 : ∀ i : Fin (r + 3), bit4 ⟨0, by decide⟩ (head1 (S1.row i)) = false :=
    elimOneBit_bit_zero S ⟨0, by decide⟩ piv0 hpiv0
  -- Step 1: Find pivot 1 in S1 with bit4 1 = true
  have hex1 : ∃ piv1 : Fin (r + 3), bit4 ⟨1, by decide⟩ (head1 (S1.row piv1)) = true := by
    apply exists_pivot_bit S1 ⟨1, by decide⟩
    intro hall
    let q := findOrtho3 (head1 u0) (⟨0, by decide⟩, ⟨1, by decide⟩) (⟨0, by decide⟩, ⟨2, by decide⟩)
    have hq := findOrtho3_spec (head1 u0) (⟨0, by decide⟩, ⟨1, by decide⟩) (⟨0, by decide⟩, ⟨2, by decide⟩)
    have hortho_S1 : ∀ i : Fin (r + 3), symp1 (head1 (S1.row i)) q = false :=
      fun i => symp1_zero_of_bits_01 q hq.2.2.1 hq.2.2.2 _ (hb1_0 i) (hall i)
    exact not_all_head1_ortho S hd hpure q hq.1 (elimOneBit_ortho_lift S ⟨0, by decide⟩ piv0 q hortho_S1 hq.2.1)
  rcases hex1 with ⟨piv1, hpiv1⟩
  let u1 := S1.row piv1
  let S2 : Q4StabCode (n + 1) (r + 2) := elimOneBit S1 ⟨1, by decide⟩ piv1
  have hc2 : S2.commuting := elimOneBit_commuting S1 ⟨1, by decide⟩ piv1 hc1
  have hf2 : S2.fullRank := elimOneBit_fullRank S1 ⟨1, by decide⟩ piv1 hf1
  have hb2_0 : ∀ i : Fin (r + 2), bit4 ⟨0, by decide⟩ (head1 (S2.row i)) = false :=
    elimOneBit_bit_preserve S1 ⟨1, by decide⟩ ⟨0, by decide⟩ piv1 hb1_0
  have hb2_1 : ∀ i : Fin (r + 2), bit4 ⟨1, by decide⟩ (head1 (S2.row i)) = false :=
    elimOneBit_bit_zero S1 ⟨1, by decide⟩ piv1 hpiv1
  -- Step 2: Find pivot 2 in S2 with bit4 2 = true
  have hex2 : ∃ piv2 : Fin (r + 2), bit4 ⟨2, by decide⟩ (head1 (S2.row piv2)) = true := by
    apply exists_pivot_bit S2 ⟨2, by decide⟩
    intro hall
    let q := findOrtho3 (head1 u0) (head1 u1) (⟨0, by decide⟩, ⟨2, by decide⟩)
    have hq := findOrtho3_spec (head1 u0) (head1 u1) (⟨0, by decide⟩, ⟨2, by decide⟩)
    have hortho_S2 : ∀ i : Fin (r + 2), symp1 (head1 (S2.row i)) q = false :=
      fun i => symp1_zero_of_bits_012 q hq.2.2.2 _ (hb2_0 i) (hb2_1 i) (hall i)
    have hortho_S1 := elimOneBit_ortho_lift S1 ⟨1, by decide⟩ piv1 q hortho_S2 hq.2.2.1
    exact not_all_head1_ortho S hd hpure q hq.1 (elimOneBit_ortho_lift S ⟨0, by decide⟩ piv0 q hortho_S1 hq.2.1)
  rcases hex2 with ⟨piv2, hpiv2⟩
  let u2 := S2.row piv2
  let S3 : Q4StabCode (n + 1) (r + 1) := elimOneBit S2 ⟨2, by decide⟩ piv2
  have hc3 : S3.commuting := elimOneBit_commuting S2 ⟨2, by decide⟩ piv2 hc2
  have hf3 : S3.fullRank := elimOneBit_fullRank S2 ⟨2, by decide⟩ piv2 hf2
  have hb3_0 : ∀ i : Fin (r + 1), bit4 ⟨0, by decide⟩ (head1 (S3.row i)) = false :=
    elimOneBit_bit_preserve S2 ⟨2, by decide⟩ ⟨0, by decide⟩ piv2 hb2_0
  have hb3_1 : ∀ i : Fin (r + 1), bit4 ⟨1, by decide⟩ (head1 (S3.row i)) = false :=
    elimOneBit_bit_preserve S2 ⟨2, by decide⟩ ⟨1, by decide⟩ piv2 hb2_1
  have hb3_2 : ∀ i : Fin (r + 1), bit4 ⟨2, by decide⟩ (head1 (S3.row i)) = false :=
    elimOneBit_bit_zero S2 ⟨2, by decide⟩ piv2 hpiv2
  -- Step 3: Find pivot 3 in S3 with bit4 3 = true
  have hex3 : ∃ piv3 : Fin (r + 1), bit4 ⟨3, by decide⟩ (head1 (S3.row piv3)) = true := by
    apply exists_pivot_bit S3 ⟨3, by decide⟩
    intro hall
    let q := findOrtho3 (head1 u0) (head1 u1) (head1 u2)
    have hq := findOrtho3_spec (head1 u0) (head1 u1) (head1 u2)
    have hortho_S3 : ∀ i : Fin (r + 1), symp1 (head1 (S3.row i)) q = false := by
      intro i
      have hz := eq_zero_of_all_bit4_false (head1 (S3.row i)) (hb3_0 i) (hb3_1 i) (hb3_2 i) (hall i)
      rw [hz]; unfold symp1; rw [f4Zero_mul, f4Zero_mul, f4Add_zero, f4Tr_zero]
    have hortho_S2 := elimOneBit_ortho_lift S2 ⟨2, by decide⟩ piv2 q hortho_S3 hq.2.2.2
    have hortho_S1 := elimOneBit_ortho_lift S1 ⟨1, by decide⟩ piv1 q hortho_S2 hq.2.2.1
    exact not_all_head1_ortho S hd hpure q hq.1 (elimOneBit_ortho_lift S ⟨0, by decide⟩ piv0 q hortho_S1 hq.2.1)
  rcases hex3 with ⟨piv3, hpiv3⟩
  let u3 := S3.row piv3
  let S4 : Q4StabCode (n + 1) r := elimOneBit S3 ⟨3, by decide⟩ piv3
  have hc4 : S4.commuting := elimOneBit_commuting S3 ⟨3, by decide⟩ piv3 hc3
  have hf4 : S4.fullRank := elimOneBit_fullRank S3 ⟨3, by decide⟩ piv3 hf3
  have hb4_0 : ∀ i : Fin r, bit4 ⟨0, by decide⟩ (head1 (S4.row i)) = false :=
    elimOneBit_bit_preserve S3 ⟨3, by decide⟩ ⟨0, by decide⟩ piv3 hb3_0
  have hb4_1 : ∀ i : Fin r, bit4 ⟨1, by decide⟩ (head1 (S4.row i)) = false :=
    elimOneBit_bit_preserve S3 ⟨3, by decide⟩ ⟨1, by decide⟩ piv3 hb3_1
  have hb4_2 : ∀ i : Fin r, bit4 ⟨2, by decide⟩ (head1 (S4.row i)) = false :=
    elimOneBit_bit_preserve S3 ⟨3, by decide⟩ ⟨2, by decide⟩ piv3 hb3_2
  have hb4_3 : ∀ i : Fin r, bit4 ⟨3, by decide⟩ (head1 (S4.row i)) = false :=
    elimOneBit_bit_zero S3 ⟨3, by decide⟩ piv3 hpiv3
  have hS4_head0 : ∀ i : Fin r, head1 (S4.row i) = (⟨0, by decide⟩, ⟨0, by decide⟩) :=
    fun i => eq_zero_of_all_bit4_false _ (hb4_0 i) (hb4_1 i) (hb4_2 i) (hb4_3 i)
  -- Drop coordinate 0 from S4!
  let S' : Q4StabCode n r := S4.dropHead
  refine ⟨S', ?_, ?_, ?_⟩
  · -- Commuting
    intro i k
    have hik := hc4 i k
    have hi_eq : S4.row i = consQ4Vec ⟨0, by decide⟩ ⟨0, by decide⟩ (S'.row i) := by
      have h0x : (S4.row i).vx ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := congrArg Prod.fst (hS4_head0 i)
      have h0z : (S4.row i).vz ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := congrArg Prod.snd (hS4_head0 i)
      have h1 := (consQ4Vec_tail (S4.row i)).symm
      rw [h0x, h0z] at h1
      exact h1
    have hk_eq : S4.row k = consQ4Vec ⟨0, by decide⟩ ⟨0, by decide⟩ (S'.row k) := by
      have h0x : (S4.row k).vx ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := congrArg Prod.fst (hS4_head0 k)
      have h0z : (S4.row k).vz ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := congrArg Prod.snd (hS4_head0 k)
      have h1 := (consQ4Vec_tail (S4.row k)).symm
      rw [h0x, h0z] at h1
      exact h1
    rw [hi_eq, hk_eq, q4Symp_cons] at hik
    have h00 : f4Tr (f4Add (f4Mul ⟨0, by decide⟩ ⟨0, by decide⟩) (f4Mul ⟨0, by decide⟩ ⟨0, by decide⟩)) = false := by decide
    rw [h00, xor_false_l] at hik
    exact hik
  · -- Full rank
    intro c hc
    have htail0 : S'.combine c = Q4Vec.zero n := (Q4Vec.ext_iff _ _).mpr hc
    have h0 : S4.combine c = Q4Vec.zero (n + 1) := by
      have hh := head1_combine_zero S4 hS4_head0 c
      have hhx : (S4.combine c).vx ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := congrArg Prod.fst hh
      have hhz : (S4.combine c).vz ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := congrArg Prod.snd hh
      rw [← consQ4Vec_tail (S4.combine c), hhx, hhz]
      change consQ4Vec ⟨0, by decide⟩ ⟨0, by decide⟩ (S'.combine c) = Q4Vec.zero (n + 1)
      rw [htail0]
      rw [Q4Vec.ext_iff]; intro j; cases j with | mk val hlt => cases val <;> exact ⟨rfl, rfl⟩
    exact S4.combine_ext_zero hf4 c h0
  · -- Pure distance >= d - 1
    intro v' hnz' hcent'
    let q := solveOrtho4 (head1 u0) (head1 u1) (head1 u2) (head1 u3)
      (q4Symp (tailQ4Vec u0) v') (q4Symp (tailQ4Vec u1) v')
      (q4Symp (tailQ4Vec u2) v') (q4Symp (tailQ4Vec u3) v')
    have hq := solveOrtho4_spec (head1 u0) (head1 u1) (head1 u2) (head1 u3)
      (q4Symp (tailQ4Vec u0) v') (q4Symp (tailQ4Vec u1) v')
      (q4Symp (tailQ4Vec u2) v') (q4Symp (tailQ4Vec u3) v')
      hpiv0 (hb1_0 piv1) hpiv1 (hb2_0 piv2) (hb2_1 piv2) hpiv2
      (hb3_0 piv3) (hb3_1 piv3) (hb3_2 piv3) hpiv3
    let v : Q4Vec (n + 1) := consQ4Vec q.1 q.2 v'
    have hnz : v.isNonzero := by
      rcases hnz' with ⟨j, hj⟩
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
    have hsymp_u : ∀ (u : Q4Vec (n + 1)), symp1 (head1 u) q = q4Symp (tailQ4Vec u) v' → q4Symp u v = false := by
      intro u heq
      rw [← consQ4Vec_tail u, q4Symp_cons]
      change xor (symp1 (head1 u) q) (q4Symp (tailQ4Vec u) v') = false
      rw [heq]; cases q4Symp (tailQ4Vec u) v' <;> rfl
    have hc_S4 : S4.isCentralizer v := by
      intro i
      have h0x : (S4.row i).vx ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := congrArg Prod.fst (hS4_head0 i)
      have h0z : (S4.row i).vz ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, by decide⟩ := congrArg Prod.snd (hS4_head0 i)
      have h1 := (consQ4Vec_tail (S4.row i)).symm
      rw [h0x, h0z] at h1
      rw [h1, q4Symp_cons]
      have h00 : ∀ x z : F4, f4Tr (f4Add (f4Mul ⟨0, by decide⟩ z) (f4Mul ⟨0, by decide⟩ x)) = false := by decide
      rw [h00, xor_false_l]
      exact hcent' i
    have hc_S3 : S3.isCentralizer v := elimOneBit_cent_lift S3 ⟨3, by decide⟩ piv3 v hc_S4 (hsymp_u u3 hq.2.2.2)
    have hc_S2 : S2.isCentralizer v := elimOneBit_cent_lift S2 ⟨2, by decide⟩ piv2 v hc_S3 (hsymp_u u2 hq.2.2.1)
    have hc_S1 : S1.isCentralizer v := elimOneBit_cent_lift S1 ⟨1, by decide⟩ piv1 v hc_S2 (hsymp_u u1 hq.2.1)
    have hc_S  : S.isCentralizer v  := elimOneBit_cent_lift S  ⟨0, by decide⟩ piv0 v hc_S1 (hsymp_u u0 hq.1)
    have hwt_v := hpure v hnz hc_S
    rw [q4Weight_cons] at hwt_v
    cases hqb : ((q.1 == ⟨0, by decide⟩) && (q.2 == ⟨0, by decide⟩)) with
    | true => rw [hqb] at hwt_v; simp only [↓reduceIte, Nat.zero_add] at hwt_v; omega
    | false => rw [hqb] at hwt_v; simp only [Bool.false_eq_true, ↓reduceIte] at hwt_v; omega

theorem q4_pure_shortening_cast {n1 n2 r1 r2 d : Nat} (hn : n1 = n2 + 1) (hr : r1 = r2 + 4)
    (hd : 2 ≤ d) (S : Q4StabCode n1 r1) (hcomm : S.commuting) (hfull : S.fullRank) (hpure : S.isPureDistanceGe d) :
    ∃ S' : Q4StabCode n2 r2, S'.commuting ∧ S'.fullRank ∧ S'.isPureDistanceGe (d - 1) := by
  subst hn; subst hr
  exact q4_pure_shortening_core S hd hcomm hfull hpure

/-- PURE SHORTENING PROPAGATION: `[[n, k, d]]_4 (pure) -> [[n - 1, k + 1, d - 1]]_4 (pure)`
    for `2 <= n`, `k + 2 <= n`, `2 <= d`. -/
theorem q4_pure_shortening {n k d : Nat} (hn : 2 ≤ n) (hkn : k + 2 ≤ n) (hd : 2 ≤ d)
    (h : ExistsPureQ4Code n k d) : ExistsPureQ4Code (n - 1) (k + 1) (d - 1) := by
  rcases h with ⟨S, hcomm, hfull, hpure⟩
  exact q4_pure_shortening_cast (by omega) (by omega) hd S hcomm hfull hpure

end QECCProof.Q4

