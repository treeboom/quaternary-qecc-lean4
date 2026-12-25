/-!
  QECCProof/StabilizerQ4.lean
  Standalone (Mathlib-free) formalization of ququart (GF(4)) trace-symplectic
  stabilizer codes and the Conformal-Symplectic GF(4)-Multiplier Puncture
  Master Theorem.

  Every theorem is kernel-verified with ZERO `sorry` and ZERO `native_decide`.
-/

namespace QECCProof.Q4

/-- Elements of GF(4) = {0, 1, a, a^2} encoded as Fin 4:
    0 = 0, 1 = 1, 2 = a, 3 = a^2 = a + 1. -/
abbrev F4 := Fin 4

@[inline] def f4Add (x y : F4) : F4 :=
  ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

@[inline] def f4Mul (x y : F4) : F4 :=
  match x.val, y.val with
  | 0, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | 1, b => ⟨b % 4, Nat.mod_lt _ (by decide)⟩
  | a, 1 => ⟨a % 4, Nat.mod_lt _ (by decide)⟩
  | 2, 2 => ⟨3, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | 3, 3 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

/-- Trace Tr_{GF(4)/GF(2)}: Tr(0) = Tr(1) = false, Tr(a) = Tr(a^2) = true. -/
@[inline] def f4Tr (x : F4) : Bool := x.val >= 2

/-- Unique Frobenius square root in GF(4): mu^2 = lam.
    sqrt(0)=0, sqrt(1)=1, sqrt(a)=a^2, sqrt(a^2)=a. -/
@[inline] def f4Sqrt (x : F4) : F4 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

theorem f4Add_comm : ∀ x y : F4, f4Add x y = f4Add y x := by decide
theorem f4Add_assoc : ∀ x y z : F4, f4Add (f4Add x y) z = f4Add x (f4Add y z) := by decide
theorem f4Add_zero : ∀ x : F4, f4Add x ⟨0, by decide⟩ = x := by decide
theorem f4Zero_add : ∀ x : F4, f4Add ⟨0, by decide⟩ x = x := by decide
theorem f4Add_self : ∀ x : F4, f4Add x x = ⟨0, by decide⟩ := by decide
theorem f4Mul_comm : ∀ x y : F4, f4Mul x y = f4Mul y x := by decide
theorem f4Mul_assoc : ∀ x y z : F4, f4Mul (f4Mul x y) z = f4Mul x (f4Mul y z) := by decide
theorem f4Mul_zero : ∀ x : F4, f4Mul x ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
theorem f4Zero_mul : ∀ x : F4, f4Mul ⟨0, by decide⟩ x = ⟨0, by decide⟩ := by decide
theorem f4Mul_one : ∀ x : F4, f4Mul x ⟨1, by decide⟩ = x := by decide
theorem f4Mul_add : ∀ a b c : F4, f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c) := by decide
theorem f4Add_mul : ∀ a b c : F4, f4Mul (f4Add a b) c = f4Add (f4Mul a c) (f4Mul b c) := by decide
theorem f4Tr_zero : f4Tr ⟨0, by decide⟩ = false := by decide
theorem f4Tr_add : ∀ x y : F4, f4Tr (f4Add x y) = xor (f4Tr x) (f4Tr y) := by decide
theorem f4Sqrt_sq : ∀ x : F4, f4Mul (f4Sqrt x) (f4Sqrt x) = x := by decide
theorem f4Sqrt_ne_zero : ∀ x : F4, x ≠ ⟨0, by decide⟩ → f4Sqrt x ≠ ⟨0, by decide⟩ := by decide
theorem f4Mul_eq_zero : ∀ x y : F4, f4Mul x y = ⟨0, by decide⟩ ↔ x = ⟨0, by decide⟩ ∨ y = ⟨0, by decide⟩ := by decide

/-- Fold XOR over Fin n. -/
def foldXorFin {n : Nat} (f : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc j => xor acc (f j)) false

theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem xor_false_l (a : Bool) : xor false a = a := by cases a <;> rfl
theorem xor_false_r (a : Bool) : xor a false = a := by cases a <;> rfl

theorem foldl_xor_init {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (xor init (f a)), ih (xor false (f a)), xor_false_l, xor_assoc_b]

theorem foldl_xor_congr {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => xor acc (f x)) false = l.foldl (fun acc x => xor acc (g x)) false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h a (List.Mem.head _)]
    rw [foldl_xor_init t f, foldl_xor_init t g]
    rw [ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_xor_false {α : Type} (l : List α) (f : α → Bool)
    (h : ∀ x ∈ l, f x = false) :
    l.foldl (fun acc x => xor acc (f x)) false = false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.Mem.head _), xor_false_l]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

theorem foldl_xor_add {α : Type} (l : List α) (f g : α → Bool) :
    l.foldl (fun acc x => xor acc (xor (f x) (g x))) false =
      xor (l.foldl (fun acc x => xor acc (f x)) false)
          (l.foldl (fun acc x => xor acc (g x)) false) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, xor_false_l]
    rw [foldl_xor_init t (fun x => xor (f x) (g x)), foldl_xor_init t f, foldl_xor_init t g, ih]
    cases f a <;> cases g a <;>
      cases t.foldl (fun acc x => xor acc (f x)) false <;>
      cases t.foldl (fun acc x => xor acc (g x)) false <;> rfl

/-- A ququart Pauli vector of length n over GF(4) x GF(4). -/
structure Q4Vec (n : Nat) where
  vx : Fin n → F4
  vz : Fin n → F4

def Q4Vec.zero (n : Nat) : Q4Vec n :=
  { vx := fun _ => ⟨0, by decide⟩, vz := fun _ => ⟨0, by decide⟩ }

def Q4Vec.isZeroAt {n : Nat} (v : Q4Vec n) (j : Fin n) : Bool :=
  (v.vx j == ⟨0, by decide⟩) && (v.vz j == ⟨0, by decide⟩)

def Q4Vec.isNonzero {n : Nat} (v : Q4Vec n) : Prop :=
  ∃ j : Fin n, v.vx j ≠ ⟨0, by decide⟩ ∨ v.vz j ≠ ⟨0, by decide⟩

/-- Symplectic (ququart) Hamming weight of v. -/
def q4Weight {n : Nat} (v : Q4Vec n) : Nat :=
  ((List.finRange n).filter (fun j => !v.isZeroAt j)).length

/-- Trace-symplectic inner product over GF(4):
    <u, v> = sum_j Tr_4(u_X[j] * v_Z[j] + u_Z[j] * v_X[j]) (mod 2). -/
def q4Symp {n : Nat} (u v : Q4Vec n) : Bool :=
  foldXorFin (fun j => f4Tr (f4Add (f4Mul (u.vx j) (v.vz j)) (f4Mul (u.vz j) (v.vx j))))

/-- An [[n, n - r/2, d]]_4 stabilizer code represented by r binary-independent
    trace-symplectic check rows over GF(4). -/
structure Q4StabCode (n r : Nat) where
  hx : Fin r → Fin n → F4
  hz : Fin r → Fin n → F4

def Q4StabCode.row {n r : Nat} (S : Q4StabCode n r) (i : Fin r) : Q4Vec n :=
  { vx := S.hx i, vz := S.hz i }

/-- All pairs of stabilizer generators trace-symplectic commute. -/
def Q4StabCode.commuting {n r : Nat} (S : Q4StabCode n r) : Prop :=
  ∀ i k : Fin r, q4Symp (S.row i) (S.row k) = false

def Q4StabCode.commutingCheck {n r : Nat} (S : Q4StabCode n r) : Bool :=
  (List.finRange r).all (fun i =>
    (List.finRange r).all (fun k => !(q4Symp (S.row i) (S.row k))))

theorem Q4StabCode.commuting_of_check {n r : Nat} (S : Q4StabCode n r)
    (h : S.commutingCheck = true) : S.commuting := by
  intro i k
  unfold Q4StabCode.commutingCheck at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  have hk := hi k (List.mem_finRange k)
  cases hval : q4Symp (S.row i) (S.row k) with
  | false => rfl
  | true => rw [hval] at hk; contradiction

/-- Membership in the trace-symplectic centralizer S^perp. -/
def Q4StabCode.isCentralizer {n r : Nat} (S : Q4StabCode n r) (v : Q4Vec n) : Prop :=
  ∀ i : Fin r, q4Symp (S.row i) v = false

/-- Pure quantum distance >= d: every nonzero operator in S^perp has weight >= d. -/
def Q4StabCode.isPureDistanceGe {n r : Nat} (S : Q4StabCode n r) (d : Nat) : Prop :=
  ∀ v : Q4Vec n, v.isNonzero → S.isCentralizer v → d ≤ q4Weight v

/-- F2-linear independence of the r stabilizer rows over GF(4)^2. -/
def Q4StabCode.fullRank {n r : Nat} (S : Q4StabCode n r) : Prop :=
  ∀ c : Fin r → Bool,
    (∀ j : Fin n,
      (List.finRange r).foldl (fun acc i => if c i then f4Add acc (S.hx i j) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
      (List.finRange r).foldl (fun acc i => if c i then f4Add acc (S.hz i j) else acc) ⟨0, by decide⟩ = ⟨0, by decide⟩) →
    ∀ i : Fin r, c i = false

/-- Extract the 4 binary parity-check bits at ququart coordinate j of row i:
    bit 0 = (hx.val &&& 1), bit 1 = (hx.val >>> 1), bit 2 = (hz.val &&& 1), bit 3 = (hz.val >>> 1). -/
@[inline] def f4Bit (x : F4) (b : Fin 2) : Bool :=
  if b.val == 0 then (x.val % 2) == 1 else (x.val / 2) == 1

theorem f4Bit_add : ∀ x y : F4, ∀ b : Fin 2, f4Bit (f4Add x y) b = xor (f4Bit x b) (f4Bit y b) := by decide
theorem f4Bit_zero : ∀ b : Fin 2, f4Bit ⟨0, by decide⟩ b = false := by decide

@[inline] def Q4StabCode.binEntry {n r : Nat} (S : Q4StabCode n r) (i : Fin r) (col : Fin n × Fin 4) : Bool :=
  match col.2.val with
  | 0 => f4Bit (S.hx i col.1) ⟨0, by decide⟩
  | 1 => f4Bit (S.hx i col.1) ⟨1, by decide⟩
  | 2 => f4Bit (S.hz i col.1) ⟨0, by decide⟩
  | _ => f4Bit (S.hz i col.1) ⟨1, by decide⟩

theorem foldl_f4Bit {α : Type} (l : List α) (f : α → Bool) (g : α → F4) (b : Fin 2) (init : F4) :
    f4Bit (l.foldl (fun acc x => if f x then f4Add acc (g x) else acc) init) b =
      l.foldl (fun acc x => xor acc (if f x then f4Bit (g x) b else false)) (f4Bit init b) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases hfa : f a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, xor_false_r]
      exact ih init
    | true =>
      simp only [↓reduceIte]
      rw [ih (f4Add init (g a)), f4Bit_add]

/-- Certificate check for full rank r: an explicit r x r binary matrix `inv`
    on r chosen coordinate-bit pivot columns `pivCols` such that `H_piv * inv = I_r`
    (i.e. sum_k (S.binEntry i (pivCols k) && inv k m) = (i == m)). -/
def Q4StabCode.rankCertCheck {n r : Nat} (S : Q4StabCode n r)
    (pivCols : Fin r → Fin n × Fin 4) (inv : Fin r → Fin r → Bool) : Bool :=
  (List.finRange r).all (fun i =>
    (List.finRange r).all (fun m =>
      (foldXorFin (fun k => S.binEntry i (pivCols k) && inv k m)) == (i == m)))

theorem foldl_xor_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Bool) :
    la.foldl (fun acc a => xor acc (lb.foldl (fun acc2 b => xor acc2 (f a b)) false)) false =
    lb.foldl (fun acc b => xor acc (la.foldl (fun acc2 a => xor acc2 (f a b)) false)) false := by
  induction la with
  | nil =>
    simp only [List.foldl_nil]
    symm
    exact foldl_xor_false lb _ (fun _ _ => rfl)
  | cons a t ih =>
    simp only [List.foldl_cons, xor_false_l]
    rw [foldl_xor_init t]
    rw [ih]
    rw [← foldl_xor_add lb]
    apply foldl_xor_congr lb
    intro b _
    rw [foldl_xor_init t (fun x => f x b) (f a b)]

theorem foldl_xor_delta {r : Nat} (c : Fin r → Bool) (m : Fin r) :
    foldXorFin (fun i : Fin r => c i && (i == m)) = c m := by
  unfold foldXorFin
  have hmem : m ∈ List.finRange r := List.mem_finRange m
  have hnodup : (List.finRange r).Nodup := List.nodup_finRange r
  generalize List.finRange r = l at hmem hnodup
  induction l with
  | nil => contradiction
  | cons a t ih =>
    simp only [List.foldl_cons, xor_false_l]
    rw [List.nodup_cons] at hnodup
    by_cases ham : a = m
    · subst ham
      simp only [beq_self_eq_true, Bool.and_true]
      rw [foldl_xor_init t]
      have hz : t.foldl (fun acc x => xor acc (c x && (x == a))) false = false := by
        apply foldl_xor_false t
        intro x hx
        have hne : x ≠ a := fun heq => hnodup.1 (heq ▸ hx)
        simp [beq_eq_false_iff_ne.mpr hne]
      rw [hz, xor_false_r]
    · have hm : m ∈ t := by
        cases hmem with
        | head => exact absurd rfl ham
        | tail _ h => exact h
      simp only [beq_eq_false_iff_ne.mpr ham, Bool.and_false]
      rw [foldl_xor_init t, xor_false_l]
      exact ih hm hnodup.2

theorem Q4StabCode.fullRank_of_cert {n r : Nat} (S : Q4StabCode n r)
    (pivCols : Fin r → Fin n × Fin 4) (inv : Fin r → Fin r → Bool)
    (hcert : S.rankCertCheck pivCols inv = true) : S.fullRank := by
  intro c hc m
  have hcol : ∀ k : Fin r, foldXorFin (fun i => c i && S.binEntry i (pivCols k)) = false := by
    intro k
    have hj := hc (pivCols k).1
    unfold Q4StabCode.binEntry foldXorFin
    match h2 : (pivCols k).2 with
    | ⟨0, _⟩ =>
      have h0 := congrArg (fun x => f4Bit x ⟨0, by decide⟩) hj.1
      rw [foldl_f4Bit, f4Bit_zero] at h0
      refine Eq.trans ?_ h0
      apply foldl_xor_congr
      intro i _; cases c i <;> rfl
    | ⟨1, _⟩ =>
      have h0 := congrArg (fun x => f4Bit x ⟨1, by decide⟩) hj.1
      rw [foldl_f4Bit, f4Bit_zero] at h0
      refine Eq.trans ?_ h0
      apply foldl_xor_congr
      intro i _; cases c i <;> rfl
    | ⟨2, _⟩ =>
      have h0 := congrArg (fun x => f4Bit x ⟨0, by decide⟩) hj.2
      rw [foldl_f4Bit, f4Bit_zero] at h0
      refine Eq.trans ?_ h0
      apply foldl_xor_congr
      intro i _; cases c i <;> rfl
    | ⟨3, _⟩ =>
      have h0 := congrArg (fun x => f4Bit x ⟨1, by decide⟩) hj.2
      rw [foldl_f4Bit, f4Bit_zero] at h0
      refine Eq.trans ?_ h0
      apply foldl_xor_congr
      intro i _; cases c i <;> rfl
  have h0 : foldXorFin (fun k => foldXorFin (fun i => c i && S.binEntry i (pivCols k) && inv k m)) = false := by
    apply foldl_xor_false
    intro k _
    cases hik : inv k m with
    | false =>
      apply foldl_xor_false; intro i _; simp
    | true =>
      have hk := hcol k
      unfold foldXorFin at hk ⊢
      refine Eq.trans ?_ hk
      apply foldl_xor_congr; intro i _; simp
  have hswap : foldXorFin (fun k => foldXorFin (fun i => c i && S.binEntry i (pivCols k) && inv k m)) =
               foldXorFin (fun i => foldXorFin (fun k => c i && S.binEntry i (pivCols k) && inv k m)) :=
    foldl_xor_swap (List.finRange r) (List.finRange r) (fun k i => c i && S.binEntry i (pivCols k) && inv k m)
  rw [hswap] at h0
  have hinner : ∀ i : Fin r,
      foldXorFin (fun k => c i && S.binEntry i (pivCols k) && inv k m) = (c i && (i == m)) := by
    intro i
    cases hci : c i with
    | false =>
      simp only [Bool.false_and]
      exact foldl_xor_false (List.finRange r) _ (fun _ _ => rfl)
    | true =>
      simp only [Bool.true_and]
      unfold Q4StabCode.rankCertCheck at hcert
      rw [List.all_eq_true] at hcert
      have hi := hcert i (List.mem_finRange i)
      rw [List.all_eq_true] at hi
      have hm := hi m (List.mem_finRange m)
      exact beq_iff_eq.mp hm
  have h1 : foldXorFin (fun i => c i && (i == m)) = false := by
    refine Eq.trans ?_ h0
    unfold foldXorFin
    apply foldl_xor_congr
    intro i _
    exact (hinner i).symm
  rw [foldl_xor_delta] at h1
  exact h1

/-! ### Conformal-Symplectic GF(4)-Multiplier Puncture Construction & Master Theorem -/

/-- Conformal-symplectic puncturing of a ququart stabilizer code S : Q4StabCode N r
    onto support `supp : Fin m -> Fin N` with nonzero multipliers `mu : Fin m -> F4`:
    H'_X[i, j] = mu[j] * H_X[i, supp[j]],  H'_Z[i, j] = mu[j] * H_Z[i, supp[j]]. -/
def Q4StabCode.conformalPuncture {N m r : Nat} (S : Q4StabCode N r)
    (supp : Fin m → Fin N) (mu : Fin m → F4) : Q4StabCode m r :=
  { hx := fun i j => f4Mul (mu j) (S.hx i (supp j))
    hz := fun i j => f4Mul (mu j) (S.hz i (supp j)) }

/-- Helper: given injective `supp : Fin m -> Fin N`, find the unique preimage of `t : Fin N` if any. -/
def findPreimage {N m : Nat} (supp : Fin m → Fin N) (t : Fin N) : Option (Fin m) :=
  (List.finRange m).find? (fun j => supp j == t)

theorem findPreimage_some {N m : Nat} (supp : Fin m → Fin N) (t : Fin N) (j : Fin m)
    (h : findPreimage supp t = some j) : supp j = t := by
  unfold findPreimage at h
  have hbeq : (supp j == t) = true := @List.find?_some _ (fun k => supp k == t) j (List.finRange m) h
  exact beq_iff_eq.mp hbeq

theorem findPreimage_self {N m : Nat} (supp : Fin m → Fin N)
    (hinj : ∀ a b : Fin m, supp a = supp b → a = b) (j : Fin m) :
    findPreimage supp (supp j) = some j := by
  cases h : findPreimage supp (supp j) with
  | none =>
    unfold findPreimage at h
    have hnone := List.find?_eq_none.mp h j (List.mem_finRange j)
    simp at hnone
  | some k =>
    have heq := findPreimage_some supp (supp j) k h
    have hkj : k = j := hinj k j heq
    rw [hkj]

theorem findPreimage_none_not_in {N m : Nat} (supp : Fin m → Fin N) (t : Fin N)
    (h : findPreimage supp t = none) : ∀ j : Fin m, supp j ≠ t := by
  intro j heq
  unfold findPreimage at h
  have hnone := List.find?_eq_none.mp h j (List.mem_finRange j)
  rw [heq] at hnone
  simp at hnone

/-- Lift a child centralizer vector v : Q4Vec m to a parent vector w : Q4Vec N by
    rescaling coordinate supp(j) by mu(j) and zero-padding outside range(supp). -/
def liftQ4Vec {N m : Nat} (supp : Fin m → Fin N) (mu : Fin m → F4) (v : Q4Vec m) : Q4Vec N :=
  { vx := fun t => match findPreimage supp t with
      | some j => f4Mul (mu j) (v.vx j)
      | none => ⟨0, by decide⟩
    vz := fun t => match findPreimage supp t with
      | some j => f4Mul (mu j) (v.vz j)
      | none => ⟨0, by decide⟩ }

theorem mem_erase_iff_nodup {α : Type} [DecidableEq α] {l : List α} {a x : α}
    (hnd : l.Nodup) : x ∈ l.erase a ↔ x ≠ a ∧ x ∈ l := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases heq : hd = a
    · subst heq
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hx; exact ⟨fun h => hnd.1 (h ▸ hx), Or.inr hx⟩
      · rintro ⟨hne, rfl | hx⟩
        · exact absurd rfl hne
        · exact hx
    · have hne_beq : (hd == a) = false := beq_eq_false_iff_ne.mpr heq
      rw [List.erase_cons_tail (by simp [hne_beq])]
      simp only [List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hne, htl⟩)
        · exact ⟨heq, Or.inl rfl⟩
        · exact ⟨hne, Or.inr htl⟩
      · rintro ⟨hne, rfl | htl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, htl⟩

theorem foldl_xor_erase {α : Type} [DecidableEq α] (la : List α) (f : α → Bool) (a0 : α)
    (hnodup : la.Nodup) (hmem : a0 ∈ la) :
    xor (f a0) ((la.erase a0).foldl (fun acc a => xor acc (f a)) false) =
      la.foldl (fun acc a => xor acc (f a)) false := by
  induction la with
  | nil => contradiction
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    by_cases heq : hd = a0
    · subst heq
      simp only [List.erase_cons_head, List.foldl_cons, xor_false_l]
      rw [foldl_xor_init tl f (f hd)]
    · have htl : a0 ∈ tl := by
        cases hmem with
        | head => exact absurd rfl heq
        | tail _ h => exact h
      have hne_beq : (hd == a0) = false := beq_eq_false_iff_ne.mpr heq
      rw [List.erase_cons_tail (by simp [hne_beq])]
      simp only [List.foldl_cons, xor_false_l]
      rw [foldl_xor_init (tl.erase a0) f (f hd), foldl_xor_init tl f (f hd)]
      rw [← xor_assoc_b, xor_comm_b (f a0) (f hd), xor_assoc_b, ih hnodup.2 htl]

/-- Auxiliary: XOR-sum over a Nodup list equals XOR-sum over a mapped subset when
    the function vanishes outside the image. -/
theorem foldl_xor_embed {α β : Type} [DecidableEq α] [DecidableEq β]
    (la : List α) (lb : List β) (g : α → β) (f : β → Bool)
    (hnodup_a : la.Nodup) (hnodup_b : lb.Nodup)
    (hinj : ∀ a1 a2, a1 ∈ la → a2 ∈ la → g a1 = g a2 → a1 = a2)
    (hsub : ∀ a ∈ la, g a ∈ lb)
    (hzero : ∀ b ∈ lb, (∀ a ∈ la, g a ≠ b) → f b = false) :
    lb.foldl (fun acc b => xor acc (f b)) false =
    la.foldl (fun acc a => xor acc (f (g a))) false := by
  induction lb generalizing la with
  | nil =>
    cases la with
    | nil => rfl
    | cons a _ => exact absurd (hsub a (List.Mem.head _)) (by simp)
  | cons b tb ih =>
    simp only [List.foldl_cons, xor_false_l]
    rw [foldl_xor_init tb f (f b)]
    rw [List.nodup_cons] at hnodup_b
    by_cases hhit : ∃ a ∈ la, g a = b
    · rcases hhit with ⟨a0, ha0_mem, ha0_eq⟩
      let la' := la.erase a0
      have hsub' : ∀ a ∈ la', g a ∈ tb := by
        intro a ha
        have ⟨hne, hmem⟩ := (mem_erase_iff_nodup hnodup_a).mp ha
        cases hsub a hmem with
        | head => exact absurd (hinj a a0 hmem ha0_mem ha0_eq.symm) hne
        | tail _ htb => exact htb
      have hzero' : ∀ x ∈ tb, (∀ a ∈ la', g a ≠ x) → f x = false := by
        intro x hxtb hall
        apply hzero x (List.Mem.tail _ hxtb)
        intro a ha heq
        by_cases hEq : a = a0
        · subst hEq; rw [ha0_eq] at heq; exact hnodup_b.1 (heq ▸ hxtb)
        · exact hall a ((mem_erase_iff_nodup hnodup_a).mpr ⟨hEq, ha⟩) heq
      rw [ih la' (hnodup_a.erase a0) hnodup_b.2
          (fun a1 a2 h1 h2 => hinj a1 a2 (List.mem_of_mem_erase h1) (List.mem_of_mem_erase h2))
          hsub' hzero']
      rw [← ha0_eq]
      exact foldl_xor_erase la (fun a => f (g a)) a0 hnodup_a ha0_mem
    · have hfb : f b = false := hzero b (List.Mem.head _) (fun a ha heq => hhit ⟨a, ha, heq⟩)
      rw [hfb, xor_false_l]
      have hsub' : ∀ a ∈ la, g a ∈ tb := by
        intro a ha
        cases hsub a ha with
        | head => exact absurd ⟨a, ha, rfl⟩ hhit
        | tail _ htb => exact htb
      exact ih la hnodup_a hnodup_b.2 hinj hsub' (fun x hxtb => hzero x (List.Mem.tail _ hxtb))

theorem filter_length_erase {α : Type} [DecidableEq α] (la : List α) (p : α → Bool) (a0 : α)
    (hnodup : la.Nodup) (hmem : a0 ∈ la) :
    (la.filter p).length = (if p a0 then 1 else 0) + ((la.erase a0).filter p).length := by
  induction la with
  | nil => contradiction
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    by_cases heq : hd = a0
    · subst heq
      simp only [List.erase_cons_head, List.filter_cons]
      cases p hd <;> simp [Nat.add_comm]
    · have htl : a0 ∈ tl := by
        cases hmem with
        | head => exact absurd rfl heq
        | tail _ h => exact h
      have hne_beq : (hd == a0) = false := beq_eq_false_iff_ne.mpr heq
      rw [List.erase_cons_tail (by simp [hne_beq]), List.filter_cons, List.filter_cons]
      have hr := ih hnodup.2 htl
      cases hp1 : p hd <;> cases hp2 : p a0 <;> simp [hp2] at hr ⊢ <;> omega

/-- Auxiliary: filter length is preserved under an injective embedding when
    the predicate is false outside the image. -/
theorem filter_length_embed {α β : Type} [DecidableEq α] [DecidableEq β]
    (la : List α) (lb : List β) (g : α → β) (p : β → Bool)
    (hnodup_a : la.Nodup) (hnodup_b : lb.Nodup)
    (hinj : ∀ a1 a2, a1 ∈ la → a2 ∈ la → g a1 = g a2 → a1 = a2)
    (hsub : ∀ a ∈ la, g a ∈ lb)
    (hzero : ∀ b ∈ lb, (∀ a ∈ la, g a ≠ b) → p b = false) :
    (lb.filter p).length = (la.filter (fun a => p (g a))).length := by
  induction lb generalizing la with
  | nil =>
    cases la with
    | nil => rfl
    | cons a _ => exact absurd (hsub a (List.Mem.head _)) (by simp)
  | cons b tb ih =>
    rw [List.nodup_cons] at hnodup_b
    by_cases hhit : ∃ a ∈ la, g a = b
    · rcases hhit with ⟨a0, ha0_mem, ha0_eq⟩
      let la' := la.erase a0
      have hsub' : ∀ a ∈ la', g a ∈ tb := by
        intro a ha
        have ⟨hne, hmem⟩ := (mem_erase_iff_nodup hnodup_a).mp ha
        cases hsub a hmem with
        | head => exact absurd (hinj a a0 hmem ha0_mem ha0_eq.symm) hne
        | tail _ htb => exact htb
      have hzero' : ∀ x ∈ tb, (∀ a ∈ la', g a ≠ x) → p x = false := by
        intro x hxtb hall
        apply hzero x (List.Mem.tail _ hxtb)
        intro a ha heq
        by_cases hEq : a = a0
        · subst hEq; rw [ha0_eq] at heq; exact hnodup_b.1 (heq ▸ hxtb)
        · exact hall a ((mem_erase_iff_nodup hnodup_a).mpr ⟨hEq, ha⟩) heq
      have hrec := ih la' (hnodup_a.erase a0) hnodup_b.2
        (fun a1 a2 h1 h2 => hinj a1 a2 (List.mem_of_mem_erase h1) (List.mem_of_mem_erase h2))
        hsub' hzero'
      have hlen_erase := filter_length_erase la (fun a => p (g a)) a0 hnodup_a ha0_mem
      rw [List.filter_cons, hlen_erase, ← ha0_eq]
      cases hp : p (g a0) with
      | true => simp [hrec, la', Nat.add_comm]
      | false => simp [hrec, la']
    · have hpb : p b = false := hzero b (List.Mem.head _) (fun a ha heq => hhit ⟨a, ha, heq⟩)
      rw [List.filter_cons, hpb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub' : ∀ a ∈ la, g a ∈ tb := by
        intro a ha
        cases hsub a ha with
        | head => exact absurd ⟨a, ha, rfl⟩ hhit
        | tail _ htb => exact htb
      exact ih la hnodup_a hnodup_b.2 hinj hsub' (fun x hxtb => hzero x (List.Mem.tail _ hxtb))

/-- THE CONFORMAL-SYMPLECTIC GF(4)-MULTIPLIER PUNCTURE MASTER THEOREM:
    If S is a pure [[N, N - r/2, >= d]]_4 stabilizer code, `supp : Fin m -> Fin N`
    is injective, and `mu : Fin m -> F4` is everywhere nonzero, then the rescaled
    restricted code `S' = S.conformalPuncture supp mu` has PURE DISTANCE >= d. -/
theorem Q4StabCode.conformal_puncture_pure_distance {N m r d : Nat}
    (S : Q4StabCode N r) (supp : Fin m → Fin N) (mu : Fin m → F4)
    (hinj : ∀ a b : Fin m, supp a = supp b → a = b)
    (hmu : ∀ j : Fin m, mu j ≠ ⟨0, by decide⟩)
    (hpure : S.isPureDistanceGe d) :
    (S.conformalPuncture supp mu).isPureDistanceGe d := by
  intro v hv_nz hv_cent
  let w := liftQ4Vec supp mu v
  -- 1. Show w is nonzero
  have hw_nz : w.isNonzero := by
    rcases hv_nz with ⟨j, hj⟩
    refine ⟨supp j, ?_⟩
    unfold w liftQ4Vec
    simp only [findPreimage_self supp hinj j]
    cases hj with
    | inl hne =>
      left
      intro heq
      rcases (f4Mul_eq_zero (mu j) (v.vx j)).mp heq with h1 | h2
      · exact hmu j h1
      · exact hne h2
    | inr hne =>
      right
      intro heq
      rcases (f4Mul_eq_zero (mu j) (v.vz j)).mp heq with h1 | h2
      · exact hmu j h1
      · exact hne h2
  -- 2. Show w is in S.isCentralizer
  have hw_cent : S.isCentralizer w := by
    intro i
    have hvi := hv_cent i
    rw [← hvi]
    unfold q4Symp foldXorFin
    rw [foldl_xor_embed (List.finRange m) (List.finRange N) supp
      (fun t => f4Tr (f4Add (f4Mul ((S.row i).vx t) (w.vz t)) (f4Mul ((S.row i).vz t) (w.vx t))))
      (List.nodup_finRange m) (List.nodup_finRange N)
      (fun a1 a2 _ _ h => hinj a1 a2 h)
      (fun a _ => List.mem_finRange (supp a))
      (fun t _ hnot => by
        have hnone : findPreimage supp t = none := by
          cases hf : findPreimage supp t with
          | none => rfl
          | some j => exact absurd (findPreimage_some supp t j hf) (hnot j (List.mem_finRange j))
        simp only [w, liftQ4Vec, hnone, f4Mul_zero, f4Add_zero, f4Tr_zero])]
    apply foldl_xor_congr
    intro j _
    simp only [w, liftQ4Vec, findPreimage_self supp hinj j, Q4StabCode.row, Q4StabCode.conformalPuncture]
    rw [← f4Mul_assoc (S.hx i (supp j)), f4Mul_comm (S.hx i (supp j)) (mu j)]
    rw [← f4Mul_assoc (S.hz i (supp j)), f4Mul_comm (S.hz i (supp j)) (mu j)]
  -- 3. Show q4Weight w = q4Weight v
  have hw_wt : q4Weight w = q4Weight v := by
    unfold q4Weight
    rw [filter_length_embed (List.finRange m) (List.finRange N) supp
      (fun t => !w.isZeroAt t)
      (List.nodup_finRange m) (List.nodup_finRange N)
      (fun a1 a2 _ _ h => hinj a1 a2 h)
      (fun a _ => List.mem_finRange (supp a))
      (fun t _ hnot => by
        have hnone : findPreimage supp t = none := by
          cases hf : findPreimage supp t with
          | none => rfl
          | some j => exact absurd (findPreimage_some supp t j hf) (hnot j (List.mem_finRange j))
        simp [w, liftQ4Vec, Q4Vec.isZeroAt, hnone])]
    congr 1
    apply List.filter_congr
    intro j _
    simp only [w, liftQ4Vec, Q4Vec.isZeroAt, findPreimage_self supp hinj j]
    have hx_iff : (f4Mul (mu j) (v.vx j) == ⟨0, by decide⟩) = (v.vx j == ⟨0, by decide⟩) := by
      cases h1 : (v.vx j == ⟨0, by decide⟩) with
      | true =>
        rw [beq_iff_eq.mp h1, f4Mul_zero]; rfl
      | false =>
        have hne : v.vx j ≠ ⟨0, by decide⟩ := beq_eq_false_iff_ne.mp h1
        apply beq_eq_false_iff_ne.mpr
        intro heq
        rcases (f4Mul_eq_zero (mu j) (v.vx j)).mp heq with hm | hvx
        · exact hmu j hm
        · exact hne hvx
    have hz_iff : (f4Mul (mu j) (v.vz j) == ⟨0, by decide⟩) = (v.vz j == ⟨0, by decide⟩) := by
      cases h1 : (v.vz j == ⟨0, by decide⟩) with
      | true =>
        rw [beq_iff_eq.mp h1, f4Mul_zero]; rfl
      | false =>
        have hne : v.vz j ≠ ⟨0, by decide⟩ := beq_eq_false_iff_ne.mp h1
        apply beq_eq_false_iff_ne.mpr
        intro heq
        rcases (f4Mul_eq_zero (mu j) (v.vz j)).mp heq with hm | hvz
        · exact hmu j hm
        · exact hne hvz
    rw [hx_iff, hz_iff]
  rw [← hw_wt]
  exact hpure w hw_nz hw_cent

/-- Decidable check for injectivity of `supp : Fin m -> Fin N`. -/
def checkInj {N m : Nat} (supp : Fin m → Fin N) : Bool :=
  (List.finRange m).all (fun a =>
    (List.finRange m).all (fun b => if a == b then true else supp a != supp b))

theorem inj_of_check {N m : Nat} (supp : Fin m → Fin N) (h : checkInj supp = true) :
    ∀ a b : Fin m, supp a = supp b → a = b := by
  intro a b hab
  unfold checkInj at h
  rw [List.all_eq_true] at h
  have ha := h a (List.mem_finRange a)
  rw [List.all_eq_true] at ha
  have hb := ha b (List.mem_finRange b)
  cases heq : (a == b) with
  | true => exact beq_iff_eq.mp heq
  | false =>
    rw [heq] at hb
    simp [hab] at hb

/-- Decidable check that all multipliers mu[j] != 0. -/
def checkMuNz {m : Nat} (mu : Fin m → F4) : Bool :=
  (List.finRange m).all (fun j => mu j != ⟨0, by decide⟩)

theorem muNz_of_check {m : Nat} (mu : Fin m → F4) (h : checkMuNz mu = true) :
    ∀ j : Fin m, mu j ≠ ⟨0, by decide⟩ := by
  intro j
  unfold checkMuNz at h
  rw [List.all_eq_true] at h
  have hj := h j (List.mem_finRange j)
  intro heq
  rw [heq] at hj
  contradiction

end QECCProof.Q4
