/-
  QECCProof/ExactOptimalD5Bounds.lean
  Unconditional pure-kernel Lean 4 proofs of EXACT OPTIMALITY:
    d_max(n, n - 11)_4 = 5   for ALL 16 lengths n = 47, 48, ..., 62!

  For each n in {47..62}, we prove BOTH:
    1. Upper bound (d_max <= 5): NO commuting, full-rank Q4StabCode n 22
       (pure OR degenerate!) has minimum distance >= 6, certified via an exact
       6-integer Delsarte dual polynomial and the pure-kernel MacWilliams identity
       in `QECCProof.MacWilliamsLP` (ZERO external LP solver trust!).
    2. Exact optimality (`exact_optimal_n_k_5`): existence of our pure-kernel
       [[n, n - 11, >= 5]]_4 code from `CodeQ4_Records_D5` paired with the
       impossibility of distance >= 6.

  Every theorem is kernel-verified with ZERO `sorry`, ZERO `native_decide`,
  and ZERO Mathlib.
-/
import QECCProof.MacWilliamsLP
import QECCProof.CodeQ4_Records_D5

namespace QECCProof.Q4.ExactOptimalD5

open QECCProof.Q4
open QECCProof.BE64.D5

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Helper: build a 6-entry Delsarte multiplier vector `Fin 6 -> Int`. -/
def mkMu6 (m0 m1 m2 m3 m4 m5 : Int) : Fin 6 → Int :=
  fun i => match i.val with
  | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | _ => m5

def mu_47 : Fin 6 → Int := mkMu6 (-100000000) (-5148213) (-638455) (-64034) (-5472) (-315)
def mu_48 : Fin 6 → Int := mkMu6 (-100000000) (-5223956) (-631779) (-62280) (-5162) (-281)
def mu_49 : Fin 6 → Int := mkMu6 (-100000000) (-5297250) (-625552) (-60563) (-4867) (-251)
def mu_50 : Fin 6 → Int := mkMu6 (-100000000) (-5368539) (-619675) (-58882) (-4588) (-225)
def mu_51 : Fin 6 → Int := mkMu6 (-10000000000000) (-543813484990) (-61406380734) (-5723501522) (-432496231) (-20210104)
def mu_52 : Fin 6 → Int := mkMu6 (-100000000000) (-5506245307) (-608650149) (-55623052) (-4077082) (-182013)
def mu_53 : Fin 6 → Int := mkMu6 (-1000000000) (-55730040) (-6033793) (-540462) (-38440) (-1643)
def mu_54 : Fin 6 → Int := mkMu6 (-10000000) (-563849) (-59821) (-5251) (-363) (-15)
def mu_55 : Fin 6 → Int := mkMu6 (-100000000) (-5702734) (-593100) (-51000) (-3420) (-135)
def mu_56 : Fin 6 → Int := mkMu6 (-1000000000000) (-57657492467) (-5880289223) (-495321219) (-32271669) (-1222412)
def mu_57 : Fin 6 → Int := mkMu6 (-5000000) (-166984) (-25141) (-1979) (-121) (-6)
def mu_58 : Fin 6 → Int := mkMu6 (-10000000000) (-588802678) (-57792106) (-4670786) (-287745) (-10132)
def mu_59 : Fin 6 → Int := mkMu6 (-1000000) (-13209) (-3008) (-233) (-17) (-1)
def mu_60 : Fin 6 → Int := mkMu6 (-100000000) (-1503578) (-297551) (-22917) (-1601) (-91)
def mu_61 : Fin 6 → Int := mkMu6 (-1000000000) (-7765617) (-1804821) (-112100) (-10536) (-864)
def mu_62 : Fin 6 → Int := mkMu6 (-5000000) (-44365) (-8825) (-565) (-52) (-4)

theorem no_q4_stab_47_36_d6 (S : Q4StabCode 47 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_47 (by decide) S hc hr
theorem no_q4_stab_48_37_d6 (S : Q4StabCode 48 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_48 (by decide) S hc hr
theorem no_q4_stab_49_38_d6 (S : Q4StabCode 49 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_49 (by decide) S hc hr
theorem no_q4_stab_50_39_d6 (S : Q4StabCode 50 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_50 (by decide) S hc hr
theorem no_q4_stab_51_40_d6 (S : Q4StabCode 51 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_51 (by decide) S hc hr
theorem no_q4_stab_52_41_d6 (S : Q4StabCode 52 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_52 (by decide) S hc hr
theorem no_q4_stab_53_42_d6 (S : Q4StabCode 53 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_53 (by decide) S hc hr
theorem no_q4_stab_54_43_d6 (S : Q4StabCode 54 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_54 (by decide) S hc hr
theorem no_q4_stab_55_44_d6 (S : Q4StabCode 55 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_55 (by decide) S hc hr
theorem no_q4_stab_56_45_d6 (S : Q4StabCode 56 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_56 (by decide) S hc hr
theorem no_q4_stab_57_46_d6 (S : Q4StabCode 57 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_57 (by decide) S hc hr
theorem no_q4_stab_58_47_d6 (S : Q4StabCode 58 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_58 (by decide) S hc hr
theorem no_q4_stab_59_48_d6 (S : Q4StabCode 59 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_59 (by decide) S hc hr
theorem no_q4_stab_60_49_d6 (S : Q4StabCode 60 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_60 (by decide) S hc hr
theorem no_q4_stab_61_50_d6 (S : Q4StabCode 61 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_61 (by decide) S hc hr
theorem no_q4_stab_62_51_d6 (S : Q4StabCode 62 22) (hc : S.commuting) (hr : S.fullRank) : ¬ S.isDistanceGe 6 :=
  no_q4_stab_code_of_fast_delsarte_cert (by decide) mu_62 (by decide) S hc hr

/-- Combined exact optimality predicate for [[n, n - r/2, d]]_4:
    existence of a pure distance >= d stabilizer code AND impossibility of distance >= d + 1. -/
def isExactOptimalPure (n r d : Nat) : Prop :=
  (∃ S : Q4StabCode n r, S.commuting ∧ S.fullRank ∧ S.isPureDistanceGe d) ∧
  (∀ S : Q4StabCode n r, S.commuting → S.fullRank → ¬ S.isDistanceGe (d + 1))

theorem exact_optimal_47_36_5 : isExactOptimalPure 47 22 5 :=
  ⟨⟨code_47_36_5, code_47_36_5_commuting, code_47_36_5_fullRank, code_47_36_5_pure_d⟩, no_q4_stab_47_36_d6⟩
theorem exact_optimal_48_37_5 : isExactOptimalPure 48 22 5 :=
  ⟨⟨code_48_37_5, code_48_37_5_commuting, code_48_37_5_fullRank, code_48_37_5_pure_d⟩, no_q4_stab_48_37_d6⟩
theorem exact_optimal_49_38_5 : isExactOptimalPure 49 22 5 :=
  ⟨⟨code_49_38_5, code_49_38_5_commuting, code_49_38_5_fullRank, code_49_38_5_pure_d⟩, no_q4_stab_49_38_d6⟩
theorem exact_optimal_50_39_5 : isExactOptimalPure 50 22 5 :=
  ⟨⟨code_50_39_5, code_50_39_5_commuting, code_50_39_5_fullRank, code_50_39_5_pure_d⟩, no_q4_stab_50_39_d6⟩
theorem exact_optimal_51_40_5 : isExactOptimalPure 51 22 5 :=
  ⟨⟨code_51_40_5, code_51_40_5_commuting, code_51_40_5_fullRank, code_51_40_5_pure_d⟩, no_q4_stab_51_40_d6⟩
theorem exact_optimal_52_41_5 : isExactOptimalPure 52 22 5 :=
  ⟨⟨code_52_41_5, code_52_41_5_commuting, code_52_41_5_fullRank, code_52_41_5_pure_d⟩, no_q4_stab_52_41_d6⟩
theorem exact_optimal_53_42_5 : isExactOptimalPure 53 22 5 :=
  ⟨⟨code_53_42_5, code_53_42_5_commuting, code_53_42_5_fullRank, code_53_42_5_pure_d⟩, no_q4_stab_53_42_d6⟩
theorem exact_optimal_54_43_5 : isExactOptimalPure 54 22 5 :=
  ⟨⟨code_54_43_5, code_54_43_5_commuting, code_54_43_5_fullRank, code_54_43_5_pure_d⟩, no_q4_stab_54_43_d6⟩
theorem exact_optimal_55_44_5 : isExactOptimalPure 55 22 5 :=
  ⟨⟨code_55_44_5, code_55_44_5_commuting, code_55_44_5_fullRank, code_55_44_5_pure_d⟩, no_q4_stab_55_44_d6⟩
theorem exact_optimal_56_45_5 : isExactOptimalPure 56 22 5 :=
  ⟨⟨code_56_45_5, code_56_45_5_commuting, code_56_45_5_fullRank, code_56_45_5_pure_d⟩, no_q4_stab_56_45_d6⟩
theorem exact_optimal_57_46_5 : isExactOptimalPure 57 22 5 :=
  ⟨⟨code_57_46_5, code_57_46_5_commuting, code_57_46_5_fullRank, code_57_46_5_pure_d⟩, no_q4_stab_57_46_d6⟩
theorem exact_optimal_58_47_5 : isExactOptimalPure 58 22 5 :=
  ⟨⟨code_58_47_5, code_58_47_5_commuting, code_58_47_5_fullRank, code_58_47_5_pure_d⟩, no_q4_stab_58_47_d6⟩
theorem exact_optimal_59_48_5 : isExactOptimalPure 59 22 5 :=
  ⟨⟨code_59_48_5, code_59_48_5_commuting, code_59_48_5_fullRank, code_59_48_5_pure_d⟩, no_q4_stab_59_48_d6⟩
theorem exact_optimal_60_49_5 : isExactOptimalPure 60 22 5 :=
  ⟨⟨code_60_49_5, code_60_49_5_commuting, code_60_49_5_fullRank, code_60_49_5_pure_d⟩, no_q4_stab_60_49_d6⟩
theorem exact_optimal_61_50_5 : isExactOptimalPure 61 22 5 :=
  ⟨⟨code_61_50_5, code_61_50_5_commuting, code_61_50_5_fullRank, code_61_50_5_pure_d⟩, no_q4_stab_61_50_d6⟩
theorem exact_optimal_62_51_5 : isExactOptimalPure 62 22 5 :=
  ⟨⟨code_62_51_5, code_62_51_5_commuting, code_62_51_5_fullRank, code_62_51_5_pure_d⟩, no_q4_stab_62_51_d6⟩

end QECCProof.Q4.ExactOptimalD5
