/-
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

theorem enc16_combine {N r : Nat} (S : Q4StabCode N r) (c : Fin r → Bool) (j : Fin N) :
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

def egloo_51_25_10_x0 (i : Fin 52) : Nat := (cond (Nat.ble i.val 25) (cond (Nat.ble i.val 12) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 2235314696511489 (cond (Nat.ble i.val 1) 1752611588825088 1261589387993088)) (cond (Nat.ble i.val 3) 292814785634304 (cond (Nat.ble i.val 4) 1736128486490114 1743199888490496))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 1556812847333376 (cond (Nat.ble i.val 7) 798299909300224 1580014284668932)) (cond (Nat.ble i.val 10) (cond (Nat.ble i.val 9) 1724350721687552 1828400115482624) (cond (Nat.ble i.val 11) 1529100449423360 616101198389256)))) (cond (Nat.ble i.val 18) (cond (Nat.ble i.val 15) (cond (Nat.ble i.val 13) 1557385426763776 (cond (Nat.ble i.val 14) 1899140631265280 2159793160634368)) (cond (Nat.ble i.val 16) 30540731523088 (cond (Nat.ble i.val 17) 592148667850752 1326527093735424))) (cond (Nat.ble i.val 21) (cond (Nat.ble i.val 19) 1436172978814976 (cond (Nat.ble i.val 20) 984376034500640 154860167512064)) (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 22) 1104774976167936 1353720730222592) (cond (Nat.ble i.val 24) 1755086370709568 725510366429184))))) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 31) (cond (Nat.ble i.val 28) (cond (Nat.ble i.val 26) 257556813692928 (cond (Nat.ble i.val 27) 1176424032428032 505702356656256)) (cond (Nat.ble i.val 29) 1811408134922240 (cond (Nat.ble i.val 30) 1528023660691456 804696641314816))) (cond (Nat.ble i.val 34) (cond (Nat.ble i.val 32) 2021016288084224 (cond (Nat.ble i.val 33) 1793129731661824 1161242995064832)) (cond (Nat.ble i.val 36) (cond (Nat.ble i.val 35) 640731015815168 2133917566206464) (cond (Nat.ble i.val 37) 1969474922004480 1461736325152768)))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 39) 1213687111360512 (cond (Nat.ble i.val 40) 1728168344904704 1185859116302336)) (cond (Nat.ble i.val 42) 35695484305408 (cond (Nat.ble i.val 43) 1669711222980608 1908460949481472))) (cond (Nat.ble i.val 47) (cond (Nat.ble i.val 45) 1854056548597760 (cond (Nat.ble i.val 46) 2165968166019072 1658966812385280)) (cond (Nat.ble i.val 49) (cond (Nat.ble i.val 48) 1272307299659776 1377130641227776) (cond (Nat.ble i.val 50) 1443978779967488 1891831978475520))))))
def egloo_51_25_10_x1 (i : Fin 52) : Nat := (cond (Nat.ble i.val 25) (cond (Nat.ble i.val 12) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 636157746249728 (cond (Nat.ble i.val 1) 1531864143265792 214044729696257)) (cond (Nat.ble i.val 3) 996610270068737 (cond (Nat.ble i.val 4) 1045119736152064 2060369132249088))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 789024635363330 (cond (Nat.ble i.val 7) 1034736357572610 104050470682624)) (cond (Nat.ble i.val 10) (cond (Nat.ble i.val 9) 862424642691072 1921944161918980) (cond (Nat.ble i.val 11) 1095011261841412 905092141187072)))) (cond (Nat.ble i.val 18) (cond (Nat.ble i.val 15) (cond (Nat.ble i.val 13) 302435131473920 (cond (Nat.ble i.val 14) 22446440161288 1283220795023368)) (cond (Nat.ble i.val 16) 1879024355074048 (cond (Nat.ble i.val 17) 470905516457984 2000533997568016))) (cond (Nat.ble i.val 21) (cond (Nat.ble i.val 19) 1316935644028944 (cond (Nat.ble i.val 20) 950052290076672 2009885030146048)) (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 22) 2036997725806624 162184942207008) (cond (Nat.ble i.val 24) 696979068796928 1345581292003328))))) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 31) (cond (Nat.ble i.val 28) (cond (Nat.ble i.val 26) 143037318545472 (cond (Nat.ble i.val 27) 1924158196736064 847508346363904)) (cond (Nat.ble i.val 29) 2170868452302848 (cond (Nat.ble i.val 30) 1547315023011968 1308787043836032))) (cond (Nat.ble i.val 34) (cond (Nat.ble i.val 32) 702534117826560 (cond (Nat.ble i.val 33) 1801657790767104 904283248050432)) (cond (Nat.ble i.val 36) (cond (Nat.ble i.val 35) 860086290858240 1071246975713280) (cond (Nat.ble i.val 37) 420728810676224 1447116060320256)))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 39) 745161338978816 (cond (Nat.ble i.val 40) 1151185852039168 1634840394547200)) (cond (Nat.ble i.val 42) 2247252172874752 (cond (Nat.ble i.val 43) 1692928148169728 325107261661184))) (cond (Nat.ble i.val 47) (cond (Nat.ble i.val 45) 656672794771456 (cond (Nat.ble i.val 46) 1606589736077312 411577922045952)) (cond (Nat.ble i.val 49) (cond (Nat.ble i.val 48) 498305135034368 1013573479497728) (cond (Nat.ble i.val 50) 1928313128316928 462218518491136))))))
def egloo_51_25_10_z0 (i : Fin 52) : Nat := (cond (Nat.ble i.val 25) (cond (Nat.ble i.val 12) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 924437036982272 (cond (Nat.ble i.val 1) 1330153641115649 703932932874241)) (cond (Nat.ble i.val 3) 1965177372803073 (cond (Nat.ble i.val 4) 387626303201280 2052189625475074))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 416830795751426 (cond (Nat.ble i.val 7) 1404021709234178 1460251606196224)) (cond (Nat.ble i.val 10) (cond (Nat.ble i.val 9) 190305377230852 1844281980788740) (cond (Nat.ble i.val 11) 267966485667844 1296870335856640)))) (cond (Nat.ble i.val 18) (cond (Nat.ble i.val 15) (cond (Nat.ble i.val 13) 1877038594203656 (cond (Nat.ble i.val 14) 883213174513672 1578921064898568)) (cond (Nat.ble i.val 16) 1045392473481216 (cond (Nat.ble i.val 17) 1034647798300688 483303769251856))) (cond (Nat.ble i.val 21) (cond (Nat.ble i.val 19) 1409538562007056 (cond (Nat.ble i.val 20) 2162889192677376 1355053689995296)) (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 22) 1227820363563040 2164368449773600) (cond (Nat.ble i.val 24) 1781301266948096 114522734723136))))) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 31) (cond (Nat.ble i.val 28) (cond (Nat.ble i.val 26) 839964292022336 (cond (Nat.ble i.val 27) 582528346079296 520154372423680)) (cond (Nat.ble i.val 29) 20877329326208 (cond (Nat.ble i.val 30) 1826888827830400 862227705987200))) (cond (Nat.ble i.val 34) (cond (Nat.ble i.val 32) 61910478290944 (cond (Nat.ble i.val 33) 1994875641708800 361205160993024)) (cond (Nat.ble i.val 36) (cond (Nat.ble i.val 35) 1522442786300160 2112834306596864) (cond (Nat.ble i.val 37) 23458923930112 1946616245068288)))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 39) 1085350779265536 (cond (Nat.ble i.val 40) 554603348934656 2211848763319296)) (cond (Nat.ble i.val 42) 1105157306983424 (cond (Nat.ble i.val 43) 1070191968363520 1340839956807680))) (cond (Nat.ble i.val 47) (cond (Nat.ble i.val 45) 568175077206016 (cond (Nat.ble i.val 46) 1286985815468032 883382422456320)) (cond (Nat.ble i.val 49) (cond (Nat.ble i.val 48) 2108488593244160 1117657348255744) (cond (Nat.ble i.val 50) 2002205701255168 630794693996544))))))
def egloo_51_25_10_z1 (i : Fin 52) : Nat := (cond (Nat.ble i.val 25) (cond (Nat.ble i.val 12) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 1752611588825088 (cond (Nat.ble i.val 1) 1261589387993088 292814785634304)) (cond (Nat.ble i.val 3) 502461468770305 (cond (Nat.ble i.val 4) 1743199888490496 1556812847333376))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 798299909300224 (cond (Nat.ble i.val 7) 30312597323778 1724350721687552)) (cond (Nat.ble i.val 10) (cond (Nat.ble i.val 9) 1828400115482624 1529100449423360) (cond (Nat.ble i.val 11) 1052550691389444 1557385426763776)))) (cond (Nat.ble i.val 18) (cond (Nat.ble i.val 15) (cond (Nat.ble i.val 13) 1899140631265280 (cond (Nat.ble i.val 14) 2159793160634368 2172876303589384)) (cond (Nat.ble i.val 16) 592148667850752 (cond (Nat.ble i.val 17) 1326527093735424 1436172978814976))) (cond (Nat.ble i.val 21) (cond (Nat.ble i.val 19) 564361025568784 (cond (Nat.ble i.val 20) 154860167512064 1104774976167936)) (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 22) 1353720730222592 1112228331446304) (cond (Nat.ble i.val 24) 725510366429184 257556813692928))))) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 31) (cond (Nat.ble i.val 28) (cond (Nat.ble i.val 26) 1176424032428032 (cond (Nat.ble i.val 27) 1319297586634816 1811408134922240)) (cond (Nat.ble i.val 29) 1528023660691456 (cond (Nat.ble i.val 30) 804696641314816 2151298975154304))) (cond (Nat.ble i.val 34) (cond (Nat.ble i.val 32) 1793129731661824 (cond (Nat.ble i.val 33) 1161242995064832 640731015815168)) (cond (Nat.ble i.val 36) (cond (Nat.ble i.val 35) 405500904530176 1969474922004480) (cond (Nat.ble i.val 37) 1461736325152768 1213687111360512)))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 39) 400168471839232 (cond (Nat.ble i.val 40) 1185859116302336 35695484305408)) (cond (Nat.ble i.val 42) 1669711222980608 (cond (Nat.ble i.val 43) 586361202467840 1854056548597760))) (cond (Nat.ble i.val 47) (cond (Nat.ble i.val 45) 2165968166019072 (cond (Nat.ble i.val 46) 1658966812385280 90147556108288)) (cond (Nat.ble i.val 49) (cond (Nat.ble i.val 48) 1377130641227776 1443978779967488) (cond (Nat.ble i.val 50) 1891831978475520 107022364848128))))))
def egloo_51_25_10 : Q4StabCode 51 52 :=
  mkBitSlicedCode 51 52 egloo_51_25_10_x0 egloo_51_25_10_x1 egloo_51_25_10_z0 egloo_51_25_10_z1
def egloo_51_25_10_pivCols (k : Fin 52) : Fin 51 × Fin 4 := (cond (Nat.ble k.val 25) (cond (Nat.ble k.val 12) (cond (Nat.ble k.val 5) (cond (Nat.ble k.val 2) (cond (Nat.ble k.val 0) (⟨0, by decide⟩, ⟨0, by decide⟩) (cond (Nat.ble k.val 1) (⟨0, by decide⟩, ⟨1, by decide⟩) (⟨0, by decide⟩, ⟨2, by decide⟩))) (cond (Nat.ble k.val 3) (⟨0, by decide⟩, ⟨3, by decide⟩) (cond (Nat.ble k.val 4) (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨1, by decide⟩, ⟨1, by decide⟩)))) (cond (Nat.ble k.val 8) (cond (Nat.ble k.val 6) (⟨1, by decide⟩, ⟨2, by decide⟩) (cond (Nat.ble k.val 7) (⟨1, by decide⟩, ⟨3, by decide⟩) (⟨2, by decide⟩, ⟨0, by decide⟩))) (cond (Nat.ble k.val 10) (cond (Nat.ble k.val 9) (⟨2, by decide⟩, ⟨1, by decide⟩) (⟨2, by decide⟩, ⟨2, by decide⟩)) (cond (Nat.ble k.val 11) (⟨2, by decide⟩, ⟨3, by decide⟩) (⟨3, by decide⟩, ⟨0, by decide⟩))))) (cond (Nat.ble k.val 18) (cond (Nat.ble k.val 15) (cond (Nat.ble k.val 13) (⟨3, by decide⟩, ⟨1, by decide⟩) (cond (Nat.ble k.val 14) (⟨3, by decide⟩, ⟨2, by decide⟩) (⟨3, by decide⟩, ⟨3, by decide⟩))) (cond (Nat.ble k.val 16) (⟨4, by decide⟩, ⟨0, by decide⟩) (cond (Nat.ble k.val 17) (⟨4, by decide⟩, ⟨1, by decide⟩) (⟨4, by decide⟩, ⟨2, by decide⟩)))) (cond (Nat.ble k.val 21) (cond (Nat.ble k.val 19) (⟨4, by decide⟩, ⟨3, by decide⟩) (cond (Nat.ble k.val 20) (⟨5, by decide⟩, ⟨0, by decide⟩) (⟨5, by decide⟩, ⟨1, by decide⟩))) (cond (Nat.ble k.val 23) (cond (Nat.ble k.val 22) (⟨5, by decide⟩, ⟨2, by decide⟩) (⟨5, by decide⟩, ⟨3, by decide⟩)) (cond (Nat.ble k.val 24) (⟨6, by decide⟩, ⟨0, by decide⟩) (⟨6, by decide⟩, ⟨1, by decide⟩)))))) (cond (Nat.ble k.val 38) (cond (Nat.ble k.val 31) (cond (Nat.ble k.val 28) (cond (Nat.ble k.val 26) (⟨6, by decide⟩, ⟨2, by decide⟩) (cond (Nat.ble k.val 27) (⟨6, by decide⟩, ⟨3, by decide⟩) (⟨7, by decide⟩, ⟨0, by decide⟩))) (cond (Nat.ble k.val 29) (⟨7, by decide⟩, ⟨1, by decide⟩) (cond (Nat.ble k.val 30) (⟨7, by decide⟩, ⟨2, by decide⟩) (⟨7, by decide⟩, ⟨3, by decide⟩)))) (cond (Nat.ble k.val 34) (cond (Nat.ble k.val 32) (⟨8, by decide⟩, ⟨0, by decide⟩) (cond (Nat.ble k.val 33) (⟨8, by decide⟩, ⟨1, by decide⟩) (⟨8, by decide⟩, ⟨2, by decide⟩))) (cond (Nat.ble k.val 36) (cond (Nat.ble k.val 35) (⟨8, by decide⟩, ⟨3, by decide⟩) (⟨9, by decide⟩, ⟨0, by decide⟩)) (cond (Nat.ble k.val 37) (⟨9, by decide⟩, ⟨1, by decide⟩) (⟨9, by decide⟩, ⟨2, by decide⟩))))) (cond (Nat.ble k.val 44) (cond (Nat.ble k.val 41) (cond (Nat.ble k.val 39) (⟨9, by decide⟩, ⟨3, by decide⟩) (cond (Nat.ble k.val 40) (⟨10, by decide⟩, ⟨0, by decide⟩) (⟨10, by decide⟩, ⟨1, by decide⟩))) (cond (Nat.ble k.val 42) (⟨10, by decide⟩, ⟨2, by decide⟩) (cond (Nat.ble k.val 43) (⟨10, by decide⟩, ⟨3, by decide⟩) (⟨11, by decide⟩, ⟨0, by decide⟩)))) (cond (Nat.ble k.val 47) (cond (Nat.ble k.val 45) (⟨11, by decide⟩, ⟨1, by decide⟩) (cond (Nat.ble k.val 46) (⟨11, by decide⟩, ⟨2, by decide⟩) (⟨11, by decide⟩, ⟨3, by decide⟩))) (cond (Nat.ble k.val 49) (cond (Nat.ble k.val 48) (⟨12, by decide⟩, ⟨0, by decide⟩) (⟨12, by decide⟩, ⟨1, by decide⟩)) (cond (Nat.ble k.val 50) (⟨12, by decide⟩, ⟨2, by decide⟩) (⟨12, by decide⟩, ⟨3, by decide⟩)))))))
def egloo_51_25_10_hRowMask (i : Fin 52) : Nat := (cond (Nat.ble i.val 25) (cond (Nat.ble i.val 12) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 1 (cond (Nat.ble i.val 1) 4 6)) (cond (Nat.ble i.val 3) 14 (cond (Nat.ble i.val 4) 16 64))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 96 (cond (Nat.ble i.val 7) 224 256)) (cond (Nat.ble i.val 10) (cond (Nat.ble i.val 9) 1024 1536) (cond (Nat.ble i.val 11) 3584 4096)))) (cond (Nat.ble i.val 18) (cond (Nat.ble i.val 15) (cond (Nat.ble i.val 13) 16384 (cond (Nat.ble i.val 14) 24576 57344)) (cond (Nat.ble i.val 16) 65536 (cond (Nat.ble i.val 17) 262144 393216))) (cond (Nat.ble i.val 21) (cond (Nat.ble i.val 19) 917504 (cond (Nat.ble i.val 20) 1048576 4194304)) (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 22) 6291456 14680064) (cond (Nat.ble i.val 24) 16777216 67108864))))) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 31) (cond (Nat.ble i.val 28) (cond (Nat.ble i.val 26) 100663296 (cond (Nat.ble i.val 27) 234881024 268435456)) (cond (Nat.ble i.val 29) 1073741824 (cond (Nat.ble i.val 30) 1610612736 3758096384))) (cond (Nat.ble i.val 34) (cond (Nat.ble i.val 32) 4294967296 (cond (Nat.ble i.val 33) 17179869184 25769803776)) (cond (Nat.ble i.val 36) (cond (Nat.ble i.val 35) 60129542144 68719476736) (cond (Nat.ble i.val 37) 274877906944 412316860416)))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 39) 962072674304 (cond (Nat.ble i.val 40) 1099511627776 4398046511104)) (cond (Nat.ble i.val 42) 6597069766656 (cond (Nat.ble i.val 43) 15393162788864 17592186044416))) (cond (Nat.ble i.val 47) (cond (Nat.ble i.val 45) 70368744177664 (cond (Nat.ble i.val 46) 105553116266496 246290604621824)) (cond (Nat.ble i.val 49) (cond (Nat.ble i.val 48) 281474976710656 1125899906842624) (cond (Nat.ble i.val 50) 1688849860263936 3940649673949184))))))
def egloo_51_25_10_invColMask (i : Fin 52) : Nat := (cond (Nat.ble i.val 25) (cond (Nat.ble i.val 12) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 1 (cond (Nat.ble i.val 1) 6 10)) (cond (Nat.ble i.val 3) 8 (cond (Nat.ble i.val 4) 16 96))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 160 (cond (Nat.ble i.val 7) 128 256)) (cond (Nat.ble i.val 10) (cond (Nat.ble i.val 9) 1536 2560) (cond (Nat.ble i.val 11) 2048 4096)))) (cond (Nat.ble i.val 18) (cond (Nat.ble i.val 15) (cond (Nat.ble i.val 13) 24576 (cond (Nat.ble i.val 14) 40960 32768)) (cond (Nat.ble i.val 16) 65536 (cond (Nat.ble i.val 17) 393216 655360))) (cond (Nat.ble i.val 21) (cond (Nat.ble i.val 19) 524288 (cond (Nat.ble i.val 20) 1048576 6291456)) (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 22) 10485760 8388608) (cond (Nat.ble i.val 24) 16777216 100663296))))) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 31) (cond (Nat.ble i.val 28) (cond (Nat.ble i.val 26) 167772160 (cond (Nat.ble i.val 27) 134217728 268435456)) (cond (Nat.ble i.val 29) 1610612736 (cond (Nat.ble i.val 30) 2684354560 2147483648))) (cond (Nat.ble i.val 34) (cond (Nat.ble i.val 32) 4294967296 (cond (Nat.ble i.val 33) 25769803776 42949672960)) (cond (Nat.ble i.val 36) (cond (Nat.ble i.val 35) 34359738368 68719476736) (cond (Nat.ble i.val 37) 412316860416 687194767360)))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 39) 549755813888 (cond (Nat.ble i.val 40) 1099511627776 6597069766656)) (cond (Nat.ble i.val 42) 10995116277760 (cond (Nat.ble i.val 43) 8796093022208 17592186044416))) (cond (Nat.ble i.val 47) (cond (Nat.ble i.val 45) 105553116266496 (cond (Nat.ble i.val 46) 175921860444160 140737488355328)) (cond (Nat.ble i.val 49) (cond (Nat.ble i.val 48) 281474976710656 1688849860263936) (cond (Nat.ble i.val 50) 2814749767106560 2251799813685248))))))

theorem egloo_51_25_10_commuting : egloo_51_25_10.commuting :=
  commuting_of_fastCommCheck128 (by decide) egloo_51_25_10_x0 egloo_51_25_10_x1 egloo_51_25_10_z0 egloo_51_25_10_z1 (by decide)

theorem egloo_51_25_10_fullRank : egloo_51_25_10.fullRank :=
  fullRank_of_fastRankCheck (by decide) egloo_51_25_10 egloo_51_25_10_pivCols egloo_51_25_10_hRowMask egloo_51_25_10_invColMask (by decide)

def emb16To256Nat (i : F16) : Nat := (cond (Nat.ble i.val 7) (cond (Nat.ble i.val 3) (cond (Nat.ble i.val 1) (cond (Nat.ble i.val 0) 0 1) (cond (Nat.ble i.val 2) 152 153)) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 4) 78 79) (cond (Nat.ble i.val 6) 214 215))) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 9) (cond (Nat.ble i.val 8) 10 11) (cond (Nat.ble i.val 10) 146 147)) (cond (Nat.ble i.val 13) (cond (Nat.ble i.val 12) 68 69) (cond (Nat.ble i.val 14) 220 221))))
@[inline] def emb16To256 (x : F16) : F256 := mkF256 (emb16To256Nat x)

theorem emb16To256_zero : emb16To256 ⟨0, by decide⟩ = 0 := by decide
theorem emb16To256_add : ∀ a b : F16, emb16To256 (f16Add a b) = f256Add (emb16To256 a) (emb16To256 b) := by decide
theorem emb16To256_mul : ∀ a b : F16, emb16To256 (f16Mul a b) = f256Mul (emb16To256 a) (emb16To256 b) := by decide
theorem emb16To256_eq_zero : ∀ a : F16, emb16To256 a = 0 ↔ a = ⟨0, by decide⟩ := by decide

private def m13Nat_r0 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 15 15)) (cond (Nat.ble j 15) 4 (cond (Nat.ble j 16) 0 13))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 8 (cond (Nat.ble j 19) 10 5)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 9 7) (cond (Nat.ble j 23) 0 14))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 13 (cond (Nat.ble j 26) 8 12)) (cond (Nat.ble j 28) 0 (cond (Nat.ble j 29) 12 3))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 13 (cond (Nat.ble j 32) 9 0)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 8 12) (cond (Nat.ble j 36) 10 12)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 14 (cond (Nat.ble j 39) 8 13)) (cond (Nat.ble j 41) 6 (cond (Nat.ble j 42) 0 14))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 13 (cond (Nat.ble j 45) 13 5)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 1 3) (cond (Nat.ble j 49) 9 13))))))
private def m13Nat_r1 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 1 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 2 13)) (cond (Nat.ble j 15) 3 (cond (Nat.ble j 16) 4 4))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 6 (cond (Nat.ble j 19) 5 5)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 13 0) (cond (Nat.ble j 23) 7 1))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 10 (cond (Nat.ble j 26) 6 15)) (cond (Nat.ble j 28) 12 (cond (Nat.ble j 29) 7 9))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 7 (cond (Nat.ble j 32) 5 9)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 11 15) (cond (Nat.ble j 36) 1 13)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 13 (cond (Nat.ble j 39) 5 12)) (cond (Nat.ble j 41) 7 (cond (Nat.ble j 42) 6 1))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 10 (cond (Nat.ble j 45) 9 2)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 6 4) (cond (Nat.ble j 49) 11 13))))))
private def m13Nat_r2 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 1)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 2 0)) (cond (Nat.ble j 15) 1 (cond (Nat.ble j 16) 3 0))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 15 (cond (Nat.ble j 19) 11 10)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 13 4) (cond (Nat.ble j 23) 0 6))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 5 (cond (Nat.ble j 26) 1 1)) (cond (Nat.ble j 28) 15 (cond (Nat.ble j 29) 11 2))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 13 (cond (Nat.ble j 32) 15 5)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 2 12) (cond (Nat.ble j 36) 2 6)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 12 (cond (Nat.ble j 39) 6 1)) (cond (Nat.ble j 41) 6 (cond (Nat.ble j 42) 7 7))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 5 (cond (Nat.ble j 45) 14 6)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 1 3) (cond (Nat.ble j 49) 12 15))))))
private def m13Nat_r3 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 1 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 1 3)) (cond (Nat.ble j 15) 6 (cond (Nat.ble j 16) 1 1))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 12 (cond (Nat.ble j 19) 0 5)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 14 0) (cond (Nat.ble j 23) 4 9))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 4 (cond (Nat.ble j 26) 9 11)) (cond (Nat.ble j 28) 1 (cond (Nat.ble j 29) 5 0))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 0 (cond (Nat.ble j 32) 9 15)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 9 8) (cond (Nat.ble j 36) 3 8)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 15 (cond (Nat.ble j 39) 0 4)) (cond (Nat.ble j 41) 4 (cond (Nat.ble j 42) 6 14))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 5 (cond (Nat.ble j 45) 7 0)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 14 10) (cond (Nat.ble j 49) 7 14))))))
private def m13Nat_r4 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 1 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 9 8)) (cond (Nat.ble j 15) 0 (cond (Nat.ble j 16) 6 0))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 7 (cond (Nat.ble j 19) 2 7)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 7 1) (cond (Nat.ble j 23) 0 9))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 8 (cond (Nat.ble j 26) 2 12)) (cond (Nat.ble j 28) 11 (cond (Nat.ble j 29) 4 9))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 1 (cond (Nat.ble j 32) 2 9)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 9 12) (cond (Nat.ble j 36) 6 6)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 5 (cond (Nat.ble j 39) 9 1)) (cond (Nat.ble j 41) 15 (cond (Nat.ble j 42) 4 11))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 15 (cond (Nat.ble j 45) 4 0)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 4 2) (cond (Nat.ble j 49) 8 6))))))
private def m13Nat_r5 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 1))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 5 12)) (cond (Nat.ble j 15) 5 (cond (Nat.ble j 16) 0 12))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 9 (cond (Nat.ble j 19) 1 1)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 0 11) (cond (Nat.ble j 23) 1 11))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 3 (cond (Nat.ble j 26) 1 6)) (cond (Nat.ble j 28) 12 (cond (Nat.ble j 29) 15 5))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 3 (cond (Nat.ble j 32) 6 2)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 0 13) (cond (Nat.ble j 36) 10 2)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 13 (cond (Nat.ble j 39) 12 3)) (cond (Nat.ble j 41) 3 (cond (Nat.ble j 42) 15 15))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 1 (cond (Nat.ble j 45) 5 7)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 14 5) (cond (Nat.ble j 49) 5 2))))))
private def m13Nat_r6 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 1 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 3 6)) (cond (Nat.ble j 15) 6 (cond (Nat.ble j 16) 5 6))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 11 (cond (Nat.ble j 19) 11 0)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 13 4) (cond (Nat.ble j 23) 11 9))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 13 (cond (Nat.ble j 26) 4 12)) (cond (Nat.ble j 28) 6 (cond (Nat.ble j 29) 1 1))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 3 (cond (Nat.ble j 32) 15 6)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 5 13) (cond (Nat.ble j 36) 15 7)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 10 (cond (Nat.ble j 39) 10 10)) (cond (Nat.ble j 41) 12 (cond (Nat.ble j 42) 3 7))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 9 (cond (Nat.ble j 45) 7 4)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 12 0) (cond (Nat.ble j 49) 9 3))))))
private def m13Nat_r7 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 1 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 11 8)) (cond (Nat.ble j 15) 9 (cond (Nat.ble j 16) 6 0))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 11 (cond (Nat.ble j 19) 8 3)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 10 11) (cond (Nat.ble j 23) 4 7))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 12 (cond (Nat.ble j 26) 0 6)) (cond (Nat.ble j 28) 12 (cond (Nat.ble j 29) 4 8))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 4 (cond (Nat.ble j 32) 9 15)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 11 7) (cond (Nat.ble j 36) 14 13)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 11 (cond (Nat.ble j 39) 7 15)) (cond (Nat.ble j 41) 11 (cond (Nat.ble j 42) 12 15))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 2 (cond (Nat.ble j 45) 12 15)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 3 5) (cond (Nat.ble j 49) 10 12))))))
private def m13Nat_r8 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 1)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 10 1)) (cond (Nat.ble j 15) 1 (cond (Nat.ble j 16) 9 1))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 1 (cond (Nat.ble j 19) 7 14)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 13 1) (cond (Nat.ble j 23) 11 1))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 0 (cond (Nat.ble j 26) 13 8)) (cond (Nat.ble j 28) 6 (cond (Nat.ble j 29) 4 6))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 15 (cond (Nat.ble j 32) 10 9)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 14 3) (cond (Nat.ble j 36) 11 6)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 8 (cond (Nat.ble j 39) 10 0)) (cond (Nat.ble j 41) 11 (cond (Nat.ble j 42) 11 9))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 8 (cond (Nat.ble j 45) 5 10)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 0 1) (cond (Nat.ble j 49) 11 13))))))
private def m13Nat_r9 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 1 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 2 8)) (cond (Nat.ble j 15) 13 (cond (Nat.ble j 16) 1 13))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 10 (cond (Nat.ble j 19) 12 8)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 6 4) (cond (Nat.ble j 23) 1 10))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 5 (cond (Nat.ble j 26) 11 10)) (cond (Nat.ble j 28) 8 (cond (Nat.ble j 29) 1 1))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 2 (cond (Nat.ble j 32) 7 10)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 2 9) (cond (Nat.ble j 36) 14 12)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 7 (cond (Nat.ble j 39) 3 14)) (cond (Nat.ble j 41) 10 (cond (Nat.ble j 42) 11 10))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 13 (cond (Nat.ble j 45) 12 10)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 9 5) (cond (Nat.ble j 49) 9 15))))))
private def m13Nat_r10 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 1 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 1 3)) (cond (Nat.ble j 15) 14 (cond (Nat.ble j 16) 13 3))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 1 (cond (Nat.ble j 19) 5 2)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 12 11) (cond (Nat.ble j 23) 4 8))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 8 (cond (Nat.ble j 26) 9 1)) (cond (Nat.ble j 28) 10 (cond (Nat.ble j 29) 2 10))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 3 (cond (Nat.ble j 32) 6 7)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 6 8) (cond (Nat.ble j 36) 6 4)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 5 (cond (Nat.ble j 39) 11 1)) (cond (Nat.ble j 41) 11 (cond (Nat.ble j 42) 10 2))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 8 (cond (Nat.ble j 45) 15 2)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 2 2) (cond (Nat.ble j 49) 1 11))))))
private def m13Nat_r11 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 1)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 0 (cond (Nat.ble j 13) 7 6)) (cond (Nat.ble j 15) 2 (cond (Nat.ble j 16) 14 3))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 1 (cond (Nat.ble j 19) 10 9)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 13 9) (cond (Nat.ble j 23) 11 14))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 6 (cond (Nat.ble j 26) 10 10)) (cond (Nat.ble j 28) 1 (cond (Nat.ble j 29) 9 6))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 4 (cond (Nat.ble j 32) 12 6)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 5 5) (cond (Nat.ble j 36) 3 5)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 14 (cond (Nat.ble j 39) 7 5)) (cond (Nat.ble j 41) 9 (cond (Nat.ble j 42) 11 0))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 12 (cond (Nat.ble j 45) 6 3)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 15 6) (cond (Nat.ble j 49) 13 15))))))
private def m13Nat_r12 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 1 (cond (Nat.ble j 13) 1 6)) (cond (Nat.ble j 15) 0 (cond (Nat.ble j 16) 2 12))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 15 (cond (Nat.ble j 19) 14 4)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 13 0) (cond (Nat.ble j 23) 9 2))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 12 (cond (Nat.ble j 26) 10 0)) (cond (Nat.ble j 28) 10 (cond (Nat.ble j 29) 11 2))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 4 (cond (Nat.ble j 32) 0 12)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 10 15) (cond (Nat.ble j 36) 10 9)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 12 (cond (Nat.ble j 39) 2 5)) (cond (Nat.ble j 41) 0 (cond (Nat.ble j 42) 9 2))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 2 (cond (Nat.ble j 45) 14 8)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 11 4) (cond (Nat.ble j 49) 2 15))))))
def m13Nat (b : Fin 13) (j : Fin 51) : Nat := (cond (Nat.ble b.val 5) (cond (Nat.ble b.val 2) (cond (Nat.ble b.val 0) (m13Nat_r0 j.val) (cond (Nat.ble b.val 1) (m13Nat_r1 j.val) (m13Nat_r2 j.val))) (cond (Nat.ble b.val 3) (m13Nat_r3 j.val) (cond (Nat.ble b.val 4) (m13Nat_r4 j.val) (m13Nat_r5 j.val)))) (cond (Nat.ble b.val 8) (cond (Nat.ble b.val 6) (m13Nat_r6 j.val) (cond (Nat.ble b.val 7) (m13Nat_r7 j.val) (m13Nat_r8 j.val))) (cond (Nat.ble b.val 10) (cond (Nat.ble b.val 9) (m13Nat_r9 j.val) (m13Nat_r10 j.val)) (cond (Nat.ble b.val 11) (m13Nat_r11 j.val) (m13Nat_r12 j.val)))))
@[inline] def M13 (b : Fin 13) (j : Fin 51) : F16 := mkF16 (m13Nat b j)

private def c51Nat_r0 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 15 (cond (Nat.ble j 1) 15 11)) (cond (Nat.ble j 3) 15 (cond (Nat.ble j 4) 13 12))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 3 (cond (Nat.ble j 7) 2 6)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 14 15) (cond (Nat.ble j 11) 13 13))))
private def c51Nat_r1 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 15 15)) (cond (Nat.ble j 3) 11 (cond (Nat.ble j 4) 15 13))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 12 (cond (Nat.ble j 7) 3 2)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 6 14) (cond (Nat.ble j 11) 15 13))))
private def c51Nat_r2 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 15)) (cond (Nat.ble j 3) 15 (cond (Nat.ble j 4) 11 15))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 13 (cond (Nat.ble j 7) 12 3)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 2 6) (cond (Nat.ble j 11) 14 15))))
private def c51Nat_r3 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 15 (cond (Nat.ble j 4) 15 11))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 15 (cond (Nat.ble j 7) 13 12)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 3 2) (cond (Nat.ble j 11) 6 14))))
private def c51Nat_r4 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 15 15))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 11 (cond (Nat.ble j 7) 15 13)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 12 3) (cond (Nat.ble j 11) 2 6))))
private def c51Nat_r5 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 15))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 15 (cond (Nat.ble j 7) 11 15)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 13 12) (cond (Nat.ble j 11) 3 2))))
private def c51Nat_r6 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 15 (cond (Nat.ble j 7) 15 11)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 15 13) (cond (Nat.ble j 11) 12 3))))
private def c51Nat_r7 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 15 15)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 11 15) (cond (Nat.ble j 11) 13 12))))
private def c51Nat_r8 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 15)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 15 11) (cond (Nat.ble j 11) 15 13))))
private def c51Nat_r9 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 15 15) (cond (Nat.ble j 11) 11 15))))
private def c51Nat_r10 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 0 15) (cond (Nat.ble j 11) 15 11))))
private def c51Nat_r11 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 0 0) (cond (Nat.ble j 11) 15 15))))
private def c51Nat_r12 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 10) (cond (Nat.ble j 9) 0 0) (cond (Nat.ble j 11) 0 15))))
def c51Nat (b : Fin 13) (j : Fin 13) : Nat := (cond (Nat.ble b.val 5) (cond (Nat.ble b.val 2) (cond (Nat.ble b.val 0) (c51Nat_r0 j.val) (cond (Nat.ble b.val 1) (c51Nat_r1 j.val) (c51Nat_r2 j.val))) (cond (Nat.ble b.val 3) (c51Nat_r3 j.val) (cond (Nat.ble b.val 4) (c51Nat_r4 j.val) (c51Nat_r5 j.val)))) (cond (Nat.ble b.val 8) (cond (Nat.ble b.val 6) (c51Nat_r6 j.val) (cond (Nat.ble b.val 7) (c51Nat_r7 j.val) (c51Nat_r8 j.val))) (cond (Nat.ble b.val 10) (cond (Nat.ble b.val 9) (c51Nat_r9 j.val) (c51Nat_r10 j.val)) (cond (Nat.ble b.val 11) (c51Nat_r11 j.val) (c51Nat_r12 j.val)))))
@[inline] def C51 (b k : Fin 13) : F16 := mkF16 (c51Nat b k)

def g51CoeffNat (i : Fin 39) : Nat := (cond (Nat.ble i.val 18) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 3) (cond (Nat.ble i.val 1) (cond (Nat.ble i.val 0) 8 8) (cond (Nat.ble i.val 2) 5 0)) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 4) 3 10) (cond (Nat.ble i.val 6) 1 (cond (Nat.ble i.val 7) 9 6)))) (cond (Nat.ble i.val 13) (cond (Nat.ble i.val 10) (cond (Nat.ble i.val 9) 2 0) (cond (Nat.ble i.val 11) 4 (cond (Nat.ble i.val 12) 3 10))) (cond (Nat.ble i.val 15) (cond (Nat.ble i.val 14) 15 0) (cond (Nat.ble i.val 16) 15 (cond (Nat.ble i.val 17) 7 3))))) (cond (Nat.ble i.val 28) (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 19) 6 0) (cond (Nat.ble i.val 21) 10 (cond (Nat.ble i.val 22) 15 1))) (cond (Nat.ble i.val 25) (cond (Nat.ble i.val 24) 15 4) (cond (Nat.ble i.val 26) 10 (cond (Nat.ble i.val 27) 3 14)))) (cond (Nat.ble i.val 33) (cond (Nat.ble i.val 30) (cond (Nat.ble i.val 29) 0 4) (cond (Nat.ble i.val 31) 3 (cond (Nat.ble i.val 32) 3 9))) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 34) 12 7) (cond (Nat.ble i.val 36) 6 (cond (Nat.ble i.val 37) 3 1))))))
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

def s51Nat (i : Fin 51) : Nat := (cond (Nat.ble i.val 24) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 1 (cond (Nat.ble i.val 1) 128 19)) (cond (Nat.ble i.val 3) 117 (cond (Nat.ble i.val 4) 24 156))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 181 (cond (Nat.ble i.val 7) 140 93)) (cond (Nat.ble i.val 9) 161 (cond (Nat.ble i.val 10) 94 60)))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 12) 107 (cond (Nat.ble i.val 13) 163 67)) (cond (Nat.ble i.val 15) 26 (cond (Nat.ble i.val 16) 129 147))) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 18) 102 (cond (Nat.ble i.val 19) 109 132)) (cond (Nat.ble i.val 22) (cond (Nat.ble i.val 21) 41 57) (cond (Nat.ble i.val 23) 209 252))))) (cond (Nat.ble i.val 37) (cond (Nat.ble i.val 30) (cond (Nat.ble i.val 27) (cond (Nat.ble i.val 25) 255 (cond (Nat.ble i.val 26) 98 87)) (cond (Nat.ble i.val 28) 200 (cond (Nat.ble i.val 29) 224 89))) (cond (Nat.ble i.val 33) (cond (Nat.ble i.val 31) 155 (cond (Nat.ble i.val 32) 18 245)) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 34) 11 233) (cond (Nat.ble i.val 36) 173 16)))) (cond (Nat.ble i.val 43) (cond (Nat.ble i.val 40) (cond (Nat.ble i.val 38) 232 (cond (Nat.ble i.val 39) 45 3)) (cond (Nat.ble i.val 41) 157 (cond (Nat.ble i.val 42) 53 159))) (cond (Nat.ble i.val 46) (cond (Nat.ble i.val 44) 40 (cond (Nat.ble i.val 45) 185 194)) (cond (Nat.ble i.val 48) (cond (Nat.ble i.val 47) 137 231) (cond (Nat.ble i.val 49) 254 226))))))
@[inline] def s51 (j : Fin 51) : F256 := mkF256 (s51Nat j)

def a51Nat (i : Fin 51) : Nat := (cond (Nat.ble i.val 24) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 1 (cond (Nat.ble i.val 1) 167 114)) (cond (Nat.ble i.val 3) 26 (cond (Nat.ble i.val 4) 160 32))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 89 (cond (Nat.ble i.val 7) 230 103)) (cond (Nat.ble i.val 9) 185 (cond (Nat.ble i.val 10) 116 239)))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 12) 145 (cond (Nat.ble i.val 13) 124 190)) (cond (Nat.ble i.val 15) 38 (cond (Nat.ble i.val 16) 172 215))) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 18) 59 (cond (Nat.ble i.val 19) 94 180)) (cond (Nat.ble i.val 22) (cond (Nat.ble i.val 21) 36 255) (cond (Nat.ble i.val 23) 51 15))))) (cond (Nat.ble i.val 37) (cond (Nat.ble i.val 30) (cond (Nat.ble i.val 27) (cond (Nat.ble i.val 25) 3 (cond (Nat.ble i.val 26) 244 150)) (cond (Nat.ble i.val 28) 46 (cond (Nat.ble i.val 29) 253 96))) (cond (Nat.ble i.val 33) (cond (Nat.ble i.val 31) 235 (cond (Nat.ble i.val 32) 55 169)) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 34) 214 156) (cond (Nat.ble i.val 36) 44 174)))) (cond (Nat.ble i.val 43) (cond (Nat.ble i.val 40) (cond (Nat.ble i.val 38) 132 (cond (Nat.ble i.val 39) 223 106)) (cond (Nat.ble i.val 41) 233 (cond (Nat.ble i.val 42) 100 77))) (cond (Nat.ble i.val 46) (cond (Nat.ble i.val 44) 226 (cond (Nat.ble i.val 45) 193 108)) (cond (Nat.ble i.val 48) (cond (Nat.ble i.val 47) 28 85) (cond (Nat.ble i.val 49) 17 5))))))
@[inline] def a51 (j : Fin 51) : F256 := mkF256 (a51Nat j)

private def a51PowNat_r0 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 1 1)) (cond (Nat.ble j 3) 1 (cond (Nat.ble j 4) 1 1))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 1 (cond (Nat.ble j 7) 1 1)) (cond (Nat.ble j 9) 1 (cond (Nat.ble j 10) 1 1)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 1 (cond (Nat.ble j 13) 1 1)) (cond (Nat.ble j 15) 1 (cond (Nat.ble j 16) 1 1))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 1 (cond (Nat.ble j 19) 1 1)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 1 1) (cond (Nat.ble j 23) 1 1))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 1 (cond (Nat.ble j 26) 1 1)) (cond (Nat.ble j 28) 1 (cond (Nat.ble j 29) 1 1))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 1 (cond (Nat.ble j 32) 1 1)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 1 1) (cond (Nat.ble j 36) 1 1)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 1 (cond (Nat.ble j 39) 1 1)) (cond (Nat.ble j 41) 1 (cond (Nat.ble j 42) 1 1))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 1 (cond (Nat.ble j 45) 1 1)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 1 1) (cond (Nat.ble j 49) 1 1))))))
private def a51PowNat_r1 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 167 114)) (cond (Nat.ble j 3) 26 (cond (Nat.ble j 4) 160 32))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 89 (cond (Nat.ble j 7) 230 103)) (cond (Nat.ble j 9) 185 (cond (Nat.ble j 10) 116 239)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 145 (cond (Nat.ble j 13) 124 190)) (cond (Nat.ble j 15) 38 (cond (Nat.ble j 16) 172 215))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 59 (cond (Nat.ble j 19) 94 180)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 36 255) (cond (Nat.ble j 23) 51 15))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 3 (cond (Nat.ble j 26) 244 150)) (cond (Nat.ble j 28) 46 (cond (Nat.ble j 29) 253 96))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 235 (cond (Nat.ble j 32) 55 169)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 214 156) (cond (Nat.ble j 36) 44 174)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 132 (cond (Nat.ble j 39) 223 106)) (cond (Nat.ble j 41) 233 (cond (Nat.ble j 42) 100 77))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 226 (cond (Nat.ble j 45) 193 108)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 28 85) (cond (Nat.ble j 49) 17 5))))))
private def a51PowNat_r2 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 114 160)) (cond (Nat.ble j 3) 89 (cond (Nat.ble j 4) 103 116))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 145 (cond (Nat.ble j 7) 190 172)) (cond (Nat.ble j 9) 59 (cond (Nat.ble j 10) 180 255)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 15 (cond (Nat.ble j 13) 244 46)) (cond (Nat.ble j 15) 96 (cond (Nat.ble j 16) 55 214))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 44 (cond (Nat.ble j 19) 132 106)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 100 226) (cond (Nat.ble j 23) 108 85))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 5 (cond (Nat.ble j 26) 167 26)) (cond (Nat.ble j 28) 32 (cond (Nat.ble j 29) 230 185))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 239 (cond (Nat.ble j 32) 124 38)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 215 94) (cond (Nat.ble j 36) 36 51)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 3 (cond (Nat.ble j 39) 150 253)) (cond (Nat.ble j 41) 235 (cond (Nat.ble j 42) 169 156))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 174 (cond (Nat.ble j 45) 223 233)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 77 193) (cond (Nat.ble j 49) 28 17))))))
private def a51PowNat_r3 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 26 89)) (cond (Nat.ble j 3) 185 (cond (Nat.ble j 4) 145 38))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 59 (cond (Nat.ble j 7) 36 15)) (cond (Nat.ble j 9) 150 (cond (Nat.ble j 10) 96 169)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 44 (cond (Nat.ble j 13) 223 100)) (cond (Nat.ble j 15) 193 (cond (Nat.ble j 16) 85 1))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 26 (cond (Nat.ble j 19) 89 185)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 145 38) (cond (Nat.ble j 23) 59 36))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 15 (cond (Nat.ble j 26) 150 96)) (cond (Nat.ble j 28) 169 (cond (Nat.ble j 29) 44 223))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 100 (cond (Nat.ble j 32) 193 85)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 1 26) (cond (Nat.ble j 36) 89 185)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 145 (cond (Nat.ble j 39) 38 59)) (cond (Nat.ble j 41) 36 (cond (Nat.ble j 42) 15 150))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 96 (cond (Nat.ble j 45) 169 44)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 223 100) (cond (Nat.ble j 49) 193 85))))))
private def a51PowNat_r4 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 160 103)) (cond (Nat.ble j 3) 145 (cond (Nat.ble j 4) 172 180))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 15 (cond (Nat.ble j 7) 46 55)) (cond (Nat.ble j 9) 44 (cond (Nat.ble j 10) 106 226)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 85 (cond (Nat.ble j 13) 167 32)) (cond (Nat.ble j 15) 185 (cond (Nat.ble j 16) 124 215))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 36 (cond (Nat.ble j 19) 3 253)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 169 174) (cond (Nat.ble j 23) 233 193))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 17 (cond (Nat.ble j 26) 114 89)) (cond (Nat.ble j 28) 116 (cond (Nat.ble j 29) 190 59))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 255 (cond (Nat.ble j 32) 244 96)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 214 132) (cond (Nat.ble j 36) 100 108)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 5 (cond (Nat.ble j 39) 26 230)) (cond (Nat.ble j 41) 239 (cond (Nat.ble j 42) 38 94))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 51 (cond (Nat.ble j 45) 150 235)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 156 223) (cond (Nat.ble j 49) 77 28))))))
private def a51PowNat_r5 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 32 116)) (cond (Nat.ble j 3) 38 (cond (Nat.ble j 4) 180 3))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 96 (cond (Nat.ble j 7) 156 106)) (cond (Nat.ble j 9) 193 (cond (Nat.ble j 10) 5 160)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 185 (cond (Nat.ble j 13) 190 94)) (cond (Nat.ble j 15) 15 (cond (Nat.ble j 16) 253 214))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 223 (cond (Nat.ble j 19) 226 17)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 26 103) (cond (Nat.ble j 23) 124 59))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 51 (cond (Nat.ble j 26) 46 169)) (cond (Nat.ble j 28) 132 (cond (Nat.ble j 29) 77 85))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 114 (cond (Nat.ble j 32) 230 145)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 215 255) (cond (Nat.ble j 36) 150 55)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 174 (cond (Nat.ble j 39) 100 28)) (cond (Nat.ble j 41) 167 (cond (Nat.ble j 42) 89 239))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 172 (cond (Nat.ble j 45) 36 244)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 235 44) (cond (Nat.ble j 49) 233 108))))))
private def a51PowNat_r6 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 89 145)) (cond (Nat.ble j 3) 59 (cond (Nat.ble j 4) 15 96))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 44 (cond (Nat.ble j 7) 100 85)) (cond (Nat.ble j 9) 26 (cond (Nat.ble j 10) 185 38)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 36 (cond (Nat.ble j 13) 150 169)) (cond (Nat.ble j 15) 223 (cond (Nat.ble j 16) 193 1))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 89 (cond (Nat.ble j 19) 145 59)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 15 96) (cond (Nat.ble j 23) 44 100))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 85 (cond (Nat.ble j 26) 26 185)) (cond (Nat.ble j 28) 38 (cond (Nat.ble j 29) 36 150))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 169 (cond (Nat.ble j 32) 223 193)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 1 89) (cond (Nat.ble j 36) 145 59)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 15 (cond (Nat.ble j 39) 96 44)) (cond (Nat.ble j 41) 100 (cond (Nat.ble j 42) 85 26))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 185 (cond (Nat.ble j 45) 38 36)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 150 169) (cond (Nat.ble j 49) 223 193))))))
private def a51PowNat_r7 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 230 190)) (cond (Nat.ble j 3) 36 (cond (Nat.ble j 4) 46 156))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 100 (cond (Nat.ble j 7) 17 32)) (cond (Nat.ble j 9) 145 (cond (Nat.ble j 10) 94 244)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 169 (cond (Nat.ble j 13) 106 28)) (cond (Nat.ble j 15) 26 (cond (Nat.ble j 16) 116 215))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 15 (cond (Nat.ble j 19) 235 132)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 193 167) (cond (Nat.ble j 23) 103 38))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 255 (cond (Nat.ble j 26) 253 44)) (cond (Nat.ble j 28) 77 (cond (Nat.ble j 29) 5 89))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 124 (cond (Nat.ble j 32) 180 150)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 214 233) (cond (Nat.ble j 36) 85 160)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 239 (cond (Nat.ble j 39) 59 3)) (cond (Nat.ble j 41) 55 (cond (Nat.ble j 42) 223 108))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 114 (cond (Nat.ble j 45) 185 172)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 51 96) (cond (Nat.ble j 49) 174 226))))))
private def a51PowNat_r8 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 103 172)) (cond (Nat.ble j 3) 15 (cond (Nat.ble j 4) 55 106))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 85 (cond (Nat.ble j 7) 32 124)) (cond (Nat.ble j 9) 36 (cond (Nat.ble j 10) 253 174)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 193 (cond (Nat.ble j 13) 114 116)) (cond (Nat.ble j 15) 59 (cond (Nat.ble j 16) 244 214))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 100 (cond (Nat.ble j 19) 5 230)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 38 51) (cond (Nat.ble j 23) 235 223))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 28 (cond (Nat.ble j 26) 160 145)) (cond (Nat.ble j 28) 180 (cond (Nat.ble j 29) 46 44))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 226 (cond (Nat.ble j 32) 167 185)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 215 3) (cond (Nat.ble j 36) 169 233)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 17 (cond (Nat.ble j 39) 89 190)) (cond (Nat.ble j 41) 255 (cond (Nat.ble j 42) 96 132))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 108 (cond (Nat.ble j 45) 26 239)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 94 150) (cond (Nat.ble j 49) 156 77))))))
private def a51PowNat_r9 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 185 59)) (cond (Nat.ble j 3) 150 (cond (Nat.ble j 4) 44 193))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 26 (cond (Nat.ble j 7) 145 36)) (cond (Nat.ble j 9) 96 (cond (Nat.ble j 10) 223 85)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 89 (cond (Nat.ble j 13) 38 15)) (cond (Nat.ble j 15) 169 (cond (Nat.ble j 16) 100 1))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 185 (cond (Nat.ble j 19) 59 150)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 44 193) (cond (Nat.ble j 23) 26 145))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 36 (cond (Nat.ble j 26) 96 223)) (cond (Nat.ble j 28) 85 (cond (Nat.ble j 29) 89 38))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 15 (cond (Nat.ble j 32) 169 100)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 1 185) (cond (Nat.ble j 36) 59 150)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 44 (cond (Nat.ble j 39) 193 26)) (cond (Nat.ble j 41) 145 (cond (Nat.ble j 42) 36 96))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 223 (cond (Nat.ble j 45) 85 89)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 38 15) (cond (Nat.ble j 49) 169 100))))))
private def a51PowNat_r10 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 116 180)) (cond (Nat.ble j 3) 96 (cond (Nat.ble j 4) 106 5))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 185 (cond (Nat.ble j 7) 94 253)) (cond (Nat.ble j 9) 223 (cond (Nat.ble j 10) 17 103)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 59 (cond (Nat.ble j 13) 46 132)) (cond (Nat.ble j 15) 85 (cond (Nat.ble j 16) 230 215))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 150 (cond (Nat.ble j 19) 174 28)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 89 172) (cond (Nat.ble j 23) 244 44))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 108 (cond (Nat.ble j 26) 32 38)) (cond (Nat.ble j 28) 3 (cond (Nat.ble j 29) 156 193))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 160 (cond (Nat.ble j 32) 190 15)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 214 226) (cond (Nat.ble j 36) 26 124)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 51 (cond (Nat.ble j 39) 169 77)) (cond (Nat.ble j 41) 114 (cond (Nat.ble j 42) 145 255))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 55 (cond (Nat.ble j 45) 100 167)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 239 36) (cond (Nat.ble j 49) 235 233))))))
private def a51PowNat_r11 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 239 255)) (cond (Nat.ble j 3) 169 (cond (Nat.ble j 4) 226 160))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 38 (cond (Nat.ble j 7) 244 174)) (cond (Nat.ble j 9) 85 (cond (Nat.ble j 10) 103 94)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 96 (cond (Nat.ble j 13) 233 167)) (cond (Nat.ble j 15) 145 (cond (Nat.ble j 16) 51 214))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 193 (cond (Nat.ble j 19) 32 172)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 150 132) (cond (Nat.ble j 23) 17 185))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 180 (cond (Nat.ble j 26) 235 100)) (cond (Nat.ble j 28) 114 (cond (Nat.ble j 29) 124 15))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 156 (cond (Nat.ble j 32) 108 89)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 215 46) (cond (Nat.ble j 36) 223 5)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 116 (cond (Nat.ble j 39) 36 55)) (cond (Nat.ble j 41) 77 (cond (Nat.ble j 42) 26 190))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 3 (cond (Nat.ble j 45) 44 28)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 230 59) (cond (Nat.ble j 49) 253 106))))))
private def a51PowNat_r12 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 145 15)) (cond (Nat.ble j 3) 44 (cond (Nat.ble j 4) 85 185))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 36 (cond (Nat.ble j 7) 169 193)) (cond (Nat.ble j 9) 89 (cond (Nat.ble j 10) 59 96)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 100 (cond (Nat.ble j 13) 26 38)) (cond (Nat.ble j 15) 150 (cond (Nat.ble j 16) 223 1))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 145 (cond (Nat.ble j 19) 15 44)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 85 185) (cond (Nat.ble j 23) 36 169))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 193 (cond (Nat.ble j 26) 89 59)) (cond (Nat.ble j 28) 96 (cond (Nat.ble j 29) 100 26))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 38 (cond (Nat.ble j 32) 150 223)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 1 145) (cond (Nat.ble j 36) 15 44)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 85 (cond (Nat.ble j 39) 185 36)) (cond (Nat.ble j 41) 169 (cond (Nat.ble j 42) 193 89))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 59 (cond (Nat.ble j 45) 96 100)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 26 38) (cond (Nat.ble j 49) 150 223))))))
private def a51PowNat_r13 (j : Nat) : Nat := (cond (Nat.ble j 24) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 124 244)) (cond (Nat.ble j 3) 223 (cond (Nat.ble j 4) 167 190))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 150 (cond (Nat.ble j 7) 106 114)) (cond (Nat.ble j 9) 38 (cond (Nat.ble j 10) 46 233)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 26 (cond (Nat.ble j 13) 172 253)) (cond (Nat.ble j 15) 100 (cond (Nat.ble j 16) 160 215))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 96 (cond (Nat.ble j 19) 77 32)) (cond (Nat.ble j 22) (cond (Nat.ble j 21) 59 235) (cond (Nat.ble j 23) 226 89))))) (cond (Nat.ble j 37) (cond (Nat.ble j 30) (cond (Nat.ble j 27) (cond (Nat.ble j 25) 94 (cond (Nat.ble j 26) 55 193)) (cond (Nat.ble j 28) 230 (cond (Nat.ble j 29) 180 169))) (cond (Nat.ble j 33) (cond (Nat.ble j 31) 108 (cond (Nat.ble j 32) 103 36)) (cond (Nat.ble j 35) (cond (Nat.ble j 34) 214 28) (cond (Nat.ble j 36) 185 255)))) (cond (Nat.ble j 43) (cond (Nat.ble j 40) (cond (Nat.ble j 38) 156 (cond (Nat.ble j 39) 85 116)) (cond (Nat.ble j 41) 51 (cond (Nat.ble j 42) 44 17))) (cond (Nat.ble j 46) (cond (Nat.ble j 44) 239 (cond (Nat.ble j 45) 15 174)) (cond (Nat.ble j 48) (cond (Nat.ble j 47) 5 145) (cond (Nat.ble j 49) 3 132))))))
def a51PowNat (b : Fin 14) (j : Fin 51) : Nat := (cond (Nat.ble b.val 6) (cond (Nat.ble b.val 2) (cond (Nat.ble b.val 0) (a51PowNat_r0 j.val) (cond (Nat.ble b.val 1) (a51PowNat_r1 j.val) (a51PowNat_r2 j.val))) (cond (Nat.ble b.val 4) (cond (Nat.ble b.val 3) (a51PowNat_r3 j.val) (a51PowNat_r4 j.val)) (cond (Nat.ble b.val 5) (a51PowNat_r5 j.val) (a51PowNat_r6 j.val)))) (cond (Nat.ble b.val 9) (cond (Nat.ble b.val 7) (a51PowNat_r7 j.val) (cond (Nat.ble b.val 8) (a51PowNat_r8 j.val) (a51PowNat_r9 j.val))) (cond (Nat.ble b.val 11) (cond (Nat.ble b.val 10) (a51PowNat_r10 j.val) (a51PowNat_r11 j.val)) (cond (Nat.ble b.val 12) (a51PowNat_r12 j.val) (a51PowNat_r13 j.val)))))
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

def egloo_97_73_8_x0 (i : Fin 48) : Nat := (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 90267288568676296890761949185 (cond (Nat.ble i.val 1) 10732748951484755517664985088 154812551749451671554499534848)) (cond (Nat.ble i.val 3) 43882136070784283593480617984 (cond (Nat.ble i.val 4) 44802916556496833904748572674 72492404484830631759322234880))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 88295876557256635472148172800 (cond (Nat.ble i.val 7) 20051920230498514762692698112 66135220898882367785247866884)) (cond (Nat.ble i.val 9) 106988632844671522388447510528 (cond (Nat.ble i.val 10) 97681151447601025083067863040 106154593477836981446405169152)))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 12) 74351220182344938459588960264 (cond (Nat.ble i.val 13) 63000645527230824968393723904 14051581772694689222836531200)) (cond (Nat.ble i.val 15) 79348002216410955667083374592 (cond (Nat.ble i.val 16) 139527179018551706294683058192 30668199097385397591129178112))) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 18) 66544224370743014998193283072 (cond (Nat.ble i.val 19) 79770895653838813449655701504 41058638807859081854602489888)) (cond (Nat.ble i.val 21) 84378623472347027699904372736 (cond (Nat.ble i.val 22) 66843529801270836294653960192 123577764683997348694695137280))))) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 29) (cond (Nat.ble i.val 26) (cond (Nat.ble i.val 24) 130663469116708110366604009536 (cond (Nat.ble i.val 25) 65755873373692787259129008128 75718881176411624438616645632)) (cond (Nat.ble i.val 27) 110930362694785464638828851200 (cond (Nat.ble i.val 28) 23948978924265983995323904128 39144926474767049167551905792))) (cond (Nat.ble i.val 32) (cond (Nat.ble i.val 30) 44761549106739530042544316416 (cond (Nat.ble i.val 31) 99057142761922979801351589888 57072976648964791575708295424)) (cond (Nat.ble i.val 33) 81953278584583748983279214592 (cond (Nat.ble i.val 34) 132626069712552913678854684672 119194012458519724839214780416)))) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 36) 13478583368407256682110214656 (cond (Nat.ble i.val 37) 32623328710446672851934334976 80248154571674281876226019328)) (cond (Nat.ble i.val 39) 53275971479202717690972950528 (cond (Nat.ble i.val 40) 129717149701239417360932217856 29430953776775107621476294656))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 42) 81570896955763632257952583680 (cond (Nat.ble i.val 43) 44214840035781637796790288384 124361806798602486038924924928)) (cond (Nat.ble i.val 45) 5366374475742377758832492544 (cond (Nat.ble i.val 46) 77406275874725835777249767424 21941068035392141796740308992))))))
def egloo_97_73_8_x1 (i : Fin 48) : Nat := (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 145637003155214073080244264960 (cond (Nat.ble i.val 1) 116970237444959855431232495616 122803600378330164045760196609)) (cond (Nat.ble i.val 3) 66716578955805264591376273409 (cond (Nat.ble i.val 4) 155807478292081679846405787648 108172474170213309036931198976))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 18011606805386198333577089026 (cond (Nat.ble i.val 7) 123030839953857749208013250562 30384046672977094044612743168)) (cond (Nat.ble i.val 9) 33616533818758336623606149120 (cond (Nat.ble i.val 10) 67779843075237825500473647108 152941439829932132928860622852)))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 12) 71481194442607701578490355712 (cond (Nat.ble i.val 13) 93159914075700252087256776704 97737023937634364181722529800)) (cond (Nat.ble i.val 15) 68505979319546347116657184776 (cond (Nat.ble i.val 16) 55741398934057601835155251200 145695998061377972017867878400))) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 18) 49535728830598662594909294608 (cond (Nat.ble i.val 19) 85981500574806090995589406736 140931663360253394017065140224)) (cond (Nat.ble i.val 21) 106683536319393982555508781056 (cond (Nat.ble i.val 22) 8437801404280274119307886624 25785504481985594916128509984))))) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 29) (cond (Nat.ble i.val 26) (cond (Nat.ble i.val 24) 10172860694086017376331788288 (cond (Nat.ble i.val 25) 124652656590367006439340462080 6241382275950027061440741440)) (cond (Nat.ble i.val 27) 104793888586687655965015752768 (cond (Nat.ble i.val 28) 73921045073448567742818263040 143818383549745019307118391296))) (cond (Nat.ble i.val 32) (cond (Nat.ble i.val 30) 114833336945993384526222499968 (cond (Nat.ble i.val 31) 68632849667318673430751285376 50842128186123469433649029120)) (cond (Nat.ble i.val 33) 14133926137993045847397797888 (cond (Nat.ble i.val 34) 15326123047701369947187548416 85688805132759505387965079808)))) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 36) 112075683656907542367314690048 (cond (Nat.ble i.val 37) 133522751539874550490396540928 73890161577889925097934512640)) (cond (Nat.ble i.val 39) 91847604129319084264998760960 (cond (Nat.ble i.val 40) 106628974786403562904916717568 121720043311296057985537101824))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 42) 114788246060795762990872495104 (cond (Nat.ble i.val 43) 50971182410720457288876176384 72818501577607036540122132480)) (cond (Nat.ble i.val 45) 58485118722479927715616247808 (cond (Nat.ble i.val 46) 140629962703429419616424048640 112586451992166969889232087040))))))
def egloo_97_73_8_z0 (i : Fin 48) : Nat := (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 107505432173118326410227130368 (cond (Nat.ble i.val 1) 37434619940699378862684344321 27961070023101459780569829377)) (cond (Nat.ble i.val 3) 133196018911911001763673370625 (cond (Nat.ble i.val 4) 136089250115986002104225198080 91450975032910890429840736258))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 142752638285421499612998041602 (cond (Nat.ble i.val 7) 64390514637869590813336834050 95684200928100840115786248192)) (cond (Nat.ble i.val 9) 148743628038432070687291535364 (cond (Nat.ble i.val 10) 57311792653542438788699271172 119674892900178685358495244292)))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 12) 150589819781952541714824859648 (cond (Nat.ble i.val 13) 86241263725795091574810947592 147694393873658407528451874824)) (cond (Nat.ble i.val 15) 153619121239736121758777053192 (cond (Nat.ble i.val 16) 135511840574181278629491552256 36841905881629121107663056912))) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 18) 6212418388280019047098560528 (cond (Nat.ble i.val 19) 60377218638360090405072408592 22305668425704625501861859328)) (cond (Nat.ble i.val 21) 63357657992666823060464132128 (cond (Nat.ble i.val 22) 147349193806777084646674235424 82912710945307180971757428768))))) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 29) (cond (Nat.ble i.val 26) (cond (Nat.ble i.val 24) 101106966863317839527918321664 (cond (Nat.ble i.val 25) 69484148952279238335569223744 16388250653887662541469347904)) (cond (Nat.ble i.val 27) 59533834542670337111538405440 (cond (Nat.ble i.val 28) 133320546252306690321813975040 149686825588291621869307412608))) (cond (Nat.ble i.val 32) (cond (Nat.ble i.val 30) 128071064801996045901487210624 (cond (Nat.ble i.val 31) 83386888174997513041243299968 90801693448026343976446259200)) (cond (Nat.ble i.val 33) 127832790868031645800775618816 (cond (Nat.ble i.val 34) 46348891901820968839964750080 96959860264060971522426269952)))) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 36) 140513508848702884215327657984 (cond (Nat.ble i.val 37) 152744405194884532708095095296 120353814184480484398101406208)) (cond (Nat.ble i.val 39) 41985846223354460327637430784 (cond (Nat.ble i.val 40) 145560425846982540321351380992 36353918950085442072295019520))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 42) 13133728305442666291555365888 (cond (Nat.ble i.val 43) 93462255641559264998002353152 53752716086559163205113565184)) (cond (Nat.ble i.val 45) 97945472484614027024886122496 (cond (Nat.ble i.val 46) 93208697525815067483828865024 145826171970219838475380635648))))))
def egloo_97_73_8_z1 (i : Fin 48) : Nat := (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 10732748951484755517664985088 (cond (Nat.ble i.val 1) 154812551749451671554499534848 43882136070784283593480617984)) (cond (Nat.ble i.val 3) 79545742268540705516761919489 (cond (Nat.ble i.val 4) 72492404484830631759322234880 88295876557256635472148172800))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 20051920230498514762692698112 (cond (Nat.ble i.val 7) 38057387913049321045601284098 106988632844671522388447510528)) (cond (Nat.ble i.val 9) 97681151447601025083067863040 (cond (Nat.ble i.val 10) 106154593477836981446405169152 122559886732769212626884902916)))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 12) 63000645527230824968393723904 (cond (Nat.ble i.val 13) 14051581772694689222836531200 79348002216410955667083374592)) (cond (Nat.ble i.val 15) 18468810936008643188642394120 (cond (Nat.ble i.val 16) 30668199097385397591129178112 66544224370743014998193283072))) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 18) 79770895653838813449655701504 (cond (Nat.ble i.val 19) 129304357151271780922695450640 84378623472347027699904372736)) (cond (Nat.ble i.val 21) 66843529801270836294653960192 (cond (Nat.ble i.val 22) 123577764683997348694695137280 125049721274771370351537016864))))) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 29) (cond (Nat.ble i.val 26) (cond (Nat.ble i.val 24) 65755873373692787259129008128 (cond (Nat.ble i.val 25) 75718881176411624438616645632 110930362694785464638828851200)) (cond (Nat.ble i.val 27) 114593710545115126519472402496 (cond (Nat.ble i.val 28) 39144926474767049167551905792 44761549106739530042544316416))) (cond (Nat.ble i.val 32) (cond (Nat.ble i.val 30) 99057142761922979801351589888 (cond (Nat.ble i.val 31) 15814927038588266597516882048 81953278584583748983279214592)) (cond (Nat.ble i.val 33) 132626069712552913678854684672 (cond (Nat.ble i.val 34) 119194012458519724839214780416 133900024658596487301865111808)))) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 36) 32623328710446672851934334976 (cond (Nat.ble i.val 37) 80248154571674281876226019328 53275971479202717690972950528)) (cond (Nat.ble i.val 39) 20702078377277088980317647360 (cond (Nat.ble i.val 40) 29430953776775107621476294656 81570896955763632257952583680))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 42) 44214840035781637796790288384 (cond (Nat.ble i.val 43) 157289957297571137577550595072 5366374475742377758832492544)) (cond (Nat.ble i.val 45) 77406275874725835777249767424 (cond (Nat.ble i.val 46) 21941068035392141796740308992 119001033648534690351924910080))))))
def egloo_97_73_8 : Q4StabCode 97 48 :=
  mkBitSlicedCode 97 48 egloo_97_73_8_x0 egloo_97_73_8_x1 egloo_97_73_8_z0 egloo_97_73_8_z1
def egloo_97_73_8_pivCols (k : Fin 48) : Fin 97 × Fin 4 := (cond (Nat.ble k.val 23) (cond (Nat.ble k.val 11) (cond (Nat.ble k.val 5) (cond (Nat.ble k.val 2) (cond (Nat.ble k.val 0) (⟨0, by decide⟩, ⟨0, by decide⟩) (cond (Nat.ble k.val 1) (⟨0, by decide⟩, ⟨1, by decide⟩) (⟨0, by decide⟩, ⟨2, by decide⟩))) (cond (Nat.ble k.val 3) (⟨0, by decide⟩, ⟨3, by decide⟩) (cond (Nat.ble k.val 4) (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨1, by decide⟩, ⟨1, by decide⟩)))) (cond (Nat.ble k.val 8) (cond (Nat.ble k.val 6) (⟨1, by decide⟩, ⟨2, by decide⟩) (cond (Nat.ble k.val 7) (⟨1, by decide⟩, ⟨3, by decide⟩) (⟨2, by decide⟩, ⟨0, by decide⟩))) (cond (Nat.ble k.val 9) (⟨2, by decide⟩, ⟨1, by decide⟩) (cond (Nat.ble k.val 10) (⟨2, by decide⟩, ⟨2, by decide⟩) (⟨2, by decide⟩, ⟨3, by decide⟩))))) (cond (Nat.ble k.val 17) (cond (Nat.ble k.val 14) (cond (Nat.ble k.val 12) (⟨3, by decide⟩, ⟨0, by decide⟩) (cond (Nat.ble k.val 13) (⟨3, by decide⟩, ⟨1, by decide⟩) (⟨3, by decide⟩, ⟨2, by decide⟩))) (cond (Nat.ble k.val 15) (⟨3, by decide⟩, ⟨3, by decide⟩) (cond (Nat.ble k.val 16) (⟨4, by decide⟩, ⟨0, by decide⟩) (⟨4, by decide⟩, ⟨1, by decide⟩)))) (cond (Nat.ble k.val 20) (cond (Nat.ble k.val 18) (⟨4, by decide⟩, ⟨2, by decide⟩) (cond (Nat.ble k.val 19) (⟨4, by decide⟩, ⟨3, by decide⟩) (⟨5, by decide⟩, ⟨0, by decide⟩))) (cond (Nat.ble k.val 21) (⟨5, by decide⟩, ⟨1, by decide⟩) (cond (Nat.ble k.val 22) (⟨5, by decide⟩, ⟨2, by decide⟩) (⟨5, by decide⟩, ⟨3, by decide⟩)))))) (cond (Nat.ble k.val 35) (cond (Nat.ble k.val 29) (cond (Nat.ble k.val 26) (cond (Nat.ble k.val 24) (⟨6, by decide⟩, ⟨0, by decide⟩) (cond (Nat.ble k.val 25) (⟨6, by decide⟩, ⟨1, by decide⟩) (⟨6, by decide⟩, ⟨2, by decide⟩))) (cond (Nat.ble k.val 27) (⟨6, by decide⟩, ⟨3, by decide⟩) (cond (Nat.ble k.val 28) (⟨7, by decide⟩, ⟨0, by decide⟩) (⟨7, by decide⟩, ⟨1, by decide⟩)))) (cond (Nat.ble k.val 32) (cond (Nat.ble k.val 30) (⟨7, by decide⟩, ⟨2, by decide⟩) (cond (Nat.ble k.val 31) (⟨7, by decide⟩, ⟨3, by decide⟩) (⟨8, by decide⟩, ⟨0, by decide⟩))) (cond (Nat.ble k.val 33) (⟨8, by decide⟩, ⟨1, by decide⟩) (cond (Nat.ble k.val 34) (⟨8, by decide⟩, ⟨2, by decide⟩) (⟨8, by decide⟩, ⟨3, by decide⟩))))) (cond (Nat.ble k.val 41) (cond (Nat.ble k.val 38) (cond (Nat.ble k.val 36) (⟨9, by decide⟩, ⟨0, by decide⟩) (cond (Nat.ble k.val 37) (⟨9, by decide⟩, ⟨1, by decide⟩) (⟨9, by decide⟩, ⟨2, by decide⟩))) (cond (Nat.ble k.val 39) (⟨9, by decide⟩, ⟨3, by decide⟩) (cond (Nat.ble k.val 40) (⟨10, by decide⟩, ⟨0, by decide⟩) (⟨10, by decide⟩, ⟨1, by decide⟩)))) (cond (Nat.ble k.val 44) (cond (Nat.ble k.val 42) (⟨10, by decide⟩, ⟨2, by decide⟩) (cond (Nat.ble k.val 43) (⟨10, by decide⟩, ⟨3, by decide⟩) (⟨11, by decide⟩, ⟨0, by decide⟩))) (cond (Nat.ble k.val 45) (⟨11, by decide⟩, ⟨1, by decide⟩) (cond (Nat.ble k.val 46) (⟨11, by decide⟩, ⟨2, by decide⟩) (⟨11, by decide⟩, ⟨3, by decide⟩)))))))
def egloo_97_73_8_hRowMask (i : Fin 48) : Nat := (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 1 (cond (Nat.ble i.val 1) 4 6)) (cond (Nat.ble i.val 3) 14 (cond (Nat.ble i.val 4) 16 64))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 96 (cond (Nat.ble i.val 7) 224 256)) (cond (Nat.ble i.val 9) 1024 (cond (Nat.ble i.val 10) 1536 3584)))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 12) 4096 (cond (Nat.ble i.val 13) 16384 24576)) (cond (Nat.ble i.val 15) 57344 (cond (Nat.ble i.val 16) 65536 262144))) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 18) 393216 (cond (Nat.ble i.val 19) 917504 1048576)) (cond (Nat.ble i.val 21) 4194304 (cond (Nat.ble i.val 22) 6291456 14680064))))) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 29) (cond (Nat.ble i.val 26) (cond (Nat.ble i.val 24) 16777216 (cond (Nat.ble i.val 25) 67108864 100663296)) (cond (Nat.ble i.val 27) 234881024 (cond (Nat.ble i.val 28) 268435456 1073741824))) (cond (Nat.ble i.val 32) (cond (Nat.ble i.val 30) 1610612736 (cond (Nat.ble i.val 31) 3758096384 4294967296)) (cond (Nat.ble i.val 33) 17179869184 (cond (Nat.ble i.val 34) 25769803776 60129542144)))) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 36) 68719476736 (cond (Nat.ble i.val 37) 274877906944 412316860416)) (cond (Nat.ble i.val 39) 962072674304 (cond (Nat.ble i.val 40) 1099511627776 4398046511104))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 42) 6597069766656 (cond (Nat.ble i.val 43) 15393162788864 17592186044416)) (cond (Nat.ble i.val 45) 70368744177664 (cond (Nat.ble i.val 46) 105553116266496 246290604621824))))))
def egloo_97_73_8_invColMask (i : Fin 48) : Nat := (cond (Nat.ble i.val 23) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 5) (cond (Nat.ble i.val 2) (cond (Nat.ble i.val 0) 1 (cond (Nat.ble i.val 1) 6 10)) (cond (Nat.ble i.val 3) 8 (cond (Nat.ble i.val 4) 16 96))) (cond (Nat.ble i.val 8) (cond (Nat.ble i.val 6) 160 (cond (Nat.ble i.val 7) 128 256)) (cond (Nat.ble i.val 9) 1536 (cond (Nat.ble i.val 10) 2560 2048)))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 12) 4096 (cond (Nat.ble i.val 13) 24576 40960)) (cond (Nat.ble i.val 15) 32768 (cond (Nat.ble i.val 16) 65536 393216))) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 18) 655360 (cond (Nat.ble i.val 19) 524288 1048576)) (cond (Nat.ble i.val 21) 6291456 (cond (Nat.ble i.val 22) 10485760 8388608))))) (cond (Nat.ble i.val 35) (cond (Nat.ble i.val 29) (cond (Nat.ble i.val 26) (cond (Nat.ble i.val 24) 16777216 (cond (Nat.ble i.val 25) 100663296 167772160)) (cond (Nat.ble i.val 27) 134217728 (cond (Nat.ble i.val 28) 268435456 1610612736))) (cond (Nat.ble i.val 32) (cond (Nat.ble i.val 30) 2684354560 (cond (Nat.ble i.val 31) 2147483648 4294967296)) (cond (Nat.ble i.val 33) 25769803776 (cond (Nat.ble i.val 34) 42949672960 34359738368)))) (cond (Nat.ble i.val 41) (cond (Nat.ble i.val 38) (cond (Nat.ble i.val 36) 68719476736 (cond (Nat.ble i.val 37) 412316860416 687194767360)) (cond (Nat.ble i.val 39) 549755813888 (cond (Nat.ble i.val 40) 1099511627776 6597069766656))) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 42) 10995116277760 (cond (Nat.ble i.val 43) 8796093022208 17592186044416)) (cond (Nat.ble i.val 45) 105553116266496 (cond (Nat.ble i.val 46) 175921860444160 140737488355328))))))

theorem egloo_97_73_8_commuting : egloo_97_73_8.commuting :=
  commuting_of_fastCommCheck128 (by decide) egloo_97_73_8_x0 egloo_97_73_8_x1 egloo_97_73_8_z0 egloo_97_73_8_z1 (by decide)

theorem egloo_97_73_8_fullRank : egloo_97_73_8.fullRank :=
  fullRank_of_fastRankCheck (by decide) egloo_97_73_8 egloo_97_73_8_pivCols egloo_97_73_8_hRowMask egloo_97_73_8_invColMask (by decide)

/-- Quotient ring `R12 = F_16[t]/(Q(t))` represented as `Fin 12 -> F16`. -/
abbrev R12 := Fin 12 → F16

@[inline] def q97Coeff (i : Fin 12) : F16 := match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨13, by decide⟩ | 2 => ⟨13, by decide⟩ | 3 => ⟨13, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨8, by decide⟩ | 6 => ⟨3, by decide⟩ | 7 => ⟨8, by decide⟩ | 8 => ⟨2, by decide⟩ | 9 => ⟨13, by decide⟩ | 10 => ⟨13, by decide⟩ | _ => ⟨13, by decide⟩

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

theorem foldl_r12Add_init {α : Type} (l : List α) (f : α → R12) (init : R12) :
    l.foldl (fun acc x => r12Add acc (f x)) init = r12Add init (l.foldl (fun acc x => r12Add acc (f x)) r12Zero) := by
  induction l generalizing init with
  | nil => exact (r12Add_zero init).symm
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (r12Add init (f a)), ih (r12Add r12Zero (f a)), r12Zero_add, r12Add_assoc]

theorem foldl_r12Add_congr {α : Type} (l : List α) (f g : α → R12) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => r12Add acc (f x)) r12Zero = l.foldl (fun acc x => r12Add acc (g x)) r12Zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.Mem.head _)]
    rw [foldl_r12Add_init t f, foldl_r12Add_init t g, ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem foldl_r12Add_add {α : Type} (l : List α) (f g : α → R12) :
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

theorem foldl_r12Add_scale {α : Type} (l : List α) (c : F16) (f : α → R12) :
    r12Scale c (l.foldl (fun acc x => r12Add acc (f x)) r12Zero) =
      l.foldl (fun acc x => r12Add acc (r12Scale c (f x))) r12Zero := by
  induction l with
  | nil => exact r12Scale_r12Zero c
  | cons a t ih =>
    simp only [List.foldl_cons, r12Zero_add]
    rw [foldl_r12Add_init t f, foldl_r12Add_init t (fun x => r12Scale c (f x)), r12Scale_add, ih]

theorem foldl_r12Add_shiftPow {α : Type} (l : List α) (k : Nat) (f : α → R12) :
    r12ShiftPow k (l.foldl (fun acc x => r12Add acc (f x)) r12Zero) =
      l.foldl (fun acc x => r12Add acc (r12ShiftPow k (f x))) r12Zero := by
  induction l with
  | nil => exact r12ShiftPow_zero k
  | cons a t ih =>
    simp only [List.foldl_cons, r12Zero_add]
    rw [foldl_r12Add_init t f, foldl_r12Add_init t (fun x => r12ShiftPow k (f x)), r12ShiftPow_add, ih]

theorem foldl_r12Add_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → R12) :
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

theorem foldl_r12Add_zero {α : Type} (l : List α) (f : α → R12) (h : ∀ x ∈ l, f x = r12Zero) :
    l.foldl (fun acc x => r12Add acc (f x)) r12Zero = r12Zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons, h a (List.Mem.head _), r12Add_zero]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

theorem foldl_r12Add_single {α : Type} [DecidableEq α] (l : List α) (f : α → R12) (a0 : α)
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
theorem r12_unit_mul_ne_zero {u v x : R12} (hinv : r12Mul v u = r12One) (hx : x ≠ r12Zero) :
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

theorem polyEvalR12_sum {N : Nat} (α : Fin N → R12) (c : Fin N → R12) (lo : Nat) :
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

def alpha97Vec (j : Fin 97) : Vec12 := (cond (Nat.ble j.val 47) (cond (Nat.ble j.val 23) (cond (Nat.ble j.val 11) (cond (Nat.ble j.val 5) (cond (Nat.ble j.val 2) (cond (Nat.ble j.val 0) ⟨mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 1) ⟨mkF16 11, mkF16 12, mkF16 7, mkF16 10, mkF16 9, mkF16 0, mkF16 8, mkF16 5, mkF16 12, mkF16 4, mkF16 4, mkF16 14⟩ ⟨mkF16 12, mkF16 7, mkF16 8, mkF16 10, mkF16 15, mkF16 7, mkF16 2, mkF16 12, mkF16 14, mkF16 0, mkF16 10, mkF16 12⟩)) (cond (Nat.ble j.val 3) ⟨mkF16 0, mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 4) ⟨mkF16 14, mkF16 1, mkF16 6, mkF16 13, mkF16 5, mkF16 0, mkF16 1, mkF16 1, mkF16 10, mkF16 6, mkF16 14, mkF16 14⟩ ⟨mkF16 12, mkF16 15, mkF16 4, mkF16 11, mkF16 1, mkF16 5, mkF16 0, mkF16 8, mkF16 7, mkF16 13, mkF16 3, mkF16 9⟩))) (cond (Nat.ble j.val 8) (cond (Nat.ble j.val 6) ⟨mkF16 0, mkF16 0, mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 7) ⟨mkF16 14, mkF16 4, mkF16 11, mkF16 12, mkF16 2, mkF16 12, mkF16 1, mkF16 8, mkF16 14, mkF16 0, mkF16 12, mkF16 4⟩ ⟨mkF16 9, mkF16 3, mkF16 0, mkF16 11, mkF16 10, mkF16 5, mkF16 13, mkF16 4, mkF16 9, mkF16 8, mkF16 2, mkF16 12⟩)) (cond (Nat.ble j.val 9) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 10) ⟨mkF16 4, mkF16 15, mkF16 5, mkF16 10, mkF16 4, mkF16 4, mkF16 0, mkF16 7, mkF16 0, mkF16 15, mkF16 1, mkF16 13⟩ ⟨mkF16 12, mkF16 10, mkF16 0, mkF16 3, mkF16 0, mkF16 0, mkF16 2, mkF16 7, mkF16 15, mkF16 10, mkF16 11, mkF16 1⟩)))) (cond (Nat.ble j.val 17) (cond (Nat.ble j.val 14) (cond (Nat.ble j.val 12) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 13) ⟨mkF16 13, mkF16 10, mkF16 1, mkF16 11, mkF16 3, mkF16 6, mkF16 0, mkF16 2, mkF16 14, mkF16 14, mkF16 1, mkF16 15⟩ ⟨mkF16 1, mkF16 1, mkF16 7, mkF16 13, mkF16 1, mkF16 8, mkF16 3, mkF16 10, mkF16 5, mkF16 2, mkF16 7, mkF16 6⟩)) (cond (Nat.ble j.val 15) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 16) ⟨mkF16 15, mkF16 10, mkF16 13, mkF16 6, mkF16 6, mkF16 2, mkF16 4, mkF16 1, mkF16 15, mkF16 9, mkF16 9, mkF16 6⟩ ⟨mkF16 6, mkF16 9, mkF16 9, mkF16 15, mkF16 1, mkF16 4, mkF16 2, mkF16 6, mkF16 6, mkF16 13, mkF16 10, mkF16 15⟩))) (cond (Nat.ble j.val 20) (cond (Nat.ble j.val 18) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 19) ⟨mkF16 6, mkF16 7, mkF16 2, mkF16 5, mkF16 10, mkF16 3, mkF16 8, mkF16 1, mkF16 13, mkF16 7, mkF16 1, mkF16 1⟩ ⟨mkF16 15, mkF16 1, mkF16 14, mkF16 14, mkF16 2, mkF16 0, mkF16 6, mkF16 3, mkF16 11, mkF16 1, mkF16 10, mkF16 13⟩)) (cond (Nat.ble j.val 21) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 1, mkF16 0, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 22) ⟨mkF16 1, mkF16 11, mkF16 10, mkF16 15, mkF16 7, mkF16 2, mkF16 0, mkF16 0, mkF16 3, mkF16 0, mkF16 10, mkF16 12⟩ ⟨mkF16 13, mkF16 1, mkF16 15, mkF16 0, mkF16 7, mkF16 0, mkF16 4, mkF16 4, mkF16 10, mkF16 5, mkF16 15, mkF16 4⟩))))) (cond (Nat.ble j.val 35) (cond (Nat.ble j.val 29) (cond (Nat.ble j.val 26) (cond (Nat.ble j.val 24) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 1, mkF16 0, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 25) ⟨mkF16 12, mkF16 2, mkF16 8, mkF16 9, mkF16 4, mkF16 13, mkF16 5, mkF16 10, mkF16 11, mkF16 0, mkF16 3, mkF16 9⟩ ⟨mkF16 4, mkF16 12, mkF16 0, mkF16 14, mkF16 8, mkF16 1, mkF16 12, mkF16 2, mkF16 12, mkF16 11, mkF16 4, mkF16 14⟩)) (cond (Nat.ble j.val 27) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 1, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 28) ⟨mkF16 9, mkF16 3, mkF16 13, mkF16 7, mkF16 8, mkF16 0, mkF16 5, mkF16 1, mkF16 11, mkF16 4, mkF16 15, mkF16 12⟩ ⟨mkF16 14, mkF16 14, mkF16 6, mkF16 10, mkF16 1, mkF16 1, mkF16 0, mkF16 5, mkF16 13, mkF16 6, mkF16 1, mkF16 14⟩))) (cond (Nat.ble j.val 32) (cond (Nat.ble j.val 30) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 1, mkF16 0⟩ (cond (Nat.ble j.val 31) ⟨mkF16 12, mkF16 10, mkF16 0, mkF16 14, mkF16 12, mkF16 2, mkF16 7, mkF16 15, mkF16 10, mkF16 8, mkF16 7, mkF16 12⟩ ⟨mkF16 14, mkF16 4, mkF16 4, mkF16 12, mkF16 5, mkF16 8, mkF16 0, mkF16 9, mkF16 10, mkF16 7, mkF16 12, mkF16 11⟩)) (cond (Nat.ble j.val 33) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 0, mkF16 1⟩ (cond (Nat.ble j.val 34) ⟨mkF16 12, mkF16 15, mkF16 9, mkF16 3, mkF16 5, mkF16 6, mkF16 5, mkF16 13, mkF16 4, mkF16 9, mkF16 11, mkF16 4⟩ ⟨mkF16 11, mkF16 8, mkF16 2, mkF16 2, mkF16 9, mkF16 2, mkF16 6, mkF16 7, mkF16 12, mkF16 12, mkF16 1, mkF16 10⟩)))) (cond (Nat.ble j.val 41) (cond (Nat.ble j.val 38) (cond (Nat.ble j.val 36) ⟨mkF16 1, mkF16 13, mkF16 13, mkF16 13, mkF16 2, mkF16 8, mkF16 3, mkF16 8, mkF16 2, mkF16 13, mkF16 13, mkF16 13⟩ (cond (Nat.ble j.val 37) ⟨mkF16 4, mkF16 13, mkF16 14, mkF16 8, mkF16 11, mkF16 3, mkF16 10, mkF16 3, mkF16 5, mkF16 5, mkF16 8, mkF16 10⟩ ⟨mkF16 10, mkF16 0, mkF16 3, mkF16 9, mkF16 5, mkF16 6, mkF16 15, mkF16 9, mkF16 0, mkF16 7, mkF16 7, mkF16 10⟩)) (cond (Nat.ble j.val 39) ⟨mkF16 13, mkF16 15, mkF16 3, mkF16 3, mkF16 4, mkF16 0, mkF16 12, mkF16 1, mkF16 1, mkF16 12, mkF16 3, mkF16 3⟩ (cond (Nat.ble j.val 40) ⟨mkF16 10, mkF16 15, mkF16 6, mkF16 5, mkF16 15, mkF16 4, mkF16 14, mkF16 5, mkF16 4, mkF16 14, mkF16 14, mkF16 3⟩ ⟨mkF16 10, mkF16 1, mkF16 11, mkF16 8, mkF16 14, mkF16 10, mkF16 11, mkF16 0, mkF16 14, mkF16 11, mkF16 12, mkF16 12⟩))) (cond (Nat.ble j.val 44) (cond (Nat.ble j.val 42) ⟨mkF16 3, mkF16 9, mkF16 11, mkF16 7, mkF16 5, mkF16 15, mkF16 5, mkF16 7, mkF16 7, mkF16 5, mkF16 8, mkF16 7⟩ (cond (Nat.ble j.val 43) ⟨mkF16 3, mkF16 14, mkF16 11, mkF16 2, mkF16 3, mkF16 4, mkF16 1, mkF16 5, mkF16 3, mkF16 0, mkF16 10, mkF16 10⟩ ⟨mkF16 12, mkF16 9, mkF16 2, mkF16 8, mkF16 3, mkF16 4, mkF16 13, mkF16 1, mkF16 11, mkF16 13, mkF16 8, mkF16 15⟩)) (cond (Nat.ble j.val 45) ⟨mkF16 7, mkF16 6, mkF16 12, mkF16 14, mkF16 9, mkF16 8, mkF16 6, mkF16 8, mkF16 9, mkF16 2, mkF16 0, mkF16 13⟩ (cond (Nat.ble j.val 46) ⟨mkF16 10, mkF16 8, mkF16 5, mkF16 0, mkF16 5, mkF16 12, mkF16 9, mkF16 14, mkF16 2, mkF16 8, mkF16 11, mkF16 1⟩ ⟨mkF16 15, mkF16 11, mkF16 14, mkF16 5, mkF16 5, mkF16 2, mkF16 6, mkF16 12, mkF16 12, mkF16 12, mkF16 10, mkF16 15⟩)))))) (cond (Nat.ble j.val 71) (cond (Nat.ble j.val 59) (cond (Nat.ble j.val 53) (cond (Nat.ble j.val 50) (cond (Nat.ble j.val 48) ⟨mkF16 13, mkF16 9, mkF16 8, mkF16 2, mkF16 7, mkF16 11, mkF16 12, mkF16 4, mkF16 1, mkF16 7, mkF16 12, mkF16 14⟩ (cond (Nat.ble j.val 49) ⟨mkF16 1, mkF16 7, mkF16 5, mkF16 8, mkF16 2, mkF16 13, mkF16 15, mkF16 1, mkF16 12, mkF16 15, mkF16 5, mkF16 6⟩ ⟨mkF16 15, mkF16 8, mkF16 12, mkF16 9, mkF16 8, mkF16 4, mkF16 0, mkF16 7, mkF16 1, mkF16 11, mkF16 11, mkF16 13⟩)) (cond (Nat.ble j.val 51) ⟨mkF16 14, mkF16 7, mkF16 3, mkF16 2, mkF16 13, mkF16 14, mkF16 10, mkF16 5, mkF16 11, mkF16 11, mkF16 13, mkF16 6⟩ (cond (Nat.ble j.val 52) ⟨mkF16 6, mkF16 9, mkF16 15, mkF16 13, mkF16 4, mkF16 7, mkF16 7, mkF16 10, mkF16 13, mkF16 4, mkF16 7, mkF16 13⟩ ⟨mkF16 13, mkF16 1, mkF16 6, mkF16 2, mkF16 0, mkF16 10, mkF16 0, mkF16 2, mkF16 14, mkF16 15, mkF16 5, mkF16 5⟩))) (cond (Nat.ble j.val 56) (cond (Nat.ble j.val 54) ⟨mkF16 6, mkF16 6, mkF16 15, mkF16 11, mkF16 14, mkF16 8, mkF16 4, mkF16 15, mkF16 9, mkF16 3, mkF16 3, mkF16 5⟩ (cond (Nat.ble j.val 55) ⟨mkF16 13, mkF16 8, mkF16 7, mkF16 1, mkF16 4, mkF16 6, mkF16 3, mkF16 5, mkF16 3, mkF16 3, mkF16 10, mkF16 9⟩ ⟨mkF16 5, mkF16 1, mkF16 13, mkF16 10, mkF16 8, mkF16 14, mkF16 5, mkF16 14, mkF16 8, mkF16 2, mkF16 3, mkF16 9⟩)) (cond (Nat.ble j.val 57) ⟨mkF16 5, mkF16 10, mkF16 10, mkF16 3, mkF16 1, mkF16 0, mkF16 7, mkF16 10, mkF16 5, mkF16 5, mkF16 15, mkF16 15⟩ (cond (Nat.ble j.val 58) ⟨mkF16 9, mkF16 2, mkF16 7, mkF16 8, mkF16 0, mkF16 0, mkF16 14, mkF16 7, mkF16 4, mkF16 12, mkF16 12, mkF16 5⟩ ⟨mkF16 9, mkF16 10, mkF16 14, mkF16 2, mkF16 11, mkF16 12, mkF16 6, mkF16 1, mkF16 15, mkF16 7, mkF16 13, mkF16 12⟩)))) (cond (Nat.ble j.val 65) (cond (Nat.ble j.val 62) (cond (Nat.ble j.val 60) ⟨mkF16 15, mkF16 2, mkF16 13, mkF16 13, mkF16 14, mkF16 0, mkF16 2, mkF16 6, mkF16 7, mkF16 2, mkF16 2, mkF16 8⟩ (cond (Nat.ble j.val 61) ⟨mkF16 5, mkF16 5, mkF16 14, mkF16 11, mkF16 2, mkF16 14, mkF16 15, mkF16 0, mkF16 13, mkF16 8, mkF16 0, mkF16 0⟩ ⟨mkF16 12, mkF16 10, mkF16 9, mkF16 13, mkF16 9, mkF16 1, mkF16 11, mkF16 12, mkF16 10, mkF16 12, mkF16 4, mkF16 14⟩)) (cond (Nat.ble j.val 63) ⟨mkF16 8, mkF16 13, mkF16 0, mkF16 15, mkF16 14, mkF16 2, mkF16 11, mkF16 14, mkF16 5, mkF16 5, mkF16 0, mkF16 0⟩ (cond (Nat.ble j.val 64) ⟨mkF16 0, mkF16 5, mkF16 5, mkF16 14, mkF16 11, mkF16 2, mkF16 14, mkF16 15, mkF16 0, mkF16 13, mkF16 8, mkF16 0⟩ ⟨mkF16 14, mkF16 6, mkF16 0, mkF16 3, mkF16 2, mkF16 0, mkF16 0, mkF16 2, mkF16 3, mkF16 0, mkF16 6, mkF16 14⟩))) (cond (Nat.ble j.val 68) (cond (Nat.ble j.val 66) ⟨mkF16 0, mkF16 8, mkF16 13, mkF16 0, mkF16 15, mkF16 14, mkF16 2, mkF16 11, mkF16 14, mkF16 5, mkF16 5, mkF16 0⟩ (cond (Nat.ble j.val 67) ⟨mkF16 0, mkF16 0, mkF16 5, mkF16 5, mkF16 14, mkF16 11, mkF16 2, mkF16 14, mkF16 15, mkF16 0, mkF16 13, mkF16 8⟩ ⟨mkF16 14, mkF16 4, mkF16 12, mkF16 10, mkF16 12, mkF16 11, mkF16 1, mkF16 9, mkF16 13, mkF16 9, mkF16 10, mkF16 12⟩)) (cond (Nat.ble j.val 69) ⟨mkF16 0, mkF16 0, mkF16 8, mkF16 13, mkF16 0, mkF16 15, mkF16 14, mkF16 2, mkF16 11, mkF16 14, mkF16 5, mkF16 5⟩ (cond (Nat.ble j.val 70) ⟨mkF16 8, mkF16 2, mkF16 2, mkF16 7, mkF16 6, mkF16 2, mkF16 0, mkF16 14, mkF16 13, mkF16 13, mkF16 2, mkF16 15⟩ ⟨mkF16 12, mkF16 13, mkF16 7, mkF16 15, mkF16 1, mkF16 6, mkF16 12, mkF16 11, mkF16 2, mkF16 14, mkF16 10, mkF16 9⟩))))) (cond (Nat.ble j.val 83) (cond (Nat.ble j.val 77) (cond (Nat.ble j.val 74) (cond (Nat.ble j.val 72) ⟨mkF16 5, mkF16 12, mkF16 12, mkF16 4, mkF16 7, mkF16 14, mkF16 0, mkF16 0, mkF16 8, mkF16 7, mkF16 2, mkF16 9⟩ (cond (Nat.ble j.val 73) ⟨mkF16 15, mkF16 15, mkF16 5, mkF16 5, mkF16 10, mkF16 7, mkF16 0, mkF16 1, mkF16 3, mkF16 10, mkF16 10, mkF16 5⟩ ⟨mkF16 9, mkF16 3, mkF16 2, mkF16 8, mkF16 14, mkF16 5, mkF16 14, mkF16 8, mkF16 10, mkF16 13, mkF16 1, mkF16 5⟩)) (cond (Nat.ble j.val 75) ⟨mkF16 9, mkF16 10, mkF16 3, mkF16 3, mkF16 5, mkF16 3, mkF16 6, mkF16 4, mkF16 1, mkF16 7, mkF16 8, mkF16 13⟩ (cond (Nat.ble j.val 76) ⟨mkF16 5, mkF16 3, mkF16 3, mkF16 9, mkF16 15, mkF16 4, mkF16 8, mkF16 14, mkF16 11, mkF16 15, mkF16 6, mkF16 6⟩ ⟨mkF16 5, mkF16 5, mkF16 15, mkF16 14, mkF16 2, mkF16 0, mkF16 10, mkF16 0, mkF16 2, mkF16 6, mkF16 1, mkF16 13⟩))) (cond (Nat.ble j.val 80) (cond (Nat.ble j.val 78) ⟨mkF16 13, mkF16 7, mkF16 4, mkF16 13, mkF16 10, mkF16 7, mkF16 7, mkF16 4, mkF16 13, mkF16 15, mkF16 9, mkF16 6⟩ (cond (Nat.ble j.val 79) ⟨mkF16 6, mkF16 13, mkF16 11, mkF16 11, mkF16 5, mkF16 10, mkF16 14, mkF16 13, mkF16 2, mkF16 3, mkF16 7, mkF16 14⟩ ⟨mkF16 13, mkF16 11, mkF16 11, mkF16 1, mkF16 7, mkF16 0, mkF16 4, mkF16 8, mkF16 9, mkF16 12, mkF16 8, mkF16 15⟩)) (cond (Nat.ble j.val 81) ⟨mkF16 6, mkF16 5, mkF16 15, mkF16 12, mkF16 1, mkF16 15, mkF16 13, mkF16 2, mkF16 8, mkF16 5, mkF16 7, mkF16 1⟩ (cond (Nat.ble j.val 82) ⟨mkF16 14, mkF16 12, mkF16 7, mkF16 1, mkF16 4, mkF16 12, mkF16 11, mkF16 7, mkF16 2, mkF16 8, mkF16 9, mkF16 13⟩ ⟨mkF16 15, mkF16 10, mkF16 12, mkF16 12, mkF16 12, mkF16 6, mkF16 2, mkF16 5, mkF16 5, mkF16 14, mkF16 11, mkF16 15⟩)))) (cond (Nat.ble j.val 89) (cond (Nat.ble j.val 86) (cond (Nat.ble j.val 84) ⟨mkF16 1, mkF16 11, mkF16 8, mkF16 2, mkF16 14, mkF16 9, mkF16 12, mkF16 5, mkF16 0, mkF16 5, mkF16 8, mkF16 10⟩ (cond (Nat.ble j.val 85) ⟨mkF16 13, mkF16 0, mkF16 2, mkF16 9, mkF16 8, mkF16 6, mkF16 8, mkF16 9, mkF16 14, mkF16 12, mkF16 6, mkF16 7⟩ ⟨mkF16 15, mkF16 8, mkF16 13, mkF16 11, mkF16 1, mkF16 13, mkF16 4, mkF16 3, mkF16 8, mkF16 2, mkF16 9, mkF16 12⟩)) (cond (Nat.ble j.val 87) ⟨mkF16 10, mkF16 10, mkF16 0, mkF16 3, mkF16 5, mkF16 1, mkF16 4, mkF16 3, mkF16 2, mkF16 11, mkF16 14, mkF16 3⟩ (cond (Nat.ble j.val 88) ⟨mkF16 7, mkF16 8, mkF16 5, mkF16 7, mkF16 7, mkF16 5, mkF16 15, mkF16 5, mkF16 7, mkF16 11, mkF16 9, mkF16 3⟩ ⟨mkF16 12, mkF16 12, mkF16 11, mkF16 14, mkF16 0, mkF16 11, mkF16 10, mkF16 14, mkF16 8, mkF16 11, mkF16 1, mkF16 10⟩))) (cond (Nat.ble j.val 92) (cond (Nat.ble j.val 90) ⟨mkF16 3, mkF16 14, mkF16 14, mkF16 4, mkF16 5, mkF16 14, mkF16 4, mkF16 15, mkF16 5, mkF16 6, mkF16 15, mkF16 10⟩ (cond (Nat.ble j.val 91) ⟨mkF16 3, mkF16 3, mkF16 12, mkF16 1, mkF16 1, mkF16 12, mkF16 0, mkF16 4, mkF16 3, mkF16 3, mkF16 15, mkF16 13⟩ ⟨mkF16 10, mkF16 7, mkF16 7, mkF16 0, mkF16 9, mkF16 15, mkF16 6, mkF16 5, mkF16 9, mkF16 3, mkF16 0, mkF16 10⟩)) (cond (Nat.ble j.val 94) (cond (Nat.ble j.val 93) ⟨mkF16 10, mkF16 8, mkF16 5, mkF16 5, mkF16 3, mkF16 10, mkF16 3, mkF16 11, mkF16 8, mkF16 14, mkF16 13, mkF16 4⟩ ⟨mkF16 13, mkF16 13, mkF16 13, mkF16 2, mkF16 8, mkF16 3, mkF16 8, mkF16 2, mkF16 13, mkF16 13, mkF16 13, mkF16 1⟩) (cond (Nat.ble j.val 95) ⟨mkF16 10, mkF16 1, mkF16 12, mkF16 12, mkF16 7, mkF16 6, mkF16 2, mkF16 9, mkF16 2, mkF16 2, mkF16 8, mkF16 11⟩ ⟨mkF16 4, mkF16 11, mkF16 9, mkF16 4, mkF16 13, mkF16 5, mkF16 6, mkF16 5, mkF16 3, mkF16 9, mkF16 15, mkF16 12⟩)))))))
def alpha97 (j : Fin 97) : R12 := (alpha97Vec j).get

def invDiff97Vec (j : Fin 96) : Vec12 := (cond (Nat.ble j.val 47) (cond (Nat.ble j.val 23) (cond (Nat.ble j.val 11) (cond (Nat.ble j.val 5) (cond (Nat.ble j.val 2) (cond (Nat.ble j.val 0) ⟨mkF16 0, mkF16 3, mkF16 4, mkF16 12, mkF16 6, mkF16 4, mkF16 4, mkF16 8, mkF16 6, mkF16 10, mkF16 12, mkF16 6⟩ (cond (Nat.ble j.val 1) ⟨mkF16 14, mkF16 13, mkF16 2, mkF16 8, mkF16 13, mkF16 7, mkF16 4, mkF16 7, mkF16 7, mkF16 5, mkF16 1, mkF16 5⟩ ⟨mkF16 15, mkF16 5, mkF16 15, mkF16 5, mkF16 10, mkF16 3, mkF16 2, mkF16 11, mkF16 4, mkF16 14, mkF16 4, mkF16 14⟩)) (cond (Nat.ble j.val 3) ⟨mkF16 9, mkF16 9, mkF16 9, mkF16 1, mkF16 2, mkF16 12, mkF16 4, mkF16 15, mkF16 6, mkF16 6, mkF16 7, mkF16 5⟩ (cond (Nat.ble j.val 4) ⟨mkF16 13, mkF16 12, mkF16 4, mkF16 2, mkF16 7, mkF16 6, mkF16 11, mkF16 3, mkF16 8, mkF16 4, mkF16 12, mkF16 10⟩ ⟨mkF16 15, mkF16 10, mkF16 5, mkF16 0, mkF16 10, mkF16 9, mkF16 11, mkF16 0, mkF16 4, mkF16 10, mkF16 14, mkF16 0⟩))) (cond (Nat.ble j.val 8) (cond (Nat.ble j.val 6) ⟨mkF16 3, mkF16 5, mkF16 5, mkF16 12, mkF16 11, mkF16 0, mkF16 15, mkF16 11, mkF16 2, mkF16 5, mkF16 14, mkF16 5⟩ (cond (Nat.ble j.val 7) ⟨mkF16 3, mkF16 5, mkF16 12, mkF16 5, mkF16 10, mkF16 1, mkF16 5, mkF16 14, mkF16 2, mkF16 9, mkF16 9, mkF16 6⟩ ⟨mkF16 15, mkF16 6, mkF16 5, mkF16 5, mkF16 9, mkF16 4, mkF16 5, mkF16 13, mkF16 6, mkF16 14, mkF16 15, mkF16 12⟩)) (cond (Nat.ble j.val 9) ⟨mkF16 11, mkF16 9, mkF16 12, mkF16 5, mkF16 7, mkF16 13, mkF16 3, mkF16 8, mkF16 9, mkF16 9, mkF16 15, mkF16 13⟩ (cond (Nat.ble j.val 10) ⟨mkF16 7, mkF16 15, mkF16 2, mkF16 2, mkF16 4, mkF16 6, mkF16 4, mkF16 3, mkF16 14, mkF16 8, mkF16 14, mkF16 11⟩ ⟨mkF16 1, mkF16 7, mkF16 11, mkF16 8, mkF16 11, mkF16 6, mkF16 12, mkF16 6, mkF16 10, mkF16 8, mkF16 11, mkF16 7⟩)))) (cond (Nat.ble j.val 17) (cond (Nat.ble j.val 14) (cond (Nat.ble j.val 12) ⟨mkF16 13, mkF16 6, mkF16 1, mkF16 11, mkF16 3, mkF16 15, mkF16 8, mkF16 1, mkF16 13, mkF16 1, mkF16 1, mkF16 15⟩ (cond (Nat.ble j.val 13) ⟨mkF16 9, mkF16 14, mkF16 1, mkF16 10, mkF16 11, mkF16 7, mkF16 5, mkF16 1, mkF16 10, mkF16 6, mkF16 3, mkF16 1⟩ ⟨mkF16 6, mkF16 3, mkF16 11, mkF16 2, mkF16 5, mkF16 0, mkF16 12, mkF16 13, mkF16 1, mkF16 9, mkF16 13, mkF16 14⟩)) (cond (Nat.ble j.val 15) ⟨mkF16 7, mkF16 11, mkF16 8, mkF16 13, mkF16 14, mkF16 4, mkF16 6, mkF16 15, mkF16 10, mkF16 2, mkF16 15, mkF16 14⟩ (cond (Nat.ble j.val 16) ⟨mkF16 2, mkF16 13, mkF16 15, mkF16 11, mkF16 1, mkF16 14, mkF16 6, mkF16 1, mkF16 10, mkF16 15, mkF16 9, mkF16 7⟩ ⟨mkF16 15, mkF16 13, mkF16 4, mkF16 9, mkF16 7, mkF16 0, mkF16 5, mkF16 9, mkF16 8, mkF16 3, mkF16 14, mkF16 7⟩))) (cond (Nat.ble j.val 20) (cond (Nat.ble j.val 18) ⟨mkF16 8, mkF16 4, mkF16 8, mkF16 4, mkF16 0, mkF16 5, mkF16 0, mkF16 2, mkF16 6, mkF16 14, mkF16 10, mkF16 13⟩ (cond (Nat.ble j.val 19) ⟨mkF16 1, mkF16 3, mkF16 8, mkF16 10, mkF16 0, mkF16 9, mkF16 14, mkF16 11, mkF16 4, mkF16 0, mkF16 11, mkF16 7⟩ ⟨mkF16 6, mkF16 11, mkF16 8, mkF16 13, mkF16 5, mkF16 14, mkF16 12, mkF16 12, mkF16 2, mkF16 9, mkF16 4, mkF16 7⟩)) (cond (Nat.ble j.val 21) ⟨mkF16 1, mkF16 12, mkF16 9, mkF16 2, mkF16 6, mkF16 9, mkF16 15, mkF16 2, mkF16 3, mkF16 11, mkF16 9, mkF16 10⟩ (cond (Nat.ble j.val 22) ⟨mkF16 2, mkF16 13, mkF16 7, mkF16 14, mkF16 7, mkF16 8, mkF16 2, mkF16 0, mkF16 9, mkF16 9, mkF16 9, mkF16 3⟩ ⟨mkF16 5, mkF16 3, mkF16 6, mkF16 0, mkF16 6, mkF16 5, mkF16 4, mkF16 5, mkF16 4, mkF16 9, mkF16 12, mkF16 5⟩))))) (cond (Nat.ble j.val 35) (cond (Nat.ble j.val 29) (cond (Nat.ble j.val 26) (cond (Nat.ble j.val 24) ⟨mkF16 2, mkF16 13, mkF16 5, mkF16 9, mkF16 1, mkF16 15, mkF16 4, mkF16 9, mkF16 3, mkF16 0, mkF16 15, mkF16 9⟩ (cond (Nat.ble j.val 25) ⟨mkF16 2, mkF16 6, mkF16 15, mkF16 13, mkF16 15, mkF16 3, mkF16 14, mkF16 11, mkF16 15, mkF16 15, mkF16 0, mkF16 2⟩ ⟨mkF16 10, mkF16 8, mkF16 2, mkF16 8, mkF16 1, mkF16 12, mkF16 9, mkF16 10, mkF16 8, mkF16 11, mkF16 15, mkF16 12⟩)) (cond (Nat.ble j.val 27) ⟨mkF16 9, mkF16 7, mkF16 15, mkF16 5, mkF16 13, mkF16 8, mkF16 6, mkF16 15, mkF16 14, mkF16 7, mkF16 11, mkF16 1⟩ (cond (Nat.ble j.val 28) ⟨mkF16 1, mkF16 2, mkF16 2, mkF16 10, mkF16 8, mkF16 5, mkF16 4, mkF16 15, mkF16 13, mkF16 4, mkF16 10, mkF16 4⟩ ⟨mkF16 9, mkF16 9, mkF16 9, mkF16 5, mkF16 2, mkF16 5, mkF16 2, mkF16 5, mkF16 9, mkF16 9, mkF16 8, mkF16 0⟩))) (cond (Nat.ble j.val 32) (cond (Nat.ble j.val 30) ⟨mkF16 0, mkF16 13, mkF16 9, mkF16 15, mkF16 15, mkF16 1, mkF16 4, mkF16 5, mkF16 13, mkF16 3, mkF16 9, mkF16 12⟩ (cond (Nat.ble j.val 31) ⟨mkF16 9, mkF16 15, mkF16 6, mkF16 4, mkF16 3, mkF16 8, mkF16 8, mkF16 1, mkF16 7, mkF16 6, mkF16 9, mkF16 7⟩ ⟨mkF16 13, mkF16 4, mkF16 10, mkF16 2, mkF16 10, mkF16 5, mkF16 5, mkF16 10, mkF16 2, mkF16 10, mkF16 4, mkF16 12⟩)) (cond (Nat.ble j.val 33) ⟨mkF16 12, mkF16 13, mkF16 6, mkF16 13, mkF16 4, mkF16 8, mkF16 4, mkF16 7, mkF16 2, mkF16 4, mkF16 5, mkF16 13⟩ (cond (Nat.ble j.val 34) ⟨mkF16 4, mkF16 7, mkF16 9, mkF16 10, mkF16 14, mkF16 5, mkF16 2, mkF16 5, mkF16 7, mkF16 2, mkF16 2, mkF16 1⟩ ⟨mkF16 1, mkF16 13, mkF16 3, mkF16 0, mkF16 6, mkF16 5, mkF16 6, mkF16 5, mkF16 6, mkF16 0, mkF16 3, mkF16 13⟩)))) (cond (Nat.ble j.val 41) (cond (Nat.ble j.val 38) (cond (Nat.ble j.val 36) ⟨mkF16 0, mkF16 12, mkF16 15, mkF16 3, mkF16 4, mkF16 15, mkF16 13, mkF16 0, mkF16 2, mkF16 1, mkF16 12, mkF16 3⟩ (cond (Nat.ble j.val 37) ⟨mkF16 11, mkF16 13, mkF16 15, mkF16 10, mkF16 9, mkF16 1, mkF16 0, mkF16 14, mkF16 2, mkF16 15, mkF16 8, mkF16 14⟩ ⟨mkF16 15, mkF16 4, mkF16 15, mkF16 4, mkF16 0, mkF16 5, mkF16 4, mkF16 12, mkF16 3, mkF16 5, mkF16 4, mkF16 15⟩)) (cond (Nat.ble j.val 39) ⟨mkF16 8, mkF16 7, mkF16 3, mkF16 5, mkF16 8, mkF16 5, mkF16 7, mkF16 13, mkF16 4, mkF16 8, mkF16 4, mkF16 9⟩ (cond (Nat.ble j.val 40) ⟨mkF16 9, mkF16 2, mkF16 0, mkF16 3, mkF16 14, mkF16 3, mkF16 10, mkF16 8, mkF16 15, mkF16 11, mkF16 5, mkF16 7⟩ ⟨mkF16 1, mkF16 0, mkF16 0, mkF16 6, mkF16 7, mkF16 1, mkF16 4, mkF16 11, mkF16 4, mkF16 1, mkF16 7, mkF16 6⟩))) (cond (Nat.ble j.val 44) (cond (Nat.ble j.val 42) ⟨mkF16 3, mkF16 9, mkF16 13, mkF16 15, mkF16 10, mkF16 15, mkF16 1, mkF16 14, mkF16 2, mkF16 11, mkF16 11, mkF16 3⟩ (cond (Nat.ble j.val 43) ⟨mkF16 15, mkF16 4, mkF16 2, mkF16 12, mkF16 9, mkF16 10, mkF16 15, mkF16 6, mkF16 11, mkF16 11, mkF16 6, mkF16 14⟩ ⟨mkF16 4, mkF16 1, mkF16 15, mkF16 9, mkF16 8, mkF16 9, mkF16 12, mkF16 5, mkF16 7, mkF16 4, mkF16 12, mkF16 14⟩)) (cond (Nat.ble j.val 45) ⟨mkF16 1, mkF16 1, mkF16 8, mkF16 0, mkF16 13, mkF16 1, mkF16 6, mkF16 9, mkF16 10, mkF16 11, mkF16 1, mkF16 5⟩ (cond (Nat.ble j.val 46) ⟨mkF16 2, mkF16 5, mkF16 7, mkF16 0, mkF16 1, mkF16 7, mkF16 3, mkF16 6, mkF16 14, mkF16 11, mkF16 14, mkF16 13⟩ ⟨mkF16 1, mkF16 11, mkF16 6, mkF16 13, mkF16 0, mkF16 5, mkF16 0, mkF16 15, mkF16 7, mkF16 4, mkF16 1, mkF16 6⟩)))))) (cond (Nat.ble j.val 71) (cond (Nat.ble j.val 59) (cond (Nat.ble j.val 53) (cond (Nat.ble j.val 50) (cond (Nat.ble j.val 48) ⟨mkF16 0, mkF16 11, mkF16 6, mkF16 13, mkF16 0, mkF16 5, mkF16 0, mkF16 15, mkF16 7, mkF16 4, mkF16 1, mkF16 6⟩ (cond (Nat.ble j.val 49) ⟨mkF16 3, mkF16 5, mkF16 7, mkF16 0, mkF16 1, mkF16 7, mkF16 3, mkF16 6, mkF16 14, mkF16 11, mkF16 14, mkF16 13⟩ ⟨mkF16 0, mkF16 1, mkF16 8, mkF16 0, mkF16 13, mkF16 1, mkF16 6, mkF16 9, mkF16 10, mkF16 11, mkF16 1, mkF16 5⟩)) (cond (Nat.ble j.val 51) ⟨mkF16 5, mkF16 1, mkF16 15, mkF16 9, mkF16 8, mkF16 9, mkF16 12, mkF16 5, mkF16 7, mkF16 4, mkF16 12, mkF16 14⟩ (cond (Nat.ble j.val 52) ⟨mkF16 14, mkF16 4, mkF16 2, mkF16 12, mkF16 9, mkF16 10, mkF16 15, mkF16 6, mkF16 11, mkF16 11, mkF16 6, mkF16 14⟩ ⟨mkF16 2, mkF16 9, mkF16 13, mkF16 15, mkF16 10, mkF16 15, mkF16 1, mkF16 14, mkF16 2, mkF16 11, mkF16 11, mkF16 3⟩))) (cond (Nat.ble j.val 56) (cond (Nat.ble j.val 54) ⟨mkF16 0, mkF16 0, mkF16 0, mkF16 6, mkF16 7, mkF16 1, mkF16 4, mkF16 11, mkF16 4, mkF16 1, mkF16 7, mkF16 6⟩ (cond (Nat.ble j.val 55) ⟨mkF16 8, mkF16 2, mkF16 0, mkF16 3, mkF16 14, mkF16 3, mkF16 10, mkF16 8, mkF16 15, mkF16 11, mkF16 5, mkF16 7⟩ ⟨mkF16 9, mkF16 7, mkF16 3, mkF16 5, mkF16 8, mkF16 5, mkF16 7, mkF16 13, mkF16 4, mkF16 8, mkF16 4, mkF16 9⟩)) (cond (Nat.ble j.val 57) ⟨mkF16 14, mkF16 4, mkF16 15, mkF16 4, mkF16 0, mkF16 5, mkF16 4, mkF16 12, mkF16 3, mkF16 5, mkF16 4, mkF16 15⟩ (cond (Nat.ble j.val 58) ⟨mkF16 10, mkF16 13, mkF16 15, mkF16 10, mkF16 9, mkF16 1, mkF16 0, mkF16 14, mkF16 2, mkF16 15, mkF16 8, mkF16 14⟩ ⟨mkF16 1, mkF16 12, mkF16 15, mkF16 3, mkF16 4, mkF16 15, mkF16 13, mkF16 0, mkF16 2, mkF16 1, mkF16 12, mkF16 3⟩)))) (cond (Nat.ble j.val 65) (cond (Nat.ble j.val 62) (cond (Nat.ble j.val 60) ⟨mkF16 0, mkF16 13, mkF16 3, mkF16 0, mkF16 6, mkF16 5, mkF16 6, mkF16 5, mkF16 6, mkF16 0, mkF16 3, mkF16 13⟩ (cond (Nat.ble j.val 61) ⟨mkF16 5, mkF16 7, mkF16 9, mkF16 10, mkF16 14, mkF16 5, mkF16 2, mkF16 5, mkF16 7, mkF16 2, mkF16 2, mkF16 1⟩ ⟨mkF16 13, mkF16 13, mkF16 6, mkF16 13, mkF16 4, mkF16 8, mkF16 4, mkF16 7, mkF16 2, mkF16 4, mkF16 5, mkF16 13⟩)) (cond (Nat.ble j.val 63) ⟨mkF16 12, mkF16 4, mkF16 10, mkF16 2, mkF16 10, mkF16 5, mkF16 5, mkF16 10, mkF16 2, mkF16 10, mkF16 4, mkF16 12⟩ (cond (Nat.ble j.val 64) ⟨mkF16 8, mkF16 15, mkF16 6, mkF16 4, mkF16 3, mkF16 8, mkF16 8, mkF16 1, mkF16 7, mkF16 6, mkF16 9, mkF16 7⟩ ⟨mkF16 1, mkF16 13, mkF16 9, mkF16 15, mkF16 15, mkF16 1, mkF16 4, mkF16 5, mkF16 13, mkF16 3, mkF16 9, mkF16 12⟩))) (cond (Nat.ble j.val 68) (cond (Nat.ble j.val 66) ⟨mkF16 8, mkF16 9, mkF16 9, mkF16 5, mkF16 2, mkF16 5, mkF16 2, mkF16 5, mkF16 9, mkF16 9, mkF16 8, mkF16 0⟩ (cond (Nat.ble j.val 67) ⟨mkF16 0, mkF16 2, mkF16 2, mkF16 10, mkF16 8, mkF16 5, mkF16 4, mkF16 15, mkF16 13, mkF16 4, mkF16 10, mkF16 4⟩ ⟨mkF16 8, mkF16 7, mkF16 15, mkF16 5, mkF16 13, mkF16 8, mkF16 6, mkF16 15, mkF16 14, mkF16 7, mkF16 11, mkF16 1⟩)) (cond (Nat.ble j.val 69) ⟨mkF16 11, mkF16 8, mkF16 2, mkF16 8, mkF16 1, mkF16 12, mkF16 9, mkF16 10, mkF16 8, mkF16 11, mkF16 15, mkF16 12⟩ (cond (Nat.ble j.val 70) ⟨mkF16 3, mkF16 6, mkF16 15, mkF16 13, mkF16 15, mkF16 3, mkF16 14, mkF16 11, mkF16 15, mkF16 15, mkF16 0, mkF16 2⟩ ⟨mkF16 3, mkF16 13, mkF16 5, mkF16 9, mkF16 1, mkF16 15, mkF16 4, mkF16 9, mkF16 3, mkF16 0, mkF16 15, mkF16 9⟩))))) (cond (Nat.ble j.val 83) (cond (Nat.ble j.val 77) (cond (Nat.ble j.val 74) (cond (Nat.ble j.val 72) ⟨mkF16 4, mkF16 3, mkF16 6, mkF16 0, mkF16 6, mkF16 5, mkF16 4, mkF16 5, mkF16 4, mkF16 9, mkF16 12, mkF16 5⟩ (cond (Nat.ble j.val 73) ⟨mkF16 3, mkF16 13, mkF16 7, mkF16 14, mkF16 7, mkF16 8, mkF16 2, mkF16 0, mkF16 9, mkF16 9, mkF16 9, mkF16 3⟩ ⟨mkF16 0, mkF16 12, mkF16 9, mkF16 2, mkF16 6, mkF16 9, mkF16 15, mkF16 2, mkF16 3, mkF16 11, mkF16 9, mkF16 10⟩)) (cond (Nat.ble j.val 75) ⟨mkF16 7, mkF16 11, mkF16 8, mkF16 13, mkF16 5, mkF16 14, mkF16 12, mkF16 12, mkF16 2, mkF16 9, mkF16 4, mkF16 7⟩ (cond (Nat.ble j.val 76) ⟨mkF16 0, mkF16 3, mkF16 8, mkF16 10, mkF16 0, mkF16 9, mkF16 14, mkF16 11, mkF16 4, mkF16 0, mkF16 11, mkF16 7⟩ ⟨mkF16 9, mkF16 4, mkF16 8, mkF16 4, mkF16 0, mkF16 5, mkF16 0, mkF16 2, mkF16 6, mkF16 14, mkF16 10, mkF16 13⟩))) (cond (Nat.ble j.val 80) (cond (Nat.ble j.val 78) ⟨mkF16 14, mkF16 13, mkF16 4, mkF16 9, mkF16 7, mkF16 0, mkF16 5, mkF16 9, mkF16 8, mkF16 3, mkF16 14, mkF16 7⟩ (cond (Nat.ble j.val 79) ⟨mkF16 3, mkF16 13, mkF16 15, mkF16 11, mkF16 1, mkF16 14, mkF16 6, mkF16 1, mkF16 10, mkF16 15, mkF16 9, mkF16 7⟩ ⟨mkF16 6, mkF16 11, mkF16 8, mkF16 13, mkF16 14, mkF16 4, mkF16 6, mkF16 15, mkF16 10, mkF16 2, mkF16 15, mkF16 14⟩)) (cond (Nat.ble j.val 81) ⟨mkF16 7, mkF16 3, mkF16 11, mkF16 2, mkF16 5, mkF16 0, mkF16 12, mkF16 13, mkF16 1, mkF16 9, mkF16 13, mkF16 14⟩ (cond (Nat.ble j.val 82) ⟨mkF16 8, mkF16 14, mkF16 1, mkF16 10, mkF16 11, mkF16 7, mkF16 5, mkF16 1, mkF16 10, mkF16 6, mkF16 3, mkF16 1⟩ ⟨mkF16 12, mkF16 6, mkF16 1, mkF16 11, mkF16 3, mkF16 15, mkF16 8, mkF16 1, mkF16 13, mkF16 1, mkF16 1, mkF16 15⟩)))) (cond (Nat.ble j.val 89) (cond (Nat.ble j.val 86) (cond (Nat.ble j.val 84) ⟨mkF16 0, mkF16 7, mkF16 11, mkF16 8, mkF16 11, mkF16 6, mkF16 12, mkF16 6, mkF16 10, mkF16 8, mkF16 11, mkF16 7⟩ (cond (Nat.ble j.val 85) ⟨mkF16 6, mkF16 15, mkF16 2, mkF16 2, mkF16 4, mkF16 6, mkF16 4, mkF16 3, mkF16 14, mkF16 8, mkF16 14, mkF16 11⟩ ⟨mkF16 10, mkF16 9, mkF16 12, mkF16 5, mkF16 7, mkF16 13, mkF16 3, mkF16 8, mkF16 9, mkF16 9, mkF16 15, mkF16 13⟩)) (cond (Nat.ble j.val 87) ⟨mkF16 14, mkF16 6, mkF16 5, mkF16 5, mkF16 9, mkF16 4, mkF16 5, mkF16 13, mkF16 6, mkF16 14, mkF16 15, mkF16 12⟩ (cond (Nat.ble j.val 88) ⟨mkF16 2, mkF16 5, mkF16 12, mkF16 5, mkF16 10, mkF16 1, mkF16 5, mkF16 14, mkF16 2, mkF16 9, mkF16 9, mkF16 6⟩ ⟨mkF16 2, mkF16 5, mkF16 5, mkF16 12, mkF16 11, mkF16 0, mkF16 15, mkF16 11, mkF16 2, mkF16 5, mkF16 14, mkF16 5⟩))) (cond (Nat.ble j.val 92) (cond (Nat.ble j.val 90) ⟨mkF16 14, mkF16 10, mkF16 5, mkF16 0, mkF16 10, mkF16 9, mkF16 11, mkF16 0, mkF16 4, mkF16 10, mkF16 14, mkF16 0⟩ (cond (Nat.ble j.val 91) ⟨mkF16 12, mkF16 12, mkF16 4, mkF16 2, mkF16 7, mkF16 6, mkF16 11, mkF16 3, mkF16 8, mkF16 4, mkF16 12, mkF16 10⟩ ⟨mkF16 8, mkF16 9, mkF16 9, mkF16 1, mkF16 2, mkF16 12, mkF16 4, mkF16 15, mkF16 6, mkF16 6, mkF16 7, mkF16 5⟩)) (cond (Nat.ble j.val 93) ⟨mkF16 14, mkF16 5, mkF16 15, mkF16 5, mkF16 10, mkF16 3, mkF16 2, mkF16 11, mkF16 4, mkF16 14, mkF16 4, mkF16 14⟩ (cond (Nat.ble j.val 94) ⟨mkF16 15, mkF16 13, mkF16 2, mkF16 8, mkF16 13, mkF16 7, mkF16 4, mkF16 7, mkF16 7, mkF16 5, mkF16 1, mkF16 5⟩ ⟨mkF16 1, mkF16 3, mkF16 4, mkF16 12, mkF16 6, mkF16 4, mkF16 4, mkF16 8, mkF16 6, mkF16 10, mkF16 12, mkF16 6⟩)))))))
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
private def m12Nat_r0 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 1 (cond (Nat.ble j 13) 5 6)) (cond (Nat.ble j 15) 4 (cond (Nat.ble j 16) 13 4))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 2 (cond (Nat.ble j 19) 6 9)) (cond (Nat.ble j 21) 3 (cond (Nat.ble j 22) 11 2))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 13 (cond (Nat.ble j 25) 4 15)) (cond (Nat.ble j 27) 8 (cond (Nat.ble j 28) 3 13))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 12 (cond (Nat.ble j 31) 15 14)) (cond (Nat.ble j 33) 7 (cond (Nat.ble j 34) 9 0)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 10 (cond (Nat.ble j 37) 11 15)) (cond (Nat.ble j 39) 15 (cond (Nat.ble j 40) 12 13))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 13 (cond (Nat.ble j 43) 13 15)) (cond (Nat.ble j 45) 2 (cond (Nat.ble j 46) 5 8)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 12 (cond (Nat.ble j 49) 12 14)) (cond (Nat.ble j 51) 15 (cond (Nat.ble j 52) 11 14))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 3 (cond (Nat.ble j 55) 3 14)) (cond (Nat.ble j 57) 11 (cond (Nat.ble j 58) 15 14)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 12 (cond (Nat.ble j 61) 12 8)) (cond (Nat.ble j 63) 5 (cond (Nat.ble j 64) 2 15))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 13 (cond (Nat.ble j 67) 13 13)) (cond (Nat.ble j 69) 12 (cond (Nat.ble j 70) 15 15))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 11 (cond (Nat.ble j 73) 10 0)) (cond (Nat.ble j 75) 9 (cond (Nat.ble j 76) 7 14))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 15 (cond (Nat.ble j 79) 12 13)) (cond (Nat.ble j 81) 3 (cond (Nat.ble j 82) 8 15)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 4 (cond (Nat.ble j 85) 13 2)) (cond (Nat.ble j 87) 11 (cond (Nat.ble j 88) 3 9))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 6 (cond (Nat.ble j 91) 2 4)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 13 4) (cond (Nat.ble j 95) 6 5)))))))
private def m12Nat_r1 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 1 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 5 (cond (Nat.ble j 13) 3 8)) (cond (Nat.ble j 15) 1 (cond (Nat.ble j 16) 8 10))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 14 (cond (Nat.ble j 19) 15 13)) (cond (Nat.ble j 21) 6 (cond (Nat.ble j 22) 2 1))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 14 (cond (Nat.ble j 25) 10 2)) (cond (Nat.ble j 27) 1 (cond (Nat.ble j 28) 7 15))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 4 (cond (Nat.ble j 31) 10 12)) (cond (Nat.ble j 33) 6 (cond (Nat.ble j 34) 12 9)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 4 (cond (Nat.ble j 37) 11 13)) (cond (Nat.ble j 39) 9 (cond (Nat.ble j 40) 6 0))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 1 (cond (Nat.ble j 43) 1 11)) (cond (Nat.ble j 45) 5 (cond (Nat.ble j 46) 0 11)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 1 (cond (Nat.ble j 49) 5 15)) (cond (Nat.ble j 51) 8 (cond (Nat.ble j 52) 14 8))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 1 (cond (Nat.ble j 55) 12 0)) (cond (Nat.ble j 57) 15 (cond (Nat.ble j 58) 13 12)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 7 (cond (Nat.ble j 61) 5 2)) (cond (Nat.ble j 63) 10 (cond (Nat.ble j 64) 15 4))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 3 (cond (Nat.ble j 67) 1 1)) (cond (Nat.ble j 69) 4 (cond (Nat.ble j 70) 10 9))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 14 (cond (Nat.ble j 73) 15 10)) (cond (Nat.ble j 75) 11 (cond (Nat.ble j 76) 1 4))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 8 (cond (Nat.ble j 79) 6 0)) (cond (Nat.ble j 81) 2 (cond (Nat.ble j 82) 13 14)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 8 (cond (Nat.ble j 85) 8 7)) (cond (Nat.ble j 87) 3 (cond (Nat.ble j 88) 4 8))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 4 (cond (Nat.ble j 91) 12 5)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 8 10) (cond (Nat.ble j 95) 9 4)))))))
private def m12Nat_r2 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 1)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 4 (cond (Nat.ble j 13) 2 8)) (cond (Nat.ble j 15) 11 (cond (Nat.ble j 16) 0 11))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 2 (cond (Nat.ble j 19) 5 13)) (cond (Nat.ble j 21) 1 (cond (Nat.ble j 22) 12 10))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 0 (cond (Nat.ble j 25) 13 3)) (cond (Nat.ble j 27) 4 (cond (Nat.ble j 28) 13 6))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 10 (cond (Nat.ble j 31) 13 7)) (cond (Nat.ble j 33) 3 (cond (Nat.ble j 34) 4 12)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 7 (cond (Nat.ble j 37) 14 2)) (cond (Nat.ble j 39) 4 (cond (Nat.ble j 40) 12 7))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 1 (cond (Nat.ble j 43) 0 8)) (cond (Nat.ble j 45) 3 (cond (Nat.ble j 46) 2 6)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 14 (cond (Nat.ble j 49) 4 8)) (cond (Nat.ble j 51) 6 (cond (Nat.ble j 52) 2 3))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 4 (cond (Nat.ble j 55) 13 1)) (cond (Nat.ble j 57) 10 (cond (Nat.ble j 58) 6 0)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 9 (cond (Nat.ble j 61) 2 3)) (cond (Nat.ble j 63) 5 (cond (Nat.ble j 64) 2 6))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 5 (cond (Nat.ble j 67) 2 0)) (cond (Nat.ble j 69) 4 (cond (Nat.ble j 70) 13 3))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 3 (cond (Nat.ble j 73) 0 15)) (cond (Nat.ble j 75) 8 (cond (Nat.ble j 76) 4 12))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 13 (cond (Nat.ble j 79) 13 7)) (cond (Nat.ble j 81) 12 (cond (Nat.ble j 82) 4 4)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 13 (cond (Nat.ble j 85) 9 0)) (cond (Nat.ble j 87) 13 (cond (Nat.ble j 88) 15 6))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 3 (cond (Nat.ble j 91) 12 15)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 4 11) (cond (Nat.ble j 95) 1 14)))))))
private def m12Nat_r3 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 1 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 14 (cond (Nat.ble j 13) 7 0)) (cond (Nat.ble j 15) 5 (cond (Nat.ble j 16) 1 13))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 4 (cond (Nat.ble j 19) 0 2)) (cond (Nat.ble j 21) 12 (cond (Nat.ble j 22) 9 3))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 0 (cond (Nat.ble j 25) 13 8)) (cond (Nat.ble j 27) 10 (cond (Nat.ble j 28) 5 7))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 2 (cond (Nat.ble j 31) 15 6)) (cond (Nat.ble j 33) 11 (cond (Nat.ble j 34) 4 4)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 10 (cond (Nat.ble j 37) 15 11)) (cond (Nat.ble j 39) 7 (cond (Nat.ble j 40) 0 6))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 13 (cond (Nat.ble j 43) 11 5)) (cond (Nat.ble j 45) 7 (cond (Nat.ble j 46) 0 11)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 2 (cond (Nat.ble j 49) 10 15)) (cond (Nat.ble j 51) 13 (cond (Nat.ble j 52) 14 9))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 2 (cond (Nat.ble j 55) 5 6)) (cond (Nat.ble j 57) 9 (cond (Nat.ble j 58) 15 13)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 4 (cond (Nat.ble j 61) 13 11)) (cond (Nat.ble j 63) 0 (cond (Nat.ble j 64) 10 7))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 12 (cond (Nat.ble j 67) 15 8)) (cond (Nat.ble j 69) 4 (cond (Nat.ble j 70) 1 8))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 11 (cond (Nat.ble j 73) 5 0)) (cond (Nat.ble j 75) 8 (cond (Nat.ble j 76) 4 15))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 9 (cond (Nat.ble j 79) 9 7)) (cond (Nat.ble j 81) 6 (cond (Nat.ble j 82) 5 1)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 9 (cond (Nat.ble j 85) 7 6)) (cond (Nat.ble j 87) 8 (cond (Nat.ble j 88) 12 8))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 4 (cond (Nat.ble j 91) 12 1)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 5 9) (cond (Nat.ble j 95) 9 2)))))))
private def m12Nat_r4 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 1 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 2 (cond (Nat.ble j 13) 4 11)) (cond (Nat.ble j 15) 8 (cond (Nat.ble j 16) 12 9))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 9 (cond (Nat.ble j 19) 8 1)) (cond (Nat.ble j 21) 4 (cond (Nat.ble j 22) 9 13))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 10 (cond (Nat.ble j 25) 8 0)) (cond (Nat.ble j 27) 11 (cond (Nat.ble j 28) 12 12))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 12 (cond (Nat.ble j 31) 15 0)) (cond (Nat.ble j 33) 8 (cond (Nat.ble j 34) 10 4)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 3 (cond (Nat.ble j 37) 15 2)) (cond (Nat.ble j 39) 6 (cond (Nat.ble j 40) 12 9))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 15 (cond (Nat.ble j 43) 4 6)) (cond (Nat.ble j 45) 1 (cond (Nat.ble j 46) 13 3)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 0 (cond (Nat.ble j 49) 9 5)) (cond (Nat.ble j 51) 2 (cond (Nat.ble j 52) 8 1))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 15 (cond (Nat.ble j 55) 4 10)) (cond (Nat.ble j 57) 3 (cond (Nat.ble j 58) 4 0)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 6 (cond (Nat.ble j 61) 15 14)) (cond (Nat.ble j 63) 1 (cond (Nat.ble j 64) 4 7))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 14 (cond (Nat.ble j 67) 5 6)) (cond (Nat.ble j 69) 3 (cond (Nat.ble j 70) 9 12))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 13 (cond (Nat.ble j 73) 12 5)) (cond (Nat.ble j 75) 1 (cond (Nat.ble j 76) 6 11))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 2 (cond (Nat.ble j 79) 2 0)) (cond (Nat.ble j 81) 1 (cond (Nat.ble j 82) 5 8)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 9 (cond (Nat.ble j 85) 0 3)) (cond (Nat.ble j 87) 3 (cond (Nat.ble j 88) 14 13))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 4 (cond (Nat.ble j 91) 0 4)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 8 13) (cond (Nat.ble j 95) 5 3)))))))
private def m12Nat_r5 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 1))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 3 (cond (Nat.ble j 13) 13 14)) (cond (Nat.ble j 15) 7 (cond (Nat.ble j 16) 12 0))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 15 (cond (Nat.ble j 19) 3 0)) (cond (Nat.ble j 21) 4 (cond (Nat.ble j 22) 10 15))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 9 (cond (Nat.ble j 25) 6 10)) (cond (Nat.ble j 27) 11 (cond (Nat.ble j 28) 14 8))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 11 (cond (Nat.ble j 31) 14 14)) (cond (Nat.ble j 33) 9 (cond (Nat.ble j 34) 0 10)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 9 (cond (Nat.ble j 37) 13 13)) (cond (Nat.ble j 39) 0 (cond (Nat.ble j 40) 1 8))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 13 (cond (Nat.ble j 43) 11 6)) (cond (Nat.ble j 45) 0 (cond (Nat.ble j 46) 14 6)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 4 (cond (Nat.ble j 49) 7 8)) (cond (Nat.ble j 51) 7 (cond (Nat.ble j 52) 12 9))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 4 (cond (Nat.ble j 55) 10 5)) (cond (Nat.ble j 57) 4 (cond (Nat.ble j 58) 1 5)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 7 (cond (Nat.ble j 61) 1 4)) (cond (Nat.ble j 63) 1 (cond (Nat.ble j 64) 7 6))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 3 (cond (Nat.ble j 67) 10 1)) (cond (Nat.ble j 69) 1 (cond (Nat.ble j 70) 1 11))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 2 (cond (Nat.ble j 73) 0 12)) (cond (Nat.ble j 75) 13 (cond (Nat.ble j 76) 8 7))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 9 (cond (Nat.ble j 79) 5 6)) (cond (Nat.ble j 81) 5 (cond (Nat.ble j 82) 10 7)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 4 (cond (Nat.ble j 85) 13 6)) (cond (Nat.ble j 87) 13 (cond (Nat.ble j 88) 6 6))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 7 (cond (Nat.ble j 91) 2 12)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 0 4) (cond (Nat.ble j 95) 7 10)))))))
private def m12Nat_r6 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 1 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 10 (cond (Nat.ble j 13) 7 4)) (cond (Nat.ble j 15) 0 (cond (Nat.ble j 16) 12 2))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 7 (cond (Nat.ble j 19) 6 6)) (cond (Nat.ble j 21) 13 (cond (Nat.ble j 22) 6 13))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 4 (cond (Nat.ble j 25) 7 10)) (cond (Nat.ble j 27) 5 (cond (Nat.ble j 28) 6 5))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 9 (cond (Nat.ble j 31) 7 8)) (cond (Nat.ble j 33) 13 (cond (Nat.ble j 34) 12 0)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 2 (cond (Nat.ble j 37) 11 1)) (cond (Nat.ble j 39) 1 (cond (Nat.ble j 40) 1 10))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 3 (cond (Nat.ble j 43) 6 7)) (cond (Nat.ble j 45) 1 (cond (Nat.ble j 46) 4 1)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 7 (cond (Nat.ble j 49) 5 1)) (cond (Nat.ble j 51) 4 (cond (Nat.ble j 52) 5 10))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 4 (cond (Nat.ble j 55) 9 12)) (cond (Nat.ble j 57) 7 (cond (Nat.ble j 58) 8 7)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 4 (cond (Nat.ble j 61) 6 14)) (cond (Nat.ble j 63) 0 (cond (Nat.ble j 64) 6 11))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 13 (cond (Nat.ble j 67) 8 1)) (cond (Nat.ble j 69) 0 (cond (Nat.ble j 70) 13 13))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 9 (cond (Nat.ble j 73) 10 0)) (cond (Nat.ble j 75) 9 (cond (Nat.ble j 76) 14 14))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 11 (cond (Nat.ble j 79) 8 14)) (cond (Nat.ble j 81) 11 (cond (Nat.ble j 82) 10 6)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 9 (cond (Nat.ble j 85) 15 10)) (cond (Nat.ble j 87) 4 (cond (Nat.ble j 88) 0 3))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 15 (cond (Nat.ble j 91) 0 12)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 7 14) (cond (Nat.ble j 95) 13 3)))))))
private def m12Nat_r7 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 1 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 3 (cond (Nat.ble j 13) 5 13)) (cond (Nat.ble j 15) 8 (cond (Nat.ble j 16) 4 0))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 4 (cond (Nat.ble j 19) 13 14)) (cond (Nat.ble j 21) 3 (cond (Nat.ble j 22) 3 0))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 9 (cond (Nat.ble j 25) 8 5)) (cond (Nat.ble j 27) 1 (cond (Nat.ble j 28) 0 2))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 2 (cond (Nat.ble j 31) 11 6)) (cond (Nat.ble j 33) 1 (cond (Nat.ble j 34) 5 12)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 13 (cond (Nat.ble j 37) 12 9)) (cond (Nat.ble j 39) 3 (cond (Nat.ble j 40) 6 5))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 14 (cond (Nat.ble j 43) 7 4)) (cond (Nat.ble j 45) 1 (cond (Nat.ble j 46) 14 15)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 6 (cond (Nat.ble j 49) 0 4)) (cond (Nat.ble j 51) 3 (cond (Nat.ble j 52) 10 4))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 15 (cond (Nat.ble j 55) 1 8)) (cond (Nat.ble j 57) 2 (cond (Nat.ble j 58) 5 9)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 0 (cond (Nat.ble j 61) 3 13)) (cond (Nat.ble j 63) 1 (cond (Nat.ble j 64) 6 4))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 15 (cond (Nat.ble j 67) 9 12)) (cond (Nat.ble j 69) 6 (cond (Nat.ble j 70) 2 15))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 3 (cond (Nat.ble j 73) 4 10)) (cond (Nat.ble j 75) 8 (cond (Nat.ble j 76) 0 15))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 12 (cond (Nat.ble j 79) 12 12)) (cond (Nat.ble j 81) 11 (cond (Nat.ble j 82) 0 8)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 10 (cond (Nat.ble j 85) 13 9)) (cond (Nat.ble j 87) 4 (cond (Nat.ble j 88) 1 8))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 9 (cond (Nat.ble j 91) 9 12)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 8 11) (cond (Nat.ble j 95) 4 2)))))))
private def m12Nat_r8 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 1)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 2 (cond (Nat.ble j 13) 9 9)) (cond (Nat.ble j 15) 5 (cond (Nat.ble j 16) 1 12))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 4 (cond (Nat.ble j 19) 8 12)) (cond (Nat.ble j 21) 8 (cond (Nat.ble j 22) 6 7))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 9 (cond (Nat.ble j 25) 1 5)) (cond (Nat.ble j 27) 6 (cond (Nat.ble j 28) 7 9))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 9 (cond (Nat.ble j 31) 15 4)) (cond (Nat.ble j 33) 8 (cond (Nat.ble j 34) 0 5)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 11 (cond (Nat.ble j 37) 8 1)) (cond (Nat.ble j 39) 4 (cond (Nat.ble j 40) 8 15))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 12 (cond (Nat.ble j 43) 7 10)) (cond (Nat.ble j 45) 0 (cond (Nat.ble j 46) 11 13)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 4 (cond (Nat.ble j 49) 13 15)) (cond (Nat.ble j 51) 9 (cond (Nat.ble j 52) 6 5))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 2 (cond (Nat.ble j 55) 9 14)) (cond (Nat.ble j 57) 13 (cond (Nat.ble j 58) 15 10)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 2 (cond (Nat.ble j 61) 11 0)) (cond (Nat.ble j 63) 7 (cond (Nat.ble j 64) 5 11))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 13 (cond (Nat.ble j 67) 6 0)) (cond (Nat.ble j 69) 7 (cond (Nat.ble j 70) 11 15))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 10 (cond (Nat.ble j 73) 4 4)) (cond (Nat.ble j 75) 11 (cond (Nat.ble j 76) 6 15))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 2 (cond (Nat.ble j 79) 7 5)) (cond (Nat.ble j 81) 10 (cond (Nat.ble j 82) 8 13)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 0 (cond (Nat.ble j 85) 3 9)) (cond (Nat.ble j 87) 12 (cond (Nat.ble j 88) 2 0))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 4 (cond (Nat.ble j 91) 13 1)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 5 0) (cond (Nat.ble j 95) 7 14)))))))
private def m12Nat_r9 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 1 (cond (Nat.ble j 10) 0 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 14 (cond (Nat.ble j 13) 1 11)) (cond (Nat.ble j 15) 4 (cond (Nat.ble j 16) 15 12))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 3 (cond (Nat.ble j 19) 6 15)) (cond (Nat.ble j 21) 13 (cond (Nat.ble j 22) 0 9))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 13 (cond (Nat.ble j 25) 4 4)) (cond (Nat.ble j 27) 12 (cond (Nat.ble j 28) 7 13))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 13 (cond (Nat.ble j 31) 12 4)) (cond (Nat.ble j 33) 8 (cond (Nat.ble j 34) 15 0)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 3 (cond (Nat.ble j 37) 3 13)) (cond (Nat.ble j 39) 4 (cond (Nat.ble j 40) 0 2))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 5 (cond (Nat.ble j 43) 6 2)) (cond (Nat.ble j 45) 5 (cond (Nat.ble j 46) 3 2)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 9 (cond (Nat.ble j 49) 0 6)) (cond (Nat.ble j 51) 10 (cond (Nat.ble j 52) 1 13))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 4 (cond (Nat.ble j 55) 3 2)) (cond (Nat.ble j 57) 6 (cond (Nat.ble j 58) 8 4)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 14 (cond (Nat.ble j 61) 6 2)) (cond (Nat.ble j 63) 3 (cond (Nat.ble j 64) 8 0))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 1 (cond (Nat.ble j 67) 7 12)) (cond (Nat.ble j 69) 4 (cond (Nat.ble j 70) 2 14))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 7 (cond (Nat.ble j 73) 12 4)) (cond (Nat.ble j 75) 3 (cond (Nat.ble j 76) 7 13))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 10 (cond (Nat.ble j 79) 6 13)) (cond (Nat.ble j 81) 4 (cond (Nat.ble j 82) 3 13)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 0 (cond (Nat.ble j 85) 10 12)) (cond (Nat.ble j 87) 1 (cond (Nat.ble j 88) 13 5))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 2 (cond (Nat.ble j 91) 11 0)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 11 8) (cond (Nat.ble j 95) 2 4)))))))
private def m12Nat_r10 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 1 0)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 4 (cond (Nat.ble j 13) 9 10)) (cond (Nat.ble j 15) 8 (cond (Nat.ble j 16) 5 12))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 4 (cond (Nat.ble j 19) 8 4)) (cond (Nat.ble j 21) 3 (cond (Nat.ble j 22) 7 8))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 8 (cond (Nat.ble j 25) 14 13)) (cond (Nat.ble j 27) 2 (cond (Nat.ble j 28) 0 6))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 8 (cond (Nat.ble j 31) 4 1)) (cond (Nat.ble j 33) 11 (cond (Nat.ble j 34) 10 15)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 14 (cond (Nat.ble j 37) 9 10)) (cond (Nat.ble j 39) 4 (cond (Nat.ble j 40) 1 1))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 3 (cond (Nat.ble j 43) 4 15)) (cond (Nat.ble j 45) 10 (cond (Nat.ble j 46) 2 5)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 7 (cond (Nat.ble j 49) 12 13)) (cond (Nat.ble j 51) 15 (cond (Nat.ble j 52) 0 12))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 1 (cond (Nat.ble j 55) 8 14)) (cond (Nat.ble j 57) 8 (cond (Nat.ble j 58) 15 5)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 1 (cond (Nat.ble j 61) 11 0)) (cond (Nat.ble j 63) 5 (cond (Nat.ble j 64) 11 1))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 1 (cond (Nat.ble j 67) 0 6)) (cond (Nat.ble j 69) 9 (cond (Nat.ble j 70) 13 11))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 4 (cond (Nat.ble j 73) 9 12)) (cond (Nat.ble j 75) 6 (cond (Nat.ble j 76) 12 10))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 4 (cond (Nat.ble j 79) 15 7)) (cond (Nat.ble j 81) 1 (cond (Nat.ble j 82) 2 10)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 14 (cond (Nat.ble j 85) 1 2)) (cond (Nat.ble j 87) 6 (cond (Nat.ble j 88) 13 15))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 14 (cond (Nat.ble j 91) 10 8)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 1 8) (cond (Nat.ble j 95) 3 5)))))))
private def m12Nat_r11 (j : Nat) : Nat := (cond (Nat.ble j 47) (cond (Nat.ble j 23) (cond (Nat.ble j 11) (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 1)))) (cond (Nat.ble j 17) (cond (Nat.ble j 14) (cond (Nat.ble j 12) 5 (cond (Nat.ble j 13) 6 4)) (cond (Nat.ble j 15) 13 (cond (Nat.ble j 16) 4 2))) (cond (Nat.ble j 20) (cond (Nat.ble j 18) 6 (cond (Nat.ble j 19) 9 3)) (cond (Nat.ble j 21) 11 (cond (Nat.ble j 22) 2 13))))) (cond (Nat.ble j 35) (cond (Nat.ble j 29) (cond (Nat.ble j 26) (cond (Nat.ble j 24) 4 (cond (Nat.ble j 25) 15 8)) (cond (Nat.ble j 27) 3 (cond (Nat.ble j 28) 13 12))) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 15 (cond (Nat.ble j 31) 14 7)) (cond (Nat.ble j 33) 9 (cond (Nat.ble j 34) 0 10)))) (cond (Nat.ble j 41) (cond (Nat.ble j 38) (cond (Nat.ble j 36) 11 (cond (Nat.ble j 37) 15 15)) (cond (Nat.ble j 39) 12 (cond (Nat.ble j 40) 13 13))) (cond (Nat.ble j 44) (cond (Nat.ble j 42) 13 (cond (Nat.ble j 43) 15 2)) (cond (Nat.ble j 45) 5 (cond (Nat.ble j 46) 8 12)))))) (cond (Nat.ble j 71) (cond (Nat.ble j 59) (cond (Nat.ble j 53) (cond (Nat.ble j 50) (cond (Nat.ble j 48) 12 (cond (Nat.ble j 49) 14 15)) (cond (Nat.ble j 51) 11 (cond (Nat.ble j 52) 14 3))) (cond (Nat.ble j 56) (cond (Nat.ble j 54) 3 (cond (Nat.ble j 55) 14 11)) (cond (Nat.ble j 57) 15 (cond (Nat.ble j 58) 14 12)))) (cond (Nat.ble j 65) (cond (Nat.ble j 62) (cond (Nat.ble j 60) 12 (cond (Nat.ble j 61) 8 5)) (cond (Nat.ble j 63) 2 (cond (Nat.ble j 64) 15 13))) (cond (Nat.ble j 68) (cond (Nat.ble j 66) 13 (cond (Nat.ble j 67) 13 12)) (cond (Nat.ble j 69) 15 (cond (Nat.ble j 70) 15 11))))) (cond (Nat.ble j 83) (cond (Nat.ble j 77) (cond (Nat.ble j 74) (cond (Nat.ble j 72) 10 (cond (Nat.ble j 73) 0 9)) (cond (Nat.ble j 75) 7 (cond (Nat.ble j 76) 14 15))) (cond (Nat.ble j 80) (cond (Nat.ble j 78) 12 (cond (Nat.ble j 79) 13 3)) (cond (Nat.ble j 81) 8 (cond (Nat.ble j 82) 15 4)))) (cond (Nat.ble j 89) (cond (Nat.ble j 86) (cond (Nat.ble j 84) 13 (cond (Nat.ble j 85) 2 11)) (cond (Nat.ble j 87) 3 (cond (Nat.ble j 88) 9 6))) (cond (Nat.ble j 92) (cond (Nat.ble j 90) 2 (cond (Nat.ble j 91) 4 13)) (cond (Nat.ble j 94) (cond (Nat.ble j 93) 4 6) (cond (Nat.ble j 95) 5 1)))))))
def m12Nat (b : Fin 12) (j : Fin 97) : Nat := (cond (Nat.ble b.val 5) (cond (Nat.ble b.val 2) (cond (Nat.ble b.val 0) (m12Nat_r0 j.val) (cond (Nat.ble b.val 1) (m12Nat_r1 j.val) (m12Nat_r2 j.val))) (cond (Nat.ble b.val 3) (m12Nat_r3 j.val) (cond (Nat.ble b.val 4) (m12Nat_r4 j.val) (m12Nat_r5 j.val)))) (cond (Nat.ble b.val 8) (cond (Nat.ble b.val 6) (m12Nat_r6 j.val) (cond (Nat.ble b.val 7) (m12Nat_r7 j.val) (m12Nat_r8 j.val))) (cond (Nat.ble b.val 9) (m12Nat_r9 j.val) (cond (Nat.ble b.val 10) (m12Nat_r10 j.val) (m12Nat_r11 j.val)))))
@[inline] def M12 (b : Fin 12) (j : Fin 97) : F16 := mkF16 (m12Nat b j)

private def c97Nat_r0 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 1 (cond (Nat.ble j 1) 5 4)) (cond (Nat.ble j 3) 14 (cond (Nat.ble j 4) 2 3))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 10 (cond (Nat.ble j 7) 3 2)) (cond (Nat.ble j 9) 14 (cond (Nat.ble j 10) 4 5))))
private def c97Nat_r1 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 1 5)) (cond (Nat.ble j 3) 4 (cond (Nat.ble j 4) 14 2))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 3 (cond (Nat.ble j 7) 10 3)) (cond (Nat.ble j 9) 2 (cond (Nat.ble j 10) 14 4))))
private def c97Nat_r2 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 1)) (cond (Nat.ble j 3) 5 (cond (Nat.ble j 4) 4 14))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 2 (cond (Nat.ble j 7) 3 10)) (cond (Nat.ble j 9) 3 (cond (Nat.ble j 10) 2 14))))
private def c97Nat_r3 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 1 (cond (Nat.ble j 4) 5 4))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 14 (cond (Nat.ble j 7) 2 3)) (cond (Nat.ble j 9) 10 (cond (Nat.ble j 10) 3 2))))
private def c97Nat_r4 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 1 5))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 4 (cond (Nat.ble j 7) 14 2)) (cond (Nat.ble j 9) 3 (cond (Nat.ble j 10) 10 3))))
private def c97Nat_r5 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 1))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 5 (cond (Nat.ble j 7) 4 14)) (cond (Nat.ble j 9) 2 (cond (Nat.ble j 10) 3 10))))
private def c97Nat_r6 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 1 (cond (Nat.ble j 7) 5 4)) (cond (Nat.ble j 9) 14 (cond (Nat.ble j 10) 2 3))))
private def c97Nat_r7 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 1 5)) (cond (Nat.ble j 9) 4 (cond (Nat.ble j 10) 14 2))))
private def c97Nat_r8 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 1)) (cond (Nat.ble j 9) 5 (cond (Nat.ble j 10) 4 14))))
private def c97Nat_r9 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 1 (cond (Nat.ble j 10) 5 4))))
private def c97Nat_r10 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 1 5))))
private def c97Nat_r11 (j : Nat) : Nat := (cond (Nat.ble j 5) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 0 (cond (Nat.ble j 1) 0 0)) (cond (Nat.ble j 3) 0 (cond (Nat.ble j 4) 0 0))) (cond (Nat.ble j 8) (cond (Nat.ble j 6) 0 (cond (Nat.ble j 7) 0 0)) (cond (Nat.ble j 9) 0 (cond (Nat.ble j 10) 0 1))))
def c97Nat (b : Fin 12) (j : Fin 12) : Nat := (cond (Nat.ble b.val 5) (cond (Nat.ble b.val 2) (cond (Nat.ble b.val 0) (c97Nat_r0 j.val) (cond (Nat.ble b.val 1) (c97Nat_r1 j.val) (c97Nat_r2 j.val))) (cond (Nat.ble b.val 3) (c97Nat_r3 j.val) (cond (Nat.ble b.val 4) (c97Nat_r4 j.val) (c97Nat_r5 j.val)))) (cond (Nat.ble b.val 8) (cond (Nat.ble b.val 6) (c97Nat_r6 j.val) (cond (Nat.ble b.val 7) (c97Nat_r7 j.val) (c97Nat_r8 j.val))) (cond (Nat.ble b.val 9) (c97Nat_r9 j.val) (cond (Nat.ble b.val 10) (c97Nat_r10 j.val) (c97Nat_r11 j.val)))))
@[inline] def C97 (b k : Fin 12) : F16 := mkF16 (c97Nat b k)

def g97CoeffNat (i : Fin 86) : Nat := (cond (Nat.ble i.val 42) (cond (Nat.ble i.val 20) (cond (Nat.ble i.val 9) (cond (Nat.ble i.val 4) (cond (Nat.ble i.val 1) (cond (Nat.ble i.val 0) 1 5) (cond (Nat.ble i.val 2) 6 (cond (Nat.ble i.val 3) 4 13))) (cond (Nat.ble i.val 6) (cond (Nat.ble i.val 5) 4 2) (cond (Nat.ble i.val 7) 6 (cond (Nat.ble i.val 8) 9 3)))) (cond (Nat.ble i.val 14) (cond (Nat.ble i.val 11) (cond (Nat.ble i.val 10) 11 2) (cond (Nat.ble i.val 12) 13 (cond (Nat.ble i.val 13) 4 15))) (cond (Nat.ble i.val 17) (cond (Nat.ble i.val 15) 8 (cond (Nat.ble i.val 16) 3 13)) (cond (Nat.ble i.val 18) 12 (cond (Nat.ble i.val 19) 15 14))))) (cond (Nat.ble i.val 31) (cond (Nat.ble i.val 25) (cond (Nat.ble i.val 22) (cond (Nat.ble i.val 21) 7 9) (cond (Nat.ble i.val 23) 0 (cond (Nat.ble i.val 24) 10 11))) (cond (Nat.ble i.val 28) (cond (Nat.ble i.val 26) 15 (cond (Nat.ble i.val 27) 15 12)) (cond (Nat.ble i.val 29) 13 (cond (Nat.ble i.val 30) 13 13)))) (cond (Nat.ble i.val 36) (cond (Nat.ble i.val 33) (cond (Nat.ble i.val 32) 15 2) (cond (Nat.ble i.val 34) 5 (cond (Nat.ble i.val 35) 8 12))) (cond (Nat.ble i.val 39) (cond (Nat.ble i.val 37) 12 (cond (Nat.ble i.val 38) 14 15)) (cond (Nat.ble i.val 40) 11 (cond (Nat.ble i.val 41) 14 3)))))) (cond (Nat.ble i.val 63) (cond (Nat.ble i.val 52) (cond (Nat.ble i.val 47) (cond (Nat.ble i.val 44) (cond (Nat.ble i.val 43) 3 14) (cond (Nat.ble i.val 45) 11 (cond (Nat.ble i.val 46) 15 14))) (cond (Nat.ble i.val 49) (cond (Nat.ble i.val 48) 12 12) (cond (Nat.ble i.val 50) 8 (cond (Nat.ble i.val 51) 5 2)))) (cond (Nat.ble i.val 57) (cond (Nat.ble i.val 54) (cond (Nat.ble i.val 53) 15 13) (cond (Nat.ble i.val 55) 13 (cond (Nat.ble i.val 56) 13 12))) (cond (Nat.ble i.val 60) (cond (Nat.ble i.val 58) 15 (cond (Nat.ble i.val 59) 15 11)) (cond (Nat.ble i.val 61) 10 (cond (Nat.ble i.val 62) 0 9))))) (cond (Nat.ble i.val 74) (cond (Nat.ble i.val 68) (cond (Nat.ble i.val 65) (cond (Nat.ble i.val 64) 7 14) (cond (Nat.ble i.val 66) 15 (cond (Nat.ble i.val 67) 12 13))) (cond (Nat.ble i.val 71) (cond (Nat.ble i.val 69) 3 (cond (Nat.ble i.val 70) 8 15)) (cond (Nat.ble i.val 72) 4 (cond (Nat.ble i.val 73) 13 2)))) (cond (Nat.ble i.val 79) (cond (Nat.ble i.val 76) (cond (Nat.ble i.val 75) 11 3) (cond (Nat.ble i.val 77) 9 (cond (Nat.ble i.val 78) 6 2))) (cond (Nat.ble i.val 82) (cond (Nat.ble i.val 80) 4 (cond (Nat.ble i.val 81) 13 4)) (cond (Nat.ble i.val 83) 6 (cond (Nat.ble i.val 84) 5 1)))))))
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
