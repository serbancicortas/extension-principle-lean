import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Internal sharp collar arrival budget, latest TeX1071–1073. The gap
and mass-range inputs are produced from the temporary flux branch. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem threshold_collar_arrival_budget {δ ε M I b L : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M) (hL : 0 < L)
    (hI : 0 ≤ I) (hGap : δ*M ≤ b-2*(M+I)) (hbL : b ≤ L)
    (hMass : ε*L ≤ 2*M) :
    (L-b)+2*(M+I)*Real.log ((L-2*(M+I))/(b-2*(M+I))) ≤
      (1+Real.log (2/(ε*δ)))*L := by
  let a := 2*(M+I)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (add_nonneg hM.le hI)
  have hDeltaM : 0 < δ*M := mul_pos hδ hM
  have hDen : 0 < b-a := hDeltaM.trans_le hGap
  have hb : 0 < b := by linarith only [hDen,ha]
  have haL : a ≤ L := (sub_pos.mp hDen).le.trans hbL
  have hNum : 0 < L-a := hDen.trans_le (sub_le_sub_right hbL a)
  have hRatioLower : 1 ≤ (L-a)/(b-a) := by
    apply (le_div_iff₀ hDen).mpr
    simpa only [one_mul] using sub_le_sub_right hbL a
  have hRatioUpper : (L-a)/(b-a) ≤ 2/(ε*δ) := by
    calc
      _ ≤ L/(b-a) := div_le_div_of_nonneg_right (sub_le_self L ha) hDen.le
      _ ≤ L/(δ*M) := div_le_div_of_nonneg_left hL.le hDeltaM hGap
      _ ≤ 2/(ε*δ) := by
        apply (div_le_div_iff₀ hDeltaM (mul_pos hε hδ)).mpr
        have hScaled := mul_le_mul_of_nonneg_right hMass hδ.le
        nlinarith only [hScaled]
  have hLog : Real.log ((L-a)/(b-a)) ≤ Real.log (2/(ε*δ)) :=
    Real.log_le_log (div_pos hNum hDen) hRatioUpper
  have hLogNonneg : 0 ≤ Real.log ((L-a)/(b-a)) := Real.log_nonneg hRatioLower
  change (L-b)+a*Real.log ((L-a)/(b-a)) ≤ _
  calc
    _ ≤ L+L*Real.log ((L-a)/(b-a)) := add_le_add
      (sub_le_self L hb.le) (mul_le_mul_of_nonneg_right haL hLogNonneg)
    _ ≤ L+L*Real.log (2/(ε*δ)) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hLog hL.le)
    _ = (1+Real.log (2/(ε*δ)))*L := by ring

end ExtensionPrinciple.Proofs
