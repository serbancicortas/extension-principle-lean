import ExtensionPrinciple.Proofs.ThresholdCollarKernelBound
import Mathlib.Tactic

/-! Internal threshold logarithmic budget, latest TeX1053–1067.
The incoming-flux cap and mass range are local consequences of the temporary
small-total-flux branch, discharged by the actual source consumer. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem threshold_collar_log_budget {δ ε c M I L : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M) (hL : 0 < L)
    (hI : 0 ≤ I) (hc : c ≤ δ/2) (hICap : I ≤ c*M)
    (hMass : ε*L ≤ 2*M) (hbL : 2*M*(1+δ) ≤ L) :
    (∫ x in 2*M*(1+δ)..L, collarCoefficientKernel (M+I) L x) ≤
      2*Real.log (2/(ε*δ))+4/δ+2 := by
  let b := 2*M*(1+δ)
  let a := 2*(M+I)
  have hSmall := hICap.trans (mul_le_mul_of_nonneg_right hc hM.le)
  have hGap : δ*M ≤ b-a := by dsimp [b,a]; linarith only [hSmall]
  have hDeltaM : 0 < δ*M := mul_pos hδ hM
  have hPositive : 0 < b-a := hDeltaM.trans_le hGap
  have hSourceGap : 2*(M+I) < b := sub_pos.mp hPositive
  have hCap : 0 ≤ M+I := add_nonneg hM.le hI
  have hBase := collarCoefficientKernel_log_bound hCap hSourceGap hbL
  have hRatio1 : L/(b-a) ≤ L/(δ*M) :=
    div_le_div_of_nonneg_left hL.le hDeltaM hGap
  have hRatio2 : L/(δ*M) ≤ 2/(ε*δ) := by
    apply (div_le_div_iff₀ hDeltaM (mul_pos hε hδ)).mpr
    have hScaled := mul_le_mul_of_nonneg_right hMass hδ.le
    nlinarith only [hScaled]
  have hLog : Real.log (L/(b-a)) ≤ Real.log (2/(ε*δ)) :=
    Real.log_le_log (div_pos hL hPositive) (hRatio1.trans hRatio2)
  have hCapRatio : 4*(M+I)/(b-a) ≤ 4/δ+2 := by
    calc
      _ ≤ 4*(M+I)/(δ*M) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hCap) hDeltaM hGap
      _ ≤ 4*(M+(δ/2)*M)/(δ*M) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hSmall) (by norm_num : (0:ℝ) ≤ 4)) hDeltaM.le
      _ = 4/δ+2 := by
        field_simp [ne_of_gt hδ,ne_of_gt hM]
        ring
  change (∫ x in b..L, collarCoefficientKernel (M+I) L x) ≤ _
  change (∫ x in b..L, collarCoefficientKernel (M+I) L x) ≤
    2*Real.log (L/(b-a))+4*(M+I)/(b-a) at hBase
  linarith only [hBase,hLog,hCapRatio]

end ExtensionPrinciple.Proofs
