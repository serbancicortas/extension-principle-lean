import ExtensionPrinciple.Proofs.ThresholdExponentScale
import Mathlib.Tactic

/-! Internal deficit budget at latest TeX1068–1071. All scalar inputs here
are the explicit collar quantities; the source consumer supplies the proved
logarithmic bound and margin. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Explicit constant controlling D_* plus the outgoing flux. -/
def thresholdCollarDeficitConstant (δ : ℝ) : ℝ :=
  thresholdCollarExponentConstant δ*(4/δ+3)+1

/-- Positive flux constant chosen using only the geometric margin. -/
def thresholdPreliminaryFluxConstant (δ : ℝ) : ℝ :=
  min (δ/2) (δ/thresholdCollarDeficitConstant δ)

theorem threshold_preliminary_flux_constant_bounds {δ : ℝ} (hδ : 0 < δ) :
    0 < thresholdPreliminaryFluxConstant δ ∧
      thresholdPreliminaryFluxConstant δ ≤ δ/2 ∧
      thresholdCollarDeficitConstant δ*thresholdPreliminaryFluxConstant δ ≤ δ := by
  have hExp : 0 < thresholdCollarExponentConstant δ := by
    unfold thresholdCollarExponentConstant
    positivity
  have hBudget : 0 < thresholdCollarDeficitConstant δ := by
    unfold thresholdCollarDeficitConstant
    positivity
  have hPos : 0 < thresholdPreliminaryFluxConstant δ := by
    unfold thresholdPreliminaryFluxConstant
    exact lt_min (div_pos hδ (by norm_num)) (div_pos hδ hBudget)
  refine ⟨hPos,min_le_left _ _,?_⟩
  have hBound : thresholdPreliminaryFluxConstant δ ≤ δ/thresholdCollarDeficitConstant δ :=
    min_le_right _ _
  have hProduct := (le_div_iff₀ hBudget).mp hBound
  simpa only [mul_comm] using hProduct

/-- The paper's concrete deficit expression has an explicit epsilon^-2
budget. The actual source consumer derives every local input internally. -/
theorem threshold_collar_deficit_scale {δ ε H d I O : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hI : 0 ≤ I) (hO : 0 ≤ O) (hdUpper : d ≤ 1)
    (hdLower : δ/(2*(1+δ)) ≤ d)
    (hH : H ≤ 2*Real.log (2/(ε*δ))+4/δ+2) :
    Real.exp H*(I+(2/d-1)*O)+O ≤
      thresholdCollarDeficitConstant δ/ε^2*(I+O) := by
  let B := 4/δ+3
  let E := thresholdCollarExponentConstant δ/ε^2
  let W := I+(2/d-1)*O
  have hBase : 0 < δ/(2*(1+δ)) := by positivity
  have hd : 0 < d := hBase.trans_le hdLower
  have hB : 1 ≤ B := by
    have hDiv : 0 ≤ 4/δ := div_nonneg (by norm_num) hδ.le
    dsimp [B]
    linarith only [hDiv]
  have hCoefficient : 2/d-1 ≤ B := by
    have hRecip := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hBase hdLower
    have hValue : 2/(δ/(2*(1+δ)))-1 = B := by
      dsimp [B]
      field_simp [ne_of_gt hδ,ne_of_gt (by positivity : (0:ℝ)<1+δ)]
      ring
    linarith only [hRecip,hValue]
  have hCoefNonneg : 0 ≤ 2/d-1 := by
    have hDiv : 1 ≤ 2/d := (le_div_iff₀ hd).mpr (by linarith only [hdUpper])
    exact sub_nonneg.mpr hDiv
  have hW : 0 ≤ W := add_nonneg hI (mul_nonneg hCoefNonneg hO)
  have hWeighted : W ≤ B*(I+O) := by
    have hIn : I ≤ B*I := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB hI
    have hOut := mul_le_mul_of_nonneg_right hCoefficient hO
    dsimp [W]
    nlinarith only [hIn,hOut]
  have hExp := (threshold_collar_exponential_scale hε hδ hH).2
  have hE : 0 ≤ E := div_nonneg
    (threshold_collar_exponential_scale hε hδ hH).1.le (sq_nonneg ε)
  have hEpsilonSq : ε^2 ≤ 1 := by nlinarith only [hε,hεOne]
  have hTotalScale : I+O ≤ (I+O)/ε^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    have hScaled := mul_le_mul_of_nonneg_left hEpsilonSq (add_nonneg hI hO)
    simpa only [mul_one] using hScaled
  calc
    Real.exp H*W+O ≤ E*W+(I+O)/ε^2 :=
      add_le_add (mul_le_mul_of_nonneg_right hExp hW)
        ((le_add_of_nonneg_left hI).trans hTotalScale)
    _ ≤ E*(B*(I+O))+(I+O)/ε^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hWeighted hE) le_rfl
    _ = thresholdCollarDeficitConstant δ/ε^2*(I+O) := by
      dsimp [E,B,thresholdCollarDeficitConstant]
      ring

end ExtensionPrinciple.Proofs
