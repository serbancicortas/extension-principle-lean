import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Internal exponential scaling in latest TeX1053–1071. The logarithmic
bound is supplied by the internally proved collar estimate in its consumer;
it is not an added frozen premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The explicit constant in exp(H) ≤ C(delta)/epsilon². -/
def thresholdCollarExponentConstant (δ : ℝ) : ℝ :=
  Real.exp (4/δ+2)*(2/δ)^2

/-- Turn the proved logarithmic estimate into the exact epsilon scaling. -/
theorem threshold_collar_exponential_scale {H ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hH : H ≤ 2*Real.log (2/(ε*δ))+4/δ+2) :
    0 < thresholdCollarExponentConstant δ ∧
      Real.exp H ≤ thresholdCollarExponentConstant δ/ε^2 := by
  have hRatio : 0 < 2/(ε*δ) := div_pos (by norm_num) (mul_pos hε hδ)
  have hConstant : 0 < thresholdCollarExponentConstant δ := by
    unfold thresholdCollarExponentConstant
    exact mul_pos (Real.exp_pos _) (sq_pos_of_pos (div_pos (by norm_num) hδ))
  refine ⟨hConstant,?_⟩
  calc
    Real.exp H ≤ Real.exp (2*Real.log (2/(ε*δ))+4/δ+2) := Real.exp_le_exp.mpr hH
    _ = Real.exp (4/δ+2)*(2/(ε*δ))^2 := by
      rw [show 2*Real.log (2/(ε*δ))+4/δ+2 =
        (4/δ+2)+(2:ℕ)*Real.log (2/(ε*δ)) by norm_num; ring,
        Real.exp_add,Real.exp_nat_mul,Real.exp_log hRatio]
    _ = thresholdCollarExponentConstant δ/ε^2 := by
      unfold thresholdCollarExponentConstant
      field_simp [ne_of_gt hε,ne_of_gt hδ]

end ExtensionPrinciple.Proofs
