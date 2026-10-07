import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Ordinary scalar annular-duration scaling, latest TeX 1482–1489.
The duration bound is multiplied by the nonnegative constant profile. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Integrating the annular error profile over a duration bounded by
`H * (ell * M)` gives the corresponding scaled mass and observation terms. -/
theorem annular_duration_profile_integral_bound
    {M ell E χ a b H : ℝ}
    (hM : 0 < M) (hell : 0 < ell) (hE : 0 ≤ E) (hχ : 0 ≤ χ)
    (hDuration : b-a ≤ H*(ell*M)) :
    (∫ x in a..b,
      χ*(M^4/(ell*M)^4 + M^2*E/(ell*M)^3)) ≤
      χ*H*(M/ell^3 + E/ell^2) := by
  have hScale : 0 < ell*M := mul_pos hell hM
  have hProfileNonneg :
      0 ≤ M^4/(ell*M)^4 + M^2*E/(ell*M)^3 := by
    apply add_nonneg
    · exact div_nonneg (by positivity) (pow_nonneg hScale.le 4)
    · exact div_nonneg (mul_nonneg (by positivity) hE)
        (pow_nonneg hScale.le 3)
  have hProfileIdentity :
      (ell*M)*(M^4/(ell*M)^4 + M^2*E/(ell*M)^3) =
        M/ell^3 + E/ell^2 := by
    field_simp [ne_of_gt hM, ne_of_gt hell]
    <;> ring
  have hConstantIntegral :
      (∫ x in a..b,
        χ*(M^4/(ell*M)^4 + M^2*E/(ell*M)^3)) =
        (b-a)*(χ*(M^4/(ell*M)^4 + M^2*E/(ell*M)^3)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  calc
    (∫ x in a..b,
      χ*(M^4/(ell*M)^4 + M^2*E/(ell*M)^3)) =
        (b-a)*(χ*(M^4/(ell*M)^4 + M^2*E/(ell*M)^3)) := hConstantIntegral
    _ ≤ (H*(ell*M))*(χ*(M^4/(ell*M)^4 + M^2*E/(ell*M)^3)) :=
      mul_le_mul_of_nonneg_right hDuration (mul_nonneg hχ hProfileNonneg)
    _ = χ*H*((ell*M)*(M^4/(ell*M)^4 + M^2*E/(ell*M)^3)) := by ring
    _ = χ*H*(M/ell^3 + E/ell^2) := by rw [hProfileIdentity]

end ExtensionPrinciple.Proofs
