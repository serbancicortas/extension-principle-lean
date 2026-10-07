import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Scalar inequalities used in the source small-mass setup, latest TeX1184–1189.
The mass-ratio lower lapse bound and initial scalar square bound are supplied
by proved source geometry and the preceding positive-kernel contradiction. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The literal logarithmic inequality used by the source. -/
theorem neg_log_one_sub_le_ratio {x : ℝ} (hx : x < 1) :
    -Real.log (1-x) ≤ x/(1-x) := by
  have hPos : 0 < 1-x := sub_pos.mpr hx
  have hLog := Real.one_sub_inv_le_log_of_pos hPos
  have hEq : (1-x)⁻¹-1 = x/(1-x) := by
    field_simp [hPos.ne']
    ring
  rw [← hEq]
  linarith only [hLog]

/-- The initial shifted energy is controlled without a lower mass-ratio
assumption; its scalar square premise is produced internally by P12a. -/
theorem small_mass_initial_energy_upper
    {R M κ q : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hLapse : κ ≤ 1-2*M/R) (hRatio : 2*M/R < 1)
    (hSquare : (R*q)^2 ≤ M*R) :
    R/2 * (q^2-Real.log (1-2*M/R)) ≤ (1/2+κ⁻¹)*M := by
  have hScalar : R*q^2 ≤ M := by
    nlinarith only [hSquare,hR]
  have hMu : 0 ≤ 2*M/R := div_nonneg (mul_nonneg (by norm_num) hM) hR.le
  have hDiv : (2*M/R)/(1-2*M/R) ≤ (2*M/R)/κ :=
    div_le_div_of_nonneg_left hMu hκ hLapse
  have hLog := (neg_log_one_sub_le_ratio hRatio).trans hDiv
  have hProduct := mul_le_mul_of_nonneg_left hLog (div_nonneg hR.le (by norm_num : (0:ℝ) ≤ 2))
  have hEq : R/2*((2*M/R)/κ) = M/κ := by
    field_simp [hR.ne',hκ.ne']
  rw [hEq] at hProduct
  have hInv : M/κ = κ⁻¹*M := by ring
  rw [hInv] at hProduct
  nlinarith only [hScalar,hProduct]

end ExtensionPrinciple.Proofs
