import ExtensionPrinciple.Proofs.WeightedRadiusPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Ordinary radial integration for the leading profile, latest TeX
1421–1430. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The square of a fixed inverse-radius profile has the expected annular
integral bound. No sign condition on its coefficient is needed. -/
theorem intervalIntegral_outer_leading_profile_sq_le
    {b L A : ℝ} (hb : 0 < b) (hbL : b ≤ L) :
    (∫ R in b..L, (A/R)^2) ≤ A^2/b := by
  have hL : 0 < L := lt_of_lt_of_le hb hbL
  have hRadiusPos : ∀ x ∈ Set.Icc b L, 0 < x := by
    intro x hx
    exact lt_of_lt_of_le hb hx.1
  have hRadialIntegral :
      (∫ x in b..L, x^(-(2:ℝ))) = b⁻¹-L⁻¹ := by
    have hPrimitive := intervalIntegral_weighted_radius_rpow
      (r := fun x : ℝ => x) (w := fun _ : ℝ => (1:ℝ))
      (q := 1) hbL continuousOn_id continuousOn_const hRadiusPos
      (fun x _ => hasDerivWithinAt_id (x := x) (s := Set.Icc b L))
      (by norm_num : (1:ℝ)<2)
    have hPrimitive' :
        (∫ x in b..L, x^(-(2:ℝ))) =
          (b^(-(1:ℝ))-L^(-(1:ℝ)))/(1:ℝ) := by
      simpa only [one_mul, show (1:ℝ)-3=-(2:ℝ) by norm_num,
        show (1:ℝ)-2=-(1:ℝ) by norm_num,
        show (2:ℝ)-1=(1:ℝ) by norm_num] using hPrimitive
    have hBpow : b^(-(1:ℝ)) = b⁻¹ := by
      rw [Real.rpow_neg hb.le (1:ℝ), Real.rpow_one]
    have hLpow : L^(-(1:ℝ)) = L⁻¹ := by
      rw [Real.rpow_neg hL.le (1:ℝ), Real.rpow_one]
    rw [hPrimitive', hBpow, hLpow]
    norm_num
  have hPowerSquare : ∀ x ∈ Set.Icc b L,
      (A/x)^2 = A^2*x^(-(2:ℝ)) := by
    intro x hx
    have hxPos : 0 < x := hRadiusPos x hx
    calc
      (A/x)^2 = A^2/x^2 := by ring
      _ = A^2*x^(-(2:ℝ)) := by
        rw [Real.rpow_neg hxPos.le (2:ℝ), Real.rpow_two]
        field_simp [ne_of_gt hxPos]
        <;> ring
  have hProfileIntegral :
      (∫ x in b..L, (A/x)^2) = A^2*(∫ x in b..L, x^(-(2:ℝ))) := by
    calc
      (∫ x in b..L, (A/x)^2) =
          ∫ x in b..L, A^2*x^(-(2:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxIcc : x ∈ Set.Icc b L := by
          simpa only [Set.uIcc_of_le hbL] using hx
        exact hPowerSquare x hxIcc
      _ = A^2*(∫ x in b..L, x^(-(2:ℝ))) := by
        rw [intervalIntegral.integral_const_mul]
  have hTailNonneg : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  have hRadialBound : (∫ x in b..L, x^(-(2:ℝ))) ≤ 1/b := by
    rw [hRadialIntegral, one_div]
    exact sub_le_self _ hTailNonneg
  calc
    (∫ R in b..L, (A/R)^2) = A^2*(∫ x in b..L, x^(-(2:ℝ))) := hProfileIntegral
    _ ≤ A^2*(1/b) := mul_le_mul_of_nonneg_left hRadialBound (sq_nonneg A)
    _ = A^2/b := by ring

end ExtensionPrinciple.Proofs
