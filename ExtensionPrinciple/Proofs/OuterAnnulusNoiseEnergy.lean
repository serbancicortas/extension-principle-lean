import ExtensionPrinciple.Proofs.WeightedRadiusPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Ordinary radial integration for the squared remainder profile, latest
TeX 1421–1430. Positivity of the radius supplies continuity and
integrability; no source estimate is assumed here. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem intervalIntegral_outer_remainder_profile_sq_le
    {b L M E C : ℝ} (hb : 0 < b) (hbL : b ≤ L)
    (hM : 0 < M) (hE : 0 ≤ E) :
    (∫ R in b..L, (C*M*Real.sqrt E * R^(-(3:ℝ)/2))^2) ≤
      C^2*M^2*E/(2*b^2) := by
  let A : ℝ := C*M*Real.sqrt E
  have hL : 0 < L := lt_of_lt_of_le hb hbL
  have hRadiusPos : ∀ x ∈ Set.Icc b L, 0 < x := by
    intro x hx
    exact lt_of_lt_of_le hb hx.1
  have hRadiusNonneg : ∀ x ∈ Set.Icc b L, 0 ≤ x := by
    intro x hx
    exact (hRadiusPos x hx).le
  have hRadialIntegral :
      (∫ x in b..L, x^(-(3:ℝ))) =
        (b^(-(2:ℝ))-L^(-(2:ℝ)))/2 := by
    have hPrimitive := intervalIntegral_weighted_radius_rpow
      (r := fun x : ℝ => x) (w := fun _ : ℝ => (1:ℝ))
      (q := 0) hbL continuousOn_id continuousOn_const hRadiusPos
      (fun x _ => hasDerivWithinAt_id (x := x) (s := Set.Icc b L))
      (by norm_num : (0:ℝ)<2)
    simpa only [one_mul, show (0:ℝ)-3=-(3:ℝ) by norm_num,
      show (0:ℝ)-2=-(2:ℝ) by norm_num,
      show (2:ℝ)-0=2 by norm_num] using hPrimitive
  have hPowerSquare : ∀ x ∈ Set.Icc b L,
      (x^(-(3:ℝ)/2))^2 = x^(-(3:ℝ)) := by
    intro x hx
    have hx0 : 0 ≤ x := hRadiusNonneg x hx
    calc
      (x^(-(3:ℝ)/2))^2 = x^((-(3:ℝ)/2)*2) :=
        (Real.rpow_mul_natCast hx0 (-(3:ℝ)/2) 2).symm
      _ = x^(-(3:ℝ)) := by congr 1; norm_num
  have hProfileIntegral :
      (∫ x in b..L, (A*x^(-(3:ℝ)/2))^2) =
        A^2*(∫ x in b..L, x^(-(3:ℝ))) := by
    calc
      (∫ x in b..L, (A*x^(-(3:ℝ)/2))^2) =
          ∫ x in b..L, A^2*x^(-(3:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxIcc : x ∈ Set.Icc b L := by
          simpa only [Set.uIcc_of_le hbL] using hx
        change (A*x^(-(3:ℝ)/2))^2 = A^2*x^(-(3:ℝ))
        rw [mul_pow, hPowerSquare x hxIcc]
      _ = A^2*(∫ x in b..L, x^(-(3:ℝ))) := by
        rw [intervalIntegral.integral_const_mul]
  have hAsquare : A^2 = C^2*M^2*E := by
    dsimp [A]
    rw [mul_pow, mul_pow, Real.sq_sqrt hE]
  have hbInv : b^(-(2:ℝ)) = (b^2)⁻¹ := by
    rw [Real.rpow_neg hb.le (2:ℝ), Real.rpow_two]
  have hInvTailNonneg : 0 ≤ L^(-(2:ℝ)) :=
    Real.rpow_nonneg hL.le (-(2:ℝ))
  have hRadialIntegralBound :
      (b^(-(2:ℝ))-L^(-(2:ℝ)))/2 ≤ 1/(2*b^2) := by
    rw [hbInv]
    calc
      ((b^2)⁻¹-L^(-(2:ℝ)))/2 ≤ (b^2)⁻¹/2 := by
        exact div_le_div_of_nonneg_right
          (sub_le_self _ hInvTailNonneg) (by norm_num)
      _ = 1/(2*b^2) := by
        field_simp [ne_of_gt hb]
        <;> ring
  have hAsquareNonneg : 0 ≤ A^2 := sq_nonneg A
  calc
    (∫ R in b..L, (C*M*Real.sqrt E * R^(-(3:ℝ)/2))^2) =
        ∫ R in b..L, (A*R^(-(3:ℝ)/2))^2 := by
          rfl
    _ = A^2*(∫ x in b..L, x^(-(3:ℝ))) := hProfileIntegral
    _ = A^2*((b^(-(2:ℝ))-L^(-(2:ℝ)))/2) := by
          rw [hRadialIntegral]
    _ ≤ A^2*(1/(2*b^2)) :=
          mul_le_mul_of_nonneg_left hRadialIntegralBound hAsquareNonneg
    _ = C^2*M^2*E/(2*b^2) := by
          rw [hAsquare]
          ring

end ExtensionPrinciple.Proofs
