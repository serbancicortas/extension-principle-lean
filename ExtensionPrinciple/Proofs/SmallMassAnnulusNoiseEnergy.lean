import ExtensionPrinciple.Proofs.WeightedRadiusPrimitive
import Mathlib.Tactic

/-! The remainder contribution to the radial noise energy, latest TeX
1388–1394. This is an ordinary one-dimensional integral computation on
`[32 M, 64 M]`; the source-facing argument supplies its pointwise remainder
bound and the nonnegative observation energy separately. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Integrating the square of the literal `C M √E r^(-3/2)` remainder
profile over the source annulus gives a constant times `C² E`. -/
theorem intervalIntegral_remainder_profile_sq_le
    {M E C : ℝ} (hM : 0 < M) (hE : 0 ≤ E) :
    (∫ R in (32*M)..(64*M),
      (C*M*Real.sqrt E * R ^ (-(3:ℝ)/2))^2) ≤
      (3/8192:ℝ)*C^2*E := by
  let a : ℝ := 32*M
  let b : ℝ := 64*M
  let A : ℝ := C*M*Real.sqrt E
  have hab : a ≤ b := by
    dsimp [a,b]
    nlinarith
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hRpos : ∀ x ∈ Set.Icc a b, 0 < x := by
    intro x hx
    exact lt_of_lt_of_le ha hx.1
  have hIntegralPower :
      (∫ x in a..b, x ^ (-(3:ℝ))) = (3:ℝ)/(8192*M^2) := by
    have hPrimitive := intervalIntegral_weighted_radius_rpow
      (r := fun x : ℝ => x) (w := fun _ : ℝ => (1:ℝ))
      (q := 0) hab continuousOn_id continuousOn_const
      hRpos (fun x _ => hasDerivWithinAt_id x (Set.Icc a b))
      (by norm_num : (0:ℝ)<2)
    have hPrimitive' :
        (∫ x in a..b, x ^ (-(3:ℝ))) =
          (a ^ (-(2:ℝ)) - b ^ (-(2:ℝ))) / 2 := by
      simpa only [one_mul, show (0:ℝ)-3=-(3:ℝ) by norm_num,
        show (0:ℝ)-2=-(2:ℝ) by norm_num,
        show (2:ℝ)-0=2 by norm_num] using hPrimitive
    have hAneg : a ^ (-(2:ℝ)) = (a^(2:ℝ))⁻¹ :=
      Real.rpow_neg ha.le (2:ℝ)
    have hBneg : b ^ (-(2:ℝ)) = (b^(2:ℝ))⁻¹ :=
      Real.rpow_neg hb.le (2:ℝ)
    rw [hPrimitive', hAneg, hBneg, Real.rpow_two, Real.rpow_two]
    dsimp [a,b]
    field_simp [ne_of_gt hM]
    ring
  have hPowerSquare : ∀ x ∈ Set.Icc a b,
      (x ^ (-(3:ℝ)/2))^2 = x ^ (-(3:ℝ)) := by
    intro x hx
    have hx0 : 0 ≤ x := (hRpos x hx).le
    calc
      (x ^ (-(3:ℝ)/2))^2 = x ^ ((-(3:ℝ)/2)*2) :=
        (Real.rpow_mul_natCast hx0 (-(3:ℝ)/2) 2).symm
      _ = x ^ (-(3:ℝ)) := by congr 1; norm_num
  have hProfileIntegral :
      (∫ x in a..b, (A*x^(-(3:ℝ)/2))^2) =
        A^2 * (∫ x in a..b, x^(-(3:ℝ))) := by
    calc
      (∫ x in a..b, (A*x^(-(3:ℝ)/2))^2) =
          ∫ x in a..b, A^2*x^(-(3:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxIcc : x ∈ Set.Icc a b := by
          simpa only [Set.uIcc_of_le hab] using hx
        change (A*x^(-(3:ℝ)/2))^2 = A^2*x^(-(3:ℝ))
        rw [mul_pow, hPowerSquare x hxIcc]
      _ = A^2 * (∫ x in a..b, x^(-(3:ℝ))) := by
        rw [intervalIntegral.integral_const_mul]
  have hAsquare : A^2 = C^2*M^2*E := by
    dsimp [A]
    rw [mul_pow, mul_pow, Real.sq_sqrt hE]
  have hExact :
      (∫ x in a..b, (A*x^(-(3:ℝ)/2))^2) =
        (3/8192:ℝ)*C^2*E := by
    rw [hProfileIntegral, hIntegralPower, hAsquare]
    field_simp [ne_of_gt hM]
  simpa only [a,b,A] using hExact.le

end ExtensionPrinciple.Proofs
