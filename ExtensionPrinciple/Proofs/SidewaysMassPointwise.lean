import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real square comparison in the final mass estimate, latest TeX1143–1148.
The actual source consumer supplies margin, positivity and scalar bounds. -/
namespace ExtensionPrinciple.Proofs

private theorem shifted_square_lower_bound {x a : ℝ} (ha : 0 ≤ a) :
    a^2/2 - (max x 0)^2 ≤ (x-a)^2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    nlinarith only [sq_nonneg (2*x-a)]
  · rw [max_eq_right (le_of_not_ge hx)]
    nlinarith only [sq_nonneg x, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) ha]

theorem sideways_mass_density_lower_bound
    {x ψ q r μ κ : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hψ : q ≤ ψ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1-μ) :
    κ*q^2/(4*r^2) - (max x 0)^2/2 ≤ (1-μ)/2 * (x-ψ/r)^2 := by
  have hψ0 := hq.trans hψ
  have ha : 0 ≤ ψ/r := div_nonneg hψ0 hr.le
  have hSmall : q/r ≤ ψ/r := div_le_div_of_nonneg_right hψ hr.le
  have hSquare : (q/r)^2 ≤ (ψ/r)^2 :=
    (sq_le_sq₀ (div_nonneg hq hr.le) ha).mpr hSmall
  have hBase := shifted_square_lower_bound (x := x) ha
  have hWeighted := mul_le_mul_of_nonneg_left hBase
    (show 0 ≤ (1-μ)/2 by linarith only [hμ1])
  have hLeading : κ*(q/r)^2 ≤ (1-μ)*(ψ/r)^2 :=
    (mul_le_mul_of_nonneg_left hSquare hκ0).trans
      (mul_le_mul_of_nonneg_right hκ (sq_nonneg _))
  have hPenalty : (1-μ)*(max x 0)^2 ≤ (max x 0)^2 := by
    nlinarith only [hμ0, mul_nonneg hμ0 (sq_nonneg (max x 0))]
  have hFraction : κ*q^2/(4*r^2) = κ*(q/r)^2/4 := by
    field_simp [ne_of_gt hr]
  rw [hFraction]
  nlinarith only [hWeighted,hLeading,hPenalty]

end ExtensionPrinciple.Proofs
