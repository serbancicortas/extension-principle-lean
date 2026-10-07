import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Closed-interval substitution for P07 boundary measures, sourceTeX801–850.
Coordinate and integrand regularity are calculus premises discharged internally
from source fields and the certified chart when used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Continuous interval integrands transform with the prescribed coordinate
density, using only within-derivatives on the actual closed interval. -/
theorem coordinate_integral_transport {a b : ℝ} {f d g : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hd : ContinuousOn d (Set.Icc a b))
    (hD : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (d x) (Set.Icc a b) x)
    (hg : ContinuousOn g (f '' Set.Icc a b)) :
    (∫ x in a..b, g (f x) * d x) = ∫ y in f a..f b, g y := by
  have hRight : ∀ x ∈ Set.Ioo (min a b) (max a b),
      HasDerivWithinAt f (d x) (Set.Ioi x) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo a b := by simpa only [min_eq_left hab.le,max_eq_right hab.le] using hx
    exact ((hD x (Set.Ioo_subset_Icc_self hx')).hasDerivAt
      (Icc_mem_nhds hx'.1 hx'.2)).hasDerivWithinAt
  have hU : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  exact intervalIntegral.integral_comp_mul_deriv''
    (by simpa only [hU] using hf) hRight
    (by simpa only [hU] using hd) (by simpa only [hU] using hg)

end ExtensionPrinciple.Proofs
