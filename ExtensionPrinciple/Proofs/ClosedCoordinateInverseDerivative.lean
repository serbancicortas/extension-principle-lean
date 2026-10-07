import ExtensionPrinciple.Proofs.ClosedCoordinateInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Interior inverse derivative for the P07 coordinate construction,
source TeX 824–850. Generic calculus premises are discharged by source time
providers when used; this is not an additional solution hypothesis. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

/-- A prescribed nonzero coordinate slope gives the reciprocal inverse slope
at every interior image point. Both domain memberships are certified. -/
theorem closedIntervalCoordinateInverse_hasDerivAt_interior
    {a b : ℝ} {f d : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b))
    (hDeriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (d x) (Set.Icc a b) x)
    (hNonzero : ∀ x ∈ Set.Icc a b, d x ≠ 0)
    {y : ℝ} (hy : y ∈ Set.Ioo (f a) (f b)) :
    closedIntervalCoordinateInverse a b f y ∈ Set.Ioo a b ∧
    HasDerivAt (closedIntervalCoordinateInverse a b f)
      (d (closedIntervalCoordinateInverse a b f y))⁻¹ y := by
  have hImage := hf.image_Ioo_of_strictMonoOn hab.le hStrict
  obtain ⟨x,hx,hxy⟩ : y ∈ f '' Set.Ioo a b := by
    rw [hImage]
    exact hy
  have hData := closedIntervalCoordinateInverse_properties hab hf hStrict
  have hInv : closedIntervalCoordinateInverse a b f y = x := by
    have h := hData.2.2.1 x (Set.Ioo_subset_Icc_self hx)
    rw [hxy] at h
    exact h
  have hInterior : closedIntervalCoordinateInverse a b f y ∈ Set.Ioo a b := by
    rw [hInv]
    exact hx
  have hInvCont := (closedIntervalCoordinateInverse_continuousOn hab hf hStrict).continuousAt (Icc_mem_nhds hy.1 hy.2)
  have hLocal : ∀ᶠ z in 𝓝 y, f (closedIntervalCoordinateInverse a b f z) = z := by
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
    exact hData.2.2.2 z hz
  have hD := (hDeriv _ (Set.Ioo_subset_Icc_self hInterior)).hasDerivAt
    (Icc_mem_nhds hInterior.1 hInterior.2)
  exact ⟨hInterior, HasDerivAt.of_local_left_inverse hInvCont hD
    (hNonzero _ (Set.Ioo_subset_Icc_self hInterior)) hLocal⟩

end ExtensionPrinciple.Proofs
