import ExtensionPrinciple.Proofs.ClosedCoordinateInverseRegularity

/-! Characteristic derivative transport by an actual interval inverse,
source TeX831–844. The original derivative and coordinate conditions are
calculus inputs for internal application, never new root hypotheses. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Pulling a one-variable characteristic trace through the certified inverse
changes its derivative by the reciprocal coordinate density, at both endpoints. -/
theorem coordinate_inverse_derivative_transport {a b : ℝ}
    {f d g q : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b))
    (hDeriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (d x) (Set.Icc a b) x)
    (hd : ContinuousOn d (Set.Icc a b))
    (hNonzero : ∀ x ∈ Set.Icc a b, d x ≠ 0)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g (q x) (Set.Icc a b) x)
    {y : ℝ} (hy : y ∈ Set.Icc (f a) (f b)) :
    HasDerivWithinAt (fun z => g (closedIntervalCoordinateInverse a b f z))
      (q (closedIntervalCoordinateInverse a b f y) /
        d (closedIntervalCoordinateInverse a b f y))
      (Set.Icc (f a) (f b)) y := by
  have hMap := (closedIntervalCoordinateInverse_properties hab hf hStrict).2.1
  have hInv := (closedIntervalCoordinateInverse_calculus hab hf hStrict hDeriv hd hNonzero).1 y hy
  have hComp := (hg _ (hMap y hy)).comp y hInv hMap
  simpa only [Function.comp_def,div_eq_mul_inv] using hComp

end ExtensionPrinciple.Proofs
