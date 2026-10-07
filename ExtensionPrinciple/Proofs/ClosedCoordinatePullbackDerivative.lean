import ExtensionPrinciple.Proofs.ClosedCoordinateInverseRegularity

/-! Radius-coordinate recovery for the W derivative, latest TeX1313–1319.
This generic chain rule uses the proved inverse on its exact closed image;
every inverse value consumed belongs to the certified original interval. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem closedIntervalCoordinateInverse_pullback_derivative
    {a b x e : ℝ} {f d w : ℝ → ℝ} {T : Set ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b))
    (hDeriv : ∀ z ∈ Set.Icc a b, HasDerivWithinAt f (d z) (Set.Icc a b) z)
    (hd : ContinuousOn d (Set.Icc a b))
    (hNonzero : ∀ z ∈ Set.Icc a b, d z ≠ 0)
    (hT : T ⊆ Set.Icc a b) (hx : x ∈ T)
    (hw : HasDerivWithinAt w e T x) :
    HasDerivWithinAt (fun y => w (closedIntervalCoordinateInverse a b f y))
      (e/d x) (f '' T) (f x) := by
  let inv := closedIntervalCoordinateInverse a b f
  have hProps := closedIntervalCoordinateInverse_properties hab hf hStrict
  have hLeft : inv (f x) = x := hProps.2.2.1 x (hT hx)
  have hImage : f '' T ⊆ Set.Icc (f a) (f b) := by
    rintro y ⟨z,hz,rfl⟩
    rw [← hProps.1]
    exact ⟨z,hT hz,rfl⟩
  have hMaps : Set.MapsTo inv (f '' T) T := by
    rintro y ⟨z,hz,rfl⟩
    have hInv : inv (f z) = z := hProps.2.2.1 z (hT hz)
    rw [hInv]
    exact hz
  have hInverse :=
    (closedIntervalCoordinateInverse_calculus hab hf hStrict hDeriv hd hNonzero).1
      (f x) (hImage ⟨x,hx,rfl⟩)
  change HasDerivWithinAt inv (d (inv (f x)))⁻¹
    (Set.Icc (f a) (f b)) (f x) at hInverse
  rw [hLeft] at hInverse
  have hW : HasDerivWithinAt w e T (inv (f x)) := by
    rw [hLeft]
    exact hw
  have hChain := hW.comp (f x) (hInverse.mono hImage) hMaps
  convert hChain using 1 <;> first | rfl | simp only [div_eq_mul_inv]

end ExtensionPrinciple.Proofs
