import ExtensionPrinciple.Proofs.ClosedCoordinateInverse
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Exact extended-real variation invariance under a certified coordinate
inverse, sourceTeX801–850,1199–1211. No finiteness or real conversion assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual inverse is strictly increasing on its certified image. -/
theorem closedIntervalCoordinateInverse_strictMonoOn {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b)) :
    StrictMonoOn (closedIntervalCoordinateInverse a b f) (Set.Icc (f a) (f b)) := by
  have hData := closedIntervalCoordinateInverse_properties hab hf hStrict
  intro x hx y hy hxy
  by_contra h
  have hle : closedIntervalCoordinateInverse a b f y ≤ closedIntervalCoordinateInverse a b f x :=
    le_of_not_gt h
  have h := hStrict.monotoneOn (hData.2.1 y hy) (hData.2.1 x hx) hle
  rw [hData.2.2.2 y hy,hData.2.2.2 x hx] at h
  exact (not_le_of_gt hxy) h

/-- Extended-real total variation is unchanged on the exact corresponding
intervals; this includes infinite variation without converting it to a real. -/
theorem coordinate_inverse_variation_transport {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b)) :
    eVariationOn (fun y => g (closedIntervalCoordinateInverse a b f y)) (Set.Icc (f a) (f b)) =
      eVariationOn g (Set.Icc a b) := by
  have hData := closedIntervalCoordinateInverse_properties hab hf hStrict
  have hImage : closedIntervalCoordinateInverse a b f '' Set.Icc (f a) (f b) = Set.Icc a b := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact hData.2.1 y hy
    · intro x hx
      refine ⟨f x,?_,hData.2.2.1 x hx⟩
      rw [←hData.1]
      exact ⟨x,hx,rfl⟩
  have h := eVariationOn.comp_eq_of_monotoneOn g (closedIntervalCoordinateInverse a b f)
    (closedIntervalCoordinateInverse_strictMonoOn hab hf hStrict).monotoneOn
  rw [hImage] at h
  exact h

end ExtensionPrinciple.Proofs
