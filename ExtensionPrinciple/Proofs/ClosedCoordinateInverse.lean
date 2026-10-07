import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Generic inverse calculus infrastructure for a strictly increasing
continuous coordinate on a closed interval. Source: latest TeX 824–850. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Literal inverse of a coordinate on its actual closed interval of definition. -/
def closedIntervalCoordinateInverse (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn f (Set.Icc a b)

/-- The concrete inverse has the exact closed image, interval membership, and
both inverse identities on the certified image. -/
theorem closedIntervalCoordinateInverse_properties {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b)) :
    (Set.image f (Set.Icc a b) = Set.Icc (f a) (f b)) ∧
    (∀ y ∈ Set.Icc (f a) (f b),
      closedIntervalCoordinateInverse a b f y ∈ Set.Icc a b) ∧
    (∀ x ∈ Set.Icc a b,
      closedIntervalCoordinateInverse a b f (f x) = x) ∧
    (∀ y ∈ Set.Icc (f a) (f b),
      f (closedIntervalCoordinateInverse a b f y) = y) := by
  let I := Set.Icc a b
  let J := Set.Icc (f a) (f b)
  have hImage : Set.image f I = J :=
    hf.image_Icc_of_monotoneOn hab.le hStrict.monotoneOn
  have hSurj : Set.SurjOn f I J := by
    intro y hy
    rw [hImage]
    exact hy
  have hMap : Set.MapsTo (closedIntervalCoordinateInverse a b f) J I :=
    hSurj.mapsTo_invFunOn
  have hLeft : Set.LeftInvOn (closedIntervalCoordinateInverse a b f) f I :=
    hStrict.injOn.leftInvOn_invFunOn
  have hRight : Set.RightInvOn (closedIntervalCoordinateInverse a b f) f J :=
    hSurj.rightInvOn_invFunOn
  refine ⟨hImage, ?_, ?_, ?_⟩
  · intro y hy
    exact hMap hy
  · intro x hx
    exact hLeft hx
  · intro y hy
    exact hRight hy

/-- The concrete inverse is continuous on the exact closed image interval. -/
theorem closedIntervalCoordinateInverse_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b)) :
    ContinuousOn (closedIntervalCoordinateInverse a b f)
      (Set.Icc (f a) (f b)) := by
  let I := Set.Icc a b
  let J := Set.Icc (f a) (f b)
  obtain ⟨hImage, hMap, hLeft, hRight⟩ :=
    closedIntervalCoordinateInverse_properties hab hf hStrict
  let e : I ≃ J := {
    toFun := fun x => ⟨f x, by
      dsimp [J]
      rw [← hImage]
      exact ⟨x, x.property, rfl⟩⟩
    invFun := fun y => ⟨closedIntervalCoordinateInverse a b f y, hMap y y.property⟩
    left_inv := fun x => Subtype.ext (hLeft x x.property)
    right_inv := fun y => Subtype.ext (hRight y y.property) }
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have he : Continuous e := hf.domRestrict.subtype_mk _
  have hInverse : Continuous (fun y : J => closedIntervalCoordinateInverse a b f y) :=
    he.continuous_symm_of_equiv_compact_to_t2.subtype_val
  exact continuousOn_iff_continuous_domRestrict.mpr hInverse

end ExtensionPrinciple.Proofs
