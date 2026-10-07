import ExtensionPrinciple.Proofs.BoundaryTime
import Mathlib.Topology.Order.IntermediateValue

/-! Each time between the endpoint clock values is attained exactly once on
the actual cylinder interval. This is internal clock-level well-definedness,
from the source clock calculus and its strict monotonicity. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- A valid cylinder's boundary clock has a unique level point on every
ordered closed subinterval. -/
theorem radiusCylinder_boundaryTime_level_existsUnique
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {a b q : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (ha : a ∈ Set.Icc C.a0 C.a1) (hb : b ∈ Set.Icc C.a0 C.a1)
    (hab : a ≤ b)
    (hqLower : radiusCylinderBoundaryTime F C a ≤ q)
    (hqUpper : q ≤ radiusCylinderBoundaryTime F C b) :
    ∃! t : ℝ, t ∈ Set.Icc a b ∧ radiusCylinderBoundaryTime F C t = q := by
  have hClock := radiusCylinder_boundaryTime_calculus hSource hC
  have hSub : Set.Icc a b ⊆ Set.Icc C.a0 C.a1 :=
    Set.Icc_subset_Icc ha.1 hb.2
  have hContinuous : ContinuousOn (radiusCylinderBoundaryTime F C) (Set.Icc a b) :=
    hClock.2.1.continuousOn.mono hSub
  obtain ⟨t, ht, hLevel⟩ :=
    intermediate_value_Icc hab hContinuous ⟨hqLower, hqUpper⟩
  refine ⟨t, ⟨ht, hLevel⟩, ?_⟩
  intro s hs
  have hsOuter : s ∈ Set.Icc C.a0 C.a1 := hSub hs.1
  have htOuter : t ∈ Set.Icc C.a0 C.a1 := hSub ht
  by_contra hNe
  rcases lt_or_gt_of_ne hNe with hst | hts
  · have hStrict := hClock.2.2 hsOuter htOuter hst
    rw [hs.2, hLevel] at hStrict
    exact (lt_irrefl q) hStrict
  · have hStrict := hClock.2.2 htOuter hsOuter hts
    rw [hLevel, hs.2] at hStrict
    exact (lt_irrefl q) hStrict

end ExtensionPrinciple.Proofs
