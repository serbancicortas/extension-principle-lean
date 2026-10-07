import ExtensionPrinciple.Proofs.CollarRayGeometry
import ExtensionPrinciple.Proofs.CylinderBoundaryContinuity
import ExtensionPrinciple.Proofs.BoundaryLabelInverse

/-! Actual stopped source region for the sideways integrations, latest
TeX1119–1129. Both integration coordinates retain source meaning;
monotonicity, not an assumed cylinder curve property, certifies the region. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual original-label sideways region above the initial incoming
ray and below the actual outer boundary, through a prescribed final u. -/
def radiusCylinderSidewaysRegion (C : Internal.RadiusCylinder) (U : ℝ) : Set Point :=
  {p | p.1 ∈ Set.Icc C.a0 U ∧ C.boundary C.a0 ≤ p.2 ∧ p.2 ≤ C.boundary p.1}

/-- Every point of the actual stopped sideways region is certified off
axis, inside the cylinder, and between the final ray radius and L. -/
theorem source_radiusCylinder_sideways_region_geometry
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    ∀ p ∈ radiusCylinderSidewaysRegion C U,
      p ∈ (originalTriangle ui).offAxis ∧
        p ∈ Internal.cylinderPoints (originalTriangle ui) F C ∧
        F.r U (C.boundary C.a0) ≤ F.r p.1 p.2 ∧ F.r p.1 p.2 ≤ C.radius := by
  have hu := hEnd.2.1
  have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords := (originalTriangle_offAxis_mem_iff ui
    (C.a0,C.boundary C.a0)).mp hStart.1
  have hEndCoords := (originalTriangle_offAxis_mem_iff ui
    (U,C.boundary C.a0)).mp hEndOff
  have hRay := source_radiusCylinder_initialRay_segment_geometry hSource hC hEnd
  intro p hp
  change p.1 ∈ Set.Icc C.a0 U ∧ C.boundary C.a0 ≤ p.2 ∧ p.2 ≤ C.boundary p.1 at hp
  have hTime : p.1 ∈ Set.Icc C.a0 C.a1 := ⟨hp.1.1,hp.1.2.trans hu.2⟩
  have hBoundary := hC.2.2 p.1 hTime
  have hBoundaryCoords := (originalTriangle_offAxis_mem_iff ui
    (p.1,C.boundary p.1)).mp hBoundary.1
  have hBelow : p.1 < C.boundary C.a0 := hp.1.2.trans_lt hEndCoords.2.1
  have hOff : p ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui p).mpr
      ⟨hStartCoords.1.trans hp.1.1,hBelow.trans_le hp.2.1,
        hp.2.2.trans hBoundaryCoords.2.2⟩
  have hOutgoing := (radius_outgoing_strictMonoOn hSource
    hBoundaryCoords.1 (hBoundaryCoords.2.1.trans_le hBoundaryCoords.2.2)).monotoneOn
  have hInitialLabel : C.boundary C.a0 ∈ Set.Icc p.1 0 := ⟨hBelow.le,hStartCoords.2.2⟩
  have hLabel : p.2 ∈ Set.Icc p.1 0 :=
    ⟨hBelow.le.trans hp.2.1,hp.2.2.trans hBoundaryCoords.2.2⟩
  have hBoundaryLabel : C.boundary p.1 ∈ Set.Icc p.1 0 :=
    ⟨hBoundaryCoords.2.1.le,hBoundaryCoords.2.2⟩
  have hLower : F.r U (C.boundary C.a0) ≤ F.r p.1 p.2 :=
    ((hRay p.1 hp.1).2.2.1).trans (hOutgoing hInitialLabel hLabel hp.2.1)
  have hUpper : F.r p.1 p.2 ≤ C.radius := by
    simpa only [hBoundary.2] using hOutgoing hLabel hBoundaryLabel hp.2.2
  exact ⟨hOff,⟨hOff.1,hTime,hUpper⟩,hLower,hUpper⟩

end ExtensionPrinciple.Proofs
