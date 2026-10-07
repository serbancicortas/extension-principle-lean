import ExtensionPrinciple.Proofs.ReducedIdentities
import ExtensionPrinciple.Internal.CylinderChart

/-! Shared actual initial incoming-ray containment for the collar proof,
latest TeX 958–967,979–1004. Radius monotonicity is internally proved;
regular-axis endpoints are included without asserting singular laws there. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Every earlier point of a certified initial incoming ray stays in the
same cylinder, with radius between its endpoint value and the outer radius. -/
theorem source_radiusCylinder_initialRay_segment_geometry
    {ui u : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hp : (u,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C) :
    ∀ s ∈ Set.Icc C.a0 u,
      (s,C.boundary C.a0) ∈ (originalTriangle ui).points ∧
      (s,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C ∧
      F.r u (C.boundary C.a0) ≤ F.r s (C.boundary C.a0) ∧
      F.r s (C.boundary C.a0) ≤ C.radius := by
  have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords := (originalTriangle_offAxis_mem_iff ui
    (C.a0,C.boundary C.a0)).mp hStart.1
  have hEndCoords := (originalTriangle_mem_iff ui (u,C.boundary C.a0)).mp hp.1
  have hu := hp.2.1
  have hAnti := radius_incoming_strictAntiOn hSource hStartCoords.1 hu.1
    hEndCoords.2.1 hStartCoords.2.2 hEndCoords.2.2.1
  intro s hs
  have hPoint : (s,C.boundary C.a0) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (s,C.boundary C.a0)).mpr
      ⟨hStartCoords.1.trans hs.1,hs.2.trans hEndCoords.2.1,
        hs.2.trans_lt hEndCoords.2.2.1,hStartCoords.2.2⟩
  have hLower := hAnti.antitoneOn hs ⟨hu.1,le_rfl⟩ hs.2
  have hUpper := hAnti.antitoneOn ⟨le_rfl,hu.1⟩ hs hs.1
  rw [hStart.2] at hUpper
  exact ⟨hPoint,⟨hPoint,⟨hs.1,hs.2.trans hu.2⟩,hUpper⟩,hLower,hUpper⟩

end ExtensionPrinciple.Proofs
