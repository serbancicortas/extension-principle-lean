import ExtensionPrinciple.Proofs.IncomingGeometryRadiusLower
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity

/-! Backwards small-exterior control on the initial incoming cylinder rays.
Source: latest TeX 1749–1751 and 1779. The exterior smallness premise is a
local condition to be supplied by the later crossing argument, not a frozen
source hypothesis. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On an actual radius cylinder, the part of an incoming ray before its
boundary point remains outside the cylinder radius. Thus any local exterior
smallness condition applies to the whole segment. The produced geometry also
gives linear growth of the radius when moving backwards along that ray. -/
theorem source_smallExterior_cylinder_incoming_segment
    {ui ℓ Λ κ ε : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hExterior : ∀ t v, (t,v) ∈ (originalTriangle ui).points →
      t ∈ Set.Icc C.a0 C.a1 → C.radius ≤ F.r t v → mu F t v ≤ ε) :
    ∀ u, u ∈ Set.Icc C.a0 C.a1 →
      ( (∀ s, s ∈ Set.Icc C.a0 u →
          (s,C.boundary u) ∈ (originalTriangle ui).offAxis ∧
          C.radius ≤ F.r s (C.boundary u) ∧
          mu F s (C.boundary u) ≤ ε) ∧
        C.radius + ℓ * (u-C.a0) ≤ F.r C.a0 (C.boundary u)) := by
  have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords :=
    (originalTriangle_offAxis_mem_iff ui (C.a0,C.boundary C.a0)).mp hStart.1
  intro u hu
  have hBoundary := hC.2.2 u hu
  have hBoundaryCoords :=
    (originalTriangle_offAxis_mem_iff ui (u,C.boundary u)).mp hBoundary.1
  have huNeg : u < 0 :=
    lt_of_lt_of_le hBoundaryCoords.2.1 hBoundaryCoords.2.2
  have hAnti := source_radius_incoming_strictAntiOn_domain hSource
    hStartCoords.1 hu.1 hBoundaryCoords.2.1.le hBoundaryCoords.2.2 huNeg
  have hGrowth := source_incoming_radius_linear_lower hSource hGeometry
    hStartCoords.1 hu.1 hBoundaryCoords.2.1.le hBoundaryCoords.2.2 huNeg
  rw [hBoundary.2] at hGrowth
  refine ⟨?_,hGrowth⟩
  intro s hs
  have hOff : (s,C.boundary u) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (s,C.boundary u)).mpr
      ⟨hStartCoords.1.trans hs.1,
        lt_of_le_of_lt hs.2 hBoundaryCoords.2.1,
        hBoundaryCoords.2.2⟩
  have hPoint : (s,C.boundary u) ∈ (originalTriangle ui).points := hOff.1
  have hRadiusOrder := hAnti.antitoneOn hs ⟨hu.1,le_rfl⟩ hs.2
  have hRadiusLower : C.radius ≤ F.r s (C.boundary u) := by
    rw [← hBoundary.2]
    exact hRadiusOrder
  have hMuSmall := hExterior s (C.boundary u) hPoint ⟨hs.1,hs.2.trans hu.2⟩
    hRadiusLower
  exact ⟨hOff,hRadiusLower,hMuSmall⟩

end ExtensionPrinciple.Proofs
