import ExtensionPrinciple.Proofs.SmallObservationEnergyBounds
import ExtensionPrinciple.Proofs.CollarInteriorMassBounds

/-! The source interior mass envelope on every point of the actual cylinder,
latest TeX1184–1189. Outgoing mass monotonicity transfers the proved boundary
energy bound; no interior estimate is a premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_interior_mass_bound
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0) :
    ∀ p ∈ Internal.cylinderPoints (originalTriangle ui) F C,
      0 ≤ F.m p.1 p.2 ∧ F.m p.1 p.2 ≤
        (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0 := by
  have hEnergy := source_radiusCylinder_small_observation_energy_bounds
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  intro p hp
  have hPoint := (originalTriangle_mem_iff ui p).mp hp.1
  have hBoundary := hC.2.2 p.1 hp.2.1
  have hBoundaryPoint := (originalTriangle_mem_iff ui (p.1,C.boundary p.1)).mp hBoundary.1.1
  have hMono := mass_outgoing_monotoneOn hSource hPoint.1 hPoint.2.2.1
  have hToBoundary := hMono ⟨hPoint.2.1,hPoint.2.2.2⟩
    ⟨hBoundaryPoint.2.1,hBoundaryPoint.2.2.2⟩
    (radiusCylinder_point_label_bounds hSource hC hp).2.1
  have hBounds := hEnergy p.1 hp.2.1
  exact ⟨(source_radiusCylinder_interiorMass_collar_bound hSource hC hp).1,
    hToBoundary.trans (hBounds.1.trans hBounds.2.1)⟩

end ExtensionPrinciple.Proofs
