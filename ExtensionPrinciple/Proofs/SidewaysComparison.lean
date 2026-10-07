import ExtensionPrinciple.Proofs.SidewaysChartMassBound
import ExtensionPrinciple.Proofs.SidewaysChartEndpoints

/-! P10 source-local comparison closure. Latest TeX1107–1149.
The conditional boundary forcing is produced in P11 and in each later use;
it is not a new hypothesis of either frozen root or keystone. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_sideways_comparison
    {ui U κ K q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ)
    (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hForcing : ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      q ≤ radiusCylinderChartShiftedBoundary F C c p.1 -
        ∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ) :
    (∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      q ≤ radiusCylinderChartShiftedScalar F C c p.1 p.2) ∧
    (∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      max (alphaRatio F (radiusCylinderOutgoingTimeInverse F C p.1)
        (radiusCylinderIncomingTimeInverse F C p.2)-c) 0 ≤
        |radiusCylinderChartRadialBoundary F C c p.2| /
          radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C p.1)
            (radiusCylinderIncomingTimeInverse F C p.2)) ∧
    ((∫ t in 0..radiusCylinderBoundaryTime F C U,
      (max (alphaRatio F U (radiusCylinderIncomingTimeInverse F C t)-c) 0)^2 *
        radiusCylinderIncomingRate F C U (radiusCylinderIncomingTimeInverse F C t)) ≤
      K * Internal.boundaryObservation F C c C.a0 C.a1) ∧
    κ*q^2/4 * (1/F.r U (C.boundary C.a0)-1/C.radius) -
      K/2 * Internal.boundaryObservation F C c C.a0 C.a1 ≤ F.m U (C.boundary U) := by
  have hMass := source_radiusCylinder_stopped_chart_mass_lower_bound
    hSource hC hGeometry hEnd hEndOff c hq hκ hForcing
  have hEndpoints := source_radiusCylinder_stopped_chart_endpoints hSource hC hEnd hEndOff
  refine ⟨source_radiusCylinder_stopped_chart_positive_forcing
    hSource hC hEnd hEndOff c hq hForcing,
    source_radiusCylinder_stopped_chart_radial_positive_part
      hSource hC hEnd hEndOff c hq hForcing,
    source_radiusCylinder_stopped_chart_positive_part_energy
      hSource hC hGeometry hEnd hEndOff c hq hForcing,?_⟩
  simpa only [hEndpoints.1,hEndpoints.2.1,hEndpoints.2.2] using hMass

end ExtensionPrinciple.Proofs
