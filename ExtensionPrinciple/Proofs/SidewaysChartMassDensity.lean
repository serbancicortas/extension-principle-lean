import ExtensionPrinciple.Proofs.SidewaysChartComparison
import ExtensionPrinciple.Proofs.SidewaysMassPointwise

/-! Pointwise normalized mass lower bound on the stopped source chart,
latest TeX1143–1148. Geometry and the conditional forcing are predecessor
certificates; this is not a closed threshold-observation theorem. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_stopped_chart_mass_density_lower_bound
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
    ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      κ*q^2/(4*(radiusCylinderChartRadius F C p.1 p.2)^2) -
        (max (alphaRatio F (radiusCylinderOutgoingTimeInverse F C p.1)
          (radiusCylinderIncomingTimeInverse F C p.2)-c) 0)^2/2 ≤
      (1-mu F (radiusCylinderOutgoingTimeInverse F C p.1)
        (radiusCylinderIncomingTimeInverse F C p.2))/2 *
        (scalarRatio F (radiusCylinderOutgoingTimeInverse F C p.1)
          (radiusCylinderIncomingTimeInverse F C p.2))^2 := by
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hPositive := source_radiusCylinder_stopped_chart_positive_forcing
    hSource hC hEnd hEndOff c hq hForcing
  intro p hp
  let u := radiusCylinderOutgoingTimeInverse F C p.1
  let v := radiusCylinderIncomingTimeInverse F C p.2
  have hCert := hStop.2 p hp
  have hr := hSource.2.1.2.2.2.2 _ hCert.2.2.1
  have hSigns := hSource.2.2.1 _ hCert.2.2.1.1
  have hMargin := hGeometry.1 _ hCert.2.1.2.2
  have hLambdaNe : F.lambda u v ≠ 0 := by
    simpa [u, v, radiusCylinderChartInverse] using ne_of_gt hSigns.1
  have hRadiusNe : F.r u v ≠ 0 := by
    simpa [u, v, radiusCylinderChartInverse] using ne_of_gt hr
  dsimp [u, v] at hLambdaNe hRadiusNe
  have hSquare := sideways_mass_density_lower_bound hr hq (hPositive p hp)
    hSigns.2.2.1 hSigns.2.2.2.le hκ hMargin
    (x := alphaRatio F u v-c)
  have hScalar : alphaRatio F u v-c -
      radiusCylinderChartShiftedScalar F C c p.1 p.2 /
        radiusCylinderChartRadius F C p.1 p.2 = scalarRatio F u v := by
    dsimp [alphaRatio,alpha,scalarRatio,radiusCylinderChartShiftedScalar,
      Internal.shiftedScalar,radiusCylinderChartRadius,u,v]
    field_simp [hRadiusNe, hLambdaNe]
    ring_nf
  change κ*q^2/(4*(radiusCylinderChartRadius F C p.1 p.2)^2) -
    (max (alphaRatio F u v-c) 0)^2/2 ≤
    (1-mu F u v)/2 * (alphaRatio F u v-c -
      radiusCylinderChartShiftedScalar F C c p.1 p.2 /
        radiusCylinderChartRadius F C p.1 p.2)^2 at hSquare
  rw [hScalar] at hSquare
  exact hSquare

end ExtensionPrinciple.Proofs
