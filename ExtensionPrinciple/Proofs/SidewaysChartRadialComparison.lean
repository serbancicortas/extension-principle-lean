import ExtensionPrinciple.Proofs.SidewaysChartComparison
import ExtensionPrinciple.Proofs.SidewaysChartOutgoingIntegral

/-! The actual positive-part radial comparison on the stopped chart,
latest TeX1134–1140. Positivity is obtained from the proven forcing comparison;
no scalar or mass estimate is added to the frozen source hypotheses. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_stopped_chart_radial_positive_part
    {ui U q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ)
    (hq : 0 ≤ q)
    (hForcing : ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      q ≤ radiusCylinderChartShiftedBoundary F C c p.1 -
        ∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ) :
    ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      max (alphaRatio F (radiusCylinderOutgoingTimeInverse F C p.1)
        (radiusCylinderIncomingTimeInverse F C p.2)-c) 0 ≤
      |radiusCylinderChartRadialBoundary F C c p.2| /
        radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C p.1)
          (radiusCylinderIncomingTimeInverse F C p.2) := by
  have hPositive := source_radiusCylinder_stopped_chart_positive_forcing
    hSource hC hEnd hEndOff c hq hForcing
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hFields := source_radiusCylinder_stopped_chart_fields hSource hC hEnd hEndOff c
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  intro p hp
  let u := radiusCylinderOutgoingTimeInverse F C p.1
  let v := radiusCylinderIncomingTimeInverse F C p.2
  let rate := radiusCylinderIncomingRate F C u v
  have hCert := hStop.2 p hp
  have hInRange := hProps.2.2.2.1 p.2 hCert.2.1.2.1
  have hEntryPos : 0 < radiusCylinderEntryDensityExtension F C v :=
    ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1 v hInRange.2).2
  have hLamPos : 0 < F.lambda u v := (hSource.2.2.1 _ hCert.2.2.1.1).1
  have hRatePos : 0 < rate := div_pos hLamPos hEntryPos
  have hIntegralNonneg : 0 ≤ ∫ x in p.2..p.1,
      radiusCylinderChartWavePotential F C x p.2 *
        radiusCylinderChartShiftedScalar F C c x p.2 := by
    apply intervalIntegral.integral_nonneg hp.2.1
    intro x hx
    have hxTriangle : (x,p.2) ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U) :=
      ⟨hp.1,hx.1,hx.2.trans hp.2.2⟩
    exact mul_nonneg (hFields.2.2 (x,p.2) hxTriangle)
      (hq.trans (hPositive (x,p.2) hxTriangle))
  have hIntegral := source_radiusCylinder_stopped_chart_T_integral hSource hC hEnd hEndOff c hp
  have hTle : radiusCylinderChartShiftedScalarT F C c p.1 p.2 ≤
      radiusCylinderChartRadialBoundary F C c p.2 := by
    rw [hIntegral]
    exact sub_le_self _ hIntegralNonneg
  have hRadial : radiusCylinderChartShiftedScalarT F C c p.1 p.2 / rate =
      alphaRatio F u v-c := by
    dsimp [u,v] at hLamPos hEntryPos
    dsimp [radiusCylinderChartShiftedScalarT,rate,radiusCylinderIncomingRate,u,v,alphaRatio,alpha]
    field_simp [ne_of_gt hLamPos,ne_of_gt hEntryPos]
    ring
  rw [← hRadial]
  apply max_le
  · exact div_le_div_of_nonneg_right
      (hTle.trans (le_abs_self _)) hRatePos.le
  · exact div_nonneg (abs_nonneg _) hRatePos.le

end ExtensionPrinciple.Proofs
