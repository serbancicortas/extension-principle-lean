import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingWaveIntegral
import ExtensionPrinciple.Proofs.CylinderRadialCoordinateCalculus
import ExtensionPrinciple.Proofs.ClosedCoordinatePullbackDerivative
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import ExtensionPrinciple.Proofs.SidewaysChartFirstDerivatives

/-! The actual incoming radial derivative of the scalar in the small-mass
Volterra region, latest TeX 1342–1351. The source integral identity gives the
incoming numerator before the already-proved inverse-coordinate chain rule. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_smallMassVolterraRegion_shiftedScalar_radial_derivative
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (c : ℝ)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    let S := smallMassVolterraRegion ui F C K b0
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let rate := fun x => radiusCylinderIncomingRate F C
      (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C x)
    let R := radiusCylinderChartRadialBoundary F C c
    HasDerivWithinAt
      (fun r => radiusCylinderChartShiftedScalar F C c s
        (closedIntervalCoordinateInverse γ s row r))
      ((R t - ∫ σ in t..s,
        radiusCylinderChartWavePotential F C σ t *
          radiusCylinderChartShiftedScalar F C c σ t)/rate t)
      (row '' {x | (s,x) ∈ S}) (row t) := by
  let S := smallMassVolterraRegion ui F C K b0
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let rate := fun x => radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C x)
  let R := radiusCylinderChartRadialBoundary F C c
  change HasDerivWithinAt
    (fun r => radiusCylinderChartShiftedScalar F C c s
      (closedIntervalCoordinateInverse γ s row r))
    ((R t - ∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t *
        radiusCylinderChartShiftedScalar F C c σ t)/rate t)
    (row '' {x | (s,x) ∈ S}) (row t)

  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hRowData := radiusCylinder_chart_radial_coordinate_calculus hSource hC hChart.1
  rcases hRowData with ⟨hGammaS,_hZero,_hEnd,hRowCont,hRowStrict,hRowDerivative,hRateCont⟩
  have hSliceEq : radiusCylinderChartTSlice (originalTriangle ui) F C s =
      Set.Icc γ s := by
    simpa only [γ] using
      (radiusCylinder_chartAxis_timeSlice hSource hC s hChart.1).2
  have hSliceSubset : {x | (s,x) ∈ S} ⊆
      radiusCylinderChartTSlice (originalTriangle ui) F C s := by
    intro x hx
    rw [hSliceEq]
    have hX :=
      (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s x).mp hx.1
    exact ⟨hX.2.1,hX.2.2⟩
  have hRowSubset : {x | (s,x) ∈ S} ⊆ Set.Icc γ s := by
    intro x hx
    rw [← hSliceEq]
    exact hSliceSubset hx
  have hRegionFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hOff : radiusCylinderChartInverse F C (s,t) ∈ (originalTriangle ui).offAxis :=
    hRegionFields.2.1 (s,t) hp
  have hPartial := radiusCylinder_chartShiftedScalar_partialDerivatives
    hSource hC c s t hp.1 hOff
  have hTIntegral := source_smallMassVolterraRegion_T_integral
    hSource hC hK hb0 c hp
  have htNonneg : 0 ≤ t :=
    (mul_nonneg (zero_le_one.trans hK) hC.2.1.le).trans hp.2.1
  have htUpper : t ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hChart.2.2.trans hChart.1.2
  have hBoundary := radiusCylinder_chart_sideways_boundary hSource hC c
    ⟨htNonneg,htUpper⟩
  have hIncomingDerivative : HasDerivWithinAt
      (fun x => radiusCylinderChartShiftedScalar F C c s x)
      (R t - ∫ σ in t..s,
        radiusCylinderChartWavePotential F C σ t *
          radiusCylinderChartShiftedScalar F C c σ t)
      {x | (s,x) ∈ S} t := by
    have hValue : radiusCylinderChartShiftedScalarT F C c s t =
        R t - ∫ σ in t..s,
          radiusCylinderChartWavePotential F C σ t *
            radiusCylinderChartShiftedScalar F C c σ t := by
      rw [hBoundary.2.1] at hTIntegral
      simpa only [R] using hTIntegral
    exact (hPartial.2.congr_deriv hValue).mono hSliceSubset

  have hRate : ContinuousOn rate (Set.Icc γ s) := by
    simpa only [rate] using hRateCont
  have hRateNe : ∀ x ∈ Set.Icc γ s, rate x ≠ 0 := by
    intro x hx
    exact ne_of_gt (hRowDerivative x hx).2
  exact closedIntervalCoordinateInverse_pullback_derivative hGammaS hRowCont hRowStrict
    (fun x hx => (hRowDerivative x hx).1) hRate hRateNe hRowSubset hp hIncomingDerivative

end ExtensionPrinciple.Proofs
