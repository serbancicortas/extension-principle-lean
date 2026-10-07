import ExtensionPrinciple.Proofs.SmallMassVolterraSourceIdentity
import ExtensionPrinciple.Proofs.SmallObservationBoundaryCoefficient
import ExtensionPrinciple.Proofs.SmallObservationAxisSlope
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! The literal boundary-coefficient decomposition of the source sideways
equation on the actual entered region, latest TeX 1320–1340. The radial
trace is integrated only on source-certified intervals. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_boundaryCoefficient_identity
    {ui κ K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (c : ℝ)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    radiusCylinderChartShiftedScalar F C c s t =
      radiusCylinderBoundaryCoefficient F C c s +
        (∫ σ in radiusCylinderChartAxisTime F C s..t,
          radiusCylinderChartRadialBoundary F C c σ) +
        sidewaysVolterraOperator
          (fun q => radiusCylinderChartWavePotential F C q.1 q.2)
          (fun q => radiusCylinderChartShiftedScalar F C c q.1 q.2) s t := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let γ := radiusCylinderChartAxisTime F C
  let R := radiusCylinderChartRadialBoundary F C c
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hLate : s ∈ Set.Icc (K*C.radius) S := by
    refine ⟨hp.2.1.trans hChart.2.2, hChart.1.2⟩
  have hAxis := source_radiusCylinder_late_axis_slope_calculus hSource hC hGeometry hK
  have hAxisAt := hAxis.2 s (by simpa only [S] using hLate)
  have hGammaNonneg : 0 ≤ γ s := hAxisAt.2.2.2.1
  have hGammaT : γ s ≤ t := hChart.2.1
  have htS : t ≤ S := hChart.2.2.trans hChart.1.2
  have hsS : s ≤ S := hChart.1.2
  have htNonneg : 0 ≤ t := by
    have hL : 0 ≤ K*C.radius := mul_nonneg (zero_le_one.trans hK) hC.2.1.le
    exact hL.trans (hp.2.1)
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hR : ContinuousOn R (Set.Icc 0 S) := by
    simpa only [R,S] using hFields.1
  have hGammaTSub : Set.Icc (γ s) t ⊆ Set.Icc 0 S :=
    Set.Icc_subset_Icc hGammaNonneg htS
  have htSSub : Set.Icc t s ⊆ Set.Icc 0 S :=
    Set.Icc_subset_Icc htNonneg hsS
  have hRadialGammaT : IntervalIntegrable R volume (γ s) t :=
    (hR.mono hGammaTSub).intervalIntegrable_of_Icc hGammaT
  have hRadialTS : IntervalIntegrable R volume t s :=
    (hR.mono htSSub).intervalIntegrable_of_Icc hChart.2.2
  have hAdjacent :
      (∫ σ in γ s..t, R σ) + (∫ σ in t..s, R σ) = ∫ σ in γ s..s, R σ :=
    intervalIntegral.integral_add_adjacent_intervals hRadialGammaT hRadialTS
  have hCoefficient :
      radiusCylinderBoundaryCoefficient F C c s + (∫ σ in γ s..t, R σ) =
        radiusCylinderChartShiftedBoundary F C c s - (∫ σ in t..s, R σ) := by
    change radiusCylinderChartShiftedBoundary F C c s - (∫ σ in γ s..s, R σ) +
        (∫ σ in γ s..t, R σ) =
      radiusCylinderChartShiftedBoundary F C c s - (∫ σ in t..s, R σ)
    rw [← hAdjacent]
    ring
  have hSourceIdentity := source_smallMassVolterraRegion_volterra_identity
    hSource hC hK hb0 c hp
  calc
    radiusCylinderChartShiftedScalar F C c s t =
        radiusCylinderChartShiftedBoundary F C c s - (∫ σ in t..s, R σ) +
          sidewaysVolterraOperator
            (fun q => radiusCylinderChartWavePotential F C q.1 q.2)
            (fun q => radiusCylinderChartShiftedScalar F C c q.1 q.2) s t := by
      simpa only [R] using hSourceIdentity
    _ = radiusCylinderBoundaryCoefficient F C c s + (∫ σ in γ s..t, R σ) +
          sidewaysVolterraOperator
            (fun q => radiusCylinderChartWavePotential F C q.1 q.2)
            (fun q => radiusCylinderChartShiftedScalar F C c q.1 q.2) s t := by
      rw [← hCoefficient]

end ExtensionPrinciple.Proofs
