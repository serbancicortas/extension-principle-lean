import ExtensionPrinciple.Proofs.SmallMassVolterraWaveIntegral
import ExtensionPrinciple.Proofs.SidewaysChartBoundary

/-! Original outgoing scalar formula, latest TeX1342–1348. The displayed
boundary coefficient is an actual within-derivative on the certified closed
boundary interval, not a presumed derivative or an inequality for R. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_shiftedBoundary_derivative_formula
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (c : ℝ)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c)
      (radiusCylinderChartShiftedScalarS F C c s t+
        radiusCylinderChartRadialBoundary F C c s-
        ∫ z in t..s, radiusCylinderChartWavePotential F C s z*
          radiusCylinderChartShiftedScalar F C c s z)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s := by
  have hs := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1).1
  have hBoundary := (radiusCylinder_chart_sideways_boundary hSource hC c hs).2.2
  have hIntegral := source_smallMassVolterraRegion_S_integral hSource hC hK hb0 c hp
  apply hBoundary.congr_deriv
  linarith only [hIntegral]

end ExtensionPrinciple.Proofs
