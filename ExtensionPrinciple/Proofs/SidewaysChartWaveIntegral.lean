import ExtensionPrinciple.Proofs.SidewaysChartWaveLaws
import ExtensionPrinciple.Proofs.SidewaysChartDerivativeContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual once-integrated normalized mixed-wave equation, latest
TeX1110–1119. Compactness/source continuity supply integrability. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_radiusCylinder_stopped_chart_S_integral
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ)
    {s t : ℝ} (hp : (s,t) ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) :
    radiusCylinderChartShiftedScalarS F C c s t =
      radiusCylinderChartShiftedScalarS F C c s s +
        ∫ z in t..s, radiusCylinderChartWavePotential F C s z *
          radiusCylinderChartShiftedScalar F C c s z := by
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hFields := source_radiusCylinder_stopped_chart_fields hSource hC hEnd hEndOff c
  have hFirst := source_radiusCylinder_stopped_chart_firstDerivatives_continuousOn
    hSource hC hEnd hEndOff c
  have hSegment : ∀ z ∈ Set.Icc t s,
      (s,z) ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U) :=
    fun z hz => ⟨hp.1.trans hz.1,hz.2,hp.2.2⟩
  have hMap : ContinuousOn (fun z : ℝ => (s,z)) (Set.Icc t s) :=
    continuousOn_const.prodMk continuousOn_id
  have hf := hFirst.1.comp hMap hSegment
  have hV := hFields.2.1.comp hMap hSegment
  have hPsi := hFields.1.comp hMap hSegment
  have hRhs := hV.neg.mul hPsi
  have hDeriv : ∀ z ∈ Set.Ioo t s,
      HasDerivAt (fun z => radiusCylinderChartShiftedScalarS F C c s z)
        (-radiusCylinderChartWavePotential F C s z *
          radiusCylinderChartShiftedScalar F C c s z) z := by
    intro z hz
    have hCert := hStop.2 (s,z) (hSegment z ⟨hz.1.le,hz.2.le⟩)
    have hWithin := (radiusCylinder_chartShiftedScalar_mixedDerivatives
      hSource hC c s z hCert.2.1 hCert.2.2.1).1
    apply hWithin.hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2)
    intro y hy
    exact (hStop.2 (s,y) (hSegment y ⟨hy.1.le,hy.2.le⟩)).2.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hp.2.1 hf hDeriv (hRhs.intervalIntegrable_of_Icc hp.2.1)
  have hEq :
      -(∫ z in t..s, radiusCylinderChartWavePotential F C s z *
        radiusCylinderChartShiftedScalar F C c s z) =
      radiusCylinderChartShiftedScalarS F C c s s-
        radiusCylinderChartShiftedScalarS F C c s t := by
    simpa only [neg_mul,intervalIntegral.integral_neg,Function.comp_apply] using hFTC
  linarith only [hEq]

end ExtensionPrinciple.Proofs
