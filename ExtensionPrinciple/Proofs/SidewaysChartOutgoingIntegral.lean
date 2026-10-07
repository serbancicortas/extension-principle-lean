import ExtensionPrinciple.Proofs.SidewaysChartWaveLaws
import ExtensionPrinciple.Proofs.SidewaysChartDerivativeContinuity
import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Once-integrated outgoing first derivative on the actual stopped chart,
latest TeX1134–1140. Source regularity supplies all integral certificates. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_radiusCylinder_stopped_chart_T_integral
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ)
    {s t : ℝ} (hp : (s,t) ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) :
    radiusCylinderChartShiftedScalarT F C c s t = radiusCylinderChartRadialBoundary F C c t -
      ∫ x in t..s, radiusCylinderChartWavePotential F C x t *
        radiusCylinderChartShiftedScalar F C c x t := by
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hFields := source_radiusCylinder_stopped_chart_fields hSource hC hEnd hEndOff c
  have hFirst := source_radiusCylinder_stopped_chart_firstDerivatives_continuousOn
    hSource hC hEnd hEndOff c
  have hSegment : ∀ x ∈ Set.Icc t s,
      (x,t) ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U) :=
    fun x hx => ⟨hp.1,hx.1,hx.2.trans hp.2.2⟩
  have hMap : ContinuousOn (fun x : ℝ => (x,t)) (Set.Icc t s) :=
    continuousOn_id.prodMk continuousOn_const
  have hf := hFirst.2.comp hMap hSegment
  have hV := hFields.2.1.comp hMap hSegment
  have hPsi := hFields.1.comp hMap hSegment
  have hRhs := hV.neg.mul hPsi
  have hDeriv : ∀ x ∈ Set.Ioo t s,
      HasDerivAt (fun x => radiusCylinderChartShiftedScalarT F C c x t)
        (-radiusCylinderChartWavePotential F C x t *
          radiusCylinderChartShiftedScalar F C c x t) x := by
    intro x hx
    have hCert := hStop.2 (x,t) (hSegment x ⟨hx.1.le,hx.2.le⟩)
    have hWithin := (radiusCylinder_chartShiftedScalar_mixedDerivatives
      hSource hC c x t hCert.2.1 hCert.2.2.1).2
    apply hWithin.hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
    intro y hy
    exact (hStop.2 (y,t) (hSegment y ⟨hy.1.le,hy.2.le⟩)).2.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hp.2.1 hf hDeriv (hRhs.intervalIntegrable_of_Icc hp.2.1)
  have hEq :
      -(∫ x in t..s, radiusCylinderChartWavePotential F C x t *
        radiusCylinderChartShiftedScalar F C c x t) =
      radiusCylinderChartShiftedScalarT F C c s t-
        radiusCylinderChartShiftedScalarT F C c t t := by
    simpa only [neg_mul,intervalIntegral.integral_neg,Function.comp_apply] using hFTC
  have hBase := (radiusCylinder_chart_sideways_boundary hSource hC c
    (hStop.2 (t,t) (hSegment t ⟨le_rfl,hp.2.1⟩)).2.1.1).2.1
  rw [hBase] at hEq
  linarith only [hEq]

end ExtensionPrinciple.Proofs
