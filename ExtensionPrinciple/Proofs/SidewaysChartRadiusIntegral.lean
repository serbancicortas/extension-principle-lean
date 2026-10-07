import ExtensionPrinciple.Proofs.SidewaysRadiusIntegral
import ExtensionPrinciple.Proofs.SidewaysChartRatesContinuity

/-! Reciprocal-radius primitive on the certified stopped chart slice. This is
the calculus consequence used in the mass lower bound, latest TeX1143–1148,
from the radius-coordinate law at TeX831–844. All helper premises are
source-derived. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_radiusCylinder_stopped_chart_radius_integral
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    (∫ t in 0..radiusCylinderBoundaryTime F C U,
      radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C U))
          (radiusCylinderIncomingTimeInverse F C t) /
        (radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C U) t)^2) =
      1/radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C U) 0 -
        1/radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C U)
          (radiusCylinderBoundaryTime F C U) := by
  let T := radiusCylinderBoundaryTime F C U
  let J := Set.Icc 0 T
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hCarrier : ∀ t ∈ J, (T,t) ∈ sidewaysTimeTriangle T :=
    fun t ht => ⟨ht.1,ht.2,le_rfl⟩
  have hMap : ContinuousOn (fun t : ℝ => (T,t)) J :=
    continuousOn_const.prodMk continuousOn_id
  have hCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hIn := hCalc.2.2.continuousOn.mono
    (fun t ht => (hStop.2 (T,t) (hCarrier t ht)).2.1.2.1)
  have hPair : ContinuousOn
      (fun t : ℝ => (radiusCylinderOutgoingTimeInverse F C T,
        radiusCylinderIncomingTimeInverse F C t)) J :=
    continuousOn_const.prodMk hIn
  have hPointMap : ∀ t ∈ J,
      (radiusCylinderOutgoingTimeInverse F C T,radiusCylinderIncomingTimeInverse F C t)
        ∈ (originalTriangle ui).points :=
    fun t ht => (hStop.2 (T,t) (hCarrier t ht)).2.2.1.1
  have hRadius : ContinuousOn (radiusCylinderChartRadius F C T) J :=
    hSource.2.1.1.comp hPair hPointMap
  have hRate := (source_radiusCylinder_stopped_chart_rates_continuousOn
    hSource hC hEnd hEndOff 0).1.comp hMap hCarrier
  have hPos : ∀ t ∈ J, 0 < radiusCylinderChartRadius F C T t :=
    fun t ht => hSource.2.1.2.2.2.2 _ (hStop.2 (T,t) (hCarrier t ht)).2.2.1
  have hDeriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (radiusCylinderChartRadius F C T)
        (radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C T)
          (radiusCylinderIncomingTimeInverse F C t)) t := by
    intro t ht
    have hCert := hStop.2 (T,t) (hCarrier t ⟨ht.1.le,ht.2.le⟩)
    have hWithin := (radiusCylinder_chartRadius_partialDerivatives
      hSource hC T t hCert.2.1).2
    apply hWithin.hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
    intro y hy
    exact (hStop.2 (T,y) (hCarrier y ⟨hy.1.le,hy.2.le⟩)).2.1
  simpa only [one_div, Function.comp_apply, Prod.fst, Prod.snd] using
    intervalIntegral_div_radius_sq_of_hasDerivAt hStop.1 hRadius hRate hPos hDeriv

end ExtensionPrinciple.Proofs
