import ExtensionPrinciple.Proofs.SidewaysChartMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The source mass equation integrated on the actual stopped incoming slice,
latest TeX1143–1148. All continuity and derivative certificates are internal. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

/-- Literal incoming-time mass derivative density. -/
def radiusCylinderChartMassDensity (F : NullFields) (C : Internal.RadiusCylinder)
    (s t : ℝ) : ℝ :=
  radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t) *
    (1-mu F (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t))/2 *
    (scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t))^2

/-- Source regularity makes the literal mass density continuous on the
certified stopped triangle, supplying integrability for later comparisons. -/
theorem source_radiusCylinder_stopped_chartMassDensity_continuousOn
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    ContinuousOn (fun p : Point => radiusCylinderChartMassDensity F C p.1 p.2)
      (sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) := by
  let I := sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hOut : ContinuousOn
      (fun p : Point => radiusCylinderOutgoingTimeInverse F C p.1) I :=
    hCalc.1.2.continuousOn.comp continuousOn_fst
      (fun p hp => (hStop.2 p hp).2.1.1)
  have hIn : ContinuousOn
      (fun p : Point => radiusCylinderIncomingTimeInverse F C p.2) I :=
    hCalc.2.2.continuousOn.comp continuousOn_snd
      (fun p hp => (hStop.2 p hp).2.1.2.1)
  have hMap : ContinuousOn (radiusCylinderChartInverse F C) I := hOut.prodMk hIn
  have hPoint : ∀ p ∈ I,
      radiusCylinderChartInverse F C p ∈ (originalTriangle ui).points :=
    fun p hp => (hStop.2 p hp).2.2.1.1
  have hMu := hSource.2.1.2.2.1.comp hMap hPoint
  have hScalar := (source_ratios_C1On hSource).1.continuousOn.comp hMap hPoint
  have hRate := (source_radiusCylinder_stopped_chart_rates_continuousOn
    hSource hC hEnd hEndOff 0).1
  exact ((hRate.mul (continuousOn_const.sub hMu)).div_const 2).mul (hScalar.pow 2)

theorem source_radiusCylinder_stopped_chartMass_integral
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    radiusCylinderChartMass F C (radiusCylinderBoundaryTime F C U)
        (radiusCylinderBoundaryTime F C U) -
      radiusCylinderChartMass F C (radiusCylinderBoundaryTime F C U) 0 =
      ∫ t in 0..radiusCylinderBoundaryTime F C U,
        radiusCylinderIncomingRate F C
            (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C U))
            (radiusCylinderIncomingTimeInverse F C t) *
          (1-mu F
            (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C U))
            (radiusCylinderIncomingTimeInverse F C t))/2 *
          (scalarRatio F
            (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C U))
            (radiusCylinderIncomingTimeInverse F C t))^2 := by
  let T := radiusCylinderBoundaryTime F C U
  let u := radiusCylinderOutgoingTimeInverse F C T
  let v := radiusCylinderIncomingTimeInverse F C
  let J := Set.Icc 0 T
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hCarrier : ∀ t ∈ J, (T,t) ∈ sidewaysTimeTriangle T :=
    fun t ht => ⟨ht.1,ht.2,le_rfl⟩
  have hMap : ContinuousOn (fun t : ℝ => (T,t)) J :=
    continuousOn_const.prodMk continuousOn_id
  have hMass := (source_radiusCylinder_stopped_chartMass_continuousOn
    hSource hC hEnd hEndOff).comp hMap hCarrier
  have hCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hIn : ContinuousOn v J := hCalc.2.2.continuousOn.mono
    (fun t ht => (hStop.2 (T,t) (hCarrier t ht)).2.1.2.1)
  have hPointMap : ContinuousOn (fun t : ℝ => (u,v t)) J :=
    continuousOn_const.prodMk hIn
  have hSourceMap : ∀ t ∈ J, (u,v t) ∈ (originalTriangle ui).points :=
    fun t ht => (hStop.2 (T,t) (hCarrier t ht)).2.2.1.1
  have hMu : ContinuousOn (fun t => mu F u (v t)) J :=
    hSource.2.1.2.2.1.comp hPointMap hSourceMap
  have hScalar : ContinuousOn (fun t => scalarRatio F u (v t)) J :=
    (source_ratios_C1On hSource).1.continuousOn.comp hPointMap hSourceMap
  have hRate := (source_radiusCylinder_stopped_chart_rates_continuousOn
    hSource hC hEnd hEndOff 0).1.comp hMap hCarrier
  have hRhs : ContinuousOn (fun t => radiusCylinderIncomingRate F C u (v t) *
      (1-mu F u (v t))/2 * (scalarRatio F u (v t))^2) J :=
    ((hRate.mul (continuousOn_const.sub hMu)).div_const 2).mul (hScalar.pow 2)
  have hDeriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun t => radiusCylinderChartMass F C T t)
        (radiusCylinderIncomingRate F C u (v t) *
          (1-mu F u (v t))/2 * (scalarRatio F u (v t))^2) t := by
    intro t ht
    have hCert := hStop.2 (T,t) (hCarrier t ⟨ht.1.le,ht.2.le⟩)
    have hWithin := radiusCylinder_chartMass_partialDerivative
      hSource hC T t hCert.2.1 hCert.2.2.1
    apply hWithin.hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
    intro y hy
    exact (hStop.2 (T,y) (hCarrier y ⟨hy.1.le,hy.2.le⟩)).2.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hStop.1 hMass hDeriv (hRhs.intervalIntegrable_of_Icc hStop.1)
  simpa only [Function.comp_apply] using hFTC.symm

end ExtensionPrinciple.Proofs
