import ExtensionPrinciple.Proofs.SidewaysStoppedChart
import ExtensionPrinciple.Proofs.CylinderChartBijection
import ExtensionPrinciple.Proofs.CylinderChartGeometryTransport

/-! The incoming-rate reciprocal retains the proved geometric ray constant
on the stopped chart, latest TeX839,859–861,1137–1140. CylinderGeometry is a
proved predecessor certificate, not an additional frozen-root hypothesis. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_stopped_chart_incomingRate_inv_le
    {ui U κ K : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      (radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C p.1)
        (radiusCylinderIncomingTimeInverse F C p.2))⁻¹ ≤ K := by
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  intro p hp
  have hCert := hStop.2 p hp
  have hs := hCert.2.1.1
  have ht : p.2 ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    ⟨hp.1,hp.2.1.trans hs.2⟩
  let u := radiusCylinderOutgoingTimeInverse F C p.1
  let a := radiusCylinderOutgoingTimeInverse F C p.2
  let v := radiusCylinderIncomingTimeInverse F C p.2
  have hu : u ∈ Set.Icc C.a0 C.a1 := hProps.2.1.2.1 p.1 hs
  have ha : a ∈ Set.Icc C.a0 C.a1 := hProps.2.1.2.1 p.2 ht
  have hau : a ≤ u := by
    by_contra hn
    have hlt := hTime.2.2 hu ha (lt_of_not_ge hn)
    rw [hProps.2.1.2.2.2 p.1 hs,hProps.2.1.2.2.2 p.2 ht] at hlt
    exact (not_lt_of_ge hp.2.1) hlt
  have hP : (a,C.boundary a) ∈ Internal.cylinderPoints (originalTriangle ui) F C :=
    ⟨(hC.2.2 a ha).1.1,ha,(hC.2.2 a ha).2.le⟩
  have hMatch : radiusCylinderChartMap F C (a,C.boundary a) = (p.2,p.2) :=
    Prod.ext (hProps.2.1.2.2.2 p.2 ht)
      (((hNorm.2.2 a ha).1).trans (hProps.2.1.2.2.2 p.2 ht))
  have hForward := (radiusCylinder_chart_bijection hSource hC).1 _ hP
  rw [hMatch] at hForward
  have hv : v = C.boundary a := congrArg Prod.snd hForward.2
  have huv : u ≤ C.boundary a := by
    rw [← hv]
    exact hCert.2.2.1.2.le
  have hRay := (hGeometry.2 C hC le_rfl le_rfl le_rfl).1 a ha u
    ⟨hau,le_min hu.2 huv⟩
  have hEntry := (hNorm.2.2 a ha).2.1
  change (F.lambda u v / radiusCylinderEntryDensityExtension F C v)⁻¹ ≤ K
  rw [hv,hEntry,inv_div]
  exact hRay

end ExtensionPrinciple.Proofs
