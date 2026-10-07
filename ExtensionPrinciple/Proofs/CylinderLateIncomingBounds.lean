import ExtensionPrinciple.Proofs.CylinderChartDomain
import ExtensionPrinciple.Proofs.CylinderEnteredRayBounds
import ExtensionPrinciple.Proofs.CylinderLateAxis

/-! Incoming-rate bounds on late slices of the fixed outer cylinder.
Source: latest TeX 831–893 and 1197–1211. The local duration condition is
consumed internally to show that every incoming chart label has crossed the
actual outer boundary; the ray comparison is the proved P03 geometry output. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On a late chart slice, each incoming ray has entered through the actual
outer boundary. Its normalized incoming radius rate is positive, at most one,
and bounded below by the reciprocal of the P03 ray constant. -/
theorem radiusCylinder_chartLate_incomingRate_bounds
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {κ K s t : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hGeometry : Internal.CylinderGeometry D F C κ K)
    (hq : (s,t) ∈ radiusCylinderChartPoints D F C)
    (hLate : K * C.radius ≤ s) :
    0 < radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C s)
        (radiusCylinderIncomingTimeInverse F C t) ∧
      1 / K ≤ radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C s)
        (radiusCylinderIncomingTimeInverse F C t) ∧
      radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C s)
        (radiusCylinderIncomingTimeInverse F C t) ≤ 1 := by
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hq
  have hAxisNonneg := radiusCylinder_late_axis_nonnegative
    hSource hC hGeometry hChart.1 hLate
  have htNonneg : 0 ≤ t := hAxisNonneg.trans hChart.2.1
  have hCoordinates := radiusCylinder_coordinate_inverse_properties hSource hC
  have hTUpper : t ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hChart.2.2.trans hChart.1.2
  have hIncomingRange : t ∈ Set.Icc
      (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) := by
    exact ⟨hCoordinates.1.2.2.le.trans htNonneg, hTUpper⟩
  have hvRange : v ∈ Set.Icc C.a0 (C.boundary C.a1) :=
    hCoordinates.2.2.2.1 t hIncomingRange
  have hIncomingStrict := radiusCylinder_incomingTimeExtension_strictMono hSource hC
  have hVEntry : C.boundary C.a0 ≤ v := by
    by_contra hnot
    have hvBefore : v < C.boundary C.a0 := lt_of_not_ge hnot
    have hNegative := hIncomingStrict.2 v hvBefore
    have hIdentity : radiusCylinderIncomingTimeExtension F C v = t :=
      hCoordinates.2.2.2.2.2 t hIncomingRange
    rw [hIdentity] at hNegative
    exact (not_lt_of_ge htNonneg) hNegative
  have hvBoundaryInterval : v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1) :=
    ⟨hVEntry, hvRange.2⟩
  let u0 := radiusCylinderBoundaryInverse C v
  have hBoundary := radiusCylinder_boundary_label_inverse hSource hC
  have hu0 : u0 ∈ Set.Icc C.a0 C.a1 :=
    hBoundary.2.2.1 v hvBoundaryInterval
  have hEntryLabel : C.boundary u0 = v :=
    hBoundary.2.2.2.2 v hvBoundaryInterval
  have hBijection := radiusCylinder_chart_bijection hSource hC
  have hOld : (u,v) ∈ Internal.cylinderPoints D F C := by
    simpa [u, v, radiusCylinderChartInverse] using (hBijection.2 (s,t) hq).1
  have hOldLabels := radiusCylinder_point_label_bounds hSource hC hOld
  have hu0u : u0 ≤ u := by
    by_contra hnot
    have huu0 : u < u0 := lt_of_not_ge hnot
    have hStrict := hBoundary.1 hOld.2.1 hu0 huu0
    rw [hEntryLabel] at hStrict
    exact (not_lt_of_ge hOldLabels.2.1) hStrict
  have huSegment : u ∈ Set.Icc u0 (min C.a1 (C.boundary u0)) := by
    refine ⟨hu0u, le_min hOld.2.1.2 ?_⟩
    rw [hEntryLabel]
    exact hOld.1.2.1
  have hRay := hGeometry.2 C hC le_rfl le_rfl le_rfl
  have hEnteredRate := radiusCylinder_enteredRay_rate_bounds
    hSource hC hRay hu0 huSegment
  have hRate :
      0 < radiusCylinderIncomingRate F C u v ∧
      radiusCylinderIncomingRate F C u v ≤ 1 ∧
      1 ≤ K * radiusCylinderIncomingRate F C u v := by
    simpa only [hEntryLabel] using hEnteredRate
  have hEntryOff := (hC.2.2 u0 hu0).1
  have hEntryOrder : u0 < C.boundary u0 := hEntryOff.2
  have hEntrySigns := hSource.2.2.1 (u0, C.boundary u0) hEntryOff.1
  have hu0Self : u0 ∈ Set.Icc u0 (min C.a1 (C.boundary u0)) :=
    ⟨le_rfl, le_min hu0.2 hEntryOrder.le⟩
  have hRatioSelf := hRay.1 u0 hu0 u0 hu0Self
  have hK : 1 ≤ K := by
    rw [div_self (ne_of_gt hEntrySigns.1)] at hRatioSelf
    exact hRatioSelf
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨hRate.1, ?_, hRate.2.1⟩
  apply (div_le_iff₀ hKpos).2
  simpa [mul_comm] using hRate.2.2

end ExtensionPrinciple.Proofs
