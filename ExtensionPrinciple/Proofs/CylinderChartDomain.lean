import ExtensionPrinciple.Proofs.CylinderChartAxis
import ExtensionPrinciple.Proofs.CylinderChartBijection
import ExtensionPrinciple.Proofs.CylinderChartContainment
import ExtensionPrinciple.Proofs.CylinderChartNormalization
import ExtensionPrinciple.Proofs.CylinderChartMonotonicity
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity

/-! Exact characteristic-domain description for the one fixed P07 chart,
source TeX824–850 and 1199–1211. The chart remains clipped by actual source
points; all recovered labels stay on the certified source domain. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

private theorem chartDomain_point_bounds {D : TriangleDomain} {p : Point}
    (hp : p ∈ D.points) : D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ D.endpoint := by
  cases hFuture : D.future <;>
    simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq] at hp
  · exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
  · exact ⟨hp.1, hp.2.1, hp.2.2.2⟩

private theorem strictMonoOn_le_iff_of_mem {f : ℝ → ℝ} {b x y : ℝ}
    (hf : StrictMonoOn f (Set.Iic b)) (hx : x ∈ Set.Iic b)
    (hy : y ∈ Set.Iic b) : f x ≤ f y ↔ x ≤ y := by
  constructor
  · intro hxy
    by_contra hnot
    have hyx : y < x := lt_of_not_ge hnot
    exact (not_le_of_gt (hf hy hx hyx)) hxy
  · exact hf.monotoneOn hx hy

private theorem radiusCylinder_axisInterval_iff {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) {u v : ℝ}
    (hu : u ∈ Set.Icc C.a0 C.a1) :
    (u,v) ∈ Internal.cylinderPoints D F C ↔
      u ≤ v ∧ v ≤ C.boundary u := by
  constructor
  · intro hp
    have hTriangle := chartDomain_point_bounds hp.1
    have hLabels := radiusCylinder_point_label_bounds hSource hC hp
    exact ⟨hTriangle.2.1, hLabels.2.1⟩
  · rintro ⟨huv, hvBoundary⟩
    have hBoundary := hC.2.2 u hu
    have hBoundaryPoint := hBoundary.1.1
    have hBoundaryBounds := chartDomain_point_bounds hBoundaryPoint
    have huEnd : u < D.endpoint := lt_of_lt_of_le hBoundary.1.2 hBoundaryBounds.2.2
    have hRadiusStrict := source_radius_outgoing_strictMonoOn_domain
      hSource hBoundaryBounds.1 huEnd
    have hvEnd : v ≤ D.endpoint := hvBoundary.trans hBoundaryBounds.2.2
    have hvSegment : v ∈ Set.Icc u D.endpoint := ⟨huv, hvEnd⟩
    have hBoundarySegment : C.boundary u ∈ Set.Icc u D.endpoint :=
      ⟨hBoundary.1.2.le, hBoundaryBounds.2.2⟩
    have hRadiusLe := hRadiusStrict.monotoneOn hvSegment hBoundarySegment hvBoundary
    rw [hBoundary.2] at hRadiusLe
    have hp : (u,v) ∈ D.points := by
      cases hFuture : D.future
      · simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq] at hBoundaryPoint ⊢
        exact ⟨hBoundaryPoint.1, huv, hBoundaryPoint.2.2.1,
          hvBoundary.trans hBoundaryPoint.2.2.2⟩
      · simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq] at hBoundaryPoint ⊢
        exact ⟨hBoundaryPoint.1, huv, hBoundaryPoint.2.2.1,
          hvBoundary.trans hBoundaryPoint.2.2.2⟩
    exact ⟨hp, hu, hRadiusLe⟩

/-- A chart point is exactly a valid outgoing time together with an incoming
time between the chart axis and the outer boundary. The incoming coordinate is
still evaluated through the single global extension. -/
theorem radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) (s t : ℝ) :
    (s,t) ∈ radiusCylinderChartPoints D F C ↔
      s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
      radiusCylinderChartAxisTime F C s ≤ t ∧ t ≤ s := by
  let T := radiusCylinderBoundaryTime F C C.a1
  let uInv := radiusCylinderOutgoingTimeInverse F C
  let vInv := radiusCylinderIncomingTimeInverse F C
  let tExt := radiusCylinderIncomingTimeExtension F C
  let gamma := radiusCylinderChartAxisTime F C
  have hCoordinates := radiusCylinder_coordinate_inverse_properties hSource hC
  have hNormalization := radiusCylinder_chart_boundary_normalization hSource hC
  have hIncomingStrict := (radiusCylinder_incomingTimeExtension_strictMono hSource hC).1
  have hBoundaryEndOff := (hC.2.2 C.a1 ⟨hC.1.le, le_rfl⟩).1
  have hEndLt : C.a1 < C.boundary C.a1 := hBoundaryEndOff.2
  constructor
  · intro hq
    change s ∈ Set.Icc 0 T ∧
      t ∈ Set.Icc (tExt C.a0) T ∧ (uInv s,vInv t) ∈ Internal.cylinderPoints D F C at hq
    rcases hq with ⟨hs, ht, hOld⟩
    have hu : uInv s ∈ Set.Icc C.a0 C.a1 := hCoordinates.2.1.2.1 s hs
    have hv : vInv t ∈ Set.Icc C.a0 (C.boundary C.a1) :=
      hCoordinates.2.2.2.1 t ht
    have hBoundaryData := hC.2.2 (uInv s) hu
    have hBoundaryCylinder :
        (uInv s,C.boundary (uInv s)) ∈ Internal.cylinderPoints D F C :=
      ⟨hBoundaryData.1.1, hu, hBoundaryData.2.le⟩
    have hBoundaryLabels := radiusCylinder_point_label_bounds hSource hC hBoundaryCylinder
    have huIic : uInv s ∈ Set.Iic (C.boundary C.a1) :=
      le_trans hu.2 hEndLt.le
    have hvIic : vInv t ∈ Set.Iic (C.boundary C.a1) := hv.2
    have hBoundaryIic : C.boundary (uInv s) ∈ Set.Iic (C.boundary C.a1) :=
      hBoundaryLabels.2.2
    have hTau : radiusCylinderBoundaryTime F C (uInv s) = s :=
      hCoordinates.2.1.2.2.2 s hs
    have hIncomingIdentity : tExt (vInv t) = t :=
      hCoordinates.2.2.2.2.2 t ht
    have hBoundaryTime : tExt (C.boundary (uInv s)) = s := by
      calc
        tExt (C.boundary (uInv s)) = radiusCylinderBoundaryTime F C (uInv s) :=
          (hNormalization.2.2 (uInv s) hu).1
        _ = s := hTau
    have hUV : uInv s ≤ vInv t := (chartDomain_point_bounds hOld.1).2.1
    have hOldLabels := radiusCylinder_point_label_bounds hSource hC hOld
    have hVBoundary := hOldLabels.2.1
    refine ⟨hs, ?_, ?_⟩
    · change tExt (uInv s) ≤ t
      calc
        tExt (uInv s) ≤ tExt (vInv t) := hIncomingStrict.monotoneOn huIic hvIic hUV
        _ = t := hIncomingIdentity
    · calc
        t = tExt (vInv t) := hIncomingIdentity.symm
        _ ≤ tExt (C.boundary (uInv s)) :=
          hIncomingStrict.monotoneOn hvIic hBoundaryIic hVBoundary
        _ = s := hBoundaryTime
  · rintro ⟨hs, hGammaLe, hts⟩
    have hu : uInv s ∈ Set.Icc C.a0 C.a1 := hCoordinates.2.1.2.1 s hs
    have huIic : uInv s ∈ Set.Iic (C.boundary C.a1) :=
      le_trans hu.2 hEndLt.le
    have hStartIic : C.a0 ∈ Set.Iic (C.boundary C.a1) :=
      le_trans hC.1.le hEndLt.le
    have hGammaLower : tExt C.a0 ≤ gamma s := by
      change tExt C.a0 ≤ tExt (uInv s)
      exact hIncomingStrict.monotoneOn hStartIic huIic hu.1
    have ht : t ∈ Set.Icc (tExt C.a0) T :=
      ⟨hGammaLower.trans hGammaLe, hts.trans hs.2⟩
    have hv : vInv t ∈ Set.Icc C.a0 (C.boundary C.a1) :=
      hCoordinates.2.2.2.1 t ht
    have hvIic : vInv t ∈ Set.Iic (C.boundary C.a1) := hv.2
    have hBoundaryData := hC.2.2 (uInv s) hu
    have hBoundaryCylinder :
        (uInv s,C.boundary (uInv s)) ∈ Internal.cylinderPoints D F C :=
      ⟨hBoundaryData.1.1, hu, hBoundaryData.2.le⟩
    have hBoundaryLabels := radiusCylinder_point_label_bounds hSource hC hBoundaryCylinder
    have hBoundaryIic : C.boundary (uInv s) ∈ Set.Iic (C.boundary C.a1) :=
      hBoundaryLabels.2.2
    have hTau : radiusCylinderBoundaryTime F C (uInv s) = s :=
      hCoordinates.2.1.2.2.2 s hs
    have hIncomingIdentity : tExt (vInv t) = t :=
      hCoordinates.2.2.2.2.2 t ht
    have hBoundaryTime : tExt (C.boundary (uInv s)) = s := by
      calc
        tExt (C.boundary (uInv s)) = radiusCylinderBoundaryTime F C (uInv s) :=
          (hNormalization.2.2 (uInv s) hu).1
        _ = s := hTau
    have hUV : uInv s ≤ vInv t := by
      apply (strictMonoOn_le_iff_of_mem hIncomingStrict huIic hvIic).mp
      change tExt (uInv s) ≤ tExt (vInv t)
      calc
        tExt (uInv s) = gamma s := rfl
        _ ≤ t := hGammaLe
        _ = tExt (vInv t) := hIncomingIdentity.symm
    have hVBoundary : vInv t ≤ C.boundary (uInv s) := by
      apply (strictMonoOn_le_iff_of_mem hIncomingStrict hvIic hBoundaryIic).mp
      calc
        tExt (vInv t) = t := hIncomingIdentity
        _ ≤ s := hts
        _ = tExt (C.boundary (uInv s)) := hBoundaryTime.symm
    have hOld := (radiusCylinder_axisInterval_iff hSource hC hu).mpr
      ⟨hUV, hVBoundary⟩
    change s ∈ Set.Icc 0 T ∧ t ∈ Set.Icc (tExt C.a0) T ∧
      (uInv s,vInv t) ∈ Internal.cylinderPoints D F C
    exact ⟨hs, ht, hOld⟩

/-- The actual incoming chart slice at s is `[gamma(s),s]`; the interval has
positive width because the axis lies strictly inside the cylinder boundary. -/
theorem radiusCylinder_chartAxis_timeSlice {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
      radiusCylinderChartAxisTime F C s < s ∧
      radiusCylinderChartTSlice D F C s =
        Set.Icc (radiusCylinderChartAxisTime F C s) s := by
  let uInv := radiusCylinderOutgoingTimeInverse F C
  let tExt := radiusCylinderIncomingTimeExtension F C
  let gamma := radiusCylinderChartAxisTime F C
  have hCoordinates := radiusCylinder_coordinate_inverse_properties hSource hC
  have hNormalization := radiusCylinder_chart_boundary_normalization hSource hC
  have hIncomingStrict := (radiusCylinder_incomingTimeExtension_strictMono hSource hC).1
  have hBoundaryLabel := radiusCylinder_boundary_label_inverse hSource hC
  have hEndOff := (hC.2.2 C.a1 ⟨hC.1.le, le_rfl⟩).1
  have hEndLt : C.a1 < C.boundary C.a1 := hEndOff.2
  intro s hs
  have hu : uInv s ∈ Set.Icc C.a0 C.a1 := hCoordinates.2.1.2.1 s hs
  have hBoundaryData := hC.2.2 (uInv s) hu
  have hBoundaryOrder := hBoundaryData.1.2
  have hBoundaryIicEnd : C.boundary (uInv s) ∈ Set.Iic (C.boundary C.a1) := by
    have hMono := hBoundaryLabel.1.monotoneOn hu ⟨hC.1.le, le_rfl⟩ hu.2
    exact hMono
  have huIic : uInv s ∈ Set.Iic (C.boundary C.a1) := le_trans hu.2 hEndLt.le
  have hTau : radiusCylinderBoundaryTime F C (uInv s) = s :=
    hCoordinates.2.1.2.2.2 s hs
  have hBoundaryTime : tExt (C.boundary (uInv s)) = s := by
    calc
      tExt (C.boundary (uInv s)) = radiusCylinderBoundaryTime F C (uInv s) :=
        (hNormalization.2.2 (uInv s) hu).1
      _ = s := hTau
  have hWidth : gamma s < s := by
    calc
      gamma s = tExt (uInv s) := rfl
      _ < tExt (C.boundary (uInv s)) :=
        hIncomingStrict huIic hBoundaryIicEnd hBoundaryOrder
      _ = s := hBoundaryTime
  have hSlice : radiusCylinderChartTSlice D F C s =
      Set.Icc (gamma s) s := by
    ext t
    change (s,t) ∈ radiusCylinderChartPoints D F C ↔ t ∈ Set.Icc (gamma s) s
    rw [radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t]
    simp [hs, gamma, radiusCylinderChartAxisTime]
  exact ⟨hWidth, hSlice⟩

end ExtensionPrinciple.Proofs
