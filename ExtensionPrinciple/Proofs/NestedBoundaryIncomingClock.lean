import ExtensionPrinciple.Proofs.NestedBoundaryChart
import ExtensionPrinciple.Proofs.NestedBoundaryIntegralTransport
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus
import ExtensionPrinciple.Proofs.CylinderTraceContinuity
import ExtensionPrinciple.Proofs.CylinderBoundaryRegularity
import ExtensionPrinciple.Proofs.CylinderChartContainment
import ExtensionPrinciple.Proofs.CylinderChartMonotonicity
import ExtensionPrinciple.Proofs.CylinderChartNormalization
import Mathlib.Tactic

/-! The actual inner boundary clock in the unchanged outer chart, latest
TeX 1467–1474. Its derivative is obtained by composing the source boundary
jet with the outer time inverse and the positive extended incoming clock. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The inner boundary's incoming label is a strictly increasing clock in the
outer boundary-time variable, with positive derivative `rho/d`. -/
theorem radiusCylinder_nested_boundary_incoming_clock
    {D : TriangleDomain} {F : NullFields}
    {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hC' : Internal.IsRadiusCylinder D F C')
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1)
    (hRadius : C'.radius ≤ C.radius) :
    let s0 := radiusCylinderBoundaryTime F C C'.a0
    let s1 := radiusCylinderBoundaryTime F C C'.a1
    let J := Set.Icc s0 s1
    let u := radiusCylinderOutgoingTimeInverse F C
    let v := fun s => C'.boundary (u s)
    let t := fun s => radiusCylinderIncomingTimeExtension F C (v s)
    let rho := nestedBoundaryDurationDensity F C C'
    let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
    ContinuousOn t J ∧ ContinuousOn rho J ∧ ContinuousOn d J ∧
      StrictMonoOn t J ∧
      ∀ s ∈ J, 0 < rho s ∧ 0 < d s ∧
        HasDerivWithinAt t (rho s/d s) J s := by
  let s0 := radiusCylinderBoundaryTime F C C'.a0
  let s1 := radiusCylinderBoundaryTime F C C'.a1
  let J := Set.Icc s0 s1
  let u := radiusCylinderOutgoingTimeInverse F C
  let v := fun s => C'.boundary (u s)
  let t := fun s => radiusCylinderIncomingTimeExtension F C (v s)
  let rho := nestedBoundaryDurationDensity F C C'
  let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
  change ContinuousOn t J ∧ ContinuousOn rho J ∧ ContinuousOn d J ∧
    StrictMonoOn t J ∧
    ∀ s ∈ J, 0 < rho s ∧ 0 < d s ∧
      HasDerivWithinAt t (rho s/d s) J s

  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hOutInverseData := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1
  rcases hOutInverseData with ⟨_,hOutMaps,_,hOutRight⟩
  have hInnerStart : C'.a0 ∈ Set.Icc C.a0 C.a1 := by
    exact ⟨hStart, hC'.1.le.trans hEnd⟩
  have hInnerEnd : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hC'.1.le,hEnd⟩
  have hs0Nonneg : 0 ≤ s0 := by
    rw [← hNorm.1]
    exact hTime.2.2.monotoneOn ⟨le_rfl,hC.1.le⟩ hInnerStart hStart
  have hs1Upper : s1 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hTime.2.2.monotoneOn hInnerEnd ⟨hC.1.le,le_rfl⟩ hEnd
  have hJsubset : J ⊆ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro s hs
    exact ⟨hs0Nonneg.trans hs.1,hs.2.trans hs1Upper⟩

  have hUContinuous : ContinuousOn u J :=
    (radiusCylinder_coordinate_inverse_continuousOn hSource hC).1.mono hJsubset
  have hUOuter : ∀ s ∈ J, u s ∈ Set.Icc C.a0 C.a1 := by
    intro s hs
    exact hOutMaps s (hJsubset hs)
  have hUTime : ∀ s ∈ J, radiusCylinderBoundaryTime F C (u s) = s := by
    intro s hs
    exact hOutRight s (hJsubset hs)
  have hUInner : ∀ s ∈ J, u s ∈ Set.Icc C'.a0 C'.a1 := by
    intro s hs
    have huOuter := hUOuter s hs
    have hLower : C'.a0 ≤ u s := by
      by_contra hnot
      have hlt : u s < C'.a0 := lt_of_not_ge hnot
      have htime := hTime.2.2 huOuter hInnerStart hlt
      have htime' : s < s0 := by simpa only [s0,hUTime s hs] using htime
      exact (not_lt_of_ge hs.1) htime'
    have hUpper : u s ≤ C'.a1 := by
      by_contra hnot
      have hlt : C'.a1 < u s := lt_of_not_ge hnot
      have htime := hTime.2.2 hInnerEnd huOuter hlt
      have htime' : s1 < s := by simpa only [s1,hUTime s hs] using htime
      exact (not_lt_of_ge hs.2) htime'
    exact ⟨hLower,hUpper⟩

  have hInnerPoint : ∀ s ∈ J,
      (u s,v s) ∈ Internal.cylinderPoints D F C := by
    intro s hs
    have hu := hUInner s hs
    have hFace := hC'.2.2 (u s) hu
    exact ⟨hFace.1.1,hUOuter s hs,hFace.2.trans_le hRadius⟩
  have hNestedPointBounds : ∀ s ∈ J,
      C.a0 ≤ v s ∧ v s ≤ C.boundary (u s) ∧ v s ≤ C.boundary C.a1 := by
    intro s hs
    exact radiusCylinder_point_label_bounds hSource hC (hInnerPoint s hs)
  have hVMap : ∀ s ∈ J, v s ∈ Set.Iic (C.boundary C.a1) := by
    intro s hs
    exact (hNestedPointBounds s hs).2.2

  have hBoundaryC' : ContinuousOn C'.boundary (Set.Icc C'.a0 C'.a1) :=
    radiusCylinder_boundary_continuousOn hSource hC'
  have hVContinuous : ContinuousOn v J := by
    change ContinuousOn (fun s => C'.boundary (u s)) J
    exact hBoundaryC'.comp hUContinuous hUInner
  have hExtension := radiusCylinder_incomingTime_extension_properties hSource hC
  have hExtensionContinuous :
      ContinuousOn (radiusCylinderIncomingTimeExtension F C)
        (Set.Iic (C.boundary C.a1)) := hExtension.2.2.continuousOn
  have hTContinuous : ContinuousOn t J := by
    change ContinuousOn (fun s => radiusCylinderIncomingTimeExtension F C (v s)) J
    exact hExtensionContinuous.comp hVContinuous hVMap

  have hNuTraceC : ContinuousOn (Internal.boundaryTrace C F.nu)
      (Set.Icc C.a0 C.a1) :=
    radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn
  have hNuTraceC' : ContinuousOn (Internal.boundaryTrace C' F.nu)
      (Set.Icc C'.a0 C'.a1) :=
    radiusCylinder_trace_continuousOn hSource hC' hSource.1.2.1.continuousOn
  have hRhoContinuous : ContinuousOn rho J := by
    have hNumerator := hNuTraceC'.neg.comp hUContinuous hUInner
    have hDenominator := hNuTraceC.neg.comp hUContinuous hUOuter
    have hDenominatorNe : ∀ s ∈ J,
        -Internal.boundaryTrace C F.nu (u s) ≠ 0 := by
      intro s hs
      have hSigns := hSource.2.2.1 (u s,C.boundary (u s))
        (hC.2.2 (u s) (hUOuter s hs)).1.1
      exact ne_of_gt (neg_pos.mpr hSigns.2.1)
    have hQuotient := hNumerator.div hDenominator hDenominatorNe
    change ContinuousOn
      (fun s => (-Internal.boundaryTrace C' F.nu (u s)) /
        (-Internal.boundaryTrace C F.nu (u s))) J
    exact hQuotient

  have hLambdaTraceC' : ContinuousOn (Internal.boundaryTrace C' F.lambda)
      (Set.Icc C'.a0 C'.a1) :=
    radiusCylinder_trace_continuousOn hSource hC' hSource.1.1.continuousOn
  have hEntryContinuous := radiusCylinder_entryDensityExtension_continuousOn hSource hC
  have hDContinuous : ContinuousOn d J := by
    have hNumerator := hLambdaTraceC'.comp hUContinuous hUInner
    have hDenominator := hEntryContinuous.comp hVContinuous hVMap
    have hDenominatorNe : ∀ s ∈ J,
        radiusCylinderEntryDensityExtension F C (v s) ≠ 0 := by
      intro s hs
      exact ne_of_gt (hExtension.2.1 (v s) (hVMap s hs)).2
    have hQuotient := hNumerator.div hDenominator hDenominatorNe
    change ContinuousOn
      (fun s => Internal.boundaryTrace C' F.lambda (u s) /
        radiusCylinderEntryDensityExtension F C (v s)) J
    exact hQuotient

  have hOutStrict := hTime.2.2
  have hUStrict : StrictMonoOn u J := by
    intro s hs s' hs' hss'
    have hSRange := hJsubset hs
    have hS'Range := hJsubset hs'
    have hu := hUOuter s hs
    have hu' := hUOuter s' hs'
    by_contra hnot
    have hReverse : u s' ≤ u s := le_of_not_gt hnot
    rcases hReverse.eq_or_lt with heq | hlt
    · have heqTimes : s' = s := by
        rw [← hUTime s' hs', ← hUTime s hs, heq]
      exact hss'.ne heqTimes.symm
    · have htime := hOutStrict hu' hu hlt
      have htime' : s' < s := by simpa only [hUTime s' hs',hUTime s hs] using htime
      exact (not_lt_of_ge hss'.le) htime'
  have hBoundaryLabels := radiusCylinder_boundary_label_inverse hSource hC'
  have hVStrict : StrictMonoOn v J := by
    intro s hs s' hs' hss'
    exact hBoundaryLabels.1 (hUInner s hs) (hUInner s' hs')
      (hUStrict hs hs' hss')
  have hTimeExtensionStrict := radiusCylinder_incomingTimeExtension_strictMono hSource hC
  have hTStrict : StrictMonoOn t J := by
    intro s hs s' hs' hss'
    exact hTimeExtensionStrict.1 (hVMap s hs) (hVMap s' hs')
      (hVStrict hs hs' hss')

  have hOutInverseDerivative := (radiusCylinder_coordinate_inverse_calculus hSource hC).1.1
  have hBoundaryTimeDerivative := hTime.1
  refine ⟨hTContinuous,hRhoContinuous,hDContinuous,hTStrict,?_⟩
  intro s hs
  let us := u s
  let vs := v s
  have huOuter := hUOuter s hs
  have huInner := hUInner s hs
  have hvOuter := hVMap s hs
  have hInnerFace := hC'.2.2 us huInner
  have hInnerSigns := hSource.2.2.1 (us,vs) hInnerFace.1.1
  have hOuterFace := hC.2.2 us huOuter
  have hOuterSigns := hSource.2.2.1 (us,C.boundary us) hOuterFace.1.1
  have hEntryPositive :
      0 < radiusCylinderEntryDensityExtension F C vs :=
    (hExtension.2.1 vs hvOuter).2
  have hRhoPositive : 0 < rho s := by
    dsimp [rho,nestedBoundaryDurationDensity,us,vs,v,u]
    exact div_pos (neg_pos.mpr hInnerSigns.2.1)
      (neg_pos.mpr hOuterSigns.2.1)
  have hDPositive : 0 < d s := by
    dsimp [d,radiusCylinderIncomingRate,us,vs,v,u]
    exact div_pos hInnerSigns.1 hEntryPositive
  have hUderiv : HasDerivWithinAt u
      ((-F.nu us (C.boundary us))⁻¹) J s := by
    have h := hOutInverseDerivative s (hJsubset hs)
    simpa only [u,us] using h.mono hJsubset
  have hBoundaryDerivative := radiusCylinder_boundary_hasDerivWithinAt
    hSource hC' huInner
  have hVderiv := hBoundaryDerivative.comp s hUderiv
    (fun x hx => hUInner x hx)
  have hTimeExtensionDerivative := (hExtension.2.1 vs hvOuter).1
  have hTderiv := hTimeExtensionDerivative.comp s hVderiv
    (fun x hx => hVMap x hx)
  have hCoefficient :
      radiusCylinderEntryDensityExtension F C vs *
        ((-F.nu us vs/F.lambda us vs)*(-F.nu us (C.boundary us))⁻¹) =
      rho s/d s := by
    dsimp [rho,nestedBoundaryDurationDensity,d,radiusCylinderIncomingRate,us,vs,v,u]
    field_simp [ne_of_gt hEntryPositive,ne_of_gt hInnerSigns.1,
      ne_of_gt (neg_pos.mpr hOuterSigns.2.1)]
    <;> ring
  have hTderiv' := hTderiv.congr_deriv hCoefficient
  exact ⟨hRhoPositive,hDPositive,by simpa only [t,v,Function.comp_def] using hTderiv'⟩

end ExtensionPrinciple.Proofs
