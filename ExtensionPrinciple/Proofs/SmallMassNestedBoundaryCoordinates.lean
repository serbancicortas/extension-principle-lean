import ExtensionPrinciple.Proofs.NestedBoundaryChart
import ExtensionPrinciple.Proofs.NestedBoundaryIncomingClock
import ExtensionPrinciple.Proofs.SmallMassAnnulusCoordinates
import ExtensionPrinciple.Proofs.SmallMassWeakChartRates
import ExtensionPrinciple.Proofs.CylinderLateIncomingBounds
import ExtensionPrinciple.Proofs.CylinderRadialCoordinateCalculus
import ExtensionPrinciple.Proofs.CylinderChartDomain
import ExtensionPrinciple.Proofs.ClosedCoordinateInverse
import Mathlib.Tactic

/-! Actual nested-cylinder boundaries in the late weak collar, latest TeX
1241–1258 and 1460–1489. The curve, chart labels, row inverse, and two lapse
ratios are all obtained from the same outer source chart. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual smaller-cylinder boundary lies in the late outer chart, and
its physical radius is recovered by the canonical inverse on the current row.
The proper-time and incoming-rate densities have their source-derived weak
collar bounds. -/
theorem source_smallMass_nested_boundary_coordinates
    {ui κ K δ : ℝ} {F : NullFields} {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hC' : Internal.IsRadiusCylinder (originalTriangle ui) F C')
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1)
    (hRadius : C'.radius ≤ C.radius)
    (hSize : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C'.radius)
    (hLate : (K+2)*C.radius ≤ radiusCylinderBoundaryTime F C C'.a0) :
    let s0 := radiusCylinderBoundaryTime F C C'.a0
    let s1 := radiusCylinderBoundaryTime F C C'.a1
    let J := Set.Icc s0 s1
    let u := radiusCylinderOutgoingTimeInverse F C
    let v := fun s => C'.boundary (u s)
    let t := fun s => radiusCylinderIncomingTimeExtension F C (v s)
    let γ := radiusCylinderChartAxisTime F C
    let row := radiusCylinderChartRadius F C
    let rowInverse := fun s R => closedIntervalCoordinateInverse (γ s) s (row s) R
    let rho := nestedBoundaryDurationDensity F C C'
    let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
    ContinuousOn t J ∧ StrictMonoOn t J ∧
      ∀ s ∈ J,
        (s,t s) ∈ radiusCylinderChartPoints (originalTriangle ui) F C ∧
        0 ≤ t s ∧ t s ≤ s ∧
        s ≤ radiusCylinderBoundaryTime F C C.a1 ∧
        row s (t s) = C'.radius ∧ rowInverse s C'.radius = t s ∧
        (1/2:ℝ) ≤ rho s ∧ rho s ≤ 1 ∧
        (1/2:ℝ) ≤ d s ∧ d s ≤ 1 := by
  let s0 := radiusCylinderBoundaryTime F C C'.a0
  let s1 := radiusCylinderBoundaryTime F C C'.a1
  let J := Set.Icc s0 s1
  let u := radiusCylinderOutgoingTimeInverse F C
  let v := fun s => C'.boundary (u s)
  let t := fun s => radiusCylinderIncomingTimeExtension F C (v s)
  let γ := radiusCylinderChartAxisTime F C
  let row := radiusCylinderChartRadius F C
  let rowInverse := fun s R => closedIntervalCoordinateInverse (γ s) s (row s) R
  let rho := nestedBoundaryDurationDensity F C C'
  let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
  change ContinuousOn t J ∧ StrictMonoOn t J ∧
    ∀ s ∈ J,
      (s,t s) ∈ radiusCylinderChartPoints (originalTriangle ui) F C ∧
      0 ≤ t s ∧ t s ≤ s ∧
      s ≤ radiusCylinderBoundaryTime F C C.a1 ∧
      row s (t s) = C'.radius ∧ rowInverse s C'.radius = t s ∧
      (1/2:ℝ) ≤ rho s ∧ rho s ≤ 1 ∧
      (1/2:ℝ) ≤ d s ∧ d s ≤ 1

  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNormalization := radiusCylinder_chart_boundary_normalization hSource hC
  have hOutProperties := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1
  rcases hOutProperties with ⟨_,hOutMaps,_,hOutRight⟩
  have hInnerStart : C'.a0 ∈ Set.Icc C.a0 C.a1 := by
    exact ⟨hStart,hC'.1.le.trans hEnd⟩
  have hInnerEnd : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hC'.1.le,hEnd⟩
  have hs0Nonneg : 0 ≤ s0 := by
    rw [← hNormalization.1]
    exact hTime.2.2.monotoneOn ⟨le_rfl,hC.1.le⟩ hInnerStart hStart
  have hs1Upper : s1 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hTime.2.2.monotoneOn hInnerEnd ⟨hC.1.le,le_rfl⟩ hEnd
  have hJsubset : J ⊆ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro s hs
    exact ⟨hs0Nonneg.trans hs.1,hs.2.trans hs1Upper⟩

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
      have hTimeLt := hTime.2.2 huOuter hInnerStart hlt
      have hTimeLt' : s < s0 := by simpa only [s0,hUTime s hs] using hTimeLt
      exact (not_lt_of_ge hs.1) hTimeLt'
    have hUpper : u s ≤ C'.a1 := by
      by_contra hnot
      have hlt : C'.a1 < u s := lt_of_not_ge hnot
      have hTimeLt := hTime.2.2 hInnerEnd huOuter hlt
      have hTimeLt' : s1 < s := by simpa only [s1,hUTime s hs] using hTimeLt
      exact (not_lt_of_ge hs.2) hTimeLt'
    exact ⟨hLower,hUpper⟩

  have hLateOuter : ∀ s ∈ J, K*C.radius ≤ s := by
    intro s hs
    calc
      K*C.radius ≤ (K+2)*C.radius := by nlinarith [hC.2.1]
      _ ≤ s0 := hLate
      _ ≤ s := hs.1

  have hClock := radiusCylinder_nested_boundary_incoming_clock
    hSource hC hC' hStart hEnd hRadius
  refine ⟨hClock.1,hClock.2.2.2.1,?_⟩
  intro s hs
  have hsOuter := hJsubset hs
  have huInner := hUInner s hs
  have hNested := radiusCylinder_nested_boundary_chart hSource hC hC'
    hStart hEnd hRadius (u s) huInner
  have hInnerFace := hC'.2.2 (u s) huInner
  have hNativePoint : (u s,C'.boundary (u s)) ∈
      Internal.cylinderPoints (originalTriangle ui) F C := by
    exact ⟨hInnerFace.1.1,hUOuter s hs,hInnerFace.2.trans_le hRadius⟩
  have hNativeBijection :=
    (radiusCylinder_chart_bijection hSource hC).1 (u s,C'.boundary (u s)) hNativePoint
  have hUTimeAt := hUTime s hs
  have hChartPoint : (s,t s) ∈ radiusCylinderChartPoints (originalTriangle ui) F C := by
    have h := hNested.1
    change (radiusCylinderBoundaryTime F C (u s),
      radiusCylinderIncomingTimeExtension F C (C'.boundary (u s))) ∈ _ at h
    rw [hUTimeAt] at h
    simpa only [t,v] using h
  have hIncomingInverse :
      radiusCylinderIncomingTimeInverse F C (t s) = v s := by
    have hPair := congrArg Prod.snd hNativeBijection.2
    change radiusCylinderIncomingTimeInverse F C
        (radiusCylinderIncomingTimeExtension F C (C'.boundary (u s))) =
      C'.boundary (u s) at hPair
    simpa only [t,v] using hPair
  have hCoordinates :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s (t s)).mp
      hChartPoint
  have hRowValue : row s (t s) = C'.radius := by
    have h := hNested.2.1
    change radiusCylinderChartRadius F C
      (radiusCylinderBoundaryTime F C (u s))
      (radiusCylinderIncomingTimeExtension F C (C'.boundary (u s))) = _ at h
    rw [hUTimeAt] at h
    simpa only [row,t,v] using h
  have hTimeNonneg : 0 ≤ t s := by
    have hAxisNonneg := radiusCylinder_late_axis_nonnegative
      hSource hC hGeometry hCoordinates.1 (hLateOuter s hs)
    exact hAxisNonneg.trans hCoordinates.2.1
  have hRadial := radiusCylinder_chart_radial_coordinate_calculus
    hSource hC hCoordinates.1
  have hRowInverse := closedIntervalCoordinateInverse_properties hRadial.1
    hRadial.2.2.2.1 hRadial.2.2.2.2.1
  have hRowInput : t s ∈ Set.Icc (γ s) s :=
    ⟨hCoordinates.2.1,hCoordinates.2.2⟩
  have hInverseAtRow := hRowInverse.2.2.1 (t s) hRowInput
  have hRowInverseValue : rowInverse s C'.radius = t s := by
    change closedIntervalCoordinateInverse (γ s) s (row s) C'.radius = t s
    rw [← hRowValue]
    exact hInverseAtRow
  have hCollar : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤
      radiusCylinderChartRadius F C s (t s) := by
    change 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ row s (t s)
    rw [hRowValue]
    exact hSize
  have hRates := source_radiusCylinder_small_observation_weak_chart_rates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hChartPoint
      (hLateOuter s hs) hCollar
  have hRhoEq : rho s = -radiusCylinderOutgoingRate F C (u s) (v s) := by
    dsimp [rho,nestedBoundaryDurationDensity,radiusCylinderOutgoingRate,u,v]
    ring
  have hOutgoingBounds :
      (1/2:ℝ) ≤ -radiusCylinderOutgoingRate F C (u s)
        (radiusCylinderIncomingTimeInverse F C (t s)) ∧
      -radiusCylinderOutgoingRate F C (u s)
        (radiusCylinderIncomingTimeInverse F C (t s)) ≤ 1 :=
    ⟨hRates.2.2.1,hRates.2.2.2.1⟩
  have hRhoBounds : (1/2:ℝ) ≤ rho s ∧ rho s ≤ 1 := by
    rw [hRhoEq]
    simpa only [hIncomingInverse] using hOutgoingBounds
  have hDBounds : (1/2:ℝ) ≤ d s ∧ d s ≤ 1 := by
    have hIncomingBounds :
        (1/2:ℝ) ≤ radiusCylinderIncomingRate F C (u s)
          (radiusCylinderIncomingTimeInverse F C (t s)) ∧
        radiusCylinderIncomingRate F C (u s)
          (radiusCylinderIncomingTimeInverse F C (t s)) ≤ 1 :=
      ⟨hRates.2.2.2.2.1,hRates.2.2.2.2.2⟩
    simpa only [d,u,v,hIncomingInverse] using hIncomingBounds
  exact ⟨hChartPoint,hTimeNonneg,hCoordinates.2.2,hCoordinates.1.2,
    hRowValue,hRowInverseValue,hRhoBounds.1,hRhoBounds.2,hDBounds.1,hDBounds.2⟩

end ExtensionPrinciple.Proofs
