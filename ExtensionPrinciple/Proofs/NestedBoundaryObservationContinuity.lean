import ExtensionPrinciple.Proofs.NestedBoundaryIntegralTransport
import ExtensionPrinciple.Proofs.BoundaryObservationContinuity
import ExtensionPrinciple.Proofs.CylinderCoordinateInverse

/-! Continuity and inverse-range certificates for a nested boundary in the
fixed outer boundary-time chart. Source TeX 801–850 and 1460–1489. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual outer-time inverse maps its smaller-boundary time interval into
the smaller native-label interval, and the literal nested observation density
is continuous there.
All mapping and regularity facts are derived from the two source cylinders. -/
theorem source_nested_boundary_observation_continuity {D : TriangleDomain}
    {F : NullFields} {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hC' : Internal.IsRadiusCylinder D F C')
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1) (c : ℝ) :
    let u := radiusCylinderOutgoingTimeInverse F C
    let s0 := radiusCylinderBoundaryTime F C C'.a0
    let s1 := radiusCylinderBoundaryTime F C C'.a1
    let J := Set.Icc s0 s1
    ContinuousOn u J ∧
      Set.MapsTo u J (Set.Icc C'.a0 C'.a1) ∧
      (∀ s ∈ J, radiusCylinderBoundaryTime F C (u s) = s) ∧
      ContinuousOn (nestedBoundaryObservationDensity F C C' c) J := by
  let u := radiusCylinderOutgoingTimeInverse F C
  let s0 := radiusCylinderBoundaryTime F C C'.a0
  let s1 := radiusCylinderBoundaryTime F C C'.a1
  let J := Set.Icc s0 s1
  change ContinuousOn u J ∧
    Set.MapsTo u J (Set.Icc C'.a0 C'.a1) ∧
    (∀ s ∈ J, radiusCylinderBoundaryTime F C (u s) = s) ∧
    ContinuousOn (nestedBoundaryObservationDensity F C C' c) J

  have hClock := radiusCylinder_boundaryTime_calculus hSource hC
  have hNormalization := radiusCylinder_chart_boundary_normalization hSource hC
  have hInnerStart : C'.a0 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart, hC'.1.le.trans hEnd⟩
  have hInnerEnd : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hC'.1.le, hEnd⟩

  have hStartTime :
      radiusCylinderBoundaryTime F C C.a0 ≤ s0 :=
    hClock.2.2.monotoneOn ⟨le_rfl, hC.1.le⟩ hInnerStart hStart
  have hEndTime : s1 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hClock.2.2.monotoneOn hInnerEnd ⟨hC.1.le, le_rfl⟩ hEnd
  have hS0Nonneg : 0 ≤ s0 := by
    rw [← hNormalization.1]
    exact hStartTime
  have hJSubset : J ⊆ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro s hs
    exact ⟨hS0Nonneg.trans hs.1, hs.2.trans hEndTime⟩

  have hInverseProperties := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1
  rcases hInverseProperties with ⟨_, hInverseMaps, _, hInverseTime⟩
  have hMapOuter : ∀ s ∈ J, u s ∈ Set.Icc C.a0 C.a1 := by
    intro s hs
    exact hInverseMaps s (hJSubset hs)
  have hTime : ∀ s ∈ J, radiusCylinderBoundaryTime F C (u s) = s := by
    intro s hs
    exact hInverseTime s (hJSubset hs)

  have hMapInner : Set.MapsTo u J (Set.Icc C'.a0 C'.a1) := by
    intro s hs
    have huOuter := hMapOuter s hs
    have huTime := hTime s hs
    have hLower : C'.a0 ≤ u s := by
      by_contra hnot
      have hlt : u s < C'.a0 := lt_of_not_ge hnot
      have hTimeLt := hClock.2.2 huOuter hInnerStart hlt
      have hTimeLt' : s < s0 := by
        simpa only [s0, huTime] using hTimeLt
      exact (not_lt_of_ge hs.1) hTimeLt'
    have hUpper : u s ≤ C'.a1 := by
      by_contra hnot
      have hlt : C'.a1 < u s := lt_of_not_ge hnot
      have hTimeLt := hClock.2.2 hInnerEnd huOuter hlt
      have hTimeLt' : s1 < s := by
        simpa only [s1, huTime] using hTimeLt
      exact (not_lt_of_ge hs.2) hTimeLt'
    exact ⟨hLower, hUpper⟩

  have hInverseContinuous :=
    (radiusCylinder_coordinate_inverse_continuousOn hSource hC).1
  have hUContinuous : ContinuousOn u J := hInverseContinuous.mono hJSubset

  have hObservationContinuous :=
    radiusCylinder_observationDensity_continuousOn hSource hC' c
  have hOuterDensityContinuous :=
    (radiusCylinder_boundaryDensity_contDiffOn hSource hC).continuousOn
  have hOuterInterval : Set.Icc C'.a0 C'.a1 ⊆ Set.Icc C.a0 C.a1 := by
    intro x hx
    exact ⟨hStart.trans hx.1, hx.2.trans hEnd⟩
  have hDenContinuous :
      ContinuousOn (fun x => -F.nu x (C.boundary x)) (Set.Icc C'.a0 C'.a1) :=
    hOuterDensityContinuous.mono hOuterInterval
  have hObservationComposite := hObservationContinuous.comp hUContinuous hMapInner
  have hDenComposite := hDenContinuous.comp hUContinuous hMapInner
  have hDenNonzero :
      ∀ s ∈ J, -F.nu (u s) (C.boundary (u s)) ≠ 0 := by
    intro s hs
    have hu := hMapOuter s hs
    have hOff := (hC.2.2 (u s) hu).1.1
    exact neg_ne_zero.mpr ((hSource.2.2.1 _ hOff).2.1).ne
  have hDensityContinuous := hObservationComposite.div hDenComposite hDenNonzero
  have hNestedDensityContinuous :
      ContinuousOn (nestedBoundaryObservationDensity F C C' c) J := by
    change ContinuousOn
      (fun s => sourceBoundaryObservationDensity F C' c (u s) /
        (-F.nu (u s) (C.boundary (u s)))) J
    exact hDensityContinuous

  exact ⟨hUContinuous, hMapInner, hTime, hNestedDensityContinuous⟩

end ExtensionPrinciple.Proofs
