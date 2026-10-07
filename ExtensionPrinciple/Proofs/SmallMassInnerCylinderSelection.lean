import ExtensionPrinciple.Proofs.ContainedRadiusCylinder
import ExtensionPrinciple.Proofs.CylinderDurationPrefix
import ExtensionPrinciple.Proofs.SmallMassNestedDurationBounds
import ExtensionPrinciple.Proofs.BoundaryTimeLevel
import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import ExtensionPrinciple.Proofs.CylinderChartNormalization

/-! Select a genuine late inner cylinder and then its prescribed-duration
prefix, latest TeX 1491–1503 and 1526–1538. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Construct an actual inner cylinder on a late outer-clock interval with
the requested radius and duration. Here the paper's outer scale `L` is the
outer cylinder radius. -/
theorem source_smallMass_inner_cylinder_selection
    {ui κ K δ b d : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hLong : (K+4)*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hb : 0 < b) (hbUpper : b ≤ C.radius)
    (hSize : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ b)
    (hd : 0 < d) (hdUpper : 2*d ≤ C.radius) :
    ∃ C' : Internal.RadiusCylinder,
      C'.radius = b ∧
      Internal.IsRadiusCylinder (originalTriangle ui) F C' ∧
      Internal.CylinderGeometry (originalTriangle ui) F C' κ K ∧
      C.a0 ≤ C'.a0 ∧ C'.a1 ≤ C.a1 ∧
      radiusCylinderBoundaryTime F C C'.a0 = (K+2)*C.radius ∧
      radiusCylinderBoundaryTime F C C'.a1 ≤ (K+3)*C.radius ∧
      Internal.boundaryDuration F C' C'.a0 C'.a1 = d ∧
      radiusCylinderBoundaryTime F C C'.a1 -
        radiusCylinderBoundaryTime F C C'.a0 ≤ 2*d := by
  let τ := radiusCylinderBoundaryTime F C
  let q0 := (K+2)*C.radius
  let q1 := (K+3)*C.radius

  have hRadius : 0 < C.radius := hC.2.1
  have hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1 := by
    calc
      K*C.radius ≤ (K+4)*C.radius := by
        exact mul_le_mul_of_nonneg_right (by linarith) hRadius.le
      _ ≤ Internal.boundaryDuration F C C.a0 C.a1 := hLong
  have hTimeZero := (radiusCylinder_chart_boundary_normalization hSource hC).1
  have hFullDuration := radiusCylinder_boundaryDuration_eq_time_difference
    hSource hC ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le
  have hEndTime : (K+4)*C.radius ≤ τ C.a1 := by
    rw [hFullDuration,hTimeZero] at hLong
    simpa only [sub_zero,τ] using hLong
  have hq0Pos : 0 < q0 := by
    dsimp [q0]
    positivity
  have hq0Lower : τ C.a0 ≤ q0 := by
    change radiusCylinderBoundaryTime F C C.a0 ≤ q0
    rw [hTimeZero]
    exact hq0Pos.le
  have hq1Lower : τ C.a0 ≤ q1 := by
    change radiusCylinderBoundaryTime F C C.a0 ≤ q1
    rw [hTimeZero]
    dsimp [q1]
    positivity
  have hq01 : q0 < q1 := by
    dsimp [q0,q1]
    nlinarith [hRadius]
  have hq0Upper : q0 ≤ τ C.a1 := by
    dsimp [q0]
    exact (mul_le_mul_of_nonneg_right (by linarith : K+2 ≤ K+4) hRadius.le).trans hEndTime
  have hq1Upper : q1 ≤ τ C.a1 := by
    dsimp [q1]
    exact (mul_le_mul_of_nonneg_right (by linarith : K+3 ≤ K+4) hRadius.le).trans hEndTime

  obtain ⟨a0,⟨ha0Bounds,ha0Level⟩,_ha0Unique⟩ :=
    radiusCylinder_boundaryTime_level_existsUnique hSource hC
      ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le hq0Lower hq0Upper
  obtain ⟨a1,⟨ha1Bounds,ha1Level⟩,_ha1Unique⟩ :=
    radiusCylinder_boundaryTime_level_existsUnique hSource hC
      ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le hq1Lower hq1Upper
  have ha0Strict : C.a0 < a0 := by
    by_contra hNot
    have hLe : a0 ≤ C.a0 := le_of_not_gt hNot
    have hEq : a0 = C.a0 := le_antisymm hLe ha0Bounds.1
    rw [hEq,hTimeZero] at ha0Level
    linarith only [hq0Pos,ha0Level]
  have ha01 : a0 < a1 := by
    by_contra hNot
    have hLe : a1 ≤ a0 := le_of_not_gt hNot
    rcases hLe.eq_or_lt with hEq | hLt
    · rw [hEq,ha0Level] at ha1Level
      linarith [hq01]
    · have hClock := (radiusCylinder_boundaryTime_calculus hSource hC).2.2
      have hTimeLt := hClock ha1Bounds ha0Bounds hLt
      rw [ha1Level,ha0Level] at hTimeLt
      exact (not_lt_of_ge hq01.le) hTimeLt

  obtain ⟨Cwhole,hWholeStart,hWholeEnd,hWholeRadius,hCwhole,hGwhole⟩ :=
    source_contained_radius_cylinder_exists hSource hC hGeometry
      ha0Bounds.1 ha01 ha1Bounds.2 hb hbUpper
  have hWholeStartTime : τ Cwhole.a0 = q0 := by
    rw [hWholeStart]
    exact ha0Level
  have hWholeEndTime : τ Cwhole.a1 = q1 := by
    rw [hWholeEnd]
    exact ha1Level

  have hWholeDurationBounds := source_smallMass_nested_boundary_duration_bounds
    hSource hC hGeometry hCwhole hκ hK c hMass hBudget hδ hObservation
      (by simpa only [hWholeStart] using ha0Bounds.1)
      (by simpa only [hWholeEnd] using ha1Bounds.2)
      (by simpa only [hWholeRadius] using hbUpper)
      (by rw [hWholeRadius]; exact hSize)
      (by change q0 ≤ τ Cwhole.a0; exact hWholeStartTime.ge)
  have hWholeSpan : τ Cwhole.a1-τ Cwhole.a0 = C.radius := by
    rw [hWholeEndTime,hWholeStartTime]
    dsimp [q0,q1]
    ring
  have hWholeDurationLower : C.radius/2 ≤
      Internal.boundaryDuration F Cwhole Cwhole.a0 Cwhole.a1 := by
    have hLower := hWholeDurationBounds.1
    change (τ Cwhole.a1-τ Cwhole.a0)/2 ≤ _ at hLower
    rw [hWholeSpan] at hLower
    exact hLower
  have hdFitsWhole : d ≤ Internal.boundaryDuration F Cwhole Cwhole.a0 Cwhole.a1 := by
    nlinarith [hdUpper,hWholeDurationLower]

  obtain ⟨Cprefix,hPrefixStart,hPrefixRadius,hPrefixBoundary,hPrefixEnd,
      hCprefix,hGprefix,hPrefixDuration,_hPrefixInitial,_hPrefixObservation⟩ :=
    source_radiusCylinder_duration_prefix hSource hCwhole hGwhole hd hdFitsWhole

  have hPrefixStartOuter : C.a0 ≤ Cprefix.a0 := by
    calc
      C.a0 ≤ Cwhole.a0 := by simpa only [hWholeStart] using ha0Bounds.1
      _ = Cprefix.a0 := hPrefixStart.symm
  have hPrefixEndOuter : Cprefix.a1 ≤ C.a1 := by
    calc
      Cprefix.a1 ≤ Cwhole.a1 := hPrefixEnd
      _ ≤ C.a1 := by simpa only [hWholeEnd] using ha1Bounds.2
  have hPrefixRadiusOuter : Cprefix.radius ≤ C.radius := by
    calc
      Cprefix.radius = Cwhole.radius := hPrefixRadius
      _ = b := hWholeRadius
      _ ≤ C.radius := hbUpper
  have hPrefixStartTime : τ Cprefix.a0 = q0 := by
    calc
      τ Cprefix.a0 = τ Cwhole.a0 := by rw [hPrefixStart]
      _ = q0 := hWholeStartTime
  have hClockOuter := (radiusCylinder_boundaryTime_calculus hSource hC).2.2
  have hPrefixEndMember : Cprefix.a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hPrefixStartOuter.trans hCprefix.1.le,hPrefixEndOuter⟩
  have hWholeEndMember : Cwhole.a1 ∈ Set.Icc C.a0 C.a1 :=
    by simpa only [hWholeEnd] using ha1Bounds
  have hPrefixEndTime : τ Cprefix.a1 ≤ q1 := by
    calc
      τ Cprefix.a1 ≤ τ Cwhole.a1 :=
        hClockOuter.monotoneOn hPrefixEndMember hWholeEndMember hPrefixEnd
      _ = q1 := hWholeEndTime

  have hPrefixDurationBounds := source_smallMass_nested_boundary_duration_bounds
    hSource hC hGeometry hCprefix hκ hK c hMass hBudget hδ hObservation
      hPrefixStartOuter hPrefixEndOuter hPrefixRadiusOuter
      (by rw [hPrefixRadius,hWholeRadius]; exact hSize)
      (by change q0 ≤ τ Cprefix.a0; exact hPrefixStartTime.ge)
  have hPrefixSpanBound :
      τ Cprefix.a1-τ Cprefix.a0 ≤ 2*d := by
    have hLower := hPrefixDurationBounds.1
    change (τ Cprefix.a1-τ Cprefix.a0)/2 ≤ _ at hLower
    rw [hPrefixDuration,hPrefixStartTime] at hLower
    rw [hPrefixStartTime]
    linarith only [hLower]

  refine ⟨Cprefix,hPrefixRadius.trans hWholeRadius,hCprefix,hGprefix,
    hPrefixStartOuter,hPrefixEndOuter,hPrefixStartTime,hPrefixEndTime,
    hPrefixDuration,hPrefixSpanBound⟩

end ExtensionPrinciple.Proofs
