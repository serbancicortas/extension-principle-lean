import ExtensionPrinciple.Proofs.CoordinateSubintervalTransport
import ExtensionPrinciple.Proofs.CylinderLateAxis
import ExtensionPrinciple.Proofs.CylinderLateIncomingBounds
import ExtensionPrinciple.Proofs.CylinderLateRadiusComparison
import ExtensionPrinciple.Proofs.CylinderRadialCoordinateCalculus
import ExtensionPrinciple.Proofs.HardyPrimitiveEndpoint
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import ExtensionPrinciple.Proofs.ShiftedHardyPrimitive

/-! The actual radial primitive Hardy estimate, latest TeX1405–1420. The
coordinate and observation bounds are produced from the source on the actual
late chart row; no estimate on the primitive is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_late_primitive_hardy
    {ui κ K s b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hK : 1 ≤ K) (c : ℝ)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : K*C.radius ≤ s) (hb : 0 < b) (hbL : b ≤ C.radius) :
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let inv := closedIntervalCoordinateInverse γ s row
    let β := radiusCylinderChartRadialBoundary F C c
    let P : ℝ → ℝ := fun t => ∫ σ in γ..t, β σ
    (∫ R in b..C.radius, (P (inv R)/R)^2) ≤
      4*K^2*Internal.boundaryObservation F C c C.a0 C.a1 := by
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let β := radiusCylinderChartRadialBoundary F C c
  let P : ℝ → ℝ := fun t => ∫ σ in γ..t, β σ
  let rate := fun t => radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)
  let J := Set.Icc γ s
  let t0 := inv b
  let qrow := fun t => (P t/row t)^2
  let qhardy := fun t => (P t/(t-γ))^2
  let w := fun t => qrow t*rate t
  change (∫ R in b..C.radius, (P (inv R)/R)^2) ≤
    4*K^2*Internal.boundaryObservation F C c C.a0 C.a1

  have hRadial := radiusCylinder_chart_radial_coordinate_calculus hSource hC hs
  have hγs : γ < s := by simpa only [γ] using hRadial.1
  have hJ : J = Set.Icc γ s := rfl
  have hγNonneg : 0 ≤ γ := by
    simpa only [γ] using
      radiusCylinder_late_axis_nonnegative hSource hC hGeometry hs hLate
  have hRowZero : row γ = 0 := by simpa only [row,γ] using hRadial.2.1
  have hRowTop : row s = C.radius := by simpa only [row] using hRadial.2.2.1
  have hRowContinuous : ContinuousOn row J := by
    simpa only [row,J] using hRadial.2.2.2.1
  have hRowStrict : StrictMonoOn row J := by
    simpa only [row,J] using hRadial.2.2.2.2.1
  have hRateContinuous : ContinuousOn rate J := by
    simpa only [rate,J] using hRadial.2.2.2.2.2.2
  have hRowDerivative : ∀ t ∈ J, HasDerivWithinAt row (rate t) J t := by
    intro t ht
    simpa only [row,rate,J] using (hRadial.2.2.2.2.2.1 t ht).1
  have hRatePositive : ∀ t ∈ J, 0 < rate t := by
    intro t ht
    simpa only [rate,J] using (hRadial.2.2.2.2.2.1 t ht).2

  have hSlice := radiusCylinder_chartAxis_timeSlice hSource hC s hs
  have hPoint : ∀ t ∈ J, (s,t) ∈ radiusCylinderChartPoints
      (originalTriangle ui) F C := by
    intro t ht
    have htSlice : t ∈ radiusCylinderChartTSlice (originalTriangle ui) F C s := by
      rw [hSlice.2]
      exact ht
    change (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C at htSlice
    exact htSlice
  have hLateRate : ∀ t ∈ J, rate t ≤ 1 := by
    intro t ht
    have hBounds := radiusCylinder_chartLate_incomingRate_bounds
      hSource hC hGeometry (hPoint t ht) hLate
    simpa only [rate] using hBounds.2.2
  have hLateRadius : ∀ t ∈ J, (t-γ)/K ≤ row t := by
    intro t ht
    have hBounds := radiusCylinder_chartLate_radius_bounds
      hSource hC hGeometry (hPoint t ht) hLate
    simpa only [row,γ] using hBounds.1

  have hObservationFields := radiusCylinder_chartObservation_fields_continuousOn
    hSource hC c
  have hBetaContinuous : ContinuousOn β
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
    simpa only [β] using hObservationFields.1
  have hJSubset : J ⊆ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro t ht
    exact ⟨hγNonneg.trans ht.1,ht.2.trans hs.2⟩
  have hBetaJ : ContinuousOn β J := hBetaContinuous.mono hJSubset
  have hBetaInt : IntervalIntegrable β volume γ s :=
    hBetaJ.intervalIntegrable_of_Icc hγs.le
  have hPContinuous : ContinuousOn P J := by
    change ContinuousOn P (Set.Icc γ s)
    rw [← Set.uIcc_of_le hγs.le]
    exact intervalIntegral.continuousOn_primitive_interval' hBetaInt
      Set.left_mem_uIcc
  have hHardy := shifted_primitive_over_radius_square_hardy hγs hBetaJ
  change (∫ t in γ..s, qhardy t) ≤ 4*(∫ t in γ..s, (β t)^2) at hHardy
  have hHardyIntegrable := shifted_primitive_over_radius_square_intervalIntegrable
    hγs hBetaJ
  change IntervalIntegrable qhardy volume γ s at hHardyIntegrable

  have hBeforeInt : IntervalIntegrable (fun t => (β t)^2) volume 0 γ := by
    have hβ0 := (hBetaContinuous.pow 2).mono
      (Set.Icc_subset_Icc le_rfl (hγs.le.trans hs.2))
    exact hβ0.intervalIntegrable_of_Icc hγNonneg
  have hAfterInt : IntervalIntegrable (fun t => (β t)^2) volume γ s :=
    (hBetaJ.pow 2).intervalIntegrable_of_Icc hγs.le
  have hSquareAdd := intervalIntegral.integral_add_adjacent_intervals hBeforeInt hAfterInt
  have hBeforeNonneg : 0 ≤ ∫ t in 0..γ, (β t)^2 :=
    intervalIntegral.integral_nonneg hγNonneg (fun t _ => sq_nonneg _)
  have hSquarePart : (∫ t in γ..s, (β t)^2) ≤ ∫ t in 0..s, (β t)^2 := by
    linarith only [hSquareAdd,hBeforeNonneg]
  have hObservation := radiusCylinder_chartObservation_partial_radial_budget
    hSource hC c hs
  have hSquareBudget : (∫ t in γ..s, (β t)^2) ≤
      Internal.boundaryObservation F C c C.a0 C.a1 := hSquarePart.trans hObservation

  have hInvData := closedIntervalCoordinateInverse_properties hγs
    hRowContinuous hRowStrict
  have hRRange : b ∈ Set.Icc (row γ) (row s) := by
    rw [hRowZero,hRowTop]
    exact ⟨hb.le,hbL⟩
  have ht0Data := hInvData.2.1 b hRRange
  have ht0J : t0 ∈ J := by simpa only [t0,inv,J] using ht0Data
  have hRowT0 : row t0 = b := by
    simpa only [t0,inv,row] using hInvData.2.2.2 b hRRange
  have ht0s : t0 ≤ s := ht0J.2
  have hGammaT0 : γ < t0 := by
    by_contra hnot
    have ht0le : t0 ≤ γ := le_of_not_gt hnot
    have hmono := hRowStrict.monotoneOn ht0J ⟨le_rfl,hγs.le⟩ ht0le
    rw [hRowT0,hRowZero] at hmono
    linarith
  have hSubJ : Set.Icc t0 s ⊆ J := by
    intro t ht
    exact ⟨le_trans ht0J.1 ht.1,ht.2⟩
  have hSInJ : s ∈ J := ⟨hγs.le,le_rfl⟩
  have hRowSubContinuous : ContinuousOn row (Set.Icc t0 s) := hRowContinuous.mono hSubJ
  have hRateSubContinuous : ContinuousOn rate (Set.Icc t0 s) := hRateContinuous.mono hSubJ
  have hPSubContinuous : ContinuousOn P (Set.Icc t0 s) := hPContinuous.mono hSubJ
  have hRowPositive : ∀ t ∈ Set.Icc t0 s, 0 < row t := by
    intro t ht
    have hLower := hLateRadius t (hSubJ ht)
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have htDelta : 0 < t-γ := sub_pos.mpr (hGammaT0.trans_le ht.1)
    have hDeltaK : 0 < (t-γ)/K := div_pos htDelta hKpos
    exact hDeltaK.trans_le hLower
  have hTDeltaPositive : ∀ t ∈ Set.Icc t0 s, 0 < t-γ := by
    intro t ht
    exact sub_pos.mpr (hGammaT0.trans_le ht.1)
  have hQrowContinuous : ContinuousOn qrow (Set.Icc t0 s) := by
    dsimp [qrow]
    apply (hPSubContinuous.div hRowSubContinuous ?_).pow 2
    intro t ht
    exact ne_of_gt (hRowPositive t ht)
  have hWContinuous : ContinuousOn w (Set.Icc t0 s) :=
    (hQrowContinuous.mul hRateSubContinuous)
  have hQhardyContinuous : ContinuousOn qhardy (Set.Icc t0 s) := by
    dsimp [qhardy]
    apply (hPSubContinuous.div (continuousOn_id.sub continuousOn_const) ?_).pow 2
    intro t ht
    exact ne_of_gt (hTDeltaPositive t ht)

  have hTransport := coordinate_globalInverse_subinterval_integral
    (A := γ) (B := s) (a := t0) (b := s)
    hγs ht0J hSInJ ht0s hRowContinuous hRowStrict hRateContinuous
    hRowDerivative (fun t ht => ne_of_gt (hRatePositive t ht)) hWContinuous
  have hTransport' :
      (∫ R in b..C.radius,
        w (inv R)/(rate (inv R))) = ∫ t in t0..s, w t := by
    simpa only [hRowT0,hRowTop] using hTransport
  have hRadialIntegral : (∫ R in b..C.radius, (P (inv R)/R)^2) =
      ∫ t in t0..s, w t := by
    calc
      (∫ R in b..C.radius, (P (inv R)/R)^2) =
          ∫ R in b..C.radius, w (inv R)/(rate (inv R)) := by
            apply intervalIntegral.integral_congr
            intro R hR
            have hRcc : R ∈ Set.Icc b C.radius := by
              simpa only [Set.uIcc_of_le hbL] using hR
            have hInvY : R ∈ Set.Icc (row γ) (row s) := by
              rw [hRowZero,hRowTop]
              exact ⟨le_trans hb.le hRcc.1,hRcc.2⟩
            have hInvRange := hInvData.2.1 R hInvY
            have hRateNe := ne_of_gt (hRatePositive (inv R) hInvRange)
            dsimp [w,qrow]
            have hRowInv : row (inv R) = R := hInvData.2.2.2 R hInvY
            rw [hRowInv]
            field_simp [hRateNe]
      _ = ∫ t in t0..s, w t := hTransport'
  have hHardySubInt : IntervalIntegrable qhardy volume t0 s :=
    hQhardyContinuous.intervalIntegrable_of_Icc ht0s
  have hWInt : IntervalIntegrable w volume t0 s :=
    hWContinuous.intervalIntegrable_of_Icc ht0s
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hPointwise : ∀ t ∈ Set.Icc t0 s, w t ≤ K^2*qhardy t := by
    intro t ht
    have htJ := hSubJ ht
    have hRate := hLateRate t htJ
    have hRowLow := hLateRadius t htJ
    have hRowPos := hRowPositive t ht
    have hDeltaPos := hTDeltaPositive t ht
    have hDeltaK : t-γ ≤ K*row t := by
      simpa only [mul_comm] using (div_le_iff₀ hKpos).1 hRowLow
    have hReciprocal : 1/row t ≤ K/(t-γ) :=
      (div_le_div_iff₀ hRowPos hDeltaPos).2 (by simpa only [one_mul] using hDeltaK)
    have hSquareReciprocal : (1/row t)^2 ≤ (K/(t-γ))^2 := by
      exact (sq_le_sq₀ (by positivity) (by positivity)).2 hReciprocal
    have hPrimitiveSquare : 0 ≤ (P t)^2 := sq_nonneg (P t)
    have hQuotientComparison : qrow t ≤ K^2*qhardy t := by
      dsimp [qrow,qhardy]
      calc
        (P t/row t)^2 = (P t)^2*(1/row t)^2 := by
          field_simp [ne_of_gt hRowPos]
        _ ≤ (P t)^2*(K/(t-γ))^2 :=
          mul_le_mul_of_nonneg_left hSquareReciprocal hPrimitiveSquare
        _ = K^2*(P t/(t-γ))^2 := by
          field_simp [ne_of_gt hDeltaPos]
          <;> ring
    calc
      w t = qrow t*rate t := rfl
      _ ≤ qrow t*1 := mul_le_mul_of_nonneg_left hRate (sq_nonneg _)
      _ = qrow t := by ring
      _ ≤ K^2*qhardy t := hQuotientComparison
  have hScaledInt : IntervalIntegrable (fun t => K^2*qhardy t) volume t0 s := by
    have h := hHardySubInt.const_mul (K^2)
    simpa only [smul_eq_mul] using h
  have hIntegralCompare := intervalIntegral.integral_mono_on ht0s
    hWInt hScaledInt hPointwise
  have hIntegralBound : (∫ t in t0..s, w t) ≤
      K^2*(∫ t in t0..s, qhardy t) := by
    simpa only [intervalIntegral.integral_const_mul] using hIntegralCompare
  have hHardySub : (∫ t in t0..s, qhardy t) ≤ ∫ t in γ..s, qhardy t := by
    have hQOn : IntegrableOn qhardy (Set.Ioc γ s) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hγs.le).1 hHardyIntegrable
    have hBeforeOn : IntegrableOn qhardy (Set.Ioc γ t0) volume :=
      hQOn.mono_set (by
        intro t ht
        exact ⟨ht.1,ht.2.trans ht0s⟩)
    have hBeforeInt : IntervalIntegrable qhardy volume γ t0 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hGammaT0.le).2 hBeforeOn
    have hAdd := intervalIntegral.integral_add_adjacent_intervals hBeforeInt hHardySubInt
    have hBeforeNonneg : 0 ≤ ∫ t in γ..t0, qhardy t :=
      intervalIntegral.integral_nonneg hGammaT0.le (fun t _ => sq_nonneg _)
    linarith only [hAdd,hBeforeNonneg]
  have hFinal : (∫ R in b..C.radius, (P (inv R)/R)^2) ≤
      4*K^2*Internal.boundaryObservation F C c C.a0 C.a1 := by
    calc
      (∫ R in b..C.radius, (P (inv R)/R)^2) = ∫ t in t0..s, w t := hRadialIntegral
      _ ≤ K^2*(∫ t in t0..s, qhardy t) := hIntegralBound
      _ ≤ K^2*(∫ t in γ..s, qhardy t) :=
        mul_le_mul_of_nonneg_left hHardySub (sq_nonneg K)
      _ ≤ K^2*(4*(∫ t in γ..s, (β t)^2)) :=
        mul_le_mul_of_nonneg_left hHardy (sq_nonneg K)
      _ ≤ 4*K^2*Internal.boundaryObservation F C c C.a0 C.a1 := by
        have hBudget := mul_le_mul_of_nonneg_left hSquareBudget
          (show 0 ≤ (4:ℝ)*K^2 by positivity)
        convert hBudget using 1 <;> ring
  exact hFinal

end ExtensionPrinciple.Proofs
