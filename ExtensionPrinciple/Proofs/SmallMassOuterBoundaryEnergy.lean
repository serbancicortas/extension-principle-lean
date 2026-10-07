import ExtensionPrinciple.Proofs.CoordinateSubintervalTransport
import ExtensionPrinciple.Proofs.SmallMassAnnulusCoordinates
import ExtensionPrinciple.Proofs.SmallMassWeakChartRates
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! The boundary-derivative contribution on the full outer annulus,
latest TeX1421–1430. The lower endpoint is any source-certified radius
between `32 M` and the cylinder radius. Row regularity, inverse properties,
and weak-rate bounds are derived from accepted source providers. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The radial boundary derivative has energy at most twice the source
observation on every actual outer annulus `[b,L]` with `32 M ≤ b ≤ L`. -/
theorem source_radiusCylinder_small_observation_outer_boundary_energy
    {ui κ K δ s b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : (K+2)*C.radius ≤ s)
    (hb : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ b)
    (hbL : b ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let inv := closedIntervalCoordinateInverse γ s row
    let β := radiusCylinderChartRadialBoundary F C c
    let rate := fun t => radiusCylinderIncomingRate F C
      (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t)
    let d := fun R => rate (inv R)
    (∫ R in b..C.radius, (β (inv R)/d R)^2) ≤
      2*Internal.boundaryObservation F C c C.a0 C.a1 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let β := radiusCylinderChartRadialBoundary F C c
  let rate := fun t => radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)
  let d := fun R => rate (inv R)
  change (∫ R in b..C.radius, (β (inv R)/d R)^2) ≤
    2*Internal.boundaryObservation F C c C.a0 C.a1

  have hb0b : b0 ≤ b := by simpa only [b0,M] using hb
  have hSizeCoordinates : b0 ≤ C.radius := hb0b.trans hbL
  have hCoordinates := source_radiusCylinder_small_observation_annulus_coordinates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
    hSizeCoordinates

  have hRadial := radiusCylinder_chart_radial_coordinate_calculus hSource hC hs
  have hγs : γ < s := by simpa only [γ] using hRadial.1
  have hRowContinuous : ContinuousOn row (Set.Icc γ s) := by
    simpa only [row] using hRadial.2.2.2.1
  have hRowStrict : StrictMonoOn row (Set.Icc γ s) := by
    simpa only [row] using hRadial.2.2.2.2.1
  have hRowRateContinuous : ContinuousOn rate (Set.Icc γ s) := by
    simpa only [rate] using hRadial.2.2.2.2.2.2
  let ta := inv b
  let tb := inv C.radius
  let J := Set.Icc ta tb
  have hAtA := hCoordinates.2.1 b ⟨hb0b,hbL⟩
  have hAtB := hCoordinates.2.1 C.radius ⟨hSizeCoordinates,le_rfl⟩
  have htaI : ta ∈ Set.Icc γ s := by simpa only [ta,inv] using hAtA.1
  have htbI : tb ∈ Set.Icc γ s := by simpa only [tb,inv] using hAtB.1
  have hRowA : row ta = b := by simpa only [ta,inv,row] using hAtA.2.1
  have hRowB : row tb = C.radius := by simpa only [tb,inv,row] using hAtB.2.1
  have htab : ta ≤ tb := by
    by_contra hnot
    have hba : tb < ta := lt_of_not_ge hnot
    have hOrder := hRowStrict htbI htaI hba
    rw [hRowB,hRowA] at hOrder
    exact (not_lt_of_ge hbL) hOrder
  have hJSubset : J ⊆ Set.Icc γ s := by
    intro t ht
    exact ⟨le_trans htaI.1 ht.1,le_trans ht.2 htbI.2⟩
  have hRowJ : ∀ t ∈ J, row t ∈ Set.Icc b C.radius := by
    intro t ht
    have hMonoA := hRowStrict.monotoneOn htaI (hJSubset ht) ht.1
    have hMonoB := hRowStrict.monotoneOn (hJSubset ht) htbI ht.2
    rw [hRowA] at hMonoA
    rw [hRowB] at hMonoB
    exact ⟨hMonoA,hMonoB⟩
  have hTnonneg : 0 ≤ radiusCylinderBoundaryTime F C C.a1 := hs.1.trans hs.2
  have hTmem : radiusCylinderBoundaryTime F C C.a1 ∈
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := ⟨hTnonneg,le_rfl⟩
  have hBetaFull := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hBetaContinuous : ContinuousOn β
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
    simpa only [β] using hBetaFull.1
  have hBetaJ : ContinuousOn β J := hBetaContinuous.mono (by
    intro t ht
    have hti := hJSubset ht
    have hAxisNonneg := radiusCylinder_late_axis_nonnegative hSource hC hGeometry hs
      (by
        have hStep : K*C.radius ≤ (K+2)*C.radius := by nlinarith [hC.2.1]
        exact hStep.trans hLate)
    exact ⟨hAxisNonneg.trans hti.1,hti.2.trans hs.2⟩)
  have hRatePositive : ∀ t ∈ J, 0 < rate t := by
    intro t ht
    exact (hRadial.2.2.2.2.2.1 t (hJSubset ht)).2
  have hRateHalf : ∀ t ∈ J, (1:ℝ)/2 ≤ rate t := by
    intro t ht
    have htI := hJSubset ht
    have hPoint : (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C := by
      apply (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mpr
      exact ⟨hs,htI.1,htI.2⟩
    have hCollar : 32*M ≤ row t := by
      exact hb.trans (hRowJ t ht).1
    have hLateK : K*C.radius ≤ s := by
      have hStep : K*C.radius ≤ (K+2)*C.radius := by nlinarith [hC.2.1]
      exact hStep.trans hLate
    have hRates := source_radiusCylinder_small_observation_weak_chart_rates
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hPoint hLateK
      (by simpa only [b0,M,row] using hCollar)
    simpa only [rate] using hRates.2.2.2.2.1

  let w : ℝ → ℝ := fun t => β t ^ 2 / rate t
  have hWContinuous : ContinuousOn w J := by
    dsimp [w]
    exact (hBetaJ.pow 2).div (hRowRateContinuous.mono hJSubset)
      (fun t ht => ne_of_gt (hRatePositive t ht))
  have hTransport := coordinate_globalInverse_subinterval_integral
    hγs htaI htbI htab hRowContinuous hRowStrict hRowRateContinuous
    (fun t ht => (hRadial.2.2.2.2.2.1 t ht).1)
    (fun t ht => ne_of_gt (hRadial.2.2.2.2.2.1 t ht).2) hWContinuous
  have hTransport' :
      (∫ R in b..C.radius, w (inv R)/rate (inv R)) =
        ∫ t in ta..tb, w t := by
    change (∫ R in row ta..row tb, w (inv R)/rate (inv R)) =
      ∫ t in ta..tb, w t at hTransport
    rw [hRowA,hRowB] at hTransport
    exact hTransport
  have hTargetEq :
      (∫ R in b..C.radius, (β (inv R)/d R)^2) =
        ∫ R in b..C.radius, w (inv R)/rate (inv R) := by
    apply intervalIntegral.integral_congr
    intro R hR
    have hRfull : R ∈ Set.Icc b C.radius := by
      simpa only [Set.uIcc_of_le hbL] using hR
    have hInvI := (hCoordinates.2.1 R
      ⟨hb0b.trans hRfull.1,hRfull.2⟩).1
    have hRatePos := hRadial.2.2.2.2.2.1 (inv R) hInvI |>.2
    dsimp [d,w]
    field_simp [ne_of_gt hRatePos] <;> ring
  have hMainTransport := hTargetEq.trans hTransport'

  have hBetaRatePoint : ∀ t ∈ J, β t ^ 2 / rate t ≤ 2*β t^2 := by
    intro t ht
    have hPos := hRatePositive t ht
    have hBetaSq : 0 ≤ β t ^ 2 := sq_nonneg (β t)
    have hOne : 1 ≤ 2*rate t := by linarith [hRateHalf t ht]
    apply (div_le_iff₀ hPos).mpr
    calc
      β t ^ 2 ≤ β t ^ 2 * (2*rate t) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hBetaSq
      _ = (2*β t^2)*rate t := by ring
  have hBetaRateIntegrable : IntervalIntegrable w volume ta tb :=
    hWContinuous.intervalIntegrable_of_Icc htab
  have hBetaSquareContinuous : ContinuousOn (fun t => β t^2) J := hBetaJ.pow 2
  have hDoubleContinuous : ContinuousOn (fun t => 2*β t^2) J := by
    exact (continuousOn_const (c := (2:ℝ))).mul hBetaSquareContinuous
  have hCompare := intervalIntegral.integral_mono_on htab
    hBetaRateIntegrable
    (hDoubleContinuous.intervalIntegrable_of_Icc htab)
    hBetaRatePoint
  have hBetaSquareNonneg : ∀ t, 0 ≤ β t^2 := fun t => sq_nonneg (β t)
  have hSubinterval : Set.Icc ta tb ⊆ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro t ht
    have htI := hJSubset ht
    have hAxisNonneg := radiusCylinder_late_axis_nonnegative hSource hC hGeometry hs
      (by
        have hStep : K*C.radius ≤ (K+2)*C.radius := by nlinarith [hC.2.1]
        exact hStep.trans hLate)
    exact ⟨hAxisNonneg.trans htI.1,htI.2.trans hs.2⟩
  have hBetaFullInt : IntervalIntegrable (fun t => β t^2) volume 0
      (radiusCylinderBoundaryTime F C C.a1) :=
    (hBetaContinuous.pow 2).intervalIntegrable_of_Icc hTnonneg
  have hBetaSubInt := intervalIntegral.integral_mono_interval
    (show 0 ≤ ta from hSubinterval ⟨le_rfl, htab⟩ |>.1)
    htab
    (show tb ≤ radiusCylinderBoundaryTime F C C.a1 from
      hSubinterval ⟨htab,le_rfl⟩ |>.2)
    (ae_of_all _ hBetaSquareNonneg)
    hBetaFullInt
  have hObservationBudget := radiusCylinder_chartObservation_partial_radial_budget
    hSource hC c hTmem
  have hMainBound :
      (∫ R in b..C.radius, (β (inv R)/d R)^2) ≤
        2*Internal.boundaryObservation F C c C.a0 C.a1 := by
    rw [hMainTransport]
    calc
      (∫ t in ta..tb, w t) ≤ ∫ t in ta..tb, 2*β t^2 := hCompare
      _ = 2*(∫ t in ta..tb, β t^2) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ 2*(∫ t in 0..radiusCylinderBoundaryTime F C C.a1, β t^2) :=
        mul_le_mul_of_nonneg_left hBetaSubInt (by norm_num)
      _ ≤ 2*Internal.boundaryObservation F C c C.a0 C.a1 :=
        mul_le_mul_of_nonneg_left hObservationBudget (by norm_num)
  exact hMainBound

end ExtensionPrinciple.Proofs
