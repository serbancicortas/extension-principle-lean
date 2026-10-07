import ExtensionPrinciple.Proofs.NestedBoundaryIncomingClock
import ExtensionPrinciple.Proofs.SmallMassNestedBoundaryCoordinates
import ExtensionPrinciple.Proofs.CoordinateIntegralTransport
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import Mathlib.Tactic

/-! The radial boundary-data term on an actual nested cylinder, latest
TeX 1467–1479 and 824–850. The inner clock and its lapse factors are those
of the same outer source chart. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The radial trace on a nested boundary has the source observation budget
when measured in the outer chart's proper-time density. -/
theorem source_smallMass_nested_boundary_radial_energy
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
    let rho := nestedBoundaryDurationDensity F C C'
    let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
    let β := radiusCylinderChartRadialBoundary F C c
    (∫ s in s0..s1, rho s * (β (t s)/d s)^2) ≤
      2*Internal.boundaryObservation F C c C.a0 C.a1 := by
  let s0 := radiusCylinderBoundaryTime F C C'.a0
  let s1 := radiusCylinderBoundaryTime F C C'.a1
  let J := Set.Icc s0 s1
  let u := radiusCylinderOutgoingTimeInverse F C
  let v := fun s => C'.boundary (u s)
  let t := fun s => radiusCylinderIncomingTimeExtension F C (v s)
  let rho := nestedBoundaryDurationDensity F C C'
  let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
  let β := radiusCylinderChartRadialBoundary F C c
  change (∫ s in s0..s1, rho s * (β (t s)/d s)^2) ≤
    2*Internal.boundaryObservation F C c C.a0 C.a1

  have hBoundaryTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hBoundaryNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hInnerStart : C'.a0 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart,hC'.1.le.trans hEnd⟩
  have hInnerEnd : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hC'.1.le,hEnd⟩
  have hs01 : s0 < s1 := by
    dsimp [s0,s1]
    exact hBoundaryTime.2.2 hInnerStart hInnerEnd hC'.1

  have hCoordinates := source_smallMass_nested_boundary_coordinates
    hSource hC hGeometry hC' hκ hK c hMass hBudget hδ hObservation
    hStart hEnd hRadius hSize hLate
  change ContinuousOn t J ∧ StrictMonoOn t J ∧
    (∀ s ∈ J,
      (s,t s) ∈ radiusCylinderChartPoints (originalTriangle ui) F C ∧
      0 ≤ t s ∧ t s ≤ s ∧
      s ≤ radiusCylinderBoundaryTime F C C.a1 ∧
      radiusCylinderChartRadius F C s (t s) = C'.radius ∧
      closedIntervalCoordinateInverse (radiusCylinderChartAxisTime F C s) s
        (radiusCylinderChartRadius F C s) C'.radius = t s ∧
      (1/2:ℝ) ≤ rho s ∧ rho s ≤ 1 ∧
      (1/2:ℝ) ≤ d s ∧ d s ≤ 1) at hCoordinates
  rcases hCoordinates with ⟨hTContinuous,hTStrict,hCert⟩

  have hClock := radiusCylinder_nested_boundary_incoming_clock
    hSource hC hC' hStart hEnd hRadius
  change ContinuousOn t J ∧ ContinuousOn rho J ∧ ContinuousOn d J ∧
    StrictMonoOn t J ∧
    (∀ s ∈ J, 0 < rho s ∧ 0 < d s ∧
      HasDerivWithinAt t (rho s/d s) J s) at hClock
  rcases hClock with ⟨_,hRhoContinuous,hDContinuous,_,hClockAt⟩

  have hTimage : t '' J ⊆ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    rintro y ⟨s,hs,rfl⟩
    rcases hCert s hs with ⟨_,ht0,hts,hsTop,_,_,_,_,_,_⟩
    exact ⟨ht0,hts.trans hsTop⟩
  have hBetaFields := radiusCylinder_chartObservation_fields_continuousOn
    hSource hC c
  have hBetaContinuous : ContinuousOn β
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
    simpa only [β] using hBetaFields.1
  have hBetaSquareContinuous : ContinuousOn (fun y => β y^2)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := hBetaContinuous.pow 2
  have hBetaOnImage : ContinuousOn (fun y => β y^2) (t '' J) :=
    hBetaSquareContinuous.mono hTimage
  have hRatePositive : ∀ s ∈ J, 0 < d s := by
    intro s hs
    exact (hClockAt s hs).2.1
  have hRhoDContinuous : ContinuousOn (fun s => rho s/d s) J :=
    hRhoContinuous.div hDContinuous (fun s hs => ne_of_gt (hRatePositive s hs))
  have hTransport := coordinate_integral_transport hs01 hTContinuous
    hRhoDContinuous (fun s hs => (hClockAt s hs).2.2) hBetaOnImage

  have hBetaTContinuous : ContinuousOn (fun s => β (t s)) J :=
    hBetaContinuous.comp hTContinuous (fun s hs => hTimage ⟨s,hs,rfl⟩)
  have hRateDivPositive : ∀ s ∈ J, d s ≠ 0 := by
    intro s hs
    exact ne_of_gt (hRatePositive s hs)
  have hTargetContinuous : ContinuousOn
      (fun s => rho s * (β (t s)/d s)^2) J :=
    hRhoContinuous.mul ((hBetaTContinuous.div hDContinuous hRateDivPositive).pow 2)
  have hTransportContinuous : ContinuousOn
      (fun s => (β (t s))^2 * (rho s/d s)) J :=
    hBetaTContinuous.pow 2 |>.mul hRhoDContinuous
  have hTargetIntegrable :
      IntervalIntegrable (fun s => rho s * (β (t s)/d s)^2) volume s0 s1 :=
    hTargetContinuous.intervalIntegrable_of_Icc hs01.le
  have hPointwise : ∀ s ∈ J,
      rho s * (β (t s)/d s)^2 ≤
        2*((β (t s))^2 * (rho s/d s)) := by
    intro s hs
    have hRateHalf : (1/2:ℝ) ≤ d s := (hCert s hs).2.2.2.2.2.2.2.2.1
    have hRhoNonneg : 0 ≤ rho s :=
      (by norm_num : (0:ℝ) ≤ 1/2).trans ((hCert s hs).2.2.2.2.2.2.1)
    have hdPos : 0 < d s := hRatePositive s hs
    have hTwoD : 1 ≤ 2*d s := by linarith
    have hInvFactor : 1/(d s)^2 ≤ 2/d s := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hdPos) hdPos).2
      have hCross := mul_le_mul_of_nonneg_left hTwoD hdPos.le
      nlinarith only [hCross]
    calc
      rho s * (β (t s)/d s)^2 =
          (rho s*(β (t s))^2)*(1/(d s)^2) := by
        field_simp [ne_of_gt hdPos]
        <;> ring
      _ ≤ (rho s*(β (t s))^2)*(2/d s) :=
        mul_le_mul_of_nonneg_left hInvFactor
          (mul_nonneg hRhoNonneg (sq_nonneg (β (t s))))
      _ = 2*((β (t s))^2*(rho s/d s)) := by ring
  have hCompare :
      (∫ s in s0..s1, rho s * (β (t s)/d s)^2) ≤
        2*(∫ s in s0..s1, (β (t s))^2*(rho s/d s)) := by
    have h := intervalIntegral.integral_mono_on hs01.le hTargetIntegrable
      ((continuousOn_const.mul hTransportContinuous).intervalIntegrable_of_Icc hs01.le)
      hPointwise
    change (∫ s in s0..s1, rho s * (β (t s)/d s)^2) ≤
      ∫ s in s0..s1, (fun _ : ℝ => (2:ℝ)) s *
        ((β (t s))^2*(rho s/d s)) at h
    rw [intervalIntegral.integral_const_mul] at h
    exact h

  have hs0I : s0 ∈ J := ⟨le_rfl,hs01.le⟩
  have hs1I : s1 ∈ J := ⟨hs01.le,le_rfl⟩
  have ht01 : t s0 < t s1 := hTStrict hs0I hs1I hs01
  have ht0 : t s0 ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    hTimage ⟨s0,hs0I,rfl⟩
  have ht1 : t s1 ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    hTimage ⟨s1,hs1I,rfl⟩
  have hBetaSquareNonneg : ∀ y ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
      0 ≤ β y^2 := by
    intro y hy
    exact sq_nonneg (β y)
  have hInt0t0 : IntervalIntegrable (fun y => β y^2) volume 0 (t s0) :=
    hBetaSquareContinuous.mono (Set.Icc_subset_Icc le_rfl ht0.2) |>.intervalIntegrable_of_Icc ht0.1
  have hIntt0t1 : IntervalIntegrable (fun y => β y^2) volume (t s0) (t s1) :=
    hBetaSquareContinuous.mono (Set.Icc_subset_Icc ht0.1 ht1.2) |>.intervalIntegrable_of_Icc ht01.le
  have hInt0t1 : IntervalIntegrable (fun y => β y^2) volume 0 (t s1) :=
    hBetaSquareContinuous.mono (Set.Icc_subset_Icc le_rfl ht1.2) |>.intervalIntegrable_of_Icc ht1.1
  have hIntt1S : IntervalIntegrable (fun y => β y^2)
      volume (t s1) (radiusCylinderBoundaryTime F C C.a1) :=
    hBetaSquareContinuous.mono
      (Set.Icc_subset_Icc ht1.1 le_rfl) |>.intervalIntegrable_of_Icc ht1.2
  have hTailLeft : 0 ≤ ∫ y in 0..t s0, β y^2 :=
    intervalIntegral.integral_nonneg ht0.1 (by intro y hy; exact hBetaSquareNonneg y ⟨hy.1,hy.2.trans ht0.2⟩)
  have hTailRight : 0 ≤ ∫ y in t s1..radiusCylinderBoundaryTime F C C.a1, β y^2 :=
    intervalIntegral.integral_nonneg ht1.2 (by intro y hy; exact hBetaSquareNonneg y ⟨ht1.1.trans hy.1,hy.2⟩)
  have hAddLeft := intervalIntegral.integral_add_adjacent_intervals hInt0t0 hIntt0t1
  have hAddRight := intervalIntegral.integral_add_adjacent_intervals hInt0t1 hIntt1S
  have hSubinterval :
      (∫ y in t s0..t s1, β y^2) ≤
        ∫ y in 0..radiusCylinderBoundaryTime F C C.a1, β y^2 := by
    linarith only [hAddLeft,hAddRight,hTailLeft,hTailRight]
  have hSNonneg : 0 ≤ radiusCylinderBoundaryTime F C C.a1 := hBoundaryNorm.2.1.le
  have hObservationRadial := radiusCylinder_chartObservation_partial_radial_budget
    hSource hC c ⟨hSNonneg,le_rfl⟩
  have hTransportBound := hTransport.trans_le hSubinterval
  have hFinal := hCompare.trans (mul_le_mul_of_nonneg_left hTransportBound (by norm_num))
  exact hFinal.trans (mul_le_mul_of_nonneg_left hObservationRadial (by norm_num))

end ExtensionPrinciple.Proofs
