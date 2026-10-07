import ExtensionPrinciple.Proofs.SmallMassNestedBoundaryFluxBound
import ExtensionPrinciple.Proofs.SmallMassNestedBoundaryRadialEnergy
import ExtensionPrinciple.Proofs.OuterTangentialPartialEnergy
import ExtensionPrinciple.Proofs.AnnularDurationProfile
import ExtensionPrinciple.Proofs.NestedBoundaryObservationContinuity
import ExtensionPrinciple.Proofs.NestedBoundaryIntegralTransport
import ExtensionPrinciple.Proofs.NestedBoundaryIncomingClock
import ExtensionPrinciple.Proofs.SmallMassNestedBoundaryCoordinates
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import Mathlib.Tactic

/-! Integrated source observation on a smaller cylinder, latest TeX 1460–1489.
The radial, diagonal, and error terms are integrated in the single outer-time
chart, then the actual nested-boundary transport identifies the result. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The actual observation of a contained small cylinder is bounded by the
outer observation and the annular duration profile. -/
theorem source_smallMass_nested_boundary_observation_bound
    {ui κ K δ ell H : ℝ} {F : NullFields} {C C' : Internal.RadiusCylinder}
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
    (hSize : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C'.radius)
    (hLate : (K+2)*C.radius ≤ radiusCylinderBoundaryTime F C C'.a0)
    (hRadiusScale : C'.radius = ell *
      ((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))
    (hDurationProfile :
      radiusCylinderBoundaryTime F C C'.a1 - radiusCylinderBoundaryTime F C C'.a0 ≤
        H*C'.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let Q := smallMassAnnulusChargeConstant κ K
    let Cin := smallMassVolterraIncomingDerivativeConstant K
    let Cout := smallMassVolterraOutgoingErrorConstant K
    let χ := 4096*(1+Q^2)*(1+Cin^2+Cout^2)
    Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
      28*E+χ*H*(M/ell^3+E/ell^2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Q := smallMassAnnulusChargeConstant κ K
  let Cin := smallMassVolterraIncomingDerivativeConstant K
  let Cout := smallMassVolterraOutgoingErrorConstant K
  let χ := 4096*(1+Q^2)*(1+Cin^2+Cout^2)
  let s0 := radiusCylinderBoundaryTime F C C'.a0
  let s1 := radiusCylinderBoundaryTime F C C'.a1
  let J := Set.Icc s0 s1
  let u := radiusCylinderOutgoingTimeInverse F C
  let v := fun s => C'.boundary (u s)
  let t := fun s => radiusCylinderIncomingTimeExtension F C (v s)
  let rho := nestedBoundaryDurationDensity F C C'
  let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
  let β := radiusCylinderChartRadialBoundary F C c
  let ψS := radiusCylinderChartShiftedScalarS F C c
  let b := C'.radius
  let P := χ*(M^4/b^4+M^2*E/b^3)
  let fRad := fun s => rho s*(β (t s)/d s)^2
  let fDiag := fun s => (ψS s s)^2
  change Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
    28*E+χ*H*(M/ell^3+E/ell^2)

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hEllM : 0 < ell*M := by simpa only [hRadiusScale, M] using hC'.2.1
  have hEll : 0 < ell := pos_of_mul_pos_left hEllM hM.le
  have hSize32 : 32*M ≤ C'.radius := by
    calc
      32*M ≤ 64*M := by nlinarith [hM]
      _ ≤ C'.radius := by simpa only [M] using hSize
  have hIntervalStrict : s0 < s1 := by
    have hClock := radiusCylinder_boundaryTime_calculus hSource hC
    have hInnerStart : C'.a0 ∈ Set.Icc C.a0 C.a1 :=
      ⟨hStart, hC'.1.le.trans hEnd⟩
    have hInnerEnd : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
      ⟨hStart.trans hC'.1.le, hEnd⟩
    dsimp [s0, s1]
    exact hClock.2.2 hInnerStart hInnerEnd hC'.1

  have hCoordinates := source_smallMass_nested_boundary_coordinates
    hSource hC hGeometry hC' hκ hK c hMass hBudget hδ hObservation
      hStart hEnd hRadius hSize32 hLate
  change ContinuousOn t J ∧ StrictMonoOn t J ∧
    (∀ s ∈ J,
      (s,t s) ∈ radiusCylinderChartPoints (originalTriangle ui) F C ∧
      0 ≤ t s ∧ t s ≤ s ∧
      s ≤ radiusCylinderBoundaryTime F C C.a1 ∧
      radiusCylinderChartRadius F C s (t s) = C'.radius ∧
      closedIntervalCoordinateInverse (radiusCylinderChartAxisTime F C s) s
        (radiusCylinderChartRadius F C s) C'.radius = t s ∧
      (1/2:ℝ) ≤ rho s ∧ rho s ≤ 1 ∧ (1/2:ℝ) ≤ d s ∧ d s ≤ 1) at hCoordinates
  rcases hCoordinates with ⟨hTContinuous, _, hCert⟩

  have hClock := radiusCylinder_nested_boundary_incoming_clock
    hSource hC hC' hStart hEnd hRadius
  change ContinuousOn t J ∧ ContinuousOn rho J ∧ ContinuousOn d J ∧
    StrictMonoOn t J ∧
    (∀ s ∈ J, 0 < rho s ∧ 0 < d s ∧ HasDerivWithinAt t (rho s/d s) J s)
    at hClock
  rcases hClock with ⟨_, hRhoContinuous, hDContinuous, _, hClockAt⟩

  have hObservationContinuity := source_nested_boundary_observation_continuity
    hSource hC hC' hStart hEnd c
  change ContinuousOn u J ∧ Set.MapsTo u J (Set.Icc C'.a0 C'.a1) ∧
    (∀ s ∈ J, radiusCylinderBoundaryTime F C (u s) = s) ∧
    ContinuousOn (nestedBoundaryObservationDensity F C C' c) J at hObservationContinuity
  rcases hObservationContinuity with ⟨_, _, _, hDensityContinuous⟩

  have hT : 0 < radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_chart_boundary_normalization hSource hC).2.1
  have hT0 : 0 ≤ s0 := by
    have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
    have hClock := radiusCylinder_boundaryTime_calculus hSource hC
    have hInnerStart : C'.a0 ∈ Set.Icc C.a0 C.a1 :=
      ⟨hStart, hC'.1.le.trans hEnd⟩
    rw [← hNorm.1]
    exact hClock.2.2.monotoneOn ⟨le_rfl, hC.1.le⟩ hInnerStart hStart
  have hT1 : s1 ≤ radiusCylinderBoundaryTime F C C.a1 := by
    have hClock := radiusCylinder_boundaryTime_calculus hSource hC
    have hInnerEnd : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
      ⟨hStart.trans hC'.1.le, hEnd⟩
    exact hClock.2.2.monotoneOn hInnerEnd ⟨hC.1.le, le_rfl⟩ hEnd
  have hT0Upper : s0 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hIntervalStrict.le.trans hT1
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hTimage : Set.MapsTo t J (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
    intro s hs
    rcases hCert s hs with ⟨_, htNonneg, hts, hsTop, _, _, _, _, _, _⟩
    exact ⟨htNonneg, hts.trans hsTop⟩
  have hBetaContinuous := hFields.1
  have hBetaComposite : ContinuousOn (fun s => β (t s)) J := by
    simpa only [β, Function.comp_def] using hBetaContinuous.comp hTContinuous hTimage
  have hDPositive : ∀ s ∈ J, 0 < d s := by
    intro s hs
    exact (hClockAt s hs).2.1
  have hRatioContinuous : ContinuousOn (fun s => β (t s)/d s) J :=
    hBetaComposite.div hDContinuous (fun s hs => ne_of_gt (hDPositive s hs))
  have hRadialContinuous : ContinuousOn fRad J := by
    change ContinuousOn (rho * (fun s : ℝ => β (t s)/d s)^2) J
    exact hRhoContinuous.mul (hRatioContinuous.pow 2)

  let T := radiusCylinderBoundaryTime F C C.a1
  let I := Set.Icc 0 T
  let ψ : ℝ → ℝ := fun s => radiusCylinderChartShiftedScalarS F C c s s
  let G := radiusCylinderChartTangentialBoundary F C
  have hDiagonal : ∀ s ∈ I, ψ s = G s - β s := by
    intro s hs
    have hDiag := radiusCylinder_chart_sideways_boundary hSource hC c hs
    have hTangential := radiusCylinder_chartShiftedBoundary_hasDerivWithinAt
      hSource hC c hs
    have hSlopeEq : ψ s + β s = G s := by
      exact (uniqueDiffOn_Icc hT).uniqueDiffWithinAt hs |>.eq_deriv I
        hDiag.2.2 hTangential
    dsimp [ψ, G, β] at hSlopeEq ⊢
    linarith only [hSlopeEq]
  have hPsiContinuous : ContinuousOn ψ I := by
    have hDifference := hFields.2.1.sub hFields.1
    apply hDifference.congr
    intro s hs
    exact hDiagonal s hs
  have hJSubset : J ⊆ I := by
    intro s hs
    exact ⟨hT0.trans hs.1, hs.2.trans hT1⟩
  have hPsiOnJ : ContinuousOn ψ J := hPsiContinuous.mono hJSubset
  have hDiagonalSquareContinuous : ContinuousOn fDiag J := by
    change ContinuousOn (fun s => ψ s ^ 2) J
    exact hPsiOnJ.pow 2

  let fFirst := fun s => 6*rho s*(β (t s)/d s)^2
  let fSecond := fun s => 8*(ψS s s)^2
  have hSixContinuous : ContinuousOn (fun _ : ℝ => (6:ℝ)) J := continuousOn_const
  have hEightContinuous : ContinuousOn (fun _ : ℝ => (8:ℝ)) J := continuousOn_const
  have hFirstContinuous : ContinuousOn fFirst J := by
    change ContinuousOn (fun s => 6 * rho s * (β (t s)/d s)^2) J
    exact (hSixContinuous.mul hRhoContinuous).mul (hRatioContinuous.pow 2)
  have hSecondContinuous : ContinuousOn fSecond J := by
    change ContinuousOn (fun s => 8 * (ψS s s)^2) J
    exact hEightContinuous.mul hDiagonalSquareContinuous
  have hProfileContinuous : ContinuousOn (fun _ : ℝ => P) J := continuousOn_const
  have hSumContinuous : ContinuousOn (fun s => (fFirst s+fSecond s)+P) J :=
    (hFirstContinuous.add hSecondContinuous).add hProfileContinuous

  have hFirstIntegrable : IntervalIntegrable fRad volume s0 s1 :=
    hRadialContinuous.intervalIntegrable_of_Icc hIntervalStrict.le
  have hSecondIntegrable : IntervalIntegrable fDiag volume s0 s1 :=
    hDiagonalSquareContinuous.intervalIntegrable_of_Icc hIntervalStrict.le
  have hConstantIntegrable : IntervalIntegrable (fun _ : ℝ => P) volume s0 s1 :=
    hProfileContinuous.intervalIntegrable_of_Icc hIntervalStrict.le
  have hFirstScaledIntegrable : IntervalIntegrable fFirst volume s0 s1 :=
    hFirstContinuous.intervalIntegrable_of_Icc hIntervalStrict.le
  have hSecondScaledIntegrable : IntervalIntegrable fSecond volume s0 s1 :=
    hSecondContinuous.intervalIntegrable_of_Icc hIntervalStrict.le
  have hRhsIntegrable : IntervalIntegrable (fun s => (fFirst s+fSecond s)+P)
      volume s0 s1 := hSumContinuous.intervalIntegrable_of_Icc hIntervalStrict.le

  have hWhole := radiusCylinder_boundaryObservation_chart hSource hC c
  change (∫ s in 0..T, radiusCylinderChartObservationDensity F C c s) = E at hWhole
  have hENonneg : 0 ≤ E := by
    rw [← hWhole]
    apply intervalIntegral.integral_nonneg hT.le
    intro s _hs
    change 0 ≤ _^2+_^2
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

  have hQ : 0 < Q := smallMassAnnulusChargeConstant_pos hκ hK
  have hCin : 0 < Cin := by
    simpa only [Cin] using smallMassVolterraIncomingDerivativeConstant_pos hK
  have hCout : 0 < Cout := by
    simpa only [Cout] using smallMassVolterraOutgoingErrorConstant_pos hK
  have hChi : 0 ≤ χ := by
    dsimp [χ]
    positivity

  have hPointwise : ∀ s ∈ J,
      nestedBoundaryObservationDensity F C C' c s ≤ fFirst s+fSecond s+P := by
    intro s hs
    have h := source_smallMass_nested_boundary_flux_bound
      hSource hC hGeometry hC' hκ hK c hMass hBudget hδ hObservation
        hStart hEnd hRadius hSize hLate s hs
    have hRaw : nestedBoundaryObservationDensity F C C' c s ≤
        6*rho s*(β (t s)/d s)^2+8*(ψS s s)^2+
          χ*(M^4/b^4+M^2*E/b^3) := by
      simpa only [M, E, Q, Cin, Cout, χ, s0, s1, J, u, v, t,
        rho, d, β, ψS, b] using h
    calc
      nestedBoundaryObservationDensity F C C' c s ≤
          6*rho s*(β (t s)/d s)^2+8*(ψS s s)^2+
            χ*(M^4/b^4+M^2*E/b^3) := hRaw
      _ = fFirst s+fSecond s+P := by
        dsimp [fFirst, fSecond, fRad, fDiag, P]

  have hCompare :
      (∫ s in s0..s1, nestedBoundaryObservationDensity F C C' c s) ≤
        ∫ s in s0..s1, (fFirst s+fSecond s)+P :=
    intervalIntegral.integral_mono_on hIntervalStrict.le
      (hDensityContinuous.intervalIntegrable_of_Icc hIntervalStrict.le)
      hRhsIntegrable hPointwise

  have hRadialEnergy := source_smallMass_nested_boundary_radial_energy
    hSource hC hGeometry hC' hκ hK c hMass hBudget hδ hObservation
      hStart hEnd hRadius hSize32 hLate
  change (∫ s in s0..s1, rho s*(β (t s)/d s)^2) ≤ 2*E at hRadialEnergy
  have hFirstEq : fFirst = fun s => 6*fRad s := by
    funext s
    dsimp [fFirst, fRad]
    ring
  have hRadialScaled : (∫ s in s0..s1, fFirst s) ≤ 12*E := by
    calc
      (∫ s in s0..s1, fFirst s) =
          ∫ s in s0..s1, 6*fRad s := by rw [hFirstEq]
      _ = 6*(∫ s in s0..s1, fRad s) := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ 6*(2*E) := mul_le_mul_of_nonneg_left hRadialEnergy (by norm_num)
      _ = 12*E := by ring

  have hDiagonalEnergy := source_radiusCylinder_outer_diagonal_partial_energy
    c hSource hC ⟨hT0, hT0Upper⟩ ⟨hT0.trans hIntervalStrict.le, hT1⟩
      hIntervalStrict.le
  have hDiagonalEnergy' :
      (∫ s in s0..s1, fDiag s) ≤ 2*E := by
    simpa only [fDiag, ψS, ψ, T] using hDiagonalEnergy
  have hDiagonalScaled : (∫ s in s0..s1, fSecond s) ≤ 16*E := by
    calc
      (∫ s in s0..s1, fSecond s) = 8*(∫ s in s0..s1, fDiag s) := by
        dsimp [fSecond]
        rw [intervalIntegral.integral_const_mul]
      _ ≤ 8*(2*E) := mul_le_mul_of_nonneg_left hDiagonalEnergy' (by norm_num)
      _ = 16*E := by ring

  have hDuration : s1-s0 ≤ H*(ell*M) := by
    calc
      s1-s0 ≤ H*C'.radius := by simpa only [s0, s1] using hDurationProfile
      _ = H*(ell*M) := by rw [hRadiusScale]
  have hProfile := annular_duration_profile_integral_bound
    (a := s0) (b := s1) (H := H) hM hEll hENonneg hChi hDuration
  have hProfile' : (∫ s in s0..s1, P) ≤
      χ*H*(M/ell^3+E/ell^2) := by
    simpa only [P, b, hRadiusScale] using hProfile

  have hIntegralSplit :
      (∫ s in s0..s1, (fFirst s+fSecond s)+P) =
        (∫ s in s0..s1, fFirst s)+(∫ s in s0..s1, fSecond s)+
          (∫ s in s0..s1, P) := by
    rw [intervalIntegral.integral_add (hFirstScaledIntegrable.add hSecondScaledIntegrable)
        hConstantIntegrable,
      intervalIntegral.integral_add hFirstScaledIntegrable hSecondScaledIntegrable]
  have hIntegrated :
      (∫ s in s0..s1, nestedBoundaryObservationDensity F C C' c s) ≤
        28*E+χ*H*(M/ell^3+E/ell^2) := by
    calc
      (∫ s in s0..s1, nestedBoundaryObservationDensity F C C' c s) ≤
          ∫ s in s0..s1, (fFirst s+fSecond s)+P := hCompare
      _ = (∫ s in s0..s1, fFirst s)+(∫ s in s0..s1, fSecond s)+
            (∫ s in s0..s1, P) := hIntegralSplit
      _ ≤ 12*E+16*E+χ*H*(M/ell^3+E/ell^2) :=
        add_le_add (add_le_add hRadialScaled hDiagonalScaled) hProfile'
      _ = 28*E+χ*H*(M/ell^3+E/ell^2) := by ring

  have hTransport := radiusCylinder_nestedBoundary_integrals
    hSource hC hC' hStart hEnd c
      ⟨le_rfl, hC'.1.le⟩ ⟨hC'.1.le, le_rfl⟩ hC'.1.le
  have hObservationTransport :
      (∫ s in s0..s1, nestedBoundaryObservationDensity F C C' c s) =
        Internal.boundaryObservation F C' c C'.a0 C'.a1 := by
    simpa only [s0, s1] using hTransport.2
  exact hObservationTransport.symm.trans_le hIntegrated

end ExtensionPrinciple.Proofs
