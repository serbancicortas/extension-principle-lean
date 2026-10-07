import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import ExtensionPrinciple.Proofs.ThresholdBoundaryFluxChart
import ExtensionPrinciple.Proofs.ThresholdBoundaryIntegral
import ExtensionPrinciple.Proofs.ThresholdFluxSquare
import ExtensionPrinciple.Proofs.ThresholdSmallScalarIntegral

/-! The small-initial-trace boundary-flux estimate from latest TeX1086–1103.
The actual chart fluxes, source boundary primitive, and radial/tangential
fields are all derived from the source; no energy or flux estimate is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Small initial shifted trace controls the actual total incoming and outgoing
boundary mass fluxes by the radial and tangential observation energies. -/
theorem source_radiusCylinder_small_scalar_flux_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (c η : ℝ) (hη : 0 ≤ η)
    (hInitial : |radiusCylinderChartShiftedBoundary F C c 0| ≤ η * C.radius) :
    radiusCylinderIncomingFluxTotal F C + radiusCylinderOutgoingFluxTotal F C ≤
      3 * (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        (radiusCylinderChartRadialBoundary F C c s) ^ 2) +
      (1 + 6 * (radiusCylinderBoundaryTime F C C.a1 / C.radius) ^ 2) *
        (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
          (radiusCylinderChartTangentialBoundary F C s) ^ 2) +
      6 * radiusCylinderBoundaryTime F C C.a1 * η ^ 2 := by
  let T := radiusCylinderBoundaryTime F C C.a1
  let L := C.radius
  let P : ℝ → ℝ := radiusCylinderChartShiftedBoundary F C c
  let R : ℝ → ℝ := radiusCylinderChartRadialBoundary F C c
  let G : ℝ → ℝ := radiusCylinderChartTangentialBoundary F C
  let q : ℝ → ℝ := fun s => R s - P s / L
  let d : ℝ → ℝ := fun s =>
    1 - mu F (radiusCylinderOutgoingTimeInverse F C s)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C s))
  have hL : 0 < L := by dsimp [L]; exact hC.2.1
  have hT : 0 ≤ T := by
    dsimp [T]
    exact (radiusCylinder_chart_boundary_normalization hSource hC).2.1.le
  have hChart := radiusCylinder_boundaryFlux_chart hSource hC
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hR : ContinuousOn R (Set.Icc 0 T) := by simpa [R, T] using hFields.1
  have hG : ContinuousOn G (Set.Icc 0 T) := by simpa [G, T] using hFields.2.1
  have hP : ContinuousOn P (Set.Icc 0 T) := by
    intro s hs
    simpa [P, T] using
      (radiusCylinder_chartShiftedBoundary_hasDerivWithinAt hSource hC c hs).continuousWithinAt
  have hPrimitive : ∀ s ∈ Set.Icc 0 T,
      P s - P 0 = ∫ x in 0..s, G x := by
    intro s hs
    simpa [P, G, T] using source_radiusCylinder_chart_shifted_boundary_integral
      hSource hC c hs
  have hSmall := interval_small_initial_trace_square_bound hT hL hη hP hR hG
    hInitial hPrimitive
  have hMuTrace := radiusCylinder_trace_continuousOn hSource hC hSource.2.1.2.2.1
  have hInvData := radiusCylinder_coordinate_inverse_properties hSource hC
  have hInvCont := radiusCylinder_coordinate_inverse_continuousOn hSource hC
  have hInvMap : ∀ s ∈ Set.Icc 0 T,
      radiusCylinderOutgoingTimeInverse F C s ∈ Set.Icc C.a0 C.a1 := by
    simpa [T] using hInvData.2.1.2.1
  have hMuChart : ContinuousOn
      (fun s => mu F (radiusCylinderOutgoingTimeInverse F C s)
        (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) (Set.Icc 0 T) := by
    change ContinuousOn (Internal.boundaryTrace C (mu F) ∘
      radiusCylinderOutgoingTimeInverse F C) (Set.Icc 0 T)
    simpa [T] using hMuTrace.comp hInvCont.1 hInvMap
  have hd : ContinuousOn d (Set.Icc 0 T) := by
    change ContinuousOn (fun s => 1 -
      mu F (radiusCylinderOutgoingTimeInverse F C s)
        (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) _
    exact continuousOn_const.sub hMuChart
  have hMargin : ∀ s ∈ Set.Icc 0 T, 0 ≤ d s ∧ d s ≤ 1 := by
    intro s hs
    have hu := hInvMap s hs
    have hOff := (hC.2.2 _ hu).1
    have hMu := hSource.2.2.1 _ hOff.1
    constructor
    · dsimp [d]
      exact (sub_pos.mpr hMu.2.2.2).le
    · dsimp [d]
      exact sub_le_self _ hMu.2.2.1
  have hq : ContinuousOn q (Set.Icc 0 T) := by
    dsimp [q]
    exact hR.sub (hP.div_const L)
  have hFluxSquare := interval_total_flux_square_bound hT hd hq hG hMargin
  have hChartIncomingInt : IntervalIntegrable (radiusCylinderChartIncomingFluxDensity F C)
      volume 0 T := by
    exact hChart.1.intervalIntegrable_of_Icc (μ := volume) hT
  have hChartOutgoingInt : IntervalIntegrable (radiusCylinderChartOutgoingFluxDensity F C)
      volume 0 T := by
    exact hChart.2.1.intervalIntegrable_of_Icc (μ := volume) hT
  have hFluxChartSum :
      radiusCylinderIncomingFluxTotal F C + radiusCylinderOutgoingFluxTotal F C =
        ∫ s in 0..T,
          radiusCylinderChartIncomingFluxDensity F C s +
            radiusCylinderChartOutgoingFluxDensity F C s := by
    calc
      _ = (∫ s in 0..T, radiusCylinderChartIncomingFluxDensity F C s) +
            (∫ s in 0..T, radiusCylinderChartOutgoingFluxDensity F C s) := by
          rw [← hChart.2.2.1, ← hChart.2.2.2]
      _ = _ := (intervalIntegral.integral_add hChartIncomingInt hChartOutgoingInt).symm
  have hFluxIntegrand : ∀ s ∈ Set.Icc 0 T,
      radiusCylinderChartIncomingFluxDensity F C s +
        radiusCylinderChartOutgoingFluxDensity F C s =
      d s / 2 * (q s ^ 2 + (G s - q s) ^ 2) := by
    intro s hs
    let u := radiusCylinderOutgoingTimeInverse F C s
    have hu : u ∈ Set.Icc C.a0 C.a1 := by simpa [u] using hInvMap s hs
    have hBoundary := hC.2.2 u hu
    have hSigns := hSource.2.2.1 (u, C.boundary u) hBoundary.1.1
    have hRadius : F.r u (C.boundary u) = L := by
      dsimp [L]
      exact hBoundary.2
    have hAlpha : alphaRatio F u (C.boundary u) =
        F.phi u (C.boundary u) + scalarRatio F u (C.boundary u) := by
      dsimp [alphaRatio, alpha, scalarRatio]
      field_simp [ne_of_gt hSigns.1]
    have hShift : P s = L * (F.phi u (C.boundary u) - c) := by
      dsimp [P, radiusCylinderChartShiftedBoundary, Internal.boundaryTrace,
        Internal.shiftedScalar, u]
      rw [hRadius]
    have hQ : q s = scalarRatio F u (C.boundary u) := by
      change alphaRatio F u (C.boundary u) - c - P s / L = _
      rw [hShift, hAlpha]
      field_simp [ne_of_gt hL]
      ring
    have hGQ : G s - q s =
        F.zeta u (C.boundary u) / (-F.nu u (C.boundary u)) := by
      dsimp [G, radiusCylinderChartTangentialBoundary, u]
      rw [hQ]
      ring
    rw [hGQ, hQ]
    dsimp [radiusCylinderChartIncomingFluxDensity,
      radiusCylinderChartOutgoingFluxDensity, d, u]
    simp only [Internal.boundaryTrace]
    field_simp [ne_of_lt hSigns.2.1]
  have hSumIntegrand :
      (∫ s in 0..T,
        radiusCylinderChartIncomingFluxDensity F C s +
          radiusCylinderChartOutgoingFluxDensity F C s) =
        ∫ s in 0..T, d s / 2 * (q s ^ 2 + (G s - q s) ^ 2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact hFluxIntegrand s (by simpa only [Set.uIcc_of_le hT] using hs)
  have hBound := calc
      radiusCylinderIncomingFluxTotal F C + radiusCylinderOutgoingFluxTotal F C ≤
          3/2 * (∫ s in 0..T, (q s) ^ 2) +
            (∫ s in 0..T, (G s) ^ 2) := by
        rw [hFluxChartSum, hSumIntegrand]
        exact hFluxSquare
      _ ≤ 3/2 * (2 * (∫ s in 0..T, (R s) ^ 2) +
              4 * T * η ^ 2 + 4 * T ^ 2 / L ^ 2 * (∫ s in 0..T, (G s) ^ 2)) +
            (∫ s in 0..T, (G s) ^ 2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hSmall (by norm_num : 0 ≤ (3/2 : ℝ))) le_rfl
  calc
    radiusCylinderIncomingFluxTotal F C + radiusCylinderOutgoingFluxTotal F C ≤
        3/2 * (2 * (∫ s in 0..T, (R s) ^ 2) +
          4 * T * η ^ 2 +
          4 * T ^ 2 / L ^ 2 * (∫ s in 0..T, (G s) ^ 2)) +
          (∫ s in 0..T, (G s) ^ 2) := hBound
    _ = 3 * (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
          (radiusCylinderChartRadialBoundary F C c s) ^ 2) +
        (1 + 6 * (radiusCylinderBoundaryTime F C C.a1 / C.radius) ^ 2) *
          (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
            (radiusCylinderChartTangentialBoundary F C s) ^ 2) +
        6 * radiusCylinderBoundaryTime F C C.a1 * η ^ 2 := by
      dsimp [T, L, R, G]
      rw [div_pow]
      ring

end ExtensionPrinciple.Proofs
