import ExtensionPrinciple.Proofs.BoundaryVariationValue
import ExtensionPrinciple.Proofs.BoundaryObservationContinuity
import ExtensionPrinciple.Proofs.BoundaryEnergy
import ExtensionPrinciple.Proofs.CylinderTraceContinuity

/-! The actual intrinsic-energy boundary observation defect, latest TeX
1607–1621. The shift is chosen from the actual initial alpha-ratio trace;
its variation and the observation estimate are derived from source regularity
and the literal boundary integral. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Set

/-- With the initial alpha-ratio as shift, the shifted initial energy is the
intrinsic energy, and the actual observation is bounded by the source flux
plus duration times the square of the actual alpha-ratio variation. -/
theorem source_radiusCylinder_intrinsic_observation_defect
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) :
    ∃ V : ℝ,
      Internal.IsVariationValue F C C.a0 C.a1 V ∧
      Internal.shiftedBoundaryEnergy F C
        (Internal.boundaryTrace C (alphaRatio F) C.a0) C.a0 =
        Internal.intrinsicBoundaryEnergy F C C.a0 ∧
      Internal.boundaryObservation F C
        (Internal.boundaryTrace C (alphaRatio F) C.a0) C.a0 C.a1 ≤
        (∫ u in Set.Icc C.a0 C.a1,
          (Internal.boundaryTrace C F.zeta u -
            Internal.boundaryTrace C F.nu u * Internal.boundaryTrace C (scalarRatio F) u)^2 /
              (-Internal.boundaryTrace C F.nu u)) +
          Internal.boundaryDuration F C C.a0 C.a1 * V^2 := by
  let A : ℝ → ℝ := Internal.boundaryTrace C (alphaRatio F)
  let T : ℝ → ℝ := Internal.boundaryTrace C (scalarRatio F)
  let N : ℝ → ℝ := fun u => -Internal.boundaryTrace C F.nu u
  let Z : ℝ → ℝ := Internal.boundaryTrace C F.zeta
  let J : ℝ → ℝ := fun u => (Z u - Internal.boundaryTrace C F.nu u * T u)^2 / N u
  let G : ℝ → ℝ := sourceBoundaryObservationDensity F C (A C.a0)

  obtain ⟨V, hVariation⟩ := source_radiusCylinder_boundary_variation_has_real_value
    hSource hC le_rfl hC.1.le le_rfl
  let H : ℝ → ℝ := fun u => N u * V^2 + J u

  have hAlphaSplit : A C.a0 =
      Internal.boundaryTrace C F.phi C.a0 + T C.a0 := by
    dsimp [A, T, Internal.boundaryTrace, alphaRatio, alpha, scalarRatio]
    have hLambda := (hSource.2.2.1 _ (hC.2.2 C.a0 ⟨le_rfl, hC.1.le⟩).1.1).1
    field_simp [ne_of_gt hLambda]

  have hEnergy :
      Internal.shiftedBoundaryEnergy F C (A C.a0) C.a0 =
        Internal.intrinsicBoundaryEnergy F C C.a0 := by
    change C.radius / 2 *
        ((Internal.boundaryTrace C F.phi C.a0 - A C.a0)^2 -
          Real.log (1 - Internal.boundaryTrace C (mu F) C.a0)) =
      C.radius / 2 *
        ((T C.a0)^2 - Real.log (1 - Internal.boundaryTrace C (mu F) C.a0))
    rw [hAlphaSplit]
    ring

  have hVariationEq : eVariationOn A (Set.Icc C.a0 C.a1) = ENNReal.ofReal V := by
    simpa only [A, Internal.boundaryVariation] using hVariation.2

  have hBV : BoundedVariationOn A (Set.Icc C.a0 C.a1) := by
    change eVariationOn A (Set.Icc C.a0 C.a1) ≠ ⊤
    rw [hVariationEq]
    exact ENNReal.ofReal_ne_top

  have hPointVariation : ∀ u ∈ Set.Icc C.a0 C.a1,
      |A u - A C.a0| ≤ V := by
    intro u hu
    have hDist := hBV.dist_le hu ⟨le_rfl, hC.1.le⟩
    rw [hVariationEq, ENNReal.toReal_ofReal hVariation.1] at hDist
    rw [Real.dist_eq] at hDist
    exact hDist

  have hNuContinuous : ContinuousOn (Internal.boundaryTrace C F.nu)
      (Set.Icc C.a0 C.a1) :=
    radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn
  have hZContinuous : ContinuousOn Z (Set.Icc C.a0 C.a1) := by
    simpa only [Z] using radiusCylinder_trace_continuousOn hSource hC
      hSource.1.2.2.2.2.continuousOn
  have hRatios := source_ratios_C1On hSource
  have hTContinuous : ContinuousOn T (Set.Icc C.a0 C.a1) := by
    simpa only [T] using (radiusCylinder_trace_contDiffOn hSource hC hRatios.1).continuousOn
  have hNContinuous : ContinuousOn N (Set.Icc C.a0 C.a1) := by
    change ContinuousOn (fun u => -Internal.boundaryTrace C F.nu u)
      (Set.Icc C.a0 C.a1)
    convert hNuContinuous.neg using 1 <;> funext u <;> rfl
  have hNNeg : ∀ u ∈ Set.Icc C.a0 C.a1, 0 < N u := by
    intro u hu
    have hPoint := (hC.2.2 u hu).1.1
    exact neg_pos.mpr (hSource.2.2.1 _ hPoint).2.1
  have hNNe : ∀ u ∈ Set.Icc C.a0 C.a1, N u ≠ 0 := by
    intro u hu
    exact (hNNeg u hu).ne'
  have hNumeratorContinuous : ContinuousOn
      (fun u => Z u - Internal.boundaryTrace C F.nu u * T u)
      (Set.Icc C.a0 C.a1) :=
    hZContinuous.sub (hNuContinuous.mul hTContinuous)
  have hJContinuous : ContinuousOn J (Set.Icc C.a0 C.a1) := by
    change ContinuousOn
      (fun u => (Z u - Internal.boundaryTrace C F.nu u * T u)^2 / N u)
      (Set.Icc C.a0 C.a1)
    convert (hNumeratorContinuous.pow 2).div hNContinuous hNNe using 1 <;>
      funext u <;> rfl
  have hGContinuous : ContinuousOn G (Set.Icc C.a0 C.a1) := by
    simpa only [G, A] using
      radiusCylinder_observationDensity_continuousOn hSource hC (A C.a0)
  have hHContinuous : ContinuousOn H (Set.Icc C.a0 C.a1) := by
    change ContinuousOn (fun u => N u * V^2 + J u) (Set.Icc C.a0 C.a1)
    convert (hNContinuous.mul (continuousOn_const :
      ContinuousOn (fun _ : ℝ => V^2) (Set.Icc C.a0 C.a1))).add hJContinuous using 1 <;>
      funext u <;> rfl

  have hSquareBound : ∀ u ∈ Set.Icc C.a0 C.a1,
      (A u - A C.a0)^2 ≤ V^2 := by
    intro u hu
    have hAbs := hPointVariation u hu
    have hSquare := (sq_le_sq₀ (abs_nonneg (A u-A C.a0)) hVariation.1).2 hAbs
    simpa only [sq_abs] using hSquare

  have hPointwise : ∀ u ∈ Set.Icc C.a0 C.a1, G u ≤ H u := by
    intro u hu
    have hFirst := mul_le_mul_of_nonneg_left (hSquareBound u hu) (le_of_lt (hNNeg u hu))
    change N u * (A u - A C.a0)^2 + J u ≤ N u * V^2 + J u
    linarith only [hFirst]

  have hGInt : IntervalIntegrable G volume C.a0 C.a1 :=
    hGContinuous.intervalIntegrable_of_Icc hC.1.le
  have hHInt : IntervalIntegrable H volume C.a0 C.a1 :=
    hHContinuous.intervalIntegrable_of_Icc hC.1.le
  have hCompare := intervalIntegral.integral_mono_on hC.1.le hGInt hHInt hPointwise

  have hJInt : IntervalIntegrable J volume C.a0 C.a1 :=
    hJContinuous.intervalIntegrable_of_Icc hC.1.le
  have hNInt : IntervalIntegrable N volume C.a0 C.a1 :=
    hNContinuous.intervalIntegrable_of_Icc hC.1.le
  have hNVInt : IntervalIntegrable (fun u => N u * V^2) volume C.a0 C.a1 :=
    hNInt.mul_const (V^2)
  have hRight : (∫ u in C.a0..C.a1, H u) =
      V^2 * (∫ u in C.a0..C.a1, N u) + ∫ u in C.a0..C.a1, J u := by
    dsimp only [H]
    rw [intervalIntegral.integral_add hNVInt hJInt]
    calc
      (∫ u in C.a0..C.a1, N u * V^2) + ∫ u in C.a0..C.a1, J u =
          (∫ u in C.a0..C.a1, V^2 * N u) + ∫ u in C.a0..C.a1, J u := by
            congr 1
            apply intervalIntegral.integral_congr
            intro u hu
            ring
      _ = V^2 * (∫ u in C.a0..C.a1, N u) + ∫ u in C.a0..C.a1, J u := by
        rw [intervalIntegral.integral_const_mul]

  have hObsEq : Internal.boundaryObservation F C (A C.a0) C.a0 C.a1 =
      ∫ u in C.a0..C.a1, G u := by
    change (∫ u in Set.Icc C.a0 C.a1, sourceBoundaryObservationDensity F C (A C.a0) u) = _
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hC.1.le).symm
  have hDurationEq : Internal.boundaryDuration F C C.a0 C.a1 =
      ∫ u in C.a0..C.a1, N u := by
    change (∫ u in Set.Icc C.a0 C.a1, N u) = _
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hC.1.le).symm
  have hFluxEq :
      (∫ u in Set.Icc C.a0 C.a1,
        (Internal.boundaryTrace C F.zeta u -
          Internal.boundaryTrace C F.nu u * Internal.boundaryTrace C (scalarRatio F) u)^2 /
            (-Internal.boundaryTrace C F.nu u)) =
        ∫ u in C.a0..C.a1, J u := by
    change (∫ u in Set.Icc C.a0 C.a1, J u) = _
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hC.1.le).symm

  refine ⟨V, hVariation, ?_, ?_⟩
  · simpa only [A] using hEnergy
  · calc
      Internal.boundaryObservation F C (A C.a0) C.a0 C.a1 =
          ∫ u in C.a0..C.a1, G u := hObsEq
      _ ≤ ∫ u in C.a0..C.a1, H u := hCompare
      _ = Internal.boundaryDuration F C C.a0 C.a1 * V^2 +
            (∫ u in Set.Icc C.a0 C.a1,
              (Internal.boundaryTrace C F.zeta u -
                Internal.boundaryTrace C F.nu u * Internal.boundaryTrace C (scalarRatio F) u)^2 /
                  (-Internal.boundaryTrace C F.nu u)) := by
          rw [hRight, ← hDurationEq, ← hFluxEq]
          ring
      _ = _ := by ring

end ExtensionPrinciple.Proofs
