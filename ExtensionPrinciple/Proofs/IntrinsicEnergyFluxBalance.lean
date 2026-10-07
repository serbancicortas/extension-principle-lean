import ExtensionPrinciple.Proofs.BoundaryEnergyIntegrals
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import ExtensionPrinciple.Proofs.CylinderTraceContinuity

/-! The exact intrinsic-energy work/flux balance in original boundary labels,
latest TeX 1626–1651. The compact-interval balance is imported only as proved
code; its loss term is identified here with the literal source flux. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Set

/-- Intrinsic energy changes by the alpha-ratio work minus one half of the
literal source flux on every actual compact boundary subinterval. -/
theorem source_radiusCylinder_intrinsic_energy_flux_balance
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {a b : ℝ} (ha : C.a0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.a1) :
    Internal.intrinsicBoundaryEnergy F C b - Internal.intrinsicBoundaryEnergy F C a =
      (∫ u in a..b,
        C.radius * Internal.boundaryTrace C (scalarRatio F) u *
          derivWithin (Internal.boundaryTrace C (alphaRatio F))
            (Set.Icc C.a0 C.a1) u) -
      (∫ u in Set.Icc a b,
        (Internal.boundaryTrace C F.zeta u -
          Internal.boundaryTrace C F.nu u * Internal.boundaryTrace C (scalarRatio F) u)^2 /
            (-Internal.boundaryTrace C F.nu u)) / 2 := by
  let I : Set ℝ := Set.Icc C.a0 C.a1
  let T : ℝ → ℝ := Internal.boundaryTrace C (scalarRatio F)
  let A : ℝ → ℝ := Internal.boundaryTrace C (alphaRatio F)
  let N : ℝ → ℝ := fun u => -Internal.boundaryTrace C F.nu u
  let Z : ℝ → ℝ := Internal.boundaryTrace C F.zeta
  let flux : ℝ → ℝ := fun u =>
    (Z u - Internal.boundaryTrace C F.nu u * T u)^2 / N u
  let work : ℝ → ℝ := fun u => C.radius * T u * derivWithin A I u

  have hRadiusPos : 0 < C.radius := hC.2.1
  have hRatios := source_ratios_C1On hSource
  have hTC1 : ContDiffOn ℝ 1 T I := by
    simpa only [T, I] using radiusCylinder_trace_contDiffOn hSource hC hRatios.1
  have hAC1 : ContDiffOn ℝ 1 A I := by
    simpa only [A, I] using radiusCylinder_trace_contDiffOn hSource hC hRatios.2
  have hTContinuous : ContinuousOn T I := hTC1.continuousOn
  have hAlphaDerivativeContinuous : ContinuousOn (derivWithin A I) I :=
    hAC1.continuousOn_derivWithin (uniqueDiffOn_Icc hC.1) (by norm_num)
  have hNuContinuous : ContinuousOn (Internal.boundaryTrace C F.nu) I :=
    radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn
  have hZContinuous : ContinuousOn Z I := by
    simpa only [Z] using radiusCylinder_trace_continuousOn hSource hC
      hSource.1.2.2.2.2.continuousOn

  have hNNeg : ∀ u ∈ I, 0 < N u := by
    intro u hu
    have hPoint := (hC.2.2 u hu).1.1
    exact neg_pos.mpr (hSource.2.2.1 _ hPoint).2.1
  have hNNe : ∀ u ∈ I, N u ≠ 0 := by
    intro u hu
    exact (hNNeg u hu).ne'
  have hNContinuous : ContinuousOn N I := by
    change ContinuousOn (fun u => -Internal.boundaryTrace C F.nu u) I
    convert hNuContinuous.neg using 1 <;> funext u <;> rfl
  have hNumeratorContinuous : ContinuousOn
      (fun u => Z u - Internal.boundaryTrace C F.nu u * T u) I :=
    hZContinuous.sub (hNuContinuous.mul hTContinuous)
  have hFluxContinuous : ContinuousOn flux I := by
    change ContinuousOn
      (fun u => (Z u - Internal.boundaryTrace C F.nu u * T u)^2 / N u) I
    convert (hNumeratorContinuous.pow 2).div hNContinuous hNNe using 1 <;>
      funext u <;> rfl
  have hWorkContinuous : ContinuousOn work I := by
    change ContinuousOn (fun u => C.radius * T u * derivWithin A I u) I
    exact (continuousOn_const.mul hTContinuous).mul hAlphaDerivativeContinuous

  have hFluxInt : IntervalIntegrable flux volume a b :=
    (hFluxContinuous.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hWorkInt : IntervalIntegrable work volume a b :=
    (hWorkContinuous.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hHalfFluxInt : IntervalIntegrable (fun u => (1/2:ℝ) * flux u) volume a b :=
    hFluxInt.const_mul (1/2:ℝ)

  have hLossIdentity : ∀ u ∈ I,
      C.radius^2 / (2*N u) *
          ((Internal.boundaryTrace C F.zeta u -
            Internal.boundaryTrace C F.nu u * T u) / C.radius)^2 =
        (1/2:ℝ) * flux u := by
    intro u hu
    have hR : C.radius ≠ 0 := ne_of_gt hRadiusPos
    have hNu : N u ≠ 0 := hNNe u hu
    dsimp only [flux, Z]
    field_simp [hR, hNu]
    <;> ring

  have hNative := radiusCylinder_intrinsicBoundaryEnergy_integral hSource hC ha hab hb
  have hRewritten :
      (∫ u in a..b, work u - (1/2:ℝ) * flux u) =
        Internal.intrinsicBoundaryEnergy F C b - Internal.intrinsicBoundaryEnergy F C a := by
    calc
      (∫ u in a..b, work u - (1/2:ℝ) * flux u) =
          ∫ u in a..b,
            (C.radius * T u * derivWithin A I u -
              C.radius^2/(2*N u) *
                ((Internal.boundaryTrace C F.zeta u -
                  Internal.boundaryTrace C F.nu u * T u)/C.radius)^2) := by
          apply intervalIntegral.integral_congr
          intro u hu
          have huI : u ∈ I := (Icc_subset_Icc ha hb) (by
            simpa only [uIcc_of_le hab] using hu)
          change C.radius * T u * derivWithin A I u - (1/2:ℝ) * flux u =
            C.radius * T u * derivWithin A I u -
              C.radius^2 / (2*N u) *
                ((Internal.boundaryTrace C F.zeta u -
                  Internal.boundaryTrace C F.nu u * T u) / C.radius)^2
          rw [← hLossIdentity u huI]
      _ = _ := hNative

  have hFluxSet :
      (∫ u in Set.Icc a b,
        (Internal.boundaryTrace C F.zeta u -
          Internal.boundaryTrace C F.nu u * Internal.boundaryTrace C (scalarRatio F) u)^2 /
            (-Internal.boundaryTrace C F.nu u)) =
        ∫ u in a..b, flux u := by
    change (∫ u in Set.Icc a b, flux u) = _
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hab).symm

  calc
    Internal.intrinsicBoundaryEnergy F C b - Internal.intrinsicBoundaryEnergy F C a =
        ∫ u in a..b, work u - (1/2:ℝ) * flux u := hRewritten.symm
    _ = (∫ u in a..b, work u) - ∫ u in a..b, (1/2:ℝ) * flux u :=
      intervalIntegral.integral_sub hWorkInt hHalfFluxInt
    _ = (∫ u in a..b, work u) -
          ((∫ u in Set.Icc a b,
            (Internal.boundaryTrace C F.zeta u -
              Internal.boundaryTrace C F.nu u * Internal.boundaryTrace C (scalarRatio F) u)^2 /
                (-Internal.boundaryTrace C F.nu u)) / 2) := by
      rw [intervalIntegral.integral_const_mul, ← hFluxSet]
      ring

end ExtensionPrinciple.Proofs
