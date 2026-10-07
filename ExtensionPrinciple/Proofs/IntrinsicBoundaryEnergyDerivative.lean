import ExtensionPrinciple.Proofs.BoundaryLogEnergyDerivative
import ExtensionPrinciple.Proofs.BoundaryScalarDerivative
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import ExtensionPrinciple.Internal.BoundaryEnergy

/-! Fixed-radius intrinsic boundary-energy balance, sourceTeX223–272.
The alpha-ratio trace is differentiated from source C1 regularity; no imported
BV transport identity is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Intrinsic boundary energy balance in the original cylinder coordinate.
All quantities and derivatives are actual traces on the closed source interval. -/
theorem radiusCylinder_intrinsicBoundaryEnergy_hasDerivWithinAt {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    HasDerivWithinAt (Internal.intrinsicBoundaryEnergy F C)
      (C.radius * Internal.boundaryTrace C (scalarRatio F) u *
          derivWithin (Internal.boundaryTrace C (alphaRatio F))
            (Set.Icc C.a0 C.a1) u -
        C.radius ^ 2 / (2 * (-F.nu u (C.boundary u))) *
          ((F.zeta u (C.boundary u) - F.nu u (C.boundary u) *
            scalarRatio F u (C.boundary u)) / C.radius) ^ 2)
      (Set.Icc C.a0 C.a1) u := by
  let I := Set.Icc C.a0 C.a1
  let T := Internal.boundaryTrace C (scalarRatio F)
  let A := Internal.boundaryTrace C (alphaRatio F)
  let P := Internal.boundaryTrace C F.phi
  have hRatios := source_ratios_C1On hSource
  have hTC1 := radiusCylinder_trace_contDiffOn hSource hC hRatios.1
  have hAC1 := radiusCylinder_trace_contDiffOn hSource hC hRatios.2
  have hTDeriv : HasDerivWithinAt T (derivWithin T I u) I u := by
    exact (hTC1.differentiableOn_one u hu).hasDerivWithinAt
  have hADeriv : HasDerivWithinAt A (derivWithin A I u) I u := by
    exact (hAC1.differentiableOn_one u hu).hasDerivWithinAt
  have hPhi := radiusCylinder_boundaryScalar_hasDerivWithinAt hSource hC hu
  have hPhiRadius : HasDerivWithinAt P
      ((F.zeta u (C.boundary u) - F.nu u (C.boundary u) *
        scalarRatio F u (C.boundary u)) / C.radius) I u := by
    apply hPhi.congr_deriv
    rw [(hC.2.2 u hu).2]
  have hTraceRelation : ∀ w ∈ I, A w = P w + T w := by
    intro w hw
    dsimp [A, P, T, Internal.boundaryTrace, alphaRatio, alpha, scalarRatio]
    have hLambda := (hSource.2.2.1 (w, C.boundary w)
      (hC.2.2 w hw).1.1).1
    field_simp [ne_of_gt hLambda]
  have hAlphaSum := (hPhiRadius.add hTDeriv).congr_of_mem hTraceRelation hu
  have hAlphaDerivative : derivWithin A I u =
      (F.zeta u (C.boundary u) - F.nu u (C.boundary u) *
        scalarRatio F u (C.boundary u)) / C.radius + derivWithin T I u := by
    exact (uniqueDiffOn_Icc hC.1).uniqueDiffWithinAt hu |>.eq_deriv I hADeriv hAlphaSum
  have hSquare := (hTDeriv.pow 2).const_mul (C.radius / 2)
  have hLog := radiusCylinder_boundaryLogEnergy_hasDerivWithinAt hSource hC hu
  have hSum := hSquare.add hLog
  have hEnergyEq : ∀ w ∈ I,
      Internal.intrinsicBoundaryEnergy F C w =
        C.radius / 2 * (T w) ^ 2 +
          (-C.radius / 2 * Real.log (1 - Internal.boundaryTrace C (mu F) w)) := by
    intro w hw
    dsimp [Internal.intrinsicBoundaryEnergy]
    dsimp [T, Internal.boundaryTrace]
    ring
  have hEnergy := hSum.congr_of_mem hEnergyEq hu
  apply hEnergy.congr_deriv
  rw [hAlphaDerivative]
  have hSigns := hSource.2.2.1 (u, C.boundary u) (hC.2.2 u hu).1.1
  dsimp [T, Internal.boundaryTrace]
  field_simp [ne_of_gt hC.2.1, ne_of_gt hSigns.1,
    ne_of_lt hSigns.2.1, ne_of_gt (neg_pos.mpr hSigns.2.1)] <;> ring

end ExtensionPrinciple.Proofs
