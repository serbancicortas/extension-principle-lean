import ExtensionPrinciple.Proofs.IntrinsicBoundaryEnergyDerivative
import ExtensionPrinciple.Proofs.BoundaryEnergyPositivity
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import Mathlib.Tactic

/-! The actual source-generated intrinsic boundary-energy work bound,
latest TeX 1626–1644. The derivative expression is the literal one from the
proved intrinsic energy identity; positivity of its dissipative term and the
scalar-square control are derived from source signs and boundary energy. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set

/-- Actual intrinsic energy derivative data on a source cylinder. The output
includes the exact native-label derivative, its continuity, continuity of the
alpha-ratio trace derivative, and the one-sided work inequality. -/
theorem source_radiusCylinder_intrinsic_energy_work_data
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) :
    let I : Set ℝ := Icc C.a0 C.a1
    let A : ℝ → ℝ := Internal.boundaryTrace C (alphaRatio F)
    let T : ℝ → ℝ := Internal.boundaryTrace C (scalarRatio F)
    let B : ℝ → ℝ := fun u =>
      (F.zeta u (C.boundary u)-F.nu u (C.boundary u)*T u)/C.radius
    let Q : ℝ → ℝ := Internal.intrinsicBoundaryEnergy F C
    let dQ : ℝ → ℝ := fun u =>
      C.radius*T u*derivWithin A I u -
        C.radius^2/(2*(-F.nu u (C.boundary u)))*(B u)^2
    (∀ u ∈ I, HasDerivWithinAt Q (dQ u) I u) ∧
      ContinuousOn dQ I ∧
      ContinuousOn (derivWithin A I) I ∧
      ∀ u ∈ I,
        0 ≤ Q u ∧
        dQ u ≤ Real.sqrt (2*C.radius*Q u) * |derivWithin A I u| := by
  dsimp only
  let I : Set ℝ := Icc C.a0 C.a1
  let A : ℝ → ℝ := Internal.boundaryTrace C (alphaRatio F)
  let T : ℝ → ℝ := Internal.boundaryTrace C (scalarRatio F)
  let B : ℝ → ℝ := fun u =>
    (F.zeta u (C.boundary u)-F.nu u (C.boundary u)*T u)/C.radius
  let Q : ℝ → ℝ := Internal.intrinsicBoundaryEnergy F C
  let dQ : ℝ → ℝ := fun u =>
    C.radius*T u*derivWithin A I u -
      C.radius^2/(2*(-F.nu u (C.boundary u)))*(B u)^2

  have hRadiusPos : 0 < C.radius := hC.2.1

  have hTraceT : ContDiffOn ℝ 1 T I := by
    simpa only [T,I] using radiusCylinder_trace_contDiffOn hSource hC
      (source_ratios_C1On hSource).1
  have hTraceA : ContDiffOn ℝ 1 A I := by
    simpa only [A,I] using radiusCylinder_trace_contDiffOn hSource hC
      (source_ratios_C1On hSource).2
  have hTContinuous : ContinuousOn T I := hTraceT.continuousOn
  have hAContinuous : ContinuousOn A I := hTraceA.continuousOn
  have hUnique : UniqueDiffOn ℝ I := by
    simpa only [I] using uniqueDiffOn_Icc hC.1
  have hAlphaDerivativeContinuous :
      ContinuousOn (derivWithin A I) I :=
    (contDiffOn_one_iff_derivWithin hUnique).1 hTraceA |>.2

  have hZetaContinuous : ContinuousOn
      (fun u => F.zeta u (C.boundary u)) I :=
    radiusCylinder_trace_continuousOn hSource hC
      hSource.1.2.2.2.2.continuousOn
  have hNuTraceContinuous : ContinuousOn
      (Internal.boundaryTrace C F.nu) I :=
    radiusCylinder_trace_continuousOn hSource hC
      hSource.1.2.1.continuousOn
  have hNuContinuous : ContinuousOn
      (fun u => F.nu u (C.boundary u)) I := by
    change ContinuousOn (fun u => F.nu u (C.boundary u)) I at hNuTraceContinuous
    exact hNuTraceContinuous
  have hFluxContinuous : ContinuousOn
      (fun u => F.zeta u (C.boundary u)-F.nu u (C.boundary u)*T u) I :=
    hZetaContinuous.sub (hNuContinuous.mul hTContinuous)
  have hBC0 : ContinuousOn B I := by
    have hQuotient : ContinuousOn
        ((fun u => F.zeta u (C.boundary u)-F.nu u (C.boundary u)*T u) /
          (fun _ : ℝ => C.radius)) I :=
      hFluxContinuous.div (continuousOn_const (c := C.radius))
        (fun _ _ => ne_of_gt hRadiusPos)
    convert hQuotient using 1 <;> funext u <;> rfl
  have hDenContinuous : ContinuousOn
      (fun u => 2*(-F.nu u (C.boundary u))) I := by
    exact (continuousOn_const (c := (2:ℝ))).mul hNuContinuous.neg
  have hDenNe : ∀ u ∈ I, 2*(-F.nu u (C.boundary u)) ≠ 0 := by
    intro u hu
    have hPoint := (hC.2.2 u hu).1.1
    have hSigns := hSource.2.2.1 (u,C.boundary u) hPoint
    exact ne_of_gt (mul_pos (by norm_num) (neg_pos.mpr hSigns.2.1))
  have hDissipativeCoefficientContinuous : ContinuousOn
      (fun u => C.radius^2/(2*(-F.nu u (C.boundary u)))) I := by
    exact (continuousOn_const (c := C.radius^2)).div hDenContinuous hDenNe
  have hDissipativeContinuous : ContinuousOn
      (fun u => C.radius^2/(2*(-F.nu u (C.boundary u)))*(B u)^2) I :=
    hDissipativeCoefficientContinuous.mul (hBC0.pow 2)
  have hWorkContinuous : ContinuousOn
      (fun u => C.radius*T u*derivWithin A I u) I :=
    (continuousOn_const (c := C.radius)).mul hTContinuous |>.mul
      hAlphaDerivativeContinuous
  have hDqContinuous : ContinuousOn dQ I := by
    have hDifference : ContinuousOn
        ((fun u => C.radius*T u*derivWithin A I u) -
          (fun u => C.radius^2/(2*(-F.nu u (C.boundary u)))*(B u)^2)) I :=
      hWorkContinuous.sub hDissipativeContinuous
    convert hDifference using 1 <;> funext u <;> rfl

  have hActualDerivative : ∀ u ∈ I,
      HasDerivWithinAt Q (dQ u) I u := by
    intro u hu
    have h := radiusCylinder_intrinsicBoundaryEnergy_hasDerivWithinAt hSource hC hu
    simpa only [Q,dQ,A,T,B,I,Internal.boundaryTrace] using h

  have hPointwise : ∀ u ∈ I,
      0 ≤ Q u ∧
        dQ u ≤ Real.sqrt (2*C.radius*Q u) * |derivWithin A I u| := by
    intro u hu
    have hLower := radiusCylinder_boundaryEnergy_lower_bounds hSource hC 0 hu
    have hScalarLower : C.radius/2*(T u)^2 ≤ Q u := by
      simpa only [Q,T] using hLower.2.2
    have hQNonneg : 0 ≤ Q u := by
      exact le_trans
        (mul_nonneg (div_nonneg hRadiusPos.le (by norm_num)) (sq_nonneg (T u)))
        hScalarLower
    have hPoint := (hC.2.2 u hu).1.1
    have hSigns := hSource.2.2.1 (u,C.boundary u) hPoint
    have hDenPos : 0 < 2*(-F.nu u (C.boundary u)) :=
      mul_pos (by norm_num) (neg_pos.mpr hSigns.2.1)
    have hDissipativeNonneg :
        0 ≤ C.radius^2/(2*(-F.nu u (C.boundary u)))*(B u)^2 :=
      mul_nonneg (div_nonneg (sq_nonneg C.radius) hDenPos.le) (sq_nonneg (B u))
    have hScalarSquare : (C.radius*T u)^2 ≤ 2*C.radius*Q u := by
      calc
        (C.radius*T u)^2 = (2*C.radius)*(C.radius/2*(T u)^2) := by ring
        _ ≤ (2*C.radius)*Q u :=
          mul_le_mul_of_nonneg_left hScalarLower (mul_nonneg (by norm_num) hRadiusPos.le)
        _ = 2*C.radius*Q u := by ring
    have hAbsBound : |C.radius*T u| ≤ Real.sqrt (2*C.radius*Q u) := by
      calc
        |C.radius*T u| = Real.sqrt ((C.radius*T u)^2) :=
          (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (2*C.radius*Q u) := Real.sqrt_le_sqrt hScalarSquare
    have hWorkAbs : C.radius*T u*derivWithin A I u ≤
        |C.radius*T u| * |derivWithin A I u| := by
      calc
        C.radius*T u*derivWithin A I u ≤
            |C.radius*T u*derivWithin A I u| := le_abs_self _
        _ = |C.radius*T u| * |derivWithin A I u| := by rw [abs_mul]
    have hWorkBound :
        C.radius*T u*derivWithin A I u ≤
          Real.sqrt (2*C.radius*Q u) * |derivWithin A I u| :=
      le_trans hWorkAbs
        (mul_le_mul_of_nonneg_right hAbsBound (abs_nonneg _))
    refine ⟨hQNonneg,?_⟩
    calc
      dQ u ≤ C.radius*T u*derivWithin A I u := sub_le_self _ hDissipativeNonneg
      _ ≤ Real.sqrt (2*C.radius*Q u) * |derivWithin A I u| := hWorkBound

  exact ⟨hActualDerivative,hDqContinuous,hAlphaDerivativeContinuous,hPointwise⟩

end ExtensionPrinciple.Proofs
