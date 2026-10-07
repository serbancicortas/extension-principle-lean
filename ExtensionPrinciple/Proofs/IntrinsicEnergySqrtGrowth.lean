import ExtensionPrinciple.Proofs.IntrinsicEnergyWorkBound
import ExtensionPrinciple.Proofs.IntervalSqrtGrowth
import ExtensionPrinciple.Proofs.IntervalDerivativeVariation
import ExtensionPrinciple.Proofs.BoundaryVariationValue
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! The actual intrinsic-energy square-root estimate on any subinterval of a
source radius cylinder. The work inequality is supplied by the source-derived
P17e theorem, and the right side is controlled by the real value of the actual
boundary-trace variation. Source: latest TeX 1589–1603 and 1626–1644. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Intrinsic energy grows in square root by at most the actual alpha-ratio
total variation on a source-cylinder subinterval. -/
theorem source_radiusCylinder_intrinsic_energy_sqrt_variation_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {a b : ℝ} (ha : C.a0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.a1) :
    ∃ V : ℝ,
      Internal.IsVariationValue F C a b V ∧
      Real.sqrt (Internal.intrinsicBoundaryEnergy F C b) ≤
        Real.sqrt (Internal.intrinsicBoundaryEnergy F C a) +
          Real.sqrt (C.radius/2)*V := by
  let I : Set ℝ := Icc C.a0 C.a1
  let J : Set ℝ := Icc a b
  let f : ℝ → ℝ := Internal.boundaryTrace C (alphaRatio F)
  let T : ℝ → ℝ := Internal.boundaryTrace C (scalarRatio F)
  let Q : ℝ → ℝ := Internal.intrinsicBoundaryEnergy F C
  let A : ℝ → ℝ := derivWithin f I
  let B : ℝ → ℝ := fun u =>
    (F.zeta u (C.boundary u)-F.nu u (C.boundary u)*T u)/C.radius
  let dQ : ℝ → ℝ := fun u =>
    C.radius*T u*A u -
      C.radius^2/(2*(-F.nu u (C.boundary u)))*(B u)^2
  have hSub : J ⊆ I := Icc_subset_Icc ha hb
  have hRadiusPos : 0 < C.radius := hC.2.1

  have hData := source_radiusCylinder_intrinsic_energy_work_data hSource hC
  dsimp only at hData
  rcases hData with ⟨hQDerivative,hDqContinuous,hAContinuous,hPointwise⟩
  have hQNonneg : ∀ x ∈ J, 0 ≤ Q x := by
    intro x hx
    exact (hPointwise x (hSub hx)).1
  have hDerivative : ∀ x ∈ J,
      HasDerivWithinAt Q (dQ x) J x := by
    intro x hx
    exact (hQDerivative x (hSub hx)).mono hSub
  have hDerivativeContinuous : ContinuousOn A J :=
    hAContinuous.mono hSub
  have hWork : ∀ x ∈ J,
      dQ x ≤ Real.sqrt (2*C.radius*Q x) * |A x| := by
    intro x hx
    exact (hPointwise x (hSub hx)).2
  have hGrowth := interval_sqrt_growth hab hRadiusPos hQNonneg hDerivative
    (hDqContinuous.mono hSub) hDerivativeContinuous hWork

  obtain ⟨V,hVariation⟩ :=
    source_radiusCylinder_boundary_variation_has_real_value hSource hC ha hab hb
  have hVariationIdentity : eVariationOn f J = ENNReal.ofReal V := by
    simpa only [Internal.boundaryVariation,f,J] using hVariation.2
  have hVariationReal : (eVariationOn f J).toReal = V := by
    rw [hVariationIdentity, ENNReal.toReal_ofReal hVariation.1]
  have hTraceC1 : ContDiffOn ℝ 1 f I := by
    simpa only [f,I] using radiusCylinder_trace_contDiffOn hSource hC
      (source_ratios_C1On hSource).2
  have hDerivativeExists : ∀ x ∈ J,
      HasDerivWithinAt f (A x) J x := by
    intro x hx
    have hOuter := (hTraceC1.differentiableOn_one x (hSub hx)).hasDerivWithinAt
    exact hOuter.mono hSub
  have hVariationIntegral :=
    interval_derivative_variation_integral_bound hab hDerivativeContinuous hDerivativeExists
  have hIntegralBound : (∫ x in a..b, |A x|) ≤ V := by
    rw [hVariationReal] at hVariationIntegral
    exact hVariationIntegral.2
  have hScaledIntegral :
      Real.sqrt (C.radius/2) * (∫ x in a..b, |A x|) ≤
        Real.sqrt (C.radius/2)*V :=
    mul_le_mul_of_nonneg_left hIntegralBound (Real.sqrt_nonneg _)
  refine ⟨V,hVariation,?_⟩
  calc
    Real.sqrt (Q b) ≤ Real.sqrt (Q a) +
        Real.sqrt (C.radius/2) * (∫ x in a..b, |A x|) := by
      simpa only [Q] using hGrowth
    _ ≤ Real.sqrt (Q a) + Real.sqrt (C.radius/2)*V :=
      by linarith only [hScaledIntegral]

end ExtensionPrinciple.Proofs
