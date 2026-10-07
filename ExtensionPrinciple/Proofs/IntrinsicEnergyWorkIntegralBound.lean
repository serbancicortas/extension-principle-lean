import ExtensionPrinciple.Proofs.IntrinsicEnergyWorkBound
import ExtensionPrinciple.Proofs.IntrinsicEnergySqrtGrowth
import ExtensionPrinciple.Proofs.IntervalDerivativeVariation
import ExtensionPrinciple.Proofs.BoundaryVariationValue
import ExtensionPrinciple.Proofs.BoundaryEnergyPositivity
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! The actual integrated intrinsic-energy work estimate, latest TeX
1645–1651. The square-root growth and derivative-to-variation estimates are
applied to the literal source traces; no integrated work estimate is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- The work term on an actual source-cylinder subinterval is controlled by
the initial intrinsic energy and the actual alpha-ratio total variation. -/
theorem source_radiusCylinder_intrinsic_energy_work_integral_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {a b : ℝ} (ha : C.a0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.a1) :
    ∃ V : ℝ,
      Internal.IsVariationValue F C a b V ∧
      |∫ u in a..b,
        C.radius * Internal.boundaryTrace C (scalarRatio F) u *
          derivWithin (Internal.boundaryTrace C (alphaRatio F))
            (Icc C.a0 C.a1) u| ≤
        Real.sqrt (2*C.radius*Internal.intrinsicBoundaryEnergy F C a)*V +
          C.radius*V^2 := by
  let I : Set ℝ := Icc C.a0 C.a1
  let J : Set ℝ := Icc a b
  let f : ℝ → ℝ := Internal.boundaryTrace C (alphaRatio F)
  let T : ℝ → ℝ := Internal.boundaryTrace C (scalarRatio F)
  let Q : ℝ → ℝ := Internal.intrinsicBoundaryEnergy F C
  let A : ℝ → ℝ := derivWithin f I
  let W : ℝ → ℝ := fun u => C.radius*T u*A u
  have hSub : J ⊆ I := Icc_subset_Icc ha hb
  have hRadiusPos : 0 < C.radius := hC.2.1

  have hData := source_radiusCylinder_intrinsic_energy_work_data hSource hC
  dsimp only at hData
  have hAlphaDerivativeContinuous : ContinuousOn A I := by
    exact hData.2.2.1
  have hDerivativeContinuous : ContinuousOn A J :=
    hAlphaDerivativeContinuous.mono hSub
  have hTraceScalarC1 : ContDiffOn ℝ 1 T I := by
    simpa only [T,I] using radiusCylinder_trace_contDiffOn hSource hC
      (source_ratios_C1On hSource).1
  have hTraceScalarContinuous : ContinuousOn T I := hTraceScalarC1.continuousOn
  have hRadiusTimesScalarContinuous :
      ContinuousOn (fun u => C.radius*T u) I :=
    (continuousOn_const (c := C.radius)).mul hTraceScalarContinuous
  have hWorkContinuous' : ContinuousOn
      ((fun u => C.radius*T u)*A) I :=
    hRadiusTimesScalarContinuous.mul hAlphaDerivativeContinuous
  have hWorkContinuous : ContinuousOn W I := by
    convert hWorkContinuous' using 1 <;> funext u <;> rfl

  obtain ⟨V,hVariation⟩ :=
    source_radiusCylinder_boundary_variation_has_real_value hSource hC ha hab hb
  have hVariationIdentity : eVariationOn f J = ENNReal.ofReal V := by
    simpa only [Internal.boundaryVariation,f,J] using hVariation.2
  have hVariationReal : (eVariationOn f J).toReal = V := by
    rw [hVariationIdentity, ENNReal.toReal_ofReal hVariation.1]

  have hTraceC1 : ContDiffOn ℝ 1 f I := by
    simpa only [f,I] using radiusCylinder_trace_contDiffOn hSource hC
      (source_ratios_C1On hSource).2
  have hDerivativeExists : ∀ u ∈ J, HasDerivWithinAt f (A u) J u := by
    intro u hu
    have hOuter := (hTraceC1.differentiableOn_one u (hSub hu)).hasDerivWithinAt
    exact hOuter.mono hSub
  have hVariationIntegral :=
    interval_derivative_variation_integral_bound hab hDerivativeContinuous hDerivativeExists
  have hIntegralDerivativeBound : (∫ u in a..b, |A u|) ≤ V := by
    rw [hVariationReal] at hVariationIntegral
    exact hVariationIntegral.2

  have hGrowthAt : ∀ u ∈ J,
      Real.sqrt (Q u) ≤ Real.sqrt (Q a)+Real.sqrt (C.radius/2)*V := by
    intro u hu
    obtain ⟨Vu,hVarU,hGrowthU⟩ :=
      source_radiusCylinder_intrinsic_energy_sqrt_variation_bound
        hSource hC ha hu.1 (hu.2.trans hb)
    have hVarUIdentity : eVariationOn f (Icc a u) = ENNReal.ofReal Vu := by
      simpa only [Internal.boundaryVariation,f] using hVarU.2
    have hVarFullIdentity : eVariationOn f J = ENNReal.ofReal V := by
      simpa only [Internal.boundaryVariation,f,J] using hVariation.2
    have hVarMonotone : eVariationOn f (Icc a u) ≤ eVariationOn f J :=
      eVariationOn.mono f (Icc_subset_Icc le_rfl hu.2)
    rw [hVarUIdentity,hVarFullIdentity] at hVarMonotone
    have hVuLeV : Vu ≤ V :=
      (ENNReal.ofReal_le_ofReal_iff hVariation.1).mp hVarMonotone
    have hScaledVariation :
        Real.sqrt (C.radius/2)*Vu ≤ Real.sqrt (C.radius/2)*V :=
      mul_le_mul_of_nonneg_left hVuLeV (Real.sqrt_nonneg _)
    calc
      Real.sqrt (Q u) ≤ Real.sqrt (Q a)+Real.sqrt (C.radius/2)*Vu := by
        simpa only [Q] using hGrowthU
      _ ≤ Real.sqrt (Q a)+Real.sqrt (C.radius/2)*V := by
        linarith only [hScaledVariation]

  let coefficient : ℝ :=
    Real.sqrt (2*C.radius*Q a)+C.radius*V
  have hCoefficientNonneg : 0 ≤ coefficient := by
    dsimp [coefficient]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hRadiusPos.le hVariation.1)
  have hAbsWorkContinuous : ContinuousOn (fun u => |W u|) J :=
    hWorkContinuous.abs.mono hSub
  have hUpperContinuous : ContinuousOn (fun u => coefficient*|A u|) J :=
    (continuousOn_const (c := coefficient)).mul
      (hDerivativeContinuous.abs)
  have hAbsWorkIntegrable : IntervalIntegrable (fun u => |W u|) volume a b :=
    hAbsWorkContinuous.intervalIntegrable_of_Icc hab
  have hUpperIntegrable : IntervalIntegrable
      (fun u => coefficient*|A u|) volume a b :=
    hUpperContinuous.intervalIntegrable_of_Icc hab
  have hScalarSquareRootBound : ∀ u ∈ J,
      Real.sqrt (2*C.radius*Q u) ≤ coefficient := by
    intro u hu
    change Real.sqrt (2*C.radius*Q u) ≤
      Real.sqrt (2*C.radius*Q a)+C.radius*V
    have hRootCoeff : Real.sqrt (2*C.radius)*
        Real.sqrt (C.radius/2)=C.radius := by
      rw [← Real.sqrt_mul (mul_nonneg (by norm_num) hRadiusPos.le)]
      have hProduct : 2*C.radius*(C.radius/2)=C.radius^2 := by ring
      rw [hProduct,Real.sqrt_sq_eq_abs,abs_of_pos hRadiusPos]
    have hTwoRadiusNonneg : 0 ≤ 2*C.radius :=
      mul_nonneg (by norm_num) hRadiusPos.le
    calc
      Real.sqrt (2*C.radius*Q u) =
          Real.sqrt (2*C.radius)*Real.sqrt (Q u) := by
        rw [Real.sqrt_mul hTwoRadiusNonneg]
      _ ≤ Real.sqrt (2*C.radius)*
          (Real.sqrt (Q a)+Real.sqrt (C.radius/2)*V) :=
        mul_le_mul_of_nonneg_left (hGrowthAt u hu) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2*C.radius)*Real.sqrt (Q a) +
          (Real.sqrt (2*C.radius)*Real.sqrt (C.radius/2))*V := by
        rw [mul_add,← mul_assoc]
      _ = Real.sqrt (2*C.radius*Q a)+C.radius*V := by
        rw [← Real.sqrt_mul hTwoRadiusNonneg,hRootCoeff]
  have hAbsWorkPointwise : ∀ u ∈ J, |W u| ≤ coefficient*|A u| := by
    intro u hu
    have hLower := radiusCylinder_boundaryEnergy_lower_bounds hSource hC 0
      (hSub hu)
    have hScalarLower : C.radius/2*(T u)^2 ≤ Q u := by
      simpa only [Q,T] using hLower.2.2
    have hScalarSquare : (C.radius*T u)^2 ≤ 2*C.radius*Q u := by
      calc
        (C.radius*T u)^2 = (2*C.radius)*(C.radius/2*(T u)^2) := by ring
        _ ≤ (2*C.radius)*Q u :=
          mul_le_mul_of_nonneg_left hScalarLower
            (mul_nonneg (by norm_num) hRadiusPos.le)
        _ = 2*C.radius*Q u := by ring
    have hScalarAbs : |C.radius*T u| ≤ Real.sqrt (2*C.radius*Q u) := by
      calc
        |C.radius*T u| = Real.sqrt ((C.radius*T u)^2) :=
          (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (2*C.radius*Q u) := Real.sqrt_le_sqrt hScalarSquare
    calc
      |W u| = |C.radius*T u| * |A u| := by
        dsimp only [W]
        rw [abs_mul]
      _ ≤ Real.sqrt (2*C.radius*Q u)*|A u| :=
        mul_le_mul_of_nonneg_right hScalarAbs (abs_nonneg _)
      _ ≤ coefficient*|A u| :=
        mul_le_mul_of_nonneg_right (hScalarSquareRootBound u hu)
          (abs_nonneg _)
  have hCompare := intervalIntegral.integral_mono_on (μ := volume) hab
    hAbsWorkIntegrable hUpperIntegrable hAbsWorkPointwise
  change (∫ u in a..b, |W u|) ≤
    ∫ u in a..b, coefficient*|A u| at hCompare
  rw [intervalIntegral.integral_const_mul] at hCompare
  have hAbsIntegral : |∫ u in a..b, W u| ≤
      coefficient*(∫ u in a..b, |A u|) :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans hCompare
  have hFinalProduct : coefficient*(∫ u in a..b, |A u|) ≤ coefficient*V :=
    mul_le_mul_of_nonneg_left hIntegralDerivativeBound hCoefficientNonneg
  refine ⟨V,hVariation,?_⟩
  calc
    |∫ u in a..b,
        C.radius*T u*A u| ≤ coefficient*(∫ u in a..b, |A u|) := by
      simpa only [W] using hAbsIntegral
    _ ≤ coefficient*V := hFinalProduct
    _ = Real.sqrt (2*C.radius*Q a)*V+C.radius*V^2 := by
      dsimp [coefficient]
      ring

end ExtensionPrinciple.Proofs
