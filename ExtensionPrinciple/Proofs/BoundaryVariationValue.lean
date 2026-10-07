import ExtensionPrinciple.Internal.BoundaryEnergy
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import ExtensionPrinciple.Proofs.DerivativeTotalVariation
import Mathlib.Analysis.Normed.Group.Bounded

/-! A source-generated real value for the actual extended variation of the
alpha-ratio boundary trace on any closed subinterval of a valid cylinder.
Source: latest TeX 1589–1661 and C¹ source class 58–117. The finite bound is
derived from source C¹ regularity; no variation finiteness or derivative
estimate is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set
open scoped ENNReal

/-- The actual alpha-ratio trace has a finite real total-variation value on
every closed subinterval of a valid source radius cylinder. -/
theorem source_radiusCylinder_boundary_variation_has_real_value
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    {a b : ℝ} (ha : C.a0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.a1) :
    ∃ V : ℝ, Internal.IsVariationValue F C a b V := by
  let f : ℝ → ℝ := Internal.boundaryTrace C (alphaRatio F)
  have hTraceC1 : ContDiffOn ℝ 1 f (Icc C.a0 C.a1) := by
    simpa only [f] using radiusCylinder_trace_contDiffOn hSource hC
      (source_ratios_C1On hSource).2
  have hUnique : UniqueDiffOn ℝ (Icc C.a0 C.a1) := uniqueDiffOn_Icc hC.1
  have hDerivativeContinuous : ContinuousOn (derivWithin f (Icc C.a0 C.a1))
      (Icc C.a0 C.a1) :=
    (contDiffOn_one_iff_derivWithin hUnique).1 hTraceC1 |>.2
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hDerivativeContinuous
  have hBnonneg : 0 ≤ B :=
    (norm_nonneg (derivWithin f (Icc C.a0 C.a1) C.a0)).trans
      (hB C.a0 ⟨le_rfl,hC.1.le⟩)
  have hDerivative : ∀ x ∈ Icc C.a0 C.a1,
      HasDerivWithinAt f (derivWithin f (Icc C.a0 C.a1) x)
        (Icc C.a0 C.a1) x := by
    intro x hx
    exact (hTraceC1.differentiableOn_one x hx).hasDerivWithinAt
  have hSub : Icc a b ⊆ Icc C.a0 C.a1 := Icc_subset_Icc ha hb
  have hTV := interval_derivative_total_variation_bound hab hBnonneg
    (fun x hx => (hDerivative x (hSub hx)).mono hSub)
    (fun x hx => by
      have h := hB x (hSub hx)
      simpa only [Real.norm_eq_abs] using h)
  have hVariation : Internal.boundaryVariation F C a b ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    simpa only [Internal.boundaryVariation, f] using hTV.1
  refine ⟨(Internal.boundaryVariation F C a b).toReal, ?_⟩
  exact ⟨ENNReal.toReal_nonneg,
    (ENNReal.ofReal_toReal hVariation).symm⟩

end ExtensionPrinciple.Proofs
