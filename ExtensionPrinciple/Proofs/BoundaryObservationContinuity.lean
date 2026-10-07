import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import ExtensionPrinciple.Internal.BoundaryEnergy

/-! Actual observation-density continuity and integrability,
sourceTeX801–818. These are internal consequences of source regularity. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Literal density of the source invariant boundary observation in original u. -/
def sourceBoundaryObservationDensity (F : NullFields) (C : Internal.RadiusCylinder)
    (c u : ℝ) : ℝ :=
  (-Internal.boundaryTrace C F.nu u) * (Internal.boundaryTrace C (alphaRatio F) u - c)^2 +
    (Internal.boundaryTrace C F.zeta u - Internal.boundaryTrace C F.nu u *
      Internal.boundaryTrace C (scalarRatio F) u)^2 / (-Internal.boundaryTrace C F.nu u)

/-- Source field regularity supplies continuity of the actual observation
integrand on the certified closed boundary interval. -/
theorem radiusCylinder_observationDensity_continuousOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C)
    (c : ℝ) :
    ContinuousOn (sourceBoundaryObservationDensity F C c) (Set.Icc C.a0 C.a1) := by
  have hNu := (radiusCylinder_trace_contDiffOn hSource hC hSource.1.2.1).continuousOn
  have hZeta := (radiusCylinder_trace_contDiffOn hSource hC hSource.1.2.2.2.2).continuousOn
  have hRatios := source_ratios_C1On hSource
  have hA := (radiusCylinder_trace_contDiffOn hSource hC hRatios.2).continuousOn
  have hT := (radiusCylinder_trace_contDiffOn hSource hC hRatios.1).continuousOn
  have hNNe : ∀ u ∈ Set.Icc C.a0 C.a1, -Internal.boundaryTrace C F.nu u ≠ 0 := by
    intro u hu
    exact neg_ne_zero.mpr (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1.ne
  exact (hNu.neg.mul ((hA.sub continuousOn_const).pow 2)).add
    (((hZeta.sub (hNu.mul hT)).pow 2).div hNu.neg hNNe)

end ExtensionPrinciple.Proofs
