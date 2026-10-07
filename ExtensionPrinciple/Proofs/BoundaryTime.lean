import ExtensionPrinciple.Proofs.CylinderBoundaryRegularity
import ExtensionPrinciple.Proofs.CylinderTraceContinuity
import ExtensionPrinciple.Internal.CylinderChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Concrete boundary time on a regular radius cylinder.

Source: latest TeX 801–850.  The time coordinate is the actual integral of
the positive boundary density `-nu`; its differentiability and strict
monotonicity are consequences of the source field regularity and signs.
-/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Topology
open scoped ContDiff

/-- Accumulated boundary time, with the lower endpoint fixed at the cylinder's
initial label. -/
def radiusCylinderBoundaryTime (F : NullFields) (C : Internal.RadiusCylinder)
    (u : ℝ) : ℝ :=
  ∫ s in C.a0..u, -F.nu s (C.boundary s)

/-- The boundary-time integral has its expected derivative on the full closed
cylinder interval, is C1 there, and is strictly increasing there.  In
particular, the derivative statement includes both endpoints. -/
theorem radiusCylinder_boundaryTime_calculus {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    (∀ u ∈ Set.Icc C.a0 C.a1,
      HasDerivWithinAt (radiusCylinderBoundaryTime F C)
        (-F.nu u (C.boundary u)) (Set.Icc C.a0 C.a1) u) ∧
    ContDiffOn ℝ 1 (radiusCylinderBoundaryTime F C) (Set.Icc C.a0 C.a1) ∧
    StrictMonoOn (radiusCylinderBoundaryTime F C) (Set.Icc C.a0 C.a1) := by
  let g : ℝ → ℝ := fun u => -F.nu u (C.boundary u)
  have hDensity : ContinuousOn g (Set.Icc C.a0 C.a1) := by
    have hNu := radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn
    dsimp [g]
    change ContinuousOn (fun u => -(Internal.boundaryTrace C F.nu u)) _
    exact hNu.neg
  have hDerivative : ∀ u ∈ Set.Icc C.a0 C.a1,
      HasDerivWithinAt (radiusCylinderBoundaryTime F C) (g u)
        (Set.Icc C.a0 C.a1) u := by
    intro u hu
    have hDensitySegment : ContinuousOn g (Set.Icc C.a0 u) :=
      hDensity.mono (Set.Icc_subset_Icc le_rfl hu.2)
    have hIntegrable : IntervalIntegrable g volume C.a0 u :=
      hDensitySegment.intervalIntegrable_of_Icc hu.1
    letI : Fact (u ∈ Set.Icc C.a0 C.a1) := ⟨hu⟩
    have hMeas : StronglyMeasurableAtFilter g
        (𝓝[Set.Icc C.a0 C.a1] u) volume :=
      hDensity.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
    have hDeriv := intervalIntegral.integral_hasDerivWithinAt_right hIntegrable
      (s := Set.Icc C.a0 C.a1) (t := Set.Icc C.a0 C.a1) hMeas
      (hDensity u hu)
    have hTauEq : ∀ x, radiusCylinderBoundaryTime F C x =
        ∫ s in C.a0..x, g s := by
      intro x
      rfl
    exact hDeriv.congr (fun x _ => hTauEq x) (hTauEq u)
  have hUnique : UniqueDiffOn ℝ (Set.Icc C.a0 C.a1) := uniqueDiffOn_Icc hC.1
  have hidx : (0 : ℕ∞ω) + 1 = 1 := by norm_num
  have hC1 : ContDiffOn ℝ 1 (radiusCylinderBoundaryTime F C)
      (Set.Icc C.a0 C.a1) := by
    rw [← hidx, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hUnique]
    refine ⟨?_, ⟨fun u => ContinuousLinearMap.toSpanSingleton ℝ (g u), ?_, ?_⟩⟩
    · intro h
      norm_num at h
    · apply contDiffOn_zero.mpr
      exact Continuous.comp_continuousOn'
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous hDensity
    · intro u hu
      exact (hDerivative u hu).hasFDerivWithinAt
  have hStrict : StrictMonoOn (radiusCylinderBoundaryTime F C)
      (Set.Icc C.a0 C.a1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g) (convex_Icc C.a0 C.a1)
      hC1.continuousOn ?_ ?_
    · intro u hu
      have huIcc := interior_subset hu
      exact (hDerivative u huIcc).mono
        (interior_subset : interior (Set.Icc C.a0 C.a1) ⊆ Set.Icc C.a0 C.a1)
    · intro u hu
      have huIcc := interior_subset hu
      have hOff := (hC.2.2 u huIcc).1
      have hNuNeg := (hSource.2.2.1 (u, C.boundary u) hOff.1).2.1
      exact neg_pos.mpr hNuNeg
  exact ⟨hDerivative, hC1, hStrict⟩

end ExtensionPrinciple.Proofs
