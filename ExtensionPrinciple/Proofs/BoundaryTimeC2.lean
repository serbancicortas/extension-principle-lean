import ExtensionPrinciple.Proofs.BoundaryTime
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity

/-! P07 internally obtained C2 boundary time; sole source TeX824–850. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open scoped ContDiff

/-- C1 source density gives C2 time; no C2 source-field hypothesis is needed. -/
theorem radiusCylinder_boundaryTime_contDiffOn_two {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    ContDiffOn ℝ 2 (radiusCylinderBoundaryTime F C) (Set.Icc C.a0 C.a1) := by
  have hDerivative := (radiusCylinder_boundaryTime_calculus hSource hC).1
  have hDensity := radiusCylinder_boundaryDensity_contDiffOn hSource hC
  have hUnique := uniqueDiffOn_Icc hC.1
  have hidx : (1 : ℕ∞ω)+1 = 2 := by norm_num
  rw [←hidx, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1) hUnique]
  refine ⟨?_, ⟨fun u => ContinuousLinearMap.toSpanSingleton ℝ
    (-F.nu u (C.boundary u)), ?_, ?_⟩⟩
  · intro h
    norm_num at h
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).contDiff.comp_contDiffOn hDensity
  · intro u hu
    exact (hDerivative u hu).hasFDerivWithinAt

end ExtensionPrinciple.Proofs
