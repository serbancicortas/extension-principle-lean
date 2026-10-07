import ExtensionPrinciple.Proofs.CylinderCoordinateInverse
import ExtensionPrinciple.Proofs.ClosedCoordinateInverseRegularity
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Source-facing reciprocal derivatives of the one fixed P07 chart,
source TeX824–850. All generic coordinate conditions are proved internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open scoped ContDiff

/-- Positive extended incoming density is continuous on its certified half-line. -/
theorem radiusCylinder_entryDensityExtension_continuousOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    ContinuousOn (radiusCylinderEntryDensityExtension F C) (Set.Iic (C.boundary C.a1)) := by
  have hE := radiusCylinder_incomingTime_extension_properties hSource hC
  have hCont := hE.2.2.continuousOn_derivWithin (uniqueDiffOn_Iic _) (by norm_num)
  exact hCont.congr (fun v hv => ((hE.2.1 v hv).1.derivWithin
    ((uniqueDiffOn_Iic _).uniqueDiffWithinAt hv)).symm)

/-- Both actual coordinate inverses are C1 with the prescribed reciprocal
lapse derivatives through the endpoints of their exact closed image intervals. -/
theorem radiusCylinder_coordinate_inverse_calculus {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    ((∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
      HasDerivWithinAt (radiusCylinderOutgoingTimeInverse F C)
        (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
          (C.boundary (radiusCylinderOutgoingTimeInverse F C s)))⁻¹
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s) ∧
      ContDiffOn ℝ 1 (radiusCylinderOutgoingTimeInverse F C)
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))) ∧
    ((∀ t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1),
      HasDerivWithinAt (radiusCylinderIncomingTimeInverse F C)
        (radiusCylinderEntryDensityExtension F C (radiusCylinderIncomingTimeInverse F C t))⁻¹
        (Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1)) t) ∧
      ContDiffOn ℝ 1 (radiusCylinderIncomingTimeInverse F C)
        (Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1))) := by
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hOut := closedIntervalCoordinateInverse_calculus hC.1 hTime.2.1.continuousOn
    hTime.2.2 hTime.1
    (radiusCylinder_boundaryDensity_contDiffOn hSource hC).continuousOn
    (fun u hu => neg_ne_zero.mpr (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1.ne)
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hLabel := (radiusCylinder_boundary_label_inverse hSource hC).1
    ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1
  have hAB := hProps.1.2.1.trans hLabel
  have hE := radiusCylinder_incomingTime_extension_properties hSource hC
  have hSubset : Set.Icc C.a0 (C.boundary C.a1) ⊆ Set.Iic (C.boundary C.a1) :=
    fun _ hv => hv.2
  have hIn := closedIntervalCoordinateInverse_calculus hAB
    (hE.2.2.continuousOn.mono hSubset)
    ((radiusCylinder_incomingTimeExtension_strictMono hSource hC).1.mono hSubset)
    (fun v hv => (hE.2.1 v (hSubset hv)).1.mono hSubset)
    ((radiusCylinder_entryDensityExtension_continuousOn hSource hC).mono hSubset)
    (fun v hv => ne_of_gt (hE.2.1 v (hSubset hv)).2)
  have hEnd := (hNorm.2.2 C.a1 ⟨hC.1.le,le_rfl⟩).1
  rw [hNorm.1] at hOut
  rw [hEnd] at hIn
  exact ⟨hOut,hIn⟩

end ExtensionPrinciple.Proofs
