import ExtensionPrinciple.Proofs.CylinderChartDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Actual entered, positive-radius domain for the weighted Volterra
argument, latest TeX1261–1277. The domain retains the certified source chart.
No extension through the missing centre is included. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The literal source region, clipped by the already certified chart. -/
def smallMassVolterraRegion (ui : ℝ) (F : NullFields)
    (C : Internal.RadiusCylinder) (K b0 : ℝ) : Set Point :=
  {p | p ∈ radiusCylinderChartPoints (originalTriangle ui) F C ∧
    K*C.radius ≤ p.2 ∧ b0 ≤ radiusCylinderChartRadius F C p.1 p.2}

/-- Actual axis labels increase on the complete certified chart interval. -/
theorem radiusCylinder_chartAxis_strictMonoOn
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    StrictMonoOn (radiusCylinderChartAxisTime F C)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
  have hAxis := radiusCylinder_chartAxis_properties hSource hC
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun s => radiusCylinderEntryDensityExtension F C (radiusCylinderOutgoingTimeInverse F C s) /
      (-F.nu (radiusCylinderOutgoingTimeInverse F C s) (C.boundary (radiusCylinderOutgoingTimeInverse F C s))))
    (convex_Icc 0 (radiusCylinderBoundaryTime F C C.a1)) hAxis.1.continuousOn ?_ ?_
  · intro s hs
    exact (hAxis.2 s (interior_subset hs)).2.2.1.mono interior_subset
  · intro s hs
    exact (hAxis.2 s (interior_subset hs)).2.2.2

end ExtensionPrinciple.Proofs
