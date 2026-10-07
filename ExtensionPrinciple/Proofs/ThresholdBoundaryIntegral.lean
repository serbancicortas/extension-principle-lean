import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual boundary-value FTC used internally at latest TeX1120–1123.
The derivative is the already derived source tangential coefficient. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_radiusCylinder_chart_shifted_boundary_integral
    {ui s : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) (c : ℝ)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    radiusCylinderChartShiftedBoundary F C c s -
      radiusCylinderChartShiftedBoundary F C c 0 =
        ∫ x in 0..s, radiusCylinderChartTangentialBoundary F C x := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let P := radiusCylinderChartShiftedBoundary F C c
  let G := radiusCylinderChartTangentialBoundary F C
  have hP : ContinuousOn P (Set.Icc 0 S) := by
    intro x hx
    exact (radiusCylinder_chartShiftedBoundary_hasDerivWithinAt hSource hC c hx).continuousWithinAt
  have hG := (radiusCylinder_chartObservation_fields_continuousOn hSource hC c).2.1
  have hDerivative : ∀ x ∈ Set.Ioo 0 s, HasDerivAt P (G x) x := by
    intro x hx
    have hWithin := radiusCylinder_chartShiftedBoundary_hasDerivWithinAt
      hSource hC c (show x ∈ Set.Icc 0 S from ⟨hx.1.le,hx.2.le.trans hs.2⟩)
    apply hWithin.hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
    intro y hy
    exact ⟨hy.1.le,hy.2.le.trans hs.2⟩
  have hInt := (hG.mono (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hP.mono (Set.Icc_subset_Icc le_rfl hs.2)) hDerivative hInt).symm

end ExtensionPrinciple.Proofs
