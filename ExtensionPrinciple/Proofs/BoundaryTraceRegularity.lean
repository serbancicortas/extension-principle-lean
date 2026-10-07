import ExtensionPrinciple.Proofs.CylinderBoundaryRegularity

/-! P07 trace regularity, sole source TeX801–850.
The certified radius curve is already proved C1; field traces inherit C1.
No additional coordinate regularity is a source assumption. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open scoped ContDiff

/-- C1 source fields restrict to C1 traces on the actual radius boundary. -/
theorem radiusCylinder_trace_contDiffOn {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} {f : ScalarField}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) (hf : C1On D f) :
    ContDiffOn ℝ 1 (Internal.boundaryTrace C f) (Set.Icc C.a0 C.a1) := by
  have hBoundary := radiusCylinder_boundary_contDiffOn hSource hC
  have hCurve : ContDiffOn ℝ 1 (fun u : ℝ => (u,C.boundary u))
      (Set.Icc C.a0 C.a1) := contDiffOn_id.prodMk hBoundary
  have hPoints : ∀ u ∈ Set.Icc C.a0 C.a1, (u,C.boundary u) ∈ D.points := by
    intro u hu
    exact (hC.2.2 u hu).1.1
  change ContDiffOn ℝ 1
    (fun u => (fun p : Point => f p.1 p.2) (u,C.boundary u)) _
  exact hf.comp hCurve hPoints

/-- The positive boundary-time density has C1 regularity from the source fields. -/
theorem radiusCylinder_boundaryDensity_contDiffOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    ContDiffOn ℝ 1 (fun u => -F.nu u (C.boundary u)) (Set.Icc C.a0 C.a1) := by
  exact (radiusCylinder_trace_contDiffOn hSource hC hSource.1.2.1).neg

end ExtensionPrinciple.Proofs
