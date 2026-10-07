import ExtensionPrinciple.Proofs.CylinderBoundaryContinuity

/-! Continuity of source fields along an already-proved radius-cylinder
boundary. The generic trace result has only an ordinary joint-continuity
premise; the source-specialized lapse ratio discharges it from SourceSolution.
Source: latest TeX lines 433–438 and 487–492. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- A jointly continuous source field remains continuous when restricted to a
valid cylinder's continuous boundary curve. -/
theorem radiusCylinder_trace_continuousOn {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} {f : ScalarField}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hf : ContinuousOn (fun p : Point => f p.1 p.2) D.points) :
    ContinuousOn (Internal.boundaryTrace C f) (Set.Icc C.a0 C.a1) := by
  have hBoundary := radiusCylinder_boundary_continuousOn hSource hC
  have hCurveContinuous : ContinuousOn
      (fun u : ℝ => (u, C.boundary u)) (Set.Icc C.a0 C.a1) :=
    continuousOn_id.prodMk hBoundary
  have hCurvePoints : ∀ u ∈ Set.Icc C.a0 C.a1,
      (u, C.boundary u) ∈ D.points := by
    intro u hu
    exact (hC.2.2 u hu).1.1
  change ContinuousOn
    (fun u => (fun p : Point => f p.1 p.2) (u, C.boundary u))
    (Set.Icc C.a0 C.a1)
  exact hf.comp hCurveContinuous hCurvePoints

/-- The null lapse ratio along a valid cylinder boundary is continuous, with
its nonzero denominator supplied by the untrapped source sign. -/
theorem radiusCylinder_lapseRatio_continuousOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ContinuousOn
      (fun u => -F.nu u (C.boundary u) / F.lambda u (C.boundary u))
      (Set.Icc C.a0 C.a1) := by
  have hNuC1 : C1On D F.nu := hSource.1.2.1
  have hLambdaC1 : C1On D F.lambda := hSource.1.1
  change ContDiffOn ℝ 1 (fun p : Point => F.nu p.1 p.2) D.points at hNuC1
  change ContDiffOn ℝ 1 (fun p : Point => F.lambda p.1 p.2) D.points at hLambdaC1
  have hNuTrace := radiusCylinder_trace_continuousOn hSource hC hNuC1.continuousOn
  have hLambdaTrace :=
    radiusCylinder_trace_continuousOn hSource hC hLambdaC1.continuousOn
  have hLambdaNe : ∀ u ∈ Set.Icc C.a0 C.a1,
      Internal.boundaryTrace C F.lambda u ≠ 0 := by
    intro u hu
    have hpOff := (hC.2.2 u hu).1
    exact ne_of_gt (hSource.2.2.1 (u, C.boundary u) hpOff.1 |>.1)
  change ContinuousOn
    (fun u => -(Internal.boundaryTrace C F.nu u) /
      Internal.boundaryTrace C F.lambda u) (Set.Icc C.a0 C.a1)
  exact hNuTrace.neg.div hLambdaTrace hLambdaNe

end ExtensionPrinciple.Proofs
