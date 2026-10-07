import ExtensionPrinciple.Proofs.JointMassBoundary
import ExtensionPrinciple.Proofs.CylinderBoundaryRegularity
import ExtensionPrinciple.Internal.BoundaryEnergy

/-! Boundary mass flux along an actual radius cylinder, sourceTeX241–272.
The mass gradient and the boundary tangent are composed on the closed source
interval; no endpoint derivative or energy estimate is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The mass trace derivative on the full closed cylinder interval, including
its endpoints, obtained from the source mass law and the actual boundary jet. -/
theorem radiusCylinder_boundaryMass_hasDerivWithinAt {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    HasDerivWithinAt (Internal.boundaryTrace C F.m)
      ((1 - mu F u (C.boundary u)) / 2 *
        ((F.zeta u (C.boundary u)) ^ 2 / F.nu u (C.boundary u) -
          F.nu u (C.boundary u) * (scalarRatio F u (C.boundary u)) ^ 2))
      (Set.Icc C.a0 C.a1) u := by
  have hOff := (hC.2.2 u hu).1
  have hMass := source_mass_hasFDerivWithinAt_originalTriangle hSource hOff.1
  have hBoundary := radiusCylinder_boundary_hasDerivWithinAt hSource hC hu
  have hCurve := (hasDerivWithinAt_id (x := u) (s := Set.Icc C.a0 C.a1)).prodMk
    hBoundary
  have hComp := hMass.comp_hasDerivWithinAt u hCurve
    (fun w hw => (hC.2.2 w hw).1.1)
  have hSigns := hSource.2.2.1 (u, C.boundary u) hOff.1
  have hCoeff : massGradient F (u, C.boundary u)
      (1, -F.nu u (C.boundary u) / F.lambda u (C.boundary u)) =
    (1 - mu F u (C.boundary u)) / 2 *
      ((F.zeta u (C.boundary u)) ^ 2 / F.nu u (C.boundary u) -
        F.nu u (C.boundary u) * (scalarRatio F u (C.boundary u)) ^ 2) := by
    simp only [massGradient, massGradientU, massGradientV,
      ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, scalarRatio]
    field_simp [ne_of_lt hSigns.2.1, ne_of_gt hSigns.1] <;> ring
  change HasDerivWithinAt (Internal.boundaryTrace C F.m) _ _ _ at hComp
  exact hComp.congr_deriv hCoeff

end ExtensionPrinciple.Proofs
