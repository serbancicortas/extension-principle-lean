import ExtensionPrinciple.Proofs.CharacteristicJointDerivative
import ExtensionPrinciple.Proofs.CylinderBoundaryRegularity
import ExtensionPrinciple.Internal.BoundaryEnergy

/-! Actual tangential scalar derivative on a fixed radius boundary,
sourceTeX801–818. Joint/curve derivatives are proved from source data. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The scalar trace derivative is the prescribed characteristic combination,
including the actual closed boundary endpoints as within-derivatives. -/
theorem radiusCylinder_boundaryScalar_hasDerivWithinAt {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C)
    {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    HasDerivWithinAt (Internal.boundaryTrace C F.phi)
      ((F.zeta u (C.boundary u) - F.nu u (C.boundary u) *
        scalarRatio F u (C.boundary u)) / F.r u (C.boundary u))
      (Set.Icc C.a0 C.a1) u := by
  rcases hSource.2.2.2 with ⟨_,_,hScalarU,hScalarV,_,_,_,_,_,_⟩
  have hOff := (hC.2.2 u hu).1
  have hGradient := C1On_hasFDerivWithinAt_of_characteristicLaws
    hSource.1.2.2.1 hScalarU hScalarV hOff
  have hBoundary := radiusCylinder_boundary_hasDerivWithinAt hSource hC hu
  have hCurve := (hasDerivWithinAt_id (x := u) (s := Set.Icc C.a0 C.a1)).prodMk hBoundary
  have hComp := hGradient.comp_hasDerivWithinAt u hCurve
    (fun w hw => (hC.2.2 w hw).1.1)
  have hSigns := hSource.2.2.1 _ hOff.1
  have hR := hSource.2.1.2.2.2.2 _ hOff
  have hCoeff : characteristicScalarGradient
      (F.zeta u (C.boundary u) / F.r u (C.boundary u))
      (F.theta u (C.boundary u) / F.r u (C.boundary u))
      (1,-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) =
      (F.zeta u (C.boundary u) - F.nu u (C.boundary u) *
        scalarRatio F u (C.boundary u)) / F.r u (C.boundary u) := by
    simp only [characteristicScalarGradient,ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,scalarRatio]
    field_simp [ne_of_gt hSigns.1,ne_of_gt hR] <;> ring
  change HasDerivWithinAt (Internal.boundaryTrace C F.phi) _ _ _ at hComp
  exact hComp.congr_deriv hCoeff

/-- The shifted boundary trace has derivative zeta-nu*T, independent of the
shift. Boundary radius constancy and the trace derivative are proved internally. -/
theorem radiusCylinder_boundaryShiftedScalar_hasDerivWithinAt {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C)
    (c : ℝ) {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    HasDerivWithinAt (Internal.boundaryTrace C (Internal.shiftedScalar F c))
      (F.zeta u (C.boundary u) - F.nu u (C.boundary u) * scalarRatio F u (C.boundary u))
      (Set.Icc C.a0 C.a1) u := by
  have hPhi := radiusCylinder_boundaryScalar_hasDerivWithinAt hSource hC hu
  have hProduct := HasDerivWithinAt.const_mul C.radius (hPhi.sub_const c)
  have hEq : ∀ w ∈ Set.Icc C.a0 C.a1,
      Internal.boundaryTrace C (Internal.shiftedScalar F c) w =
        C.radius * (Internal.boundaryTrace C F.phi w - c) := by
    intro w hw
    dsimp [Internal.boundaryTrace,Internal.shiftedScalar]
    rw [(hC.2.2 w hw).2]
  have hTrace := hProduct.congr_of_mem hEq hu
  have hCoeff : C.radius * ((F.zeta u (C.boundary u) - F.nu u (C.boundary u) *
      scalarRatio F u (C.boundary u)) / F.r u (C.boundary u)) =
      F.zeta u (C.boundary u) - F.nu u (C.boundary u) * scalarRatio F u (C.boundary u) := by
    rw [(hC.2.2 u hu).2]
    field_simp [ne_of_gt hC.2.1]
  exact hTrace.congr_deriv hCoeff

end ExtensionPrinciple.Proofs
