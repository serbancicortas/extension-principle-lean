import ExtensionPrinciple.Proofs.BoundaryLogEnergyDerivative
import ExtensionPrinciple.Proofs.BoundaryScalarDerivative

/-! P08 shifted boundary energy balance in the fixed original coordinate.
Sole latest TeX897–931; normalized-time transport is a separate consumption step. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The exact shifted energy balance, retaining the original-coordinate lapse.
All derivatives are obtained from the source equations on the actual boundary. -/
theorem radiusCylinder_shiftedBoundaryEnergy_hasDerivWithinAt {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (c : ℝ) {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    HasDerivWithinAt (fun w => Internal.shiftedBoundaryEnergy F C c w)
      ((alphaRatio F u (C.boundary u)-c) *
        (F.zeta u (C.boundary u)-F.nu u (C.boundary u)*scalarRatio F u (C.boundary u)) -
        (F.zeta u (C.boundary u)-F.nu u (C.boundary u)*scalarRatio F u (C.boundary u))^2 /
          (2*(-F.nu u (C.boundary u))))
      (Set.Icc C.a0 C.a1) u := by
  have hPhi := radiusCylinder_boundaryScalar_hasDerivWithinAt hSource hC hu
  have hSquare := ((hPhi.sub_const c).pow 2).const_mul (C.radius/2)
  have hLog := radiusCylinder_boundaryLogEnergy_hasDerivWithinAt hSource hC hu
  have hSum := hSquare.add hLog
  have hEq : ∀ w ∈ Set.Icc C.a0 C.a1,
      Internal.shiftedBoundaryEnergy F C c w =
        C.radius/2*(Internal.boundaryTrace C F.phi w-c)^2 +
          (-C.radius/2*Real.log (1-Internal.boundaryTrace C (mu F) w)) := by
    intro w hw
    dsimp [Internal.shiftedBoundaryEnergy]
    ring
  have hEnergy := hSum.congr_of_mem hEq hu
  apply hEnergy.congr_deriv
  have hSigns := hSource.2.2.1 _ (hC.2.2 u hu).1.1
  dsimp [Internal.boundaryTrace]
  rw [(hC.2.2 u hu).2]
  dsimp [alphaRatio,alpha,scalarRatio]
  field_simp [ne_of_gt hC.2.1,ne_of_gt hSigns.1,ne_of_lt hSigns.2.1] <;> ring

end ExtensionPrinciple.Proofs
