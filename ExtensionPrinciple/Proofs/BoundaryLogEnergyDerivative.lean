import ExtensionPrinciple.Proofs.BoundaryMassDerivative
import ExtensionPrinciple.Proofs.GenericReducedIdentities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! P08: original-coordinate logarithmic boundary-energy derivative.
Sole source latest TeX250–262 and925–931. No BV transport law is proved. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Differentiating the literal fixed-radius logarithmic term cancels the
untrapped factor from the source mass flux, including actual interval endpoints. -/
theorem radiusCylinder_boundaryLogEnergy_hasDerivWithinAt {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    HasDerivWithinAt
      (fun w => -C.radius / 2 * Real.log (1-Internal.boundaryTrace C (mu F) w))
      (1/2 * ((F.zeta u (C.boundary u))^2 / F.nu u (C.boundary u) -
        F.nu u (C.boundary u) * (scalarRatio F u (C.boundary u))^2))
      (Set.Icc C.a0 C.a1) u := by
  have hMass := radiusCylinder_boundaryMass_hasDerivWithinAt hSource hC hu
  have hMuRaw := (hMass.const_mul 2).div_const C.radius
  have hMuEq : ∀ w ∈ Set.Icc C.a0 C.a1,
      Internal.boundaryTrace C (mu F) w =
        2 * Internal.boundaryTrace C F.m w / C.radius := by
    intro w hw
    dsimp [Internal.boundaryTrace]
    rw [mu_eq_mass_ratio_on_domain hSource (hC.2.2 w hw).1.1,
      (hC.2.2 w hw).2]
  have hMu := hMuRaw.congr_of_mem hMuEq hu
  have hSigns := hSource.2.2.1 _ (hC.2.2 u hu).1.1
  have hOneNe : 1-Internal.boundaryTrace C (mu F) u ≠ 0 :=
    ne_of_gt (sub_pos.mpr hSigns.2.2.2)
  have hLog := (hMu.const_sub 1).log hOneNe
  have hEnergy := hLog.const_mul (-C.radius / 2)
  change HasDerivWithinAt
    (fun w => -C.radius / 2 * Real.log (1-Internal.boundaryTrace C (mu F) w)) _ _ _ at hEnergy
  apply hEnergy.congr_deriv
  dsimp [Internal.boundaryTrace]
  field_simp [ne_of_gt hC.2.1, ne_of_lt hSigns.2.1,
    ne_of_gt (sub_pos.mpr hSigns.2.2.2)]

end ExtensionPrinciple.Proofs
