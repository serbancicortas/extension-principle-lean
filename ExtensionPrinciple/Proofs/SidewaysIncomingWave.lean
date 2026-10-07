import ExtensionPrinciple.Proofs.SidewaysWavePotential

/-! Symmetric once-integrated wave calculus for P10, latest TeX
379–415,908–910,1110–1119. The first incoming derivative of the actual
shifted scalar is differentiated only on certified off-axis source slices. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Differentiate the actual incoming first derivative in the outgoing
direction using the explicit primitive field equations, without C² data. -/
theorem shiftedScalarIncomingDerivative_vLaw_eq_neg_sidewaysWavePotential0
    {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) (c : ℝ)
    {p : Point} (hp : p ∈ D.offAxis) :
    HasDerivWithinAt
      (fun v => F.nu p.1 v*(F.phi p.1 v-c)+F.zeta p.1 v)
      (-sidewaysWavePotential0 F p.1 p.2*Internal.shiftedScalar F c p.1 p.2)
      (D.vSlice p.1) p.2 := by
  have hRpos := hSource.2.1.2.2.2.2 p hp
  have hMargin := sub_pos.mpr (hSource.2.2.1 p hp.1).2.2.2
  rcases hSource.2.2.2 with ⟨_,_,_,hScalarV,_,hNuV,_,_,_,hZetaV⟩
  have hProduct := ((hNuV p hp).mul ((hScalarV p hp).sub_const c)).add (hZetaV p hp)
  apply hProduct.congr_deriv
  dsimp [focusingCoefficient,sidewaysWavePotential0,Internal.shiftedScalar]
  field_simp [ne_of_gt hRpos,ne_of_gt hMargin]
  ring

end ExtensionPrinciple.Proofs
