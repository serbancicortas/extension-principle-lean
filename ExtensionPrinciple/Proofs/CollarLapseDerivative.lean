import ExtensionPrinciple.Proofs.RadialCalculus

/-! Differential comparison weight for the collar lapse estimate,
latest TeX979–1004. The constant M is later the internally derived mass
budget. A positive denominator is a local collar condition, not a root premise.
Only the explicit primitive radius and focusing laws are consumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Differentiate the lapse divided by the model factor 1-2M/r on the
actual outgoing slice. Its slope is nonpositive when the produced mass is ≤M. -/
theorem source_collarLapse_weight_hasDerivWithinAt
    {D : TriangleDomain} {F : NullFields} {M : ℝ} {p : Point}
    (hSource : Internal.SourceSolution D F) (hp : p ∈ D.offAxis)
    (hGap : 2*M < F.r p.1 p.2) :
    HasDerivWithinAt
      (fun v => (-F.nu p.1 v)*F.r p.1 v/(F.r p.1 v-2*M))
      ((-F.nu p.1 p.2)*F.lambda p.1 p.2 *
        (mu F p.1 p.2*F.r p.1 p.2-2*M) /
          ((1-mu F p.1 p.2)*(F.r p.1 p.2-2*M)^2))
      (D.vSlice p.1) p.2 := by
  have hR : 0 < F.r p.1 p.2 := hSource.2.1.2.2.2.2 p hp
  have hMargin : 0 < 1-mu F p.1 p.2 :=
    sub_pos.mpr (hSource.2.2.1 p hp.1).2.2.2
  have hDen : F.r p.1 p.2-2*M ≠ 0 := ne_of_gt (sub_pos.mpr hGap)
  rcases hSource.2.2.2 with ⟨_,hRadiusV,_,_,_,hNuV,_,_,_,_⟩
  have hRadius := hRadiusV p hp.1
  have hLapse := (hNuV p hp).neg
  have hDerivative := (hLapse.mul hRadius).div (hRadius.sub_const (2*M)) hDen
  apply hDerivative.congr_deriv
  dsimp [focusingCoefficient]
  field_simp [hDen,ne_of_gt hR,ne_of_gt hMargin]
  ring

end ExtensionPrinciple.Proofs
