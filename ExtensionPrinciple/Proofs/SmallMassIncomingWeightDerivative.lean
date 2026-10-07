import ExtensionPrinciple.Proofs.RadialCalculus

/-! Incoming model lapse weight for the small-mass weak collar,
latest TeX1249–1258. Differentiate the literal comparison function using
only explicit radius and focusing laws from SourceSolution. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_collarIncomingLapse_weight_hasDerivWithinAt
    {D : TriangleDomain} {F : NullFields} {M : ℝ} {p : Point}
    (hSource : Internal.SourceSolution D F) (hp : p ∈ D.offAxis)
    (hGap : 2*M < F.r p.1 p.2) :
    HasDerivWithinAt
      (fun u => F.lambda u p.2*F.r u p.2/(F.r u p.2-2*M))
      (F.lambda p.1 p.2*F.nu p.1 p.2 *
        (mu F p.1 p.2*F.r p.1 p.2-2*M) /
          ((1-mu F p.1 p.2)*(F.r p.1 p.2-2*M)^2))
      (D.uSlice p.2) p.1 := by
  have hR : 0 < F.r p.1 p.2 := hSource.2.1.2.2.2.2 p hp
  have hMargin : 0 < 1-mu F p.1 p.2 :=
    sub_pos.mpr (hSource.2.2.1 p hp.1).2.2.2
  have hDen : F.r p.1 p.2-2*M ≠ 0 := ne_of_gt (sub_pos.mpr hGap)
  rcases hSource.2.2.2 with ⟨hRadiusU,_,_,_,hLambdaU,_,_,_,_,_⟩
  have hRadius := hRadiusU p hp.1
  have hLapse := hLambdaU p hp
  have hDerivative := (hLapse.mul hRadius).div (hRadius.sub_const (2*M)) hDen
  apply hDerivative.congr_deriv
  dsimp [focusingCoefficient]
  field_simp [hDen,ne_of_gt hR,ne_of_gt hMargin]
  ring

end ExtensionPrinciple.Proofs
