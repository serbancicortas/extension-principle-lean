import ExtensionPrinciple.Proofs.RadialCalculus

/-! Annular mass-logarithm derivative, latest TeX989–997. R is the radius
at the inner endpoint in its consumer; positivity is obtained from the
internally produced collar mass cap and the local collar gap. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Differentiate the positive comparison denominator R-2m on the actual
outgoing source slice, using only the explicit primitive mass-V law. -/
theorem source_collarMass_log_hasDerivWithinAt
    {D : TriangleDomain} {F : NullFields} {R : ℝ} {p : Point}
    (hSource : Internal.SourceSolution D F) (hp : p ∈ D.offAxis)
    (hGap : 2*F.m p.1 p.2 < R) :
    HasDerivWithinAt (fun v => Real.log (R-2*F.m p.1 v))
      (-((1-mu F p.1 p.2)*(F.theta p.1 p.2)^2 /
        (F.lambda p.1 p.2*(R-2*F.m p.1 p.2))))
      (D.vSlice p.1) p.2 := by
  have hLambda := (hSource.2.2.1 p hp.1).1
  have hDen := ne_of_gt (sub_pos.mpr hGap)
  rcases hSource.2.2.2 with ⟨_,_,_,_,_,_,_,hMassV,_,_⟩
  have hDerivative := ((hMassV p hp).const_mul 2).const_sub R
  have hLog := hDerivative.log hDen
  apply hLog.congr_deriv
  field_simp [hDen,ne_of_gt hLambda]

end ExtensionPrinciple.Proofs
