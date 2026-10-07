import ExtensionPrinciple.Proofs.RegularLimitingFaceAgreement
import ExtensionPrinciple.Internal.BasicCalculus

/-! Continuity of the actual source fields upgrades interior characteristic
agreement to the regular limiting face. Source: latest TeX 1960–1962. The
missing corner of the punctured triangle remains outside the conclusion. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Seven-field agreement on the strict interior and actual source regularity
imply agreement on the full punctured carrier, including its regular face. -/
theorem source_fields_agree_on_punctured_limiting_face
    {b w₁ : ℝ} (hb : 0 < b) (hbw₁ : b < w₁)
    {F₀ G : NullFields}
    (hF₀ : Internal.SourceSolution (puncturedTriangle 0 b) F₀)
    (hG : Internal.SourceSolution (closedTriangle 0 w₁) G)
    (hInterior : FieldsAgreeOn F₀ G
      {p : Point | p ∈ (puncturedTriangle 0 b).points ∧ p.2 < b}) :
    FieldsAgreeOn F₀ G (puncturedTriangle 0 b).points := by
  rcases hF₀ with ⟨hF₀Local, hF₀Centre, _, _⟩
  rcases hG with ⟨hGLocal, hGCentre, _, _⟩
  have hF₀r : ContinuousOn (fun p : Point => F₀.r p.1 p.2)
      (puncturedTriangle 0 b).points := hF₀Centre.1
  have hF₀m : ContinuousOn (fun p : Point => F₀.m p.1 p.2)
      (puncturedTriangle 0 b).points := hF₀Centre.2.1
  have hF₀phi : ContinuousOn (fun p : Point => F₀.phi p.1 p.2)
      (puncturedTriangle 0 b).points := hF₀Local.2.2.1.continuousOn
  have hF₀lambda : ContinuousOn (fun p : Point => F₀.lambda p.1 p.2)
      (puncturedTriangle 0 b).points := hF₀Local.1.continuousOn
  have hF₀nu : ContinuousOn (fun p : Point => F₀.nu p.1 p.2)
      (puncturedTriangle 0 b).points := hF₀Local.2.1.continuousOn
  have hF₀theta : ContinuousOn (fun p : Point => F₀.theta p.1 p.2)
      (puncturedTriangle 0 b).points := hF₀Local.2.2.2.1.continuousOn
  have hF₀zeta : ContinuousOn (fun p : Point => F₀.zeta p.1 p.2)
      (puncturedTriangle 0 b).points := hF₀Local.2.2.2.2.continuousOn
  have hGr : ContinuousOn (fun p : Point => G.r p.1 p.2)
      (closedTriangle 0 w₁).points := hGCentre.1
  have hGm : ContinuousOn (fun p : Point => G.m p.1 p.2)
      (closedTriangle 0 w₁).points := hGCentre.2.1
  have hGphi : ContinuousOn (fun p : Point => G.phi p.1 p.2)
      (closedTriangle 0 w₁).points := hGLocal.2.2.1.continuousOn
  have hGlambda : ContinuousOn (fun p : Point => G.lambda p.1 p.2)
      (closedTriangle 0 w₁).points := hGLocal.1.continuousOn
  have hGnu : ContinuousOn (fun p : Point => G.nu p.1 p.2)
      (closedTriangle 0 w₁).points := hGLocal.2.1.continuousOn
  have hGtheta : ContinuousOn (fun p : Point => G.theta p.1 p.2)
      (closedTriangle 0 w₁).points := hGLocal.2.2.2.1.continuousOn
  have hGzeta : ContinuousOn (fun p : Point => G.zeta p.1 p.2)
      (closedTriangle 0 w₁).points := hGLocal.2.2.2.2.continuousOn
  have hR := continuous_agreement_on_punctured_limiting_face hb hbw₁ hF₀r hGr
    (by
      intro p hp hpFace
      exact congrArg FieldValues.r (hInterior p ⟨hp, hpFace⟩))
  have hM := continuous_agreement_on_punctured_limiting_face hb hbw₁ hF₀m hGm
    (by
      intro p hp hpFace
      exact congrArg FieldValues.m (hInterior p ⟨hp, hpFace⟩))
  have hPhi := continuous_agreement_on_punctured_limiting_face hb hbw₁ hF₀phi hGphi
    (by
      intro p hp hpFace
      exact congrArg FieldValues.phi (hInterior p ⟨hp, hpFace⟩))
  have hLambda := continuous_agreement_on_punctured_limiting_face hb hbw₁ hF₀lambda hGlambda
    (by
      intro p hp hpFace
      exact congrArg FieldValues.lambda (hInterior p ⟨hp, hpFace⟩))
  have hNu := continuous_agreement_on_punctured_limiting_face hb hbw₁ hF₀nu hGnu
    (by
      intro p hp hpFace
      exact congrArg FieldValues.nu (hInterior p ⟨hp, hpFace⟩))
  have hTheta := continuous_agreement_on_punctured_limiting_face hb hbw₁ hF₀theta hGtheta
    (by
      intro p hp hpFace
      exact congrArg FieldValues.theta (hInterior p ⟨hp, hpFace⟩))
  have hZeta := continuous_agreement_on_punctured_limiting_face hb hbw₁ hF₀zeta hGzeta
    (by
      intro p hp hpFace
      exact congrArg FieldValues.zeta (hInterior p ⟨hp, hpFace⟩))
  intro p hp
  change values F₀ p.1 p.2 = values G p.1 p.2
  simp only [values, FieldValues.mk.injEq]
  exact ⟨hR p hp, hM p hp, hPhi p hp, hLambda p hp,
    hNu p hp, hTheta p hp, hZeta p hp⟩

end ExtensionPrinciple.Proofs
