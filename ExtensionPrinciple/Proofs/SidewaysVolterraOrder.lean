import ExtensionPrinciple.Proofs.SidewaysVolterraOperator

/-! Order preservation for the literal sideways Volterra operator,
corresponding to the positivity argument in the latest TeX 1127–1132. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A nonnegative kernel makes the literal sideways Volterra operator
monotone in its function argument on the certified time triangle. -/
theorem sidewaysVolterraOperator_mono_on_triangle
    {T : ℝ} {K f g : Point → ℝ}
    (hT : 0 ≤ T)
    (hK : ContinuousOn K (sidewaysTimeTriangle T))
    (hKNonneg : ∀ p ∈ sidewaysTimeTriangle T, 0 ≤ K p)
    (hf : ContinuousOn f (sidewaysTimeTriangle T))
    (hg : ContinuousOn g (sidewaysTimeTriangle T))
    (hOrder : ∀ p ∈ sidewaysTimeTriangle T, f p ≤ g p) :
    ∀ p ∈ sidewaysTimeTriangle T,
      sidewaysVolterraOperator K f p.1 p.2 ≤
        sidewaysVolterraOperator K g p.1 p.2 := by
  let Kext : Point → ℝ := sidewaysTimeTriangleExtension T K
  let fext : Point → ℝ := sidewaysTimeTriangleExtension T f
  let gext : Point → ℝ := sidewaysTimeTriangleExtension T g
  have hKExt : Continuous Kext :=
    (sidewaysTimeTriangle_extension_properties hT hK).1
  have hfExt : Continuous fext :=
    (sidewaysTimeTriangle_extension_properties hT hf).1
  have hgExt : Continuous gext :=
    (sidewaysTimeTriangle_extension_properties hT hg).1
  have hKAgree : ∀ q ∈ sidewaysTimeTriangle T, Kext q = K q :=
    (sidewaysTimeTriangle_extension_properties hT hK).2
  have hfAgree : ∀ q ∈ sidewaysTimeTriangle T, fext q = f q :=
    (sidewaysTimeTriangle_extension_properties hT hf).2
  have hgAgree : ∀ q ∈ sidewaysTimeTriangle T, gext q = g q :=
    (sidewaysTimeTriangle_extension_properties hT hg).2
  let Hf : Point → ℝ := fun q => Kext q * fext q
  let Hg : Point → ℝ := fun q => Kext q * gext q
  have hHf : Continuous Hf := hKExt.mul hfExt
  have hHg : Continuous Hg := hKExt.mul hgExt
  have hHfParam : Continuous
      (Function.uncurry (fun σ : ℝ => fun z : ℝ => Hf (σ,z))) := by
    exact hHf.comp (continuous_fst.prodMk continuous_snd)
  have hHgParam : Continuous
      (Function.uncurry (fun σ : ℝ => fun z : ℝ => Hg (σ,z))) := by
    exact hHg.comp (continuous_fst.prodMk continuous_snd)
  intro p hp
  rcases hp with ⟨h0t, hts, hsT⟩
  let s := p.1
  let t := p.2
  have hInnerFContinuous :
      Continuous (fun σ : ℝ => ∫ z in t..σ, Hf (σ,z)) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := t) hHfParam continuous_id
  have hInnerGContinuous :
      Continuous (fun σ : ℝ => ∫ z in t..σ, Hg (σ,z)) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := t) hHgParam continuous_id
  let Jf : ℝ → ℝ := fun σ => ∫ z in t..σ, Hf (σ,z)
  let Jg : ℝ → ℝ := fun σ => ∫ z in t..σ, Hg (σ,z)
  have hOperatorEqF : sidewaysVolterraOperator K f s t =
      ∫ σ in t..s, Jf σ := by
    unfold sidewaysVolterraOperator
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le hts] at hσ
    dsimp [Jf]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hσ.1] at hz
    have hPoint : (σ,z) ∈ sidewaysTimeTriangle T :=
      ⟨h0t.trans hz.1, hz.2, hσ.2.trans hsT⟩
    change K (σ,z) * f (σ,z) = Kext (σ,z) * fext (σ,z)
    rw [← hKAgree (σ,z) hPoint, ← hfAgree (σ,z) hPoint]
  have hOperatorEqG : sidewaysVolterraOperator K g s t =
      ∫ σ in t..s, Jg σ := by
    unfold sidewaysVolterraOperator
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le hts] at hσ
    dsimp [Jg]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hσ.1] at hz
    have hPoint : (σ,z) ∈ sidewaysTimeTriangle T :=
      ⟨h0t.trans hz.1, hz.2, hσ.2.trans hsT⟩
    change K (σ,z) * g (σ,z) = Kext (σ,z) * gext (σ,z)
    rw [← hKAgree (σ,z) hPoint, ← hgAgree (σ,z) hPoint]
  have hInnerOrder : ∀ σ ∈ Set.Icc t s, Jf σ ≤ Jg σ := by
    intro σ hσ
    have hFIntegrable : IntervalIntegrable (fun z => Hf (σ,z)) volume t σ :=
      (hHf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t σ
    have hGIntegrable : IntervalIntegrable (fun z => Hg (σ,z)) volume t σ :=
      (hHg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t σ
    have hPointwise : ∀ z ∈ Set.Icc t σ, Hf (σ,z) ≤ Hg (σ,z) := by
      intro z hz
      have hPoint : (σ,z) ∈ sidewaysTimeTriangle T :=
        ⟨h0t.trans hz.1, hz.2, hσ.2.trans hsT⟩
      have hKernel : 0 ≤ Kext (σ,z) := by
        rw [hKAgree (σ,z) hPoint]
        exact hKNonneg (σ,z) hPoint
      have hFunctions : fext (σ,z) ≤ gext (σ,z) := by
        rw [hfAgree (σ,z) hPoint, hgAgree (σ,z) hPoint]
        exact hOrder (σ,z) hPoint
      exact mul_le_mul_of_nonneg_left hFunctions hKernel
    have hMono := intervalIntegral.integral_mono_on hσ.1
      hFIntegrable hGIntegrable hPointwise
    exact hMono
  have hOuterFIntegrable : IntervalIntegrable Jf volume t s :=
    hInnerFContinuous.intervalIntegrable t s
  have hOuterGIntegrable : IntervalIntegrable Jg volume t s :=
    hInnerGContinuous.intervalIntegrable t s
  have hOuterMono := intervalIntegral.integral_mono_on hts
    hOuterFIntegrable hOuterGIntegrable hInnerOrder
  rw [hOperatorEqF, hOperatorEqG]
  exact hOuterMono

end ExtensionPrinciple.Proofs
