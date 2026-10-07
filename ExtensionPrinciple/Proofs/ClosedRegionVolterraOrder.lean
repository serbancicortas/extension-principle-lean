import ExtensionPrinciple.Proofs.ClosedRegionInnerContinuity
import ExtensionPrinciple.Proofs.SidewaysVolterraOperator

/-! Order preservation and positivity for the literal closed-region Volterra
integral, latest TeX1284–1305. Continuity supplies integrability only for the
order comparison; positivity uses the unconditional integral order lemma. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The literal double integral is monotone in its test function when the
kernel is nonnegative on every certified integration point. -/
theorem closedRegion_sidewaysVolterraOperator_mono
    {S : Set Point} (hClosed : IsClosed S) {K f g : Point → ℝ}
    (hK : ContinuousOn K S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {s t : ℝ} (hts : t ≤ s)
    (hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S)
    (hKernel : ∀ p ∈ S, 0 ≤ K p) (hOrder : ∀ p ∈ S, f p ≤ g p) :
    sidewaysVolterraOperator K f s t ≤ sidewaysVolterraOperator K g s t := by
  let I := Set.Icc t s
  let Hf : Point → ℝ := fun p => K p * f p
  let Hg : Point → ℝ := fun p => K p * g p
  let Jf : ℝ → ℝ := fun σ => ∫ z in t..σ, Hf (σ,z)
  let Jg : ℝ → ℝ := fun σ => ∫ z in t..σ, Hg (σ,z)
  have hHf : ContinuousOn Hf S := hK.mul hf
  have hHg : ContinuousOn Hg S := hK.mul hg
  have hJf : ContinuousOn Jf I :=
    closedRegion_inner_integral_continuousOn hClosed hHf hts hPoints
  have hJg : ContinuousOn Jg I :=
    closedRegion_inner_integral_continuousOn hClosed hHg hts hPoints
  have hJfInt : IntervalIntegrable Jf volume t s := hJf.intervalIntegrable_of_Icc hts
  have hJgInt : IntervalIntegrable Jg volume t s := hJg.intervalIntegrable_of_Icc hts
  have hInnerOrder : ∀ σ ∈ I, Jf σ ≤ Jg σ := by
    intro σ hσ
    have hCurve : ContinuousOn (fun z : ℝ => (σ,z)) (Set.Icc t σ) :=
      continuousOn_const.prodMk continuousOn_id
    have hMaps : Set.MapsTo (fun z : ℝ => (σ,z)) (Set.Icc t σ) S := by
      intro z hz
      exact hPoints σ hσ z hz
    have hFint : IntervalIntegrable (fun z => Hf (σ,z)) volume t σ := by
      exact (hHf.comp hCurve hMaps).intervalIntegrable_of_Icc hσ.1
    have hGint : IntervalIntegrable (fun z => Hg (σ,z)) volume t σ := by
      exact (hHg.comp hCurve hMaps).intervalIntegrable_of_Icc hσ.1
    have hPointwise : ∀ z ∈ Set.Icc t σ, Hf (σ,z) ≤ Hg (σ,z) := by
      intro z hz
      have hPoint := hPoints σ hσ z hz
      exact mul_le_mul_of_nonneg_left (hOrder (σ,z) hPoint) (hKernel (σ,z) hPoint)
    change (∫ z in t..σ, Hf (σ,z)) ≤ (∫ z in t..σ, Hg (σ,z))
    exact intervalIntegral.integral_mono_on hσ.1 hFint hGint hPointwise
  calc
    sidewaysVolterraOperator K f s t = ∫ σ in t..s, Jf σ := by rfl
    _ ≤ ∫ σ in t..s, Jg σ :=
      intervalIntegral.integral_mono_on hts hJfInt hJgInt
        (fun σ hσ => hInnerOrder σ hσ)
    _ = sidewaysVolterraOperator K g s t := by rfl

/-- Nonnegative source kernels preserve nonnegative integrands without
continuity assumptions; the nested actual-domain certificate supplies every
point needed to use the pointwise signs. -/
theorem closedRegion_sidewaysVolterraOperator_nonneg
    {S : Set Point} {K f : Point → ℝ} {s t : ℝ}
    (hts : t ≤ s)
    (hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S)
    (hKernel : ∀ p ∈ S, 0 ≤ K p) (hf : ∀ p ∈ S, 0 ≤ f p) :
    0 ≤ sidewaysVolterraOperator K f s t := by
  unfold sidewaysVolterraOperator
  apply intervalIntegral.integral_nonneg hts
  intro σ hσ
  apply intervalIntegral.integral_nonneg hσ.1
  intro z hz
  have hPoint := hPoints σ hσ z hz
  exact mul_nonneg (hKernel (σ,z) hPoint) (hf (σ,z) hPoint)

end ExtensionPrinciple.Proofs
