import ExtensionPrinciple.Proofs.SidewaysTimeTriangle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Concrete sideways Volterra operator, latest TeX1114–1132.
The compact time triangle and canonical extensions supply continuity;
all integration points stay inside that same triangle. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Literal double integral of the source sideways equation. -/
def sidewaysVolterraOperator (K f : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ σ in t..s, ∫ z in t..σ, K (σ,z)*f (σ,z)

private def sidewaysVolterraInner (K f : ℝ × ℝ → ℝ) (σ t : ℝ) : ℝ :=
  ∫ z in t..σ, K (σ,z)*f (σ,z)

/-- Globally continuous integrands produce a globally continuous double
primitive, by the parametric interval-integral theorem twice. -/
theorem sidewaysVolterraOperator_continuous
    {K f : ℝ × ℝ → ℝ} (hK : Continuous K) (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ => sidewaysVolterraOperator K f p.1 p.2) := by
  let H : ℝ × ℝ → ℝ := fun p => K p*f p
  have hH : Continuous H := hK.mul hf
  have hParameter : Continuous (Function.uncurry
      (fun p : ℝ × ℝ => fun z : ℝ => H (p.1,z))) :=
    hH.comp (continuous_fst.fst.prodMk continuous_snd)
  have hUpper : Continuous (fun p : ℝ × ℝ => ∫ z in (0:ℝ)..p.1, H (p.1,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hParameter continuous_fst
  have hLower : Continuous (fun p : ℝ × ℝ => ∫ z in (0:ℝ)..p.2, H (p.1,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hParameter continuous_snd
  have hHInt : ∀ σ a b : ℝ, IntervalIntegrable (fun z => H (σ,z)) volume a b :=
    fun σ a b => (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hInner : Continuous (fun p : ℝ × ℝ => sidewaysVolterraInner K f p.1 p.2) := by
    apply (hUpper.sub hLower).congr
    intro p
    exact intervalIntegral.integral_interval_sub_left (hHInt p.1 0 p.1) (hHInt p.1 0 p.2)
  have hOuterParameter : Continuous (Function.uncurry
      (fun p : ℝ × ℝ => fun σ : ℝ => sidewaysVolterraInner K f σ p.2)) :=
    hInner.comp (continuous_snd.prodMk continuous_fst.snd)
  have hOuterUpper : Continuous (fun p : ℝ × ℝ =>
      ∫ σ in (0:ℝ)..p.1, sidewaysVolterraInner K f σ p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hOuterParameter continuous_fst
  have hOuterLower : Continuous (fun p : ℝ × ℝ =>
      ∫ σ in (0:ℝ)..p.2, sidewaysVolterraInner K f σ p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hOuterParameter continuous_snd
  have hInnerInt : ∀ t a b : ℝ,
      IntervalIntegrable (fun σ => sidewaysVolterraInner K f σ t) volume a b :=
    fun t a b => (hInner.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  apply (hOuterUpper.sub hOuterLower).congr
  intro p
  exact intervalIntegral.integral_interval_sub_left (hInnerInt p.2 0 p.1) (hInnerInt p.2 0 p.2)

/-- Continuity on the certified closed triangle suffices: canonical
extensions agree at every inner and outer integration point. -/
theorem sidewaysVolterraOperator_continuousOn_triangle
    {T : ℝ} (hT : 0 ≤ T) {K f : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (sidewaysTimeTriangle T))
    (hf : ContinuousOn f (sidewaysTimeTriangle T)) :
    ContinuousOn (fun p : ℝ × ℝ => sidewaysVolterraOperator K f p.1 p.2)
      (sidewaysTimeTriangle T) := by
  obtain ⟨hKext,hKagree⟩ := sidewaysTimeTriangle_extension_properties hT hK
  obtain ⟨hfext,hfagree⟩ := sidewaysTimeTriangle_extension_properties hT hf
  have hGlobal := sidewaysVolterraOperator_continuous hKext hfext
  apply hGlobal.continuousOn.congr
  intro p hp
  rcases hp with ⟨ht0,hts,hsT⟩
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [Set.uIcc_of_le hts] at hσ
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le hσ.1] at hz
  have hPoint : (σ,z) ∈ sidewaysTimeTriangle T :=
    ⟨ht0.trans hz.1,hz.2,hσ.2.trans hsT⟩
  change K (σ,z)*f (σ,z) = sidewaysTimeTriangleExtension T K (σ,z)*
    sidewaysTimeTriangleExtension T f (σ,z)
  rw [hKagree (σ,z) hPoint,hfagree (σ,z) hPoint]

/-- The literal operator preserves nonnegative functions on the same
triangle whenever its literal kernel is nonnegative there. -/
theorem sidewaysVolterraOperator_nonneg_on_triangle
    {T : ℝ} {K f : ℝ × ℝ → ℝ}
    (hK : ∀ p ∈ sidewaysTimeTriangle T, 0 ≤ K p)
    (hf : ∀ p ∈ sidewaysTimeTriangle T, 0 ≤ f p)
    {p : ℝ × ℝ} (hp : p ∈ sidewaysTimeTriangle T) :
    0 ≤ sidewaysVolterraOperator K f p.1 p.2 := by
  rcases hp with ⟨ht0,hts,hsT⟩
  apply intervalIntegral.integral_nonneg hts
  intro σ hσ
  apply intervalIntegral.integral_nonneg hσ.1
  intro z hz
  have hPoint : (σ,z) ∈ sidewaysTimeTriangle T :=
    ⟨ht0.trans hz.1,hz.2,hσ.2.trans hsT⟩
  exact mul_nonneg (hK (σ,z) hPoint) (hf (σ,z) hPoint)

end ExtensionPrinciple.Proofs
