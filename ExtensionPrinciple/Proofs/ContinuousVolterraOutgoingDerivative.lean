import ExtensionPrinciple.Proofs.SidewaysVolterraOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differentiation of the outer integral limit, latest TeX1307–1312.
This ordinary continuous-test-function lemma differentiates no kernel.
Source consumers must transport the identity only on certified slices. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory
open scoped Topology

theorem continuous_sidewaysVolterraOperator_hasDerivAt_outgoing
    {K f : Point → ℝ} (hK : Continuous K) (hf : Continuous f) (s t : ℝ) :
    HasDerivAt (fun x => sidewaysVolterraOperator K f x t)
      (∫ z in t..s, K (s,z)*f (s,z)) s := by
  let H : Point → ℝ := fun p => K p*f p
  have hH : Continuous H := hK.mul hf
  have hParameter : Continuous (Function.uncurry
      (fun σ : ℝ => fun z : ℝ => H (σ,z))) := hH
  have hUpper : Continuous (fun σ : ℝ => ∫ z in (0:ℝ)..σ, H (σ,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hParameter continuous_id
  have hLower : Continuous (fun σ : ℝ => ∫ z in (0:ℝ)..t, H (σ,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hParameter continuous_const
  have hInt : ∀ σ a b : ℝ, IntervalIntegrable (fun z => H (σ,z)) volume a b :=
    fun σ a b => (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  let J : ℝ → ℝ := fun σ => ∫ z in t..σ, H (σ,z)
  have hJ : Continuous J := by
    apply (hUpper.sub hLower).congr
    intro σ
    exact intervalIntegral.integral_interval_sub_left (hInt σ 0 σ) (hInt σ 0 t)
  exact intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable t s)
    (hJ.stronglyMeasurableAtFilter volume (𝓝 s)) hJ.continuousAt

end ExtensionPrinciple.Proofs
