import ExtensionPrinciple.Proofs.ContinuousVolterraTriangleSwap
import ExtensionPrinciple.Proofs.SidewaysVolterraOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The incoming integral-limit derivative, latest TeX1307–1312.
Triangular Fubini followed by FTC differentiates no potential. The
future diagonal is handled by a within-derivative on the left closed ray. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory
open scoped Topology

theorem continuous_sidewaysVolterraOperator_hasDerivWithinAt_incoming
    {K f : Point → ℝ} (hK : Continuous K) (hf : Continuous f)
    {s t : ℝ} (hts : t ≤ s) :
    HasDerivWithinAt (fun x => sidewaysVolterraOperator K f s x)
      (-(∫ σ in t..s, K (σ,t)*f (σ,t))) (Set.Iic s) t := by
  let H : Point → ℝ := fun p => K p*f p
  have hH : Continuous H := hK.mul hf
  have hParameter : Continuous (Function.uncurry
      (fun z : ℝ => fun σ : ℝ => H (σ,z))) :=
    hH.comp (continuous_snd.prodMk continuous_fst)
  have hUpper : Continuous (fun z : ℝ => ∫ σ in (0:ℝ)..s, H (σ,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hParameter continuous_const
  have hLower : Continuous (fun z : ℝ => ∫ σ in (0:ℝ)..z, H (σ,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hParameter continuous_id
  have hInt : ∀ z a b : ℝ, IntervalIntegrable (fun σ => H (σ,z)) volume a b :=
    fun z a b => (hH.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  let J : ℝ → ℝ := fun z => ∫ σ in z..s, H (σ,z)
  have hJ : Continuous J := by
    apply (hUpper.sub hLower).congr
    intro z
    exact intervalIntegral.integral_interval_sub_left (hInt z 0 s) (hInt z 0 z)
  have hFTC := intervalIntegral.integral_hasDerivAt_left (hJ.intervalIntegrable t s)
    (hJ.stronglyMeasurableAtFilter volume (𝓝 t)) hJ.continuousAt
  apply hFTC.hasDerivWithinAt.congr_of_mem
  · intro x hx
    exact continuous_volterra_triangle_swap hH hx
  · exact hts

end ExtensionPrinciple.Proofs
