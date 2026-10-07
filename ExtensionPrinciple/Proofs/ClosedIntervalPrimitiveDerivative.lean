import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Endpoint-safe primitive differentiation used in the source boundary
coefficient, latest TeX1214–1233. A concrete clamped continuous extension
is constructed inside the proof; no extension or endpoint derivative is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem continuousOn_closed_interval_primitive_hasDerivWithinAt
    {S s : ℝ} {f : ℝ → ℝ} (hS : 0 ≤ S)
    (hf : ContinuousOn f (Set.Icc 0 S)) (hs : s ∈ Set.Icc 0 S) :
    HasDerivWithinAt (fun t => ∫ x in 0..t,f x) (f s) (Set.Icc 0 S) s := by
  let clamp : ℝ → ℝ := fun x => (Set.projIcc 0 S hS x : ℝ)
  have hClamp : Continuous clamp :=
    continuous_subtype_val.comp continuous_projIcc
  have hMaps : ∀ x, clamp x ∈ Set.Icc 0 S :=
    fun x => (Set.projIcc 0 S hS x).property
  have hEq : ∀ x ∈ Set.Icc 0 S, f (clamp x) = f x := by
    intro x hx
    dsimp [clamp]
    rw [Set.projIcc_of_mem hS hx]
  have hExtended : Continuous (fun x => f (clamp x)) :=
    hf.comp_continuous hClamp hMaps
  have hDerivative : HasDerivWithinAt (fun t => ∫ x in 0..t,f (clamp x))
      (f (clamp s)) (Set.Icc 0 S) s :=
    (hExtended.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt
  rw [hEq s hs] at hDerivative
  have hIntegralEq : ∀ t ∈ Set.Icc 0 S,
      (∫ x in 0..t,f x) = ∫ x in 0..t,f (clamp x) := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Set.Icc 0 S := by
      rw [Set.uIcc_of_le ht.1] at hx
      exact ⟨hx.1,hx.2.trans ht.2⟩
    exact (hEq x hx').symm
  exact hDerivative.congr_of_mem hIntegralEq hs

end ExtensionPrinciple.Proofs
