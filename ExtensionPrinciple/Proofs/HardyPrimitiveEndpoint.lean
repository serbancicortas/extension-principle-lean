import ExtensionPrinciple.Proofs.SubintervalSquareObservation
import ExtensionPrinciple.Proofs.ClosedIntervalPrimitiveDerivative

/-! The primitive boundary term vanishes at the left endpoint, latest TeX
lines 1416–1420. This proves only the endpoint limit, using the actual
continuous source integrand and its partial square observation. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem primitive_square_over_radius_tendsto_zero
    {B : ℝ} {f : ℝ → ℝ} (hB : 0 < B)
    (hf : ContinuousOn f (Set.Icc 0 B)) :
    let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
    Tendsto (fun x => (P x)^2/x)
      (nhdsWithin 0 (Set.Ioc 0 B)) (𝓝 0) := by
  let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
  let E : ℝ → ℝ := fun x => ∫ t in 0..x, (f t)^2
  have hB0 : 0 ≤ B := hB.le
  have hSquareContinuous : ContinuousOn (fun t => (f t)^2) (Set.Icc 0 B) :=
    hf.pow 2
  have hEnergyDerivative := continuousOn_closed_interval_primitive_hasDerivWithinAt
    hB0 hSquareContinuous ⟨le_rfl,hB0⟩
  change HasDerivWithinAt E ((f 0)^2) (Set.Icc 0 B) 0 at hEnergyDerivative
  have hEnergyContinuous : ContinuousWithinAt E (Set.Icc 0 B) 0 :=
    hEnergyDerivative.continuousWithinAt
  have hEnergyZero : E 0 = 0 := by simp [E]
  have hEnergyTendsto : Tendsto E (nhdsWithin 0 (Set.Ioc 0 B)) (𝓝 0) := by
    have hSubset : Set.Ioc 0 B ⊆ Set.Icc 0 B := by
        intro x hx
        exact ⟨hx.1.le,hx.2⟩
    have hFilter : nhdsWithin 0 (Set.Ioc 0 B) ≤ nhdsWithin 0 (Set.Icc 0 B) :=
      nhdsWithin_mono 0 hSubset
    have hAtEnergy : Tendsto E (nhdsWithin 0 (Set.Ioc 0 B)) (𝓝 (E 0)) :=
      hEnergyContinuous.tendsto.mono_left hFilter
    simpa only [hEnergyZero] using hAtEnergy
  have hNonneg : ∀ᶠ x in nhdsWithin 0 (Set.Ioc 0 B),
      0 ≤ (P x)^2/x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_nonneg (sq_nonneg (P x)) hx.1.le
  have hUpper : ∀ᶠ x in nhdsWithin 0 (Set.Ioc 0 B),
      (P x)^2/x ≤ E x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hfX : ContinuousOn f (Set.Icc 0 x) :=
      hf.mono (Set.Icc_subset_Icc le_rfl hx.2)
    have hCS := subinterval_integral_sq_le_full_square
      (S := x) (a := 0) (b := x) (f := f) le_rfl hx.1.le le_rfl hfX
    have hPrimitiveBound : (P x)^2 ≤ x*E x := by
      simpa [P,E] using hCS
    apply (div_le_iff₀ hx.1).2
    simpa [mul_comm] using hPrimitiveBound
  change Tendsto (fun x => (P x)^2/x)
    (nhdsWithin 0 (Set.Ioc 0 B)) (𝓝 0)
  exact squeeze_zero' hNonneg hUpper hEnergyTendsto

end ExtensionPrinciple.Proofs
