import ExtensionPrinciple.Proofs.ClosedIntervalPrimitiveDerivative
import ExtensionPrinciple.Proofs.ThresholdObservationEnergyBudget
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Actual moving-endpoint square estimate used by the source charge bound,
latest TeX1227–1233. The ordinary calculus premises below are supplied by
source-produced axis/boundary regularity and slope bounds in the application. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem moving_endpoint_square_integral_le
    {a b S K : ℝ} {γ Γ R : ℝ → ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b))
    (hΓ : ContinuousOn Γ (Set.Icc a b)) (hR : ContinuousOn R (Set.Icc 0 S))
    (hMap : Set.MapsTo γ (Set.Icc a b) (Set.Icc 0 S))
    (hDerivative : ∀ x ∈ Set.Icc a b, HasDerivWithinAt γ (Γ x) (Set.Icc a b) x)
    (hBounds : ∀ x ∈ Set.Icc a b, 0 ≤ Γ x ∧ Γ x ≤ K) :
    (∫ x in a..b,(R (γ x)*Γ x)^2) ≤ K*(∫ x in 0..S,(R x)^2) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab,le_rfl⟩
  have hS : 0 ≤ S := (hMap ha).1.trans (hMap ha).2
  have hK : 0 ≤ K := (hBounds a ha).1.trans (hBounds a ha).2
  have hMono : MonotoneOn γ (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hγ
      (fun x hx => (hDerivative x (interior_subset hx)).mono interior_subset)
      (fun x hx => (hBounds x (interior_subset hx)).1)
  have hOrder : γ a ≤ γ b := hMono ha hb hab
  let P := fun t => ∫ x in 0..t,(R x)^2
  have hComposition : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (P ∘ γ) ((R (γ x))^2*Γ x) (Set.Icc a b) x := by
    intro x hx
    exact (continuousOn_closed_interval_primitive_hasDerivWithinAt hS (hR.pow 2)
      (hMap hx)).comp x (hDerivative x hx) hMap
  have hPrimitive : ContinuousOn (P ∘ γ) (Set.Icc a b) :=
    fun x hx => (hComposition x hx).continuousWithinAt
  have hIntegrand : ContinuousOn (fun x => (R (γ x))^2*Γ x) (Set.Icc a b) :=
    ((hR.comp hγ hMap).pow 2).mul hΓ
  have hAt : ∀ x ∈ Set.Ioo a b, HasDerivAt (P ∘ γ) ((R (γ x))^2*Γ x) x := by
    intro x hx
    exact (hComposition x ⟨hx.1.le,hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hPrimitive hAt
    (hIntegrand.intervalIntegrable_of_Icc (μ := volume) hab)
  have hBefore : IntervalIntegrable (fun x => (R x)^2) volume 0 (γ a) :=
    ((hR.pow 2).mono (Set.Icc_subset_Icc le_rfl (hMap ha).2)).intervalIntegrable_of_Icc (hMap ha).1
  have hBetween : IntervalIntegrable (fun x => (R x)^2) volume (γ a) (γ b) :=
    ((hR.pow 2).mono (Set.Icc_subset_Icc (hMap ha).1 (hMap hb).2)).intervalIntegrable_of_Icc hOrder
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hBefore hBetween
  have hChange : (∫ x in a..b,(R (γ x))^2*Γ x) = ∫ x in γ a..γ b,(R x)^2 := by
    dsimp [P,Function.comp_def] at hFTC
    linarith only [hFTC,hAdd]
  have hSquareContinuous : ContinuousOn (fun x => (R (γ x)*Γ x)^2) (Set.Icc a b) :=
    ((hR.comp hγ hMap).mul hΓ).pow 2
  have hMajorant : ContinuousOn (fun x => K*((R (γ x))^2*Γ x)) (Set.Icc a b) :=
    continuousOn_const.mul hIntegrand
  have hCompare := intervalIntegral.integral_mono_on hab
    (hSquareContinuous.intervalIntegrable_of_Icc (μ := volume) hab)
    (hMajorant.intervalIntegrable_of_Icc (μ := volume) hab) (by
      intro x hx
      have h := mul_le_mul_of_nonneg_right (hBounds x hx).2 (hBounds x hx).1
      have hScaled := mul_le_mul_of_nonneg_left h (sq_nonneg (R (γ x)))
      nlinarith only [hScaled])
  have hBudget := interval_observation_component_budget hR
    (continuousOn_const (c := (0:ℝ))) (hMap ha).1 hOrder (hMap hb).2
  have hBudget' : (∫ x in γ a..γ b,(R x)^2) ≤ ∫ x in 0..S,(R x)^2 := by
    simpa using hBudget
  calc
    _ ≤ ∫ x in a..b,K*((R (γ x))^2*Γ x) := hCompare
    _ = K*(∫ x in a..b,(R (γ x))^2*Γ x) := intervalIntegral.integral_const_mul _ _
    _ = K*(∫ x in γ a..γ b,(R x)^2) := by rw [hChange]
    _ ≤ K*(∫ x in 0..S,(R x)^2) := mul_le_mul_of_nonneg_left hBudget' hK

end ExtensionPrinciple.Proofs
