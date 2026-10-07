import ExtensionPrinciple.Proofs.HardyPrimitiveEndpoint
import ExtensionPrinciple.Proofs.HardyPrimitiveFiniteBound
import ExtensionPrinciple.Proofs.HardyPrimitiveIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.DenselyOrdered

/-! The full finite-interval Hardy inequality for the actual source
primitive, latest TeX lines 1405–1420. The endpoint term and convergence of
the truncated quotient integral are proved from the accepted endpoint and
integrability providers. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem primitive_over_radius_square_hardy
    {B : ℝ} {f : ℝ → ℝ} (hB : 0 < B)
    (hf : ContinuousOn f (Set.Icc 0 B)) :
    let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
    (∫ x in 0..B, (P x / x)^2) ≤ 4 * (∫ x in 0..B, (f x)^2) := by
  let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
  let q : ℝ → ℝ := fun x => (P x/x)^2
  let H : ℝ → ℝ := fun x => ∫ t in 0..x, q t
  let E : ℝ := ∫ x in 0..B, (f x)^2
  let F : Filter ℝ := nhdsWithin 0 (Set.Ioc 0 B)
  have hB0 : 0 ≤ B := hB.le
  have hQIntegrable : IntervalIntegrable q volume 0 B := by
    have h := primitive_over_radius_square_intervalIntegrable hB hf
    change IntervalIntegrable q volume 0 B at h
    exact h
  have hQOn : IntegrableOn q (Set.Ioc 0 B) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB0).1 hQIntegrable
  have hHContinuous : ContinuousOn H (Set.uIcc 0 B) := by
    change ContinuousOn (fun x => ∫ t in 0..x, q t) (Set.uIcc 0 B)
    exact intervalIntegral.continuousOn_primitive_interval'
      hQIntegrable Set.left_mem_uIcc
  have hHZero : H 0 = 0 := by simp [H]
  have hHAt : Tendsto H F (𝓝 0) := by
    have hWithin : ContinuousWithinAt H (Set.uIcc 0 B) 0 :=
      hHContinuous 0 Set.left_mem_uIcc
    have hSubset : Set.Ioc 0 B ⊆ Set.uIcc 0 B := by
      rw [Set.uIcc_of_le hB0]
      exact Set.Ioc_subset_Icc_self
    have hFilter : F ≤ nhdsWithin 0 (Set.uIcc 0 B) :=
      nhdsWithin_mono 0 hSubset
    have hTendsto := hWithin.tendsto.mono_left hFilter
    simpa only [hHZero] using hTendsto
  have hEndpoint : Tendsto (fun x => (P x)^2/x) F (𝓝 0) := by
    have h := primitive_square_over_radius_tendsto_zero hB hf
    change Tendsto (fun x => (P x)^2/x) F (𝓝 0) at h
    exact h
  have hBoundaryTendsto : Tendsto
      (fun x => (2:ℝ)*((P x)^2/x)) F (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hEndpoint)
  have hRhsTendsto : Tendsto
      (fun x => (2:ℝ)*((P x)^2/x) + 4*E) F (𝓝 (4*E)) := by
    simpa only [zero_add] using hBoundaryTendsto.add_const (4*E)
  have hTailEq : (fun x => ∫ t in x..B, q t) =ᶠ[F]
      (fun x => (∫ t in 0..B, q t) - H x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hBefore : IntervalIntegrable q volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
      exact hQOn.mono_set (by
        intro t ht
        exact ⟨ht.1,ht.2.trans hx.2⟩)
    have hAfter : IntervalIntegrable q volume x B := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
      exact hQOn.mono_set (by
        intro t ht
        exact ⟨lt_trans hx.1 ht.1,ht.2⟩)
    have hSplit := intervalIntegral.integral_add_adjacent_intervals hBefore hAfter
    dsimp [H] at hSplit ⊢
    linarith only [hSplit]
  have hTailTendsto : Tendsto (fun x => ∫ t in x..B, q t) F
      (𝓝 (∫ t in 0..B, q t)) := by
    have hConstMinus : Tendsto
        (fun x => (∫ t in 0..B, q t) - H x) F
        (𝓝 ((∫ t in 0..B, q t) - 0)) :=
      tendsto_const_nhds.sub hHAt
    rw [tendsto_congr' hTailEq]
    simpa using hConstMinus
  have hFiniteEventually :
      (fun x => ∫ t in x..B, q t) ≤ᶠ[F]
        (fun x => (2:ℝ)*((P x)^2/x) + 4*E) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h := finite_primitive_over_radius_square_bound hx.1 hx.2 hf
    change (∫ t in x..B, q t) ≤ (2:ℝ)*(P x)^2/x + 4*E at h
    simpa only [mul_div_assoc] using h
  haveI : NeBot F := by
    dsimp [F]
    exact left_nhdsWithin_Ioc_neBot hB
  have hFinal := le_of_tendsto_of_tendsto hTailTendsto hRhsTendsto hFiniteEventually
  change (∫ x in 0..B, q x) ≤ 4*E at hFinal
  exact hFinal

end ExtensionPrinciple.Proofs
