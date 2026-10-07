import ExtensionPrinciple.Proofs.HardyPrimitiveInequality
import ExtensionPrinciple.Proofs.HardyPrimitiveIntegrability

/-! Translation of the finite-interval Hardy primitive to an arbitrary
lower endpoint. The primitive and quotient are the literal source
integrals; only the ordinary translation invariance of interval integrals is
used. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem shifted_primitive_hardy_pair
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    let P : ℝ → ℝ := fun t => ∫ u in a..t, f u
    IntervalIntegrable (fun t => (P t / (t-a))^2) volume a b ∧
      (∫ t in a..b, (P t / (t-a))^2) ≤ 4 * (∫ t in a..b, (f t)^2) := by
  let B : ℝ := b-a
  let g : ℝ → ℝ := fun x => f (x+a)
  let P : ℝ → ℝ := fun t => ∫ u in a..t, f u
  let Q : ℝ → ℝ := fun x => ∫ u in 0..x, g u
  let q : ℝ → ℝ := fun t => (P t/(t-a))^2
  let q0 : ℝ → ℝ := fun x => (Q x/x)^2
  have hB : 0 < B := by dsimp [B]; linarith
  have hB0 : 0 ≤ B := hB.le
  have hMap : Set.MapsTo (fun x : ℝ => x+a) (Set.Icc 0 B) (Set.Icc a b) := by
    intro x hx
    rcases hx with ⟨hx0,hxB⟩
    constructor
    · linarith
    · dsimp [B] at hxB ⊢
      linarith
  have hg : ContinuousOn g (Set.Icc 0 B) := by
    dsimp [g]
    exact hf.comp (continuousOn_id.add continuousOn_const) hMap
  have hPrim : ∀ x : ℝ, P (x+a) = Q x := by
    intro x
    dsimp [P,Q,g]
    simpa only [zero_add] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := x) f a).symm
  have hQeq : ∀ x : ℝ, q (x+a) = q0 x := by
    intro x
    dsimp [q,q0]
    rw [hPrim x]
    simp only [add_sub_cancel_right]
  have hInt0 : IntervalIntegrable q0 volume 0 B := by
    have h := primitive_over_radius_square_intervalIntegrable hB hg
    change IntervalIntegrable q0 volume 0 B at h
    exact h
  have hIntShift : IntervalIntegrable (fun x => q (x+a)) volume 0 B := by
    apply hInt0.congr
    intro x hx
    exact (hQeq x).symm
  have hInt : IntervalIntegrable q volume a b := by
    have h := (IntervalIntegrable.comp_add_right_iff
      (f := q) (a := 0) (b := B) (c := a)).mp hIntShift
    simpa only [zero_add, B, sub_add_cancel] using h
  have hHardy0 : (∫ x in 0..B, q0 x) ≤ 4 * (∫ x in 0..B, (g x)^2) := by
    have h := primitive_over_radius_square_hardy hB hg
    change (∫ x in 0..B, q0 x) ≤ 4 * (∫ x in 0..B, (g x)^2) at h
    exact h
  have hQIntegral : (∫ x in 0..B, q0 x) = ∫ t in a..b, q t := by
    calc
      (∫ x in 0..B, q0 x) = ∫ x in 0..B, q (x+a) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact (hQeq x).symm
      _ = ∫ t in a..b, q t := by
        simpa only [zero_add, B, sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (a := 0) (b := B) q a)
  have hFIntegral : (∫ x in 0..B, (g x)^2) = ∫ t in a..b, (f t)^2 := by
    dsimp [g]
    simpa only [zero_add, B, sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := B) (fun t => (f t)^2) a)
  change IntervalIntegrable q volume a b ∧
    (∫ t in a..b, q t) ≤ 4 * (∫ t in a..b, (f t)^2)
  constructor
  · exact hInt
  · rw [← hQIntegral, ← hFIntegral]
    exact hHardy0

theorem shifted_primitive_over_radius_square_intervalIntegrable
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    let P : ℝ → ℝ := fun t => ∫ u in a..t, f u
    IntervalIntegrable (fun t => (P t / (t-a))^2) volume a b := by
  have h := shifted_primitive_hardy_pair hab hf
  change IntervalIntegrable (fun t => ((∫ u in a..t, f u)/(t-a))^2) volume a b ∧ _ at h
  exact h.1

theorem shifted_primitive_over_radius_square_hardy
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    let P : ℝ → ℝ := fun t => ∫ u in a..t, f u
    (∫ t in a..b, (P t / (t-a))^2) ≤ 4 * (∫ t in a..b, (f t)^2) := by
  have h := shifted_primitive_hardy_pair hab hf
  change IntervalIntegrable _ volume a b ∧
    (∫ t in a..b, ((∫ u in a..t, f u)/(t-a))^2) ≤
      4 * (∫ t in a..b, (f t)^2) at h
  exact h.2

end ExtensionPrinciple.Proofs
