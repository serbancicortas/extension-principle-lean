import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! A concrete uniform mesh supplies the local oscillation hypothesis used by
latest TeX 1628–1651. Compactness gives uniform continuity; the degenerate
interval is included in the same construction. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set

/-- A continuous function on a closed interval has an equal uniform mesh on
which its oscillation from each left endpoint is at most `ε`. -/
theorem exists_interval_uniform_mesh
    {a b ε : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hε : 0 < ε)
    (hg : ContinuousOn g (Icc a b)) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : ℕ → ℝ,
      (∀ i, t i = a+(b-a)*(i:ℝ)/(n:ℝ)) ∧
      t 0 = a ∧ t n = b ∧
      (∀ i, i < n → t i ≤ t (i+1)) ∧
      (∀ i, i ≤ n → t i ∈ Icc a b) ∧
      (∀ i, i < n → ∀ x ∈ Icc (t i) (t (i+1)),
        |g x-g (t i)| ≤ ε) := by
  have hLength : 0 ≤ b-a := sub_nonneg.mpr hab
  have hUniform : UniformContinuousOn g (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ,hδ,hModulus⟩ := (Metric.uniformContinuousOn_iff.mp hUniform) ε hε
  obtain ⟨n,hNat⟩ := exists_nat_gt ((b-a)/δ)
  have hnReal : 0 < (n:ℝ) := by
    have hNonneg : 0 ≤ (b-a)/δ := div_nonneg hLength hδ.le
    exact lt_of_le_of_lt hNonneg hNat
  have hn : 0 < n := by exact_mod_cast hnReal
  have hLengthNat : b-a < (n:ℝ)*δ :=
    (div_lt_iff₀ hδ).mp hNat
  have hMesh : (b-a)/(n:ℝ) < δ := by
    apply (div_lt_iff₀ hnReal).2
    nlinarith only [hLengthNat]

  let t : ℕ → ℝ := fun i => a+(b-a)*(i:ℝ)/(n:ℝ)
  have hFormula : ∀ i, t i = a+(b-a)*(i:ℝ)/(n:ℝ) := by
    intro i
    rfl
  have ht0 : t 0 = a := by simp [t]
  have htn : t n = b := by
    dsimp [t]
    field_simp [ne_of_gt hnReal]
    <;> ring
  have hStep : ∀ i, t (i+1)-t i = (b-a)/(n:ℝ) := by
    intro i
    dsimp [t]
    push_cast
    ring
  have hMono : ∀ i, i < n → t i ≤ t (i+1) := by
    intro i hi
    rw [← sub_nonneg, hStep]
    exact div_nonneg hLength hnReal.le
  have hRange : ∀ i, i ≤ n → t i ∈ Icc a b := by
    intro i hi
    have hiCast : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
    have hiNonneg : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
    have hFracNonneg : 0 ≤ (i:ℝ)/(n:ℝ) := div_nonneg hiNonneg hnReal.le
    have hFracLe : (i:ℝ)/(n:ℝ) ≤ 1 := (div_le_one hnReal).2 hiCast
    have hTform : t i = a+(b-a)*((i:ℝ)/(n:ℝ)) := by
      dsimp [t]
      ring
    constructor
    · rw [hTform]
      have hProduct : 0 ≤ (b-a)*((i:ℝ)/(n:ℝ)) :=
        mul_nonneg hLength hFracNonneg
      linarith only [hProduct]
    · rw [hTform]
      have hProduct : (b-a)*((i:ℝ)/(n:ℝ)) ≤ b-a := by
        calc
          (b-a)*((i:ℝ)/(n:ℝ)) ≤ (b-a)*1 :=
            mul_le_mul_of_nonneg_left hFracLe hLength
          _ = b-a := by ring
      linarith only [hProduct]

  have hCellRange : ∀ i, i < n → Icc (t i) (t (i+1)) ⊆ Icc a b := by
    intro i hi x hx
    have hiRange := hRange i (Nat.le_of_lt hi)
    have hiSuccRange := hRange (i+1) (Nat.succ_le_of_lt hi)
    exact ⟨hiRange.1.trans hx.1,hx.2.trans hiSuccRange.2⟩
  have hOscillation : ∀ i, i < n → ∀ x ∈ Icc (t i) (t (i+1)),
      |g x-g (t i)| ≤ ε := by
    intro i hi x hx
    have hDistance : dist x (t i) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      calc
        x-t i ≤ t (i+1)-t i := sub_le_sub_right hx.2 _
        _ = (b-a)/(n:ℝ) := hStep i
        _ < δ := hMesh
    have hMod := hModulus x (hCellRange i hi hx)
      (t i) (hRange i (Nat.le_of_lt hi)) hDistance
    have hAbs : |g x-g (t i)| < ε := by
      simpa only [Real.dist_eq] using hMod
    exact le_of_lt hAbs

  exact ⟨n,hn,t,hFormula,ht0,htn,hMono,hRange,hOscillation⟩

end ExtensionPrinciple.Proofs
