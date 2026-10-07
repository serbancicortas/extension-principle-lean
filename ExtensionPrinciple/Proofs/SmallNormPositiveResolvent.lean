import ExtensionPrinciple.Proofs.SmallNormResolvent
import Mathlib.Topology.ContinuousMap.Compact

/-! Positivity of the resolvent, latest TeX1299–1306. This ordinary
functional-analysis helper requires positivity of its operator; the source
operator must discharge it from the literal nonnegative kernel. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter

theorem smallNorm_positive_resolvent_exists_unique
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (K : C(S,ℝ) →L[ℝ] C(S,ℝ)) (hK : ‖K‖ ≤ (1:ℝ)/3)
    (hPositive : ∀ f : C(S,ℝ), (∀ p, 0 ≤ f p) → ∀ p, 0 ≤ K f p)
    (g : C(S,ℝ)) (hg : ∀ p, 0 ≤ g p) :
    ∃ f : C(S,ℝ), f = g+K f ∧ ‖f‖ ≤ 2*‖g‖ ∧
      (∀ p, g p ≤ f p) ∧ ∀ f' : C(S,ℝ), f' = g+K f' → f' = f := by
  let T : C(S,ℝ) → C(S,ℝ) := fun f => g+K f
  have hContract : ContractingWith ‖K‖₊ T := by
    constructor
    · have hSmall : (‖K‖₊ : ℝ) < 1 := by
        change ‖K‖ < 1
        linarith only [hK]
      exact_mod_cast hSmall
    · apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      change dist (g+K x) (g+K y) ≤ (‖K‖₊ : ℝ)*dist x y
      rw [dist_add_left]
      exact K.lipschitzWith.dist_le_mul x y
  obtain ⟨f,hEquation,hNorm,hUnique⟩ := smallNorm_resolvent_exists_unique K hK g
  have hFixed : f = hContract.fixedPoint T :=
    hContract.fixedPoint_unique hEquation.symm
  have hIterate : ∀ n : ℕ, ∀ p : S, 0 ≤ (T^[n] 0) p := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply']
      exact add_nonneg (hg p) (hPositive _ ih p)
  have hNonnegative : ∀ p, 0 ≤ f p := by
    intro p
    have hLimit := (continuous_eval_const p : Continuous (fun h : C(S,ℝ) => h p)).tendsto
      (hContract.fixedPoint T)
    have hConverges := hLimit.comp (hContract.tendsto_iterate_fixedPoint 0)
    rw [← hFixed] at hConverges
    exact ge_of_tendsto' hConverges (fun n => hIterate n p)
  refine ⟨f,hEquation,hNorm,?_,hUnique⟩
  intro p
  have hValue := congrArg (fun h : C(S,ℝ) => h p) hEquation
  change f p = g p + K f p at hValue
  linarith only [hValue,hPositive f hNonnegative p]

end ExtensionPrinciple.Proofs
