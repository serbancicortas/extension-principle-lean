import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! A proved Banach-space resolvent bound for latest TeX1284–1305.
The operator is an ordinary continuous linear map; its norm bound must be
proved for the literal source Volterra operator before this helper is used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem smallNorm_resolvent_exists_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hK : ‖K‖ ≤ (1:ℝ)/3) (g : E) :
    ∃ f : E, f = g+K f ∧ ‖f‖ ≤ 2*‖g‖ ∧
      ∀ f' : E, f' = g+K f' → f' = f := by
  let T : E → E := fun f => g+K f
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
  let f := hContract.fixedPoint T
  have hEquation : f = g+K f := hContract.fixedPoint_isFixedPt.symm
  have hBound : ‖f‖ ≤ ‖g‖+‖K‖*‖f‖ := by
    calc
      ‖f‖ = ‖g+K f‖ := congrArg norm hEquation
      _ ≤ ‖g‖+‖K f‖ := norm_add_le _ _
      _ ≤ ‖g‖+‖K‖*‖f‖ := add_le_add le_rfl (K.le_opNorm f)
  refine ⟨f,hEquation,?_,?_⟩
  · have hProduct := mul_le_mul_of_nonneg_right hK (norm_nonneg f)
    nlinarith only [hBound,hProduct,norm_nonneg g]
  · intro f' hf'
    exact hContract.fixedPoint_unique hf'.symm

end ExtensionPrinciple.Proofs
