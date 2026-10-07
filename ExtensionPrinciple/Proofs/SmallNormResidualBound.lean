import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! The residual form of the inverse norm estimate used at latest
TeX1337–1340. The actual source operator norm is produced by its proved
weighted-kernel estimate; this generic norm premise is never a root premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem smallNorm_residual_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (hA : ‖A‖ ≤ (1:ℝ)/3) (f : E) :
    ‖f‖ ≤ 2*‖f-A f‖ := by
  have hTriangle : ‖f‖ ≤ ‖f-A f‖+‖A f‖ := by
    calc
      ‖f‖ = ‖(f-A f)+A f‖ := by rw [sub_add_cancel]
      _ ≤ ‖f-A f‖+‖A f‖ := norm_add_le _ _
  have hOperator : ‖A f‖ ≤ ((1:ℝ)/3)*‖f‖ :=
    (A.le_opNorm f).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg f))
  nlinarith only [hTriangle,hOperator,norm_nonneg (f-A f)]

end ExtensionPrinciple.Proofs
