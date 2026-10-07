import ExtensionPrinciple.Proofs.SidewaysVolterraBudget
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Recursive iterates of the literal sideways Volterra operator and their
factorial time bound, following the ordered-integrations argument in the
latest TeX 1127–1132. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The literal iterates of the sideways Volterra operator. -/
def sidewaysVolterraIterate (K f : Point → ℝ) : ℕ → Point → ℝ
  | 0 => f
  | n + 1 => fun p =>
      sidewaysVolterraOperator K (sidewaysVolterraIterate K f n) p.1 p.2

/-- Continuity of every literal Volterra iterate on the compact time
triangle follows from continuity of the initial function and kernel. -/
theorem sidewaysVolterraIterate_continuousOn_triangle
    {T : ℝ} {K f : Point → ℝ}
    (hT : 0 ≤ T)
    (hK : ContinuousOn K (sidewaysTimeTriangle T))
    (hf : ContinuousOn f (sidewaysTimeTriangle T)) :
    ∀ n, ContinuousOn (sidewaysVolterraIterate K f n)
      (sidewaysTimeTriangle T) := by
  intro n
  induction n with
  | zero => simpa [sidewaysVolterraIterate] using hf
  | succ n ih =>
      have hNext := sidewaysVolterraOperator_continuousOn_triangle hT hK ih
      simpa [sidewaysVolterraIterate] using hNext

private def sidewaysVolterraIterateCoefficient
    (M A T : ℝ) (n : ℕ) : ℝ :=
  M * (A * T) ^ n / (Nat.factorial n : ℝ)

/-- The nth literal Volterra iterate has the factorial bound obtained by
integrating the previous power envelope once more. -/
theorem sidewaysVolterraIterate_factorial_bound
    {T A M : ℝ} {K f : Point → ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hK : ContinuousOn K (sidewaysTimeTriangle T))
    (hKBound : ∀ p ∈ sidewaysTimeTriangle T, |K p| ≤ A)
    (hf : ContinuousOn f (sidewaysTimeTriangle T))
    (hfBound : ∀ p ∈ sidewaysTimeTriangle T, |f p| ≤ M) :
    ∀ n p, p ∈ sidewaysTimeTriangle T →
      |sidewaysVolterraIterate K f n p| ≤
        M * (A * T) ^ n * p.1 ^ n / (Nat.factorial n : ℝ) := by
  have hContinuous := sidewaysVolterraIterate_continuousOn_triangle hT hK hf
  have hIterateBound : ∀ n p, p ∈ sidewaysTimeTriangle T →
      |sidewaysVolterraIterate K f n p| ≤
        sidewaysVolterraIterateCoefficient M A T n * p.1 ^ n := by
    intro n
    induction n with
    | zero =>
        intro p hp
        simpa [sidewaysVolterraIterate, sidewaysVolterraIterateCoefficient]
          using hfBound p hp
    | succ n ih =>
        intro p hp
        rcases hp with ⟨h0t, hts, hsT⟩
        let G : ℝ → ℝ := fun s =>
          sidewaysVolterraIterateCoefficient M A T n * s ^ n
        have hCoeffNonneg : 0 ≤ sidewaysVolterraIterateCoefficient M A T n :=
          div_nonneg
            (mul_nonneg hM (pow_nonneg (mul_nonneg hA hT) n))
            (Nat.cast_nonneg _)
        have hGContinuous : ContinuousOn G (Set.Icc 0 T) := by
          dsimp [G]
          exact continuousOn_const.mul (continuousOn_id.pow n)
        have hGNonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s := by
          intro s hs
          dsimp [G]
          exact mul_nonneg hCoeffNonneg (pow_nonneg hs.1 n)
        have hPreviousBound :
            ∀ q ∈ sidewaysTimeTriangle T,
              |sidewaysVolterraIterate K f n q| ≤ G q.1 := by
          intro q hq
          simpa [G] using ih q hq
        have hBudget := sidewaysVolterraOperator_weighted_time_budget
          hT hA hK hKBound (hContinuous n) hGContinuous hGNonneg
          hPreviousBound p ⟨h0t, hts, hsT⟩
        have hIntegral : (∫ s in 0..p.1, G s) =
            sidewaysVolterraIterateCoefficient M A T n *
              p.1 ^ (n + 1) / (n + 1 : ℝ) := by
          dsimp [G]
          rw [intervalIntegral.integral_const_mul,
            integral_pow]
          simp; ring
        have hCoefficientStep :
            A * T *
                (sidewaysVolterraIterateCoefficient M A T n *
                  p.1 ^ (n + 1) / (n + 1 : ℝ)) =
              sidewaysVolterraIterateCoefficient M A T (n + 1) *
                p.1 ^ (n + 1) := by
          dsimp [sidewaysVolterraIterateCoefficient]
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          push_cast
          field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos n)),
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.succ_pos n))]; ring
        change |sidewaysVolterraOperator K
          (sidewaysVolterraIterate K f n) p.1 p.2| ≤ _
        rw [hIntegral] at hBudget
        rw [← hCoefficientStep]
        exact hBudget
  intro n p hp
  calc
    |sidewaysVolterraIterate K f n p| ≤
        sidewaysVolterraIterateCoefficient M A T n * p.1 ^ n :=
      hIterateBound n p hp
    _ = M * (A * T) ^ n * p.1 ^ n / (Nat.factorial n : ℝ) := by
      dsimp [sidewaysVolterraIterateCoefficient]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos n))]

end ExtensionPrinciple.Proofs
