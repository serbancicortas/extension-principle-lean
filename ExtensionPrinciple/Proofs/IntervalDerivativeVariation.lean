import ExtensionPrinciple.Proofs.DerivativeTotalVariation
import ExtensionPrinciple.Proofs.IntervalVariationPartitionError
import ExtensionPrinciple.Proofs.IntervalUniformMesh
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic

/-! Integral control by the actual finite total variation of a C¹ interval
trace. Compact derivative bounds establish finiteness before any `toReal`
conversion; uniform meshes and the finite-partition estimate give the integral
bound. Source: latest TeX 1628–1651. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set
open MeasureTheory

/-- A continuous derivative with an actual within-derivative on a compact
interval has finite total variation, and its absolute integral is bounded by
the actual variation. -/
theorem interval_derivative_variation_integral_bound
    {a b : ℝ} {f f' : ℝ → ℝ}
    (hab : a ≤ b)
    (hf' : ContinuousOn f' (Icc a b))
    (hDerivative : ∀ x ∈ Icc a b,
      HasDerivWithinAt f (f' x) (Icc a b) x) :
    eVariationOn f (Icc a b) ≠ ⊤ ∧
      (∫ x in a..b, |f' x|) ≤ (eVariationOn f (Icc a b)).toReal := by
  obtain ⟨M,hMbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  have hMnonneg : 0 ≤ M := by
    have h := hMbound a ⟨le_rfl,hab⟩
    exact (norm_nonneg (f' a)).trans h
  have hDerivativeBound := interval_derivative_total_variation_bound hab hMnonneg
    hDerivative (fun x hx => by
      have h := hMbound x hx
      simpa only [Real.norm_eq_abs] using h)
  let V : ENNReal := eVariationOn f (Icc a b)
  have hVFinite : V ≠ ⊤ := by
    simpa only [V] using hDerivativeBound.2.1
  have hLength : 0 ≤ b-a := sub_nonneg.mpr hab
  have hApprox : ∀ ε : ℝ, 0 < ε →
      (∫ x in a..b, |f' x|) ≤ V.toReal+2*ε*(b-a) := by
    intro ε hε
    obtain ⟨n,hn,t,hFormula,ht0,htn,hAdjacent,hRange,hOscillation⟩ :=
      exists_interval_uniform_mesh hab hε hf'
    have hMonoOn : MonotoneOn t (Iic n) := by
      intro i hi j hj hij
      have hijReal : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
      have hRatio : (i:ℝ)/(n:ℝ) ≤ (j:ℝ)/(n:ℝ) :=
        div_le_div_of_nonneg_right hijReal (by exact_mod_cast hn.le)
      have hProduct := mul_le_mul_of_nonneg_left hRatio hLength
      calc
        t i = a+(b-a)*((i:ℝ)/(n:ℝ)) := by rw [hFormula i]; ring
        _ ≤ a+(b-a)*((j:ℝ)/(n:ℝ)) := by linarith only [hProduct]
        _ = t j := by rw [hFormula j]; ring
    have hVariationPartition :=
      eVariationOn.sum_le_of_monotoneOn_Iic
        (f := f) (s := Icc a b) (n := n) (u := t) hMonoOn hRange
    have hVariationCells :
        (∑ i ∈ Finset.range n,
          ENNReal.ofReal |f (t (i+1))-f (t i)|) ≤ V := by
      simpa only [edist_dist,Real.dist_eq,V] using hVariationPartition
    have hSumRealNonneg :
        0 ≤ ∑ i ∈ Finset.range n, |f (t (i+1))-f (t i)| :=
      Finset.sum_nonneg fun i hi => abs_nonneg _
    have hOfRealSum :
        ENNReal.ofReal (∑ i ∈ Finset.range n, |f (t (i+1))-f (t i)|) =
          ∑ i ∈ Finset.range n,
            ENNReal.ofReal |f (t (i+1))-f (t i)| :=
      ENNReal.ofReal_sum_of_nonneg fun i hi => abs_nonneg _
    have hSumRealBound :
        (∑ i ∈ Finset.range n, |f (t (i+1))-f (t i)|) ≤ V.toReal := by
      have hOfRealBound :
          ENNReal.ofReal (∑ i ∈ Finset.range n,
            |f (t (i+1))-f (t i)|) ≤ V := by
        rw [hOfRealSum]
        exact hVariationCells
      have hRealBound := ENNReal.toReal_mono hVFinite hOfRealBound
      rw [ENNReal.toReal_ofReal hSumRealNonneg] at hRealBound
      exact hRealBound
    have hPartition := interval_variation_partition_error hab hε.le
      ht0 htn (fun i hi => hAdjacent i hi) hRange hf' hDerivative
      (fun i hi x hx => hOscillation i hi x hx)
    calc
      (∫ x in a..b, |f' x|) ≤
          (∑ i ∈ Finset.range n, |f (t (i+1))-f (t i)|)+2*ε*(b-a) := hPartition
      _ ≤ V.toReal+2*ε*(b-a) := by linarith only [hSumRealBound]

  have hIntegralBound :
      (∫ x in a..b, |f' x|) ≤ V.toReal := by
    by_cases habEq : a=b
    · have hIntegralZero : (∫ x in a..b, |f' x|) = 0 := by
        rw [habEq,intervalIntegral.integral_same]
      rw [hIntegralZero]
      exact ENNReal.toReal_nonneg
    · have hLengthPos : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab habEq)
      by_contra hNot
      have hGap : V.toReal < (∫ x in a..b, |f' x|) := lt_of_not_ge hNot
      let ε : ℝ := ((∫ x in a..b, |f' x|)-V.toReal)/(4*(b-a))
      have hε : 0 < ε := by
        dsimp [ε]
        exact div_pos (sub_pos.mpr hGap) (by positivity)
      have hEstimate := hApprox ε hε
      have hPenalty : 2*ε*(b-a) =
          ((∫ x in a..b, |f' x|)-V.toReal)/2 := by
        dsimp [ε]
        field_simp [ne_of_gt hLengthPos]
        <;> ring
      rw [hPenalty] at hEstimate
      nlinarith only [hEstimate,hGap]

  exact ⟨hVFinite,by simpa only [V] using hIntegralBound⟩

end ExtensionPrinciple.Proofs
