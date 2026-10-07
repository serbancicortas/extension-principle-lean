import ExtensionPrinciple.Proofs.BoundaryEnergyIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A local cell estimate for the P17 variation/integral comparison,
latest TeX 1628–1651. If the continuous derivative stays within ε of a
constant on one interval, its absolute integral differs from the endpoint
increment by at most twice ε times the interval length. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set
open MeasureTheory

/-- On a cell where a continuous derivative is ε-close to one constant, the
integral of its absolute value exceeds the absolute endpoint increment by at
most `2 ε` times the cell length. The endpoint increment is obtained from
FTC internally. -/
theorem interval_variation_cell_error
    {a b ε z : ℝ} {f f' : ℝ → ℝ}
    (hab : a ≤ b) (hε : 0 ≤ ε)
    (hf' : ContinuousOn f' (Icc a b))
    (hDerivative : ∀ x ∈ Icc a b,
      HasDerivWithinAt f (f' x) (Icc a b) x)
    (hOscillation : ∀ x ∈ Icc a b, |f' x-z| ≤ ε) :
    (∫ x in a..b, |f' x|) - |f b-f a| ≤ 2*ε*(b-a) := by
  have hFContinuous : ContinuousOn f (Icc a b) := by
    intro x hx
    exact (hDerivative x hx).continuousWithinAt
  have hFIntegrable : IntervalIntegrable f' volume a b :=
    hf'.intervalIntegrable_of_Icc hab
  have hFTC : (∫ x in a..b, f' x) = f b-f a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFContinuous
    · intro x hx
      exact (hDerivative x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    · exact hFIntegrable

  have hLengthNonneg : 0 ≤ b-a := sub_nonneg.mpr hab
  have hAbsIntegrable : IntervalIntegrable (fun x => |f' x|) volume a b :=
    hf'.abs.intervalIntegrable_of_Icc hab
  have hConstIntegrable : IntervalIntegrable (fun _ : ℝ => |z| + ε) volume a b :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => |z| + ε) (Icc a b))
      |>.intervalIntegrable_of_Icc hab
  have hPointwise : ∀ x ∈ Icc a b, |f' x| ≤ |z| + ε := by
    intro x hx
    calc
      |f' x| = |(f' x-z)+z| := by congr 1 <;> ring
      _ ≤ |f' x-z| + |z| := abs_add_le _ _
      _ ≤ ε+|z| := add_le_add (hOscillation x hx) le_rfl
      _ = |z| + ε := add_comm _ _
  have hAbsUpper := intervalIntegral.integral_mono_on hab
    hAbsIntegrable hConstIntegrable hPointwise
  have hAbsUpper' : (∫ x in a..b, |f' x|) ≤ (|z| + ε)*(b-a) := by
    calc
      (∫ x in a..b, |f' x|) ≤ ∫ x in a..b, (|z| + ε) := hAbsUpper
      _ = (|z| + ε)*(b-a) := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring

  have hPerturbIntegrable : IntervalIntegrable (fun x => f' x-z) volume a b :=
    (hf'.sub (continuousOn_const (c := z))).intervalIntegrable_of_Icc hab
  have hPerturbNorm : ‖∫ x in a..b, (f' x-z)‖ ≤ ε*(b-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := ε) (f := fun x => f' x-z) (by
        intro x hx
        have hxIoc : x ∈ Ioc a b := by
          simpa only [uIoc_of_le hab] using hx
        have hx' : x ∈ Icc a b := ⟨hxIoc.1.le,hxIoc.2⟩
        simpa only [Real.norm_eq_abs] using hOscillation x hx')
    simpa only [abs_of_nonneg hLengthNonneg] using h
  have hPerturbAbs : |∫ x in a..b, (f' x-z)| ≤ ε*(b-a) := by
    simpa only [Real.norm_eq_abs] using hPerturbNorm

  have hConstantIntegral : (∫ x in a..b, z) = z*(b-a) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hSplit : (∫ x in a..b, f' x) =
      (∫ x in a..b, (f' x-z)) + z*(b-a) := by
    calc
      (∫ x in a..b, f' x) =
          ∫ x in a..b, ((f' x-z)+z) := by congr 1 <;> funext x <;> ring
      _ = (∫ x in a..b, (f' x-z)) + ∫ x in a..b, z :=
        intervalIntegral.integral_add hPerturbIntegrable
          ((continuousOn_const : ContinuousOn (fun _ : ℝ => z) (Icc a b))
            |>.intervalIntegrable_of_Icc hab)
      _ = _ := by rw [hConstantIntegral]
  have hConstantAsDifference : z*(b-a) =
      (∫ x in a..b, f' x) - (∫ x in a..b, (f' x-z)) := by
    rw [hSplit]
    ring
  have hConstantLower : |z| * (b-a) ≤
      |∫ x in a..b, f' x| + ε*(b-a) := by
    calc
      |z| * (b-a) = |z * (b-a)| := by rw [abs_mul, abs_of_nonneg hLengthNonneg]
      _ = |(∫ x in a..b, f' x) - (∫ x in a..b, (f' x-z))| :=
        congrArg abs hConstantAsDifference
      _ ≤ |∫ x in a..b, f' x| + |∫ x in a..b, (f' x-z)| := by
        calc
          |(∫ x in a..b, f' x) - (∫ x in a..b, (f' x-z))| =
              |(∫ x in a..b, f' x) + -(∫ x in a..b, (f' x-z))| := by
                congr 1 <;> ring
          _ ≤ |∫ x in a..b, f' x| + |-∫ x in a..b, (f' x-z)| := abs_add_le _ _
          _ = _ := by simp
      _ ≤ |∫ x in a..b, f' x| + ε*(b-a) :=
        add_le_add le_rfl hPerturbAbs

  rw [← hFTC]
  calc
    (∫ x in a..b, |f' x|) - |∫ x in a..b, f' x| ≤
        (|z| + ε)*(b-a) - |∫ x in a..b, f' x| :=
      sub_le_sub_right hAbsUpper' _
    _ ≤ 2*ε*(b-a) := by nlinarith only [hConstantLower]

end ExtensionPrinciple.Proofs
