import ExtensionPrinciple.Proofs.CollarWeightedCauchySchwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The small-initial-trace Cauchy–Schwarz estimate from latest TeX1086–1103.
This is a generic interval-calculus helper; the source consumer derives its
continuity, primitive, and initial-trace premises internally. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem interval_small_initial_trace_square_bound
    {T L η : ℝ} {P R G : ℝ → ℝ}
    (hT : 0 ≤ T) (hL : 0 < L) (hη : 0 ≤ η)
    (hP : ContinuousOn P (Set.Icc 0 T))
    (hR : ContinuousOn R (Set.Icc 0 T))
    (hG : ContinuousOn G (Set.Icc 0 T))
    (hInitial : |P 0| ≤ η * L)
    (hPrimitive : ∀ s ∈ Set.Icc 0 T,
      P s - P 0 = ∫ x in 0..s, G x) :
    (∫ s in 0..T, (R s - P s / L) ^ 2) ≤
      2 * (∫ s in 0..T, (R s) ^ 2) + 4 * T * η ^ 2 +
        4 * T ^ 2 / L ^ 2 * (∫ s in 0..T, (G s) ^ 2) := by
  let J := Set.Icc 0 T
  let GE := ∫ s in 0..T, (G s) ^ 2
  let Q := fun s => R s - P s / L
  let B := fun s => 2 * (R s) ^ 2 + (4 * η ^ 2 + 4 * T / L ^ 2 * GE)
  have hEtaL : 0 ≤ η * L := mul_nonneg hη hL.le
  have hInitialSq : (P 0) ^ 2 ≤ (η * L) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg (P 0)) hEtaL).2 hInitial
    simpa only [sq_abs] using h
  have hGE : 0 ≤ GE := by
    dsimp [GE]
    exact intervalIntegral.integral_nonneg hT (fun s hs => sq_nonneg (G s))
  have hGFull : ContinuousOn (fun s => (G s) ^ 2) J := hG.pow 2
  have hGFullInt : IntervalIntegrable (fun s => (G s) ^ 2) volume 0 T :=
    hGFull.intervalIntegrable_of_Icc hT
  have hIntegralSquare : ∀ s ∈ J,
      (∫ x in 0..s, G x) ^ 2 ≤ T * GE := by
    intro s hs
    have hGPart : ContinuousOn G (Set.Icc 0 s) :=
      hG.mono (Set.Icc_subset_Icc le_rfl hs.2)
    have hCS := collar_weighted_integral_mul_sq_le
      (a := 0) (b := s) (w := fun _ : ℝ => (1 : ℝ))
      (f := G) (g := fun _ : ℝ => (1 : ℝ)) hs.1
      continuousOn_const hGPart continuousOn_const
      (by intro x hx; norm_num)
    have hCS' : (∫ x in 0..s, G x) ^ 2 ≤
        (∫ x in 0..s, (G x) ^ 2) * s := by
      simpa using hCS
    have hPartInt : IntervalIntegrable (fun x => (G x) ^ 2) volume 0 s :=
      (hGPart.pow 2).intervalIntegrable_of_Icc hs.1
    have hPartBound : (∫ x in 0..s, (G x) ^ 2) ≤ GE := by
      have hTailInt : IntervalIntegrable (fun x => (G x) ^ 2) volume s T :=
        (hGFull.mono (Set.Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
      have hAdd := intervalIntegral.integral_add_adjacent_intervals hPartInt hTailInt
      have hTailNonneg : 0 ≤ ∫ x in s..T, (G x) ^ 2 :=
        intervalIntegral.integral_nonneg hs.2 (fun x hx => sq_nonneg (G x))
      dsimp [GE]
      linarith only [hAdd, hTailNonneg]
    calc
      (∫ x in 0..s, G x) ^ 2 ≤ (∫ x in 0..s, (G x) ^ 2) * s := hCS'
      _ ≤ GE * T := mul_le_mul hPartBound hs.2 hs.1 hGE
      _ = T * GE := by ring
  have hPBound : ∀ s ∈ J, (P s) ^ 2 ≤
      2 * (η * L) ^ 2 + 2 * T * GE := by
    intro s hs
    have hSum : P s = P 0 + ∫ x in 0..s, G x := by
      linarith [hPrimitive s hs]
    rw [hSum]
    nlinarith only [hInitialSq, hIntegralSquare s hs, hSum,
      sq_nonneg (P 0 - ∫ x in 0..s, G x)]
  have hPDiv : ∀ s ∈ J, (P s / L) ^ 2 ≤
      2 * η ^ 2 + 2 * T / L ^ 2 * GE := by
    intro s hs
    have hDiv := div_le_div_of_nonneg_right (hPBound s hs) (sq_nonneg L)
    calc
      (P s / L) ^ 2 = (P s) ^ 2 / L ^ 2 := by rw [div_pow]
      _ ≤ (2 * (η * L) ^ 2 + 2 * T * GE) / L ^ 2 := hDiv
      _ = 2 * η ^ 2 + 2 * T / L ^ 2 * GE := by
        field_simp [ne_of_gt hL]
  have hPointwise : ∀ s ∈ J, (Q s) ^ 2 ≤ B s := by
    intro s hs
    have hSplit : (R s - P s / L) ^ 2 ≤
        2 * (R s) ^ 2 + 2 * (P s / L) ^ 2 := by
      nlinarith only [sq_nonneg (R s + P s / L)]
    dsimp [Q, B]
    calc
      (R s - P s / L) ^ 2 ≤ 2 * (R s) ^ 2 + 2 * (P s / L) ^ 2 := hSplit
      _ ≤ 2 * (R s) ^ 2 + (4 * η ^ 2 + 4 * T / L ^ 2 * GE) := by
        calc
          _ ≤ 2 * (R s) ^ 2 + 2 * (2 * η ^ 2 + 2 * T / L ^ 2 * GE) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (hPDiv s hs)
                (by norm_num : 0 ≤ (2 : ℝ)))
          _ = 2 * (R s) ^ 2 + (4 * η ^ 2 + 4 * T / L ^ 2 * GE) := by ring
  have hQCont : ContinuousOn Q J := hR.sub (hP.div_const L)
  have hBCont : ContinuousOn B J := by
    dsimp [B]
    fun_prop
  have hQInt : IntervalIntegrable (fun s => (Q s) ^ 2) volume 0 T :=
    (hQCont.pow 2).intervalIntegrable_of_Icc hT
  have hBInt : IntervalIntegrable B volume 0 T :=
    hBCont.intervalIntegrable_of_Icc hT
  have hIntegralBound :
      (∫ s in 0..T, (Q s) ^ 2) ≤ ∫ s in 0..T, B s := by
    exact intervalIntegral.integral_mono_on hT hQInt hBInt hPointwise
  let C₀ := 4 * η ^ 2 + 4 * T / L ^ 2 * GE
  have hRInt : IntervalIntegrable (fun s => (R s) ^ 2) volume 0 T :=
    (hR.pow 2).intervalIntegrable_of_Icc hT
  have hC₀Int : IntervalIntegrable (fun _ : ℝ => C₀) volume 0 T :=
    continuousOn_const.intervalIntegrable_of_Icc hT
  have hIntegralB : (∫ s in 0..T, B s) =
      2 * (∫ s in 0..T, (R s) ^ 2) + C₀ * T := by
    change (∫ s in 0..T, 2 * (R s) ^ 2 + C₀) = _
    rw [intervalIntegral.integral_add (hRInt.const_mul 2) hC₀Int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  change (∫ s in 0..T, (Q s) ^ 2) ≤ _
  rw [hIntegralB] at hIntegralBound
  simpa only [GE, C₀] using hIntegralBound.trans_eq (by ring)

end ExtensionPrinciple.Proofs
