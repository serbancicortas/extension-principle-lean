import ExtensionPrinciple.Proofs.RegularizedSqrtDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The ordinary integrated regularized-square-root estimate in latest
TeX 1630–1644. The derivative, nonnegativity, and work inequality are
explicit local inputs for this calculus helper; source consumers must
produce them from the actual equations. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

/-- Integrate the one-sided work inequality for `Q`, regularize at zero,
and pass to the actual square root without assuming `Q` is positive. -/
theorem interval_sqrt_growth
    {a b L : ℝ} {Q dQ A : ℝ → ℝ}
    (hab : a ≤ b) (hL : 0 < L)
    (hQ : ∀ x ∈ Set.Icc a b, 0 ≤ Q x)
    (hDerivative : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt Q (dQ x) (Set.Icc a b) x)
    (hdQ : ContinuousOn dQ (Set.Icc a b))
    (hA : ContinuousOn A (Set.Icc a b))
    (hWork : ∀ x ∈ Set.Icc a b,
      dQ x ≤ Real.sqrt (2*L*Q x) * |A x|) :
    Real.sqrt (Q b) ≤ Real.sqrt (Q a) +
      Real.sqrt (L/2)*(∫ x in a..b, |A x|) := by
  let I : Set ℝ := Set.Icc a b
  have hQContinuous : ContinuousOn Q I := by
    intro x hx
    exact (hDerivative x hx).continuousWithinAt
  have hAAbsContinuous : ContinuousOn (fun x => |A x|) I := hA.abs
  let c : ℝ := Real.sqrt (L/2)
  let F : Filter ℝ := 𝓝[Set.Ioc (0:ℝ) 1] 0
  haveI : NeBot F := by
    dsimp [F]
    exact left_nhdsWithin_Ioc_neBot one_pos
  have hLeftLimit : Tendsto (fun ε : ℝ => Real.sqrt (Q b+ε)) F
      (𝓝 (Real.sqrt (Q b))) := by
    have hAt : ContinuousAt (fun ε : ℝ => Real.sqrt (Q b+ε)) 0 := by
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add continuousAt_id)
    simpa only [add_zero] using hAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRightLimit : Tendsto
      (fun ε : ℝ => Real.sqrt (Q a+ε) + c * (∫ x in a..b, |A x|)) F
      (𝓝 (Real.sqrt (Q a) + c * (∫ x in a..b, |A x|))) := by
    have hAt : ContinuousAt
        (fun ε : ℝ => Real.sqrt (Q a+ε) + c * (∫ x in a..b, |A x|)) 0 := by
      exact (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add continuousAt_id)).add continuousAt_const
    simpa using hAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRegularized : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (Q b+ε) ≤ Real.sqrt (Q a+ε) +
        c * (∫ x in a..b, |A x|) := by
    intro ε hε
    let fε : ℝ → ℝ := fun x => Real.sqrt (Q x+ε)
    let gε : ℝ → ℝ := fun x => dQ x/(2*Real.sqrt (Q x+ε))
    have hQPlusContinuous : ContinuousOn (fun x => Q x+ε) I :=
      hQContinuous.add continuousOn_const
    have hfεContinuous : ContinuousOn fε I := by
      dsimp [fε]
      exact Real.continuous_sqrt.continuousOn.comp hQPlusContinuous
        (fun x hx => Set.mem_univ (Q x+ε))
    have hDenContinuous : ContinuousOn
        (fun x => 2*Real.sqrt (Q x+ε)) I := by
      exact continuousOn_const.mul hfεContinuous
    have hDenPositive : ∀ x ∈ I, 0 < 2*Real.sqrt (Q x+ε) := by
      intro x hx
      have hPositive : 0 < Q x+ε := add_pos_of_nonneg_of_pos (hQ x hx) hε
      positivity
    have hgεContinuous : ContinuousOn gε I := by
      dsimp [gε]
      exact hdQ.div hDenContinuous (fun x hx => ne_of_gt (hDenPositive x hx))
    have hRhsContinuous : ContinuousOn (fun x => c * |A x|) I :=
      continuousOn_const.mul hAAbsContinuous
    have hgεIntegrable : IntervalIntegrable gε volume a b :=
      hgεContinuous.intervalIntegrable_of_Icc hab
    have hRhsIntegrable : IntervalIntegrable (fun x => c * |A x|) volume a b :=
      hRhsContinuous.intervalIntegrable_of_Icc hab
    have hDerivativeAt : ∀ x ∈ Set.Ioo a b, HasDerivAt fε (gε x) x := by
      intro x hx
      have hxI : x ∈ I := ⟨hx.1.le,hx.2.le⟩
      have hLocal := regularized_sqrt_hasDerivWithinAt hL hε (hQ x hxI)
        (hDerivative x hxI) (hWork x hxI)
      have hxNhds : I ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hWithin : HasDerivWithinAt fε (gε x) I x := by
        simpa [fε,gε] using hLocal.1
      exact hWithin.hasDerivAt hxNhds
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hab hfεContinuous hDerivativeAt hgεIntegrable
    have hPointwise : ∀ x ∈ I, gε x ≤ c * |A x| := by
      intro x hx
      have hLocal := regularized_sqrt_hasDerivWithinAt hL hε (hQ x hx)
        (hDerivative x hx) (hWork x hx)
      simpa [gε,c] using hLocal.2
    have hCompare := intervalIntegral.integral_mono_on hab hgεIntegrable
      hRhsIntegrable hPointwise
    have hScaledCompare : (∫ x in a..b, gε x) ≤
        c * (∫ x in a..b, |A x|) := by
      rw [intervalIntegral.integral_const_mul] at hCompare
      exact hCompare
    have hEndpointCompare : fε b-fε a ≤ c * (∫ x in a..b, |A x|) := by
      calc
        fε b-fε a = ∫ x in a..b, gε x := hFTC.symm
        _ ≤ c * (∫ x in a..b, |A x|) := hScaledCompare
    dsimp [fε,c] at hEndpointCompare ⊢
    linarith only [hEndpointCompare]
  have hEventually :
      (fun ε : ℝ => Real.sqrt (Q b+ε)) ≤ᶠ[F]
        (fun ε => Real.sqrt (Q a+ε) + c * (∫ x in a..b, |A x|)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hRegularized ε hε.1
  have hLimit := le_of_tendsto_of_tendsto hLeftLimit hRightLimit hEventually
  simpa only [c] using hLimit

end ExtensionPrinciple.Proofs
