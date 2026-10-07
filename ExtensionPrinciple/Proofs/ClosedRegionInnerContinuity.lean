import ExtensionPrinciple.Proofs.ClosedRegionVolterraContinuity

/-! Continuity of the single primitive used in latest TeX1278–1288.
The proved extension agrees at every certified integration point; no value
of the original integrand outside the closed source region is consumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem closedRegion_inner_integral_continuousOn
    {S : Set Point} (hClosed : IsClosed S) {H : Point → ℝ}
    (hH : ContinuousOn H S) {s t : ℝ} (hts : t ≤ s)
    (hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S) :
    ContinuousOn (fun σ => ∫ z in t..σ, H (σ,z)) (Set.Icc t s) := by
  let HC : C(S,ℝ) := ⟨fun p => H p,continuousOn_iff_continuous_restrict.mp hH⟩
  obtain ⟨He,hHe⟩ := ContinuousMap.exists_restrict_eq hClosed HC
  have hAgree : ∀ p ∈ S, He p = H p := by
    intro p hp
    exact congrArg (fun g : C(S,ℝ) => g ⟨p,hp⟩) hHe
  have hParameter : Continuous (Function.uncurry
      (fun σ : ℝ => fun z : ℝ => He (σ,z))) := He.continuous
  have hUpper : Continuous (fun σ : ℝ => ∫ z in (0:ℝ)..σ, He (σ,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hParameter continuous_id
  have hLower : Continuous (fun σ : ℝ => ∫ z in (0:ℝ)..t, He (σ,z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hParameter continuous_const
  have hInt : ∀ σ a b : ℝ, IntervalIntegrable (fun z => He (σ,z)) volume a b :=
    fun σ a b => (He.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hInner : Continuous (fun σ : ℝ => ∫ z in t..σ, He (σ,z)) := by
    apply (hUpper.sub hLower).congr
    intro σ
    exact intervalIntegral.integral_interval_sub_left (hInt σ 0 σ) (hInt σ 0 t)
  apply hInner.continuousOn.congr
  intro σ hσ
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le hσ.1] at hz
  change H (σ,z) = He (σ,z)
  exact (hAgree (σ,z) (hPoints σ hσ z hz)).symm

end ExtensionPrinciple.Proofs
