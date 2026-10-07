import ExtensionPrinciple.StatementInterface
import Mathlib.MeasureTheory.Integral.Prod

/-! A generic Fubini identity on a compact Volterra triangle.  This is the
ordinary continuous-integrand calculus used in the incoming W-limit argument
at latest TeX1307–1312; no source-field regularity is assumed here. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Set

/-- Swap the order of integration over the triangle `t ≤ z ≤ σ ≤ s`.
Continuity on the whole plane supplies all compact-region integrability. -/
theorem continuous_volterra_triangle_swap
    {H : Point → ℝ} (hH : Continuous H) {t s : ℝ} (hts : t ≤ s) :
    (∫ σ in t..s, ∫ z in t..σ, H (σ,z)) =
      ∫ z in t..s, ∫ σ in z..s, H (σ,z) := by
  let tri : Set Point :=
    (Prod.snd ⁻¹' Ici t) ∩ ({p | p.2 ≤ p.1} ∩ (Prod.fst ⁻¹' Iic s))
  let F : ℝ → ℝ → ℝ := fun σ z => tri.indicator H (σ,z)
  have hTriClosed : IsClosed tri := by
    dsimp [tri]
    exact (isClosed_Ici.preimage continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_Iic.preimage continuous_fst))
  have hBoxCompact : IsCompact (Icc t s ×ˢ Icc t s) := isCompact_Icc.prod isCompact_Icc
  have hTriSubset : tri ⊆ Icc t s ×ˢ Icc t s := by
    intro p hp
    rcases hp with ⟨htz, hzp, hps⟩
    refine ⟨⟨?_, ?_⟩, ⟨htz, ?_⟩⟩
    · exact htz.trans hzp
    · exact hps
    · exact hzp.trans hps
  have hTriCompact := hBoxCompact.of_isClosed_subset hTriClosed hTriSubset
  have hHOnTri : IntegrableOn H tri (volume.prod volume) :=
    hH.continuousOn.integrableOn_compact hTriCompact
  have hFIntegrable : Integrable F.uncurry (volume.prod volume) := by
    change Integrable (tri.indicator H) (volume.prod volume)
    exact hHOnTri.integrable_indicator hTriClosed.measurableSet
  have hFRect : IntegrableOn F.uncurry (uIoc t s ×ˢ uIoc t s)
      (volume.prod volume) := hFIntegrable.integrableOn
  have hSwap :
      (∫ σ in t..s, ∫ z in t..s, F σ z) =
        ∫ z in t..s, ∫ σ in t..s, F σ z :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap hFRect
  have hInnerSection (σ : ℝ) (hσ : σ ∈ Icc t s) :
      (∫ z in t..σ, H (σ,z)) = ∫ z in t..s, F σ z := by
    have hIocSub : Ioc t σ ⊆ Ioc t s := Ioc_subset_Ioc_right hσ.2
    let G : ℝ → ℝ := fun z => (Ioc t σ).indicator (fun z => H (σ,z)) z
    have hSupport : Function.support G ⊆ Ioc t σ := by
      intro z hz
      change G z ≠ 0 at hz
      by_contra hz'
      apply hz
      simp [G, hz']
    have hSupportOuter : Function.support G ⊆ Ioc t s := hSupport.trans hIocSub
    calc
      (∫ z in t..σ, H (σ,z)) = ∫ z in Ioc t σ, H (σ,z) :=
        intervalIntegral.integral_of_le hσ.1
      _ = ∫ z, G z := by
        rw [← integral_indicator measurableSet_Ioc]
      _ = ∫ z in t..s, G z :=
        (intervalIntegral.integral_eq_integral_of_support_subset hSupportOuter).symm
      _ = ∫ z in t..s, F σ z := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with z
        intro hz
        rw [uIoc_of_le hts] at hz
        by_cases hzs : z ≤ σ
        · have hIoc : z ∈ Ioc t σ := ⟨hz.1, hzs⟩
          have hTri : (σ,z) ∈ tri := by
            change t ≤ z ∧ z ≤ σ ∧ σ ≤ s
            exact ⟨hz.1.le, hzs, hσ.2⟩
          calc
            G z = H (σ,z) := by simp [G, hIoc]
            _ = F σ z := by simp [F, hTri]
        · have hIoc : z ∉ Ioc t σ := by
            simp only [mem_Ioc]
            exact fun h => hzs h.2
          have hTri : (σ,z) ∉ tri := by
            intro h
            have hFacts : t ≤ z ∧ z ≤ σ ∧ σ ≤ s := by
              change t ≤ z ∧ z ≤ σ ∧ σ ≤ s at h
              exact h
            exact hzs hFacts.2.1
          calc
            G z = 0 := by simp [G, hIoc]
            _ = F σ z := by simp [F, hTri]
  have hOuterSection (z : ℝ) (hz : z ∈ Icc t s) :
      (∫ σ in t..s, F σ z) = ∫ σ in z..s, H (σ,z) := by
    have hIocSub : Ioc z s ⊆ Ioc t s := Ioc_subset_Ioc_left hz.1
    let G : ℝ → ℝ := fun σ => (Ioc z s).indicator (fun σ => H (σ,z)) σ
    have hSupport : Function.support G ⊆ Ioc z s := by
      intro σ hσ
      change G σ ≠ 0 at hσ
      by_contra hσ'
      apply hσ
      simp [G, hσ']
    have hSupportOuter : Function.support G ⊆ Ioc t s := hSupport.trans hIocSub
    calc
      (∫ σ in t..s, F σ z) = ∫ σ in t..s, G σ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne z] with σ hσz
        intro hσ
        rw [uIoc_of_le hts] at hσ
        by_cases hzs : z < σ
        · have hG : σ ∈ Ioc z s := ⟨hzs, hσ.2⟩
          have hTri : (σ,z) ∈ tri := by
            change t ≤ z ∧ z ≤ σ ∧ σ ≤ s
            exact ⟨hz.1, hzs.le, hσ.2⟩
          calc
            F σ z = H (σ,z) := by simp [F, hTri]
            _ = G σ := by simp [G, hG]
        · have hσz' : σ < z := lt_of_le_of_ne (le_of_not_gt hzs) hσz
          have hG : σ ∉ Ioc z s := by
            simp only [mem_Ioc]
            exact fun h => hzs h.1
          have hTri : (σ,z) ∉ tri := by
            intro h
            have hFacts : t ≤ z ∧ z ≤ σ ∧ σ ≤ s := by
              change t ≤ z ∧ z ≤ σ ∧ σ ≤ s at h
              exact h
            exact (not_le_of_gt hσz') hFacts.2.1
          calc
            F σ z = 0 := by simp [F, hTri]
            _ = G σ := by simp [G, hG]
      _ = ∫ σ, G σ :=
        intervalIntegral.integral_eq_integral_of_support_subset hSupportOuter
      _ = ∫ σ in Ioc z s, H (σ,z) := by
        change (∫ σ, (Ioc z s).indicator (fun σ => H (σ,z)) σ) = _
        rw [integral_indicator measurableSet_Ioc]
      _ = ∫ σ in z..s, H (σ,z) := by
        rw [intervalIntegral.integral_of_le hz.2]
  calc
    (∫ σ in t..s, ∫ z in t..σ, H (σ,z)) =
        ∫ σ in t..s, ∫ z in t..s, F σ z := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      rw [uIcc_of_le hts] at hσ
      exact hInnerSection σ hσ
    _ = ∫ z in t..s, ∫ σ in t..s, F σ z := hSwap
    _ = ∫ z in t..s, ∫ σ in z..s, H (σ,z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hts] at hz
      exact hOuterSection z hz

end ExtensionPrinciple.Proofs
