import ExtensionPrinciple.Proofs.SidewaysVolterraOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A weighted budget for the literal sideways Volterra operator, latest
TeX 1127–1132. The geometric source region and its coefficient estimates are
discharged by later source-facing consumers. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A nonnegative time-dependent envelope bounds the literal Volterra
operator by its kernel bound, terminal time, and accumulated envelope. -/
theorem sidewaysVolterraOperator_weighted_time_budget
    {T A : ℝ} {K f : Point → ℝ} {G : ℝ → ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hK : ContinuousOn K (sidewaysTimeTriangle T))
    (hKBound : ∀ p ∈ sidewaysTimeTriangle T, |K p| ≤ A)
    (hf : ContinuousOn f (sidewaysTimeTriangle T))
    (hG : ContinuousOn G (Set.Icc 0 T))
    (hGNonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hfBound : ∀ p ∈ sidewaysTimeTriangle T, |f p| ≤ G p.1) :
    ∀ p ∈ sidewaysTimeTriangle T,
      |sidewaysVolterraOperator K f p.1 p.2| ≤
        A * T * (∫ σ in 0..p.1, G σ) := by
  let Kext : Point → ℝ := sidewaysTimeTriangleExtension T K
  let fext : Point → ℝ := sidewaysTimeTriangleExtension T f
  have hKExt : Continuous Kext :=
    (sidewaysTimeTriangle_extension_properties hT hK).1
  have hfExt : Continuous fext :=
    (sidewaysTimeTriangle_extension_properties hT hf).1
  have hKAgree : ∀ q ∈ sidewaysTimeTriangle T, Kext q = K q :=
    (sidewaysTimeTriangle_extension_properties hT hK).2
  have hfAgree : ∀ q ∈ sidewaysTimeTriangle T, fext q = f q :=
    (sidewaysTimeTriangle_extension_properties hT hf).2
  let H : Point → ℝ := fun q => Kext q * fext q
  have hH : Continuous H := hKExt.mul hfExt
  have hHParam : Continuous
      (Function.uncurry (fun σ : ℝ => fun z : ℝ => H (σ,z))) := by
    exact hH.comp (continuous_fst.prodMk continuous_snd)
  intro p hp
  rcases hp with ⟨h0t, hts, hsT⟩
  let s := p.1
  let t := p.2
  have h0s : 0 ≤ s := h0t.trans hts
  have hInnerContinuous :
      Continuous (fun σ : ℝ => ∫ z in t..σ, H (σ,z)) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := t) hHParam continuous_id
  let J : ℝ → ℝ := fun σ => ∫ z in t..σ, H (σ,z)
  have hInnerEq : ∀ σ ∈ Set.Icc t s,
      (∫ z in t..σ, K (σ,z) * f (σ,z)) = J σ := by
    intro σ hσ
    dsimp [J]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hσ.1] at hz
    have hPoint : (σ,z) ∈ sidewaysTimeTriangle T :=
      ⟨h0t.trans hz.1, hz.2, hσ.2.trans hsT⟩
    change K (σ,z) * f (σ,z) = Kext (σ,z) * fext (σ,z)
    rw [← hKAgree (σ,z) hPoint, ← hfAgree (σ,z) hPoint]
  have hOperatorEq : sidewaysVolterraOperator K f s t =
      ∫ σ in t..s, J σ := by
    unfold sidewaysVolterraOperator
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le hts] at hσ
    exact hInnerEq σ hσ
  have hInnerBound : ∀ σ ∈ Set.Icc t s, |J σ| ≤ A * T * G σ := by
    intro σ hσ
    have hGσ : 0 ≤ G σ :=
      hGNonneg σ ⟨h0t.trans hσ.1, hσ.2.trans hsT⟩
    have hProductNorm : ∀ z ∈ Set.uIoc t σ,
        ‖H (σ,z)‖ ≤ A * G σ := by
      intro z hz
      rw [Set.uIoc_of_le hσ.1] at hz
      have hPoint : (σ,z) ∈ sidewaysTimeTriangle T :=
        ⟨h0t.trans hz.1.le, hz.2, hσ.2.trans hsT⟩
      have hKAbs : |Kext (σ,z)| ≤ A := by
        rw [hKAgree (σ,z) hPoint]
        exact hKBound (σ,z) hPoint
      have hfAbs : |fext (σ,z)| ≤ G σ := by
        rw [hfAgree (σ,z) hPoint]
        exact hfBound (σ,z) hPoint
      have hAbsProduct :
          |Kext (σ,z) * fext (σ,z)| ≤ A * G σ := by
        rw [abs_mul]
        calc
          |Kext (σ,z)| * |fext (σ,z)| ≤ A * |fext (σ,z)| :=
            mul_le_mul_of_nonneg_right hKAbs (abs_nonneg _)
          _ ≤ A * G σ := mul_le_mul_of_nonneg_left hfAbs hA
      simpa only [Real.norm_eq_abs, H] using hAbsProduct
    have hInnerNorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun z => H (σ,z)) (C := A * G σ) hProductNorm
    have hInnerAbs : |J σ| ≤ (A * G σ) * (σ - t) := by
      dsimp [J]
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hσ.1)] using hInnerNorm
    have hDistance : σ - t ≤ T := by linarith [hσ.2, hsT, h0t]
    calc
      |J σ| ≤ (A * G σ) * (σ - t) := hInnerAbs
      _ ≤ (A * G σ) * T :=
        mul_le_mul_of_nonneg_left hDistance (mul_nonneg hA hGσ)
      _ = A * T * G σ := by ring
  have hGOnTS : ContinuousOn G (Set.Icc t s) := hG.mono (by
    intro x hx
    exact ⟨h0t.trans hx.1, hx.2.trans hsT⟩)
  have hAbsJIntegrable : IntervalIntegrable (fun σ => |J σ|)
      volume t s := hInnerContinuous.abs.intervalIntegrable t s
  have hMajorIntegrable : IntervalIntegrable (fun σ => A * T * G σ)
      volume t s := (continuousOn_const.mul hGOnTS).intervalIntegrable_of_Icc hts
  have hOuterCompare := intervalIntegral.integral_mono_on hts
    hAbsJIntegrable hMajorIntegrable hInnerBound
  have hOuterNorm :
      |∫ σ in t..s, J σ| ≤ ∫ σ in t..s, |J σ| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm hts (f := J)
  have hGOnZeroT : ContinuousOn G (Set.Icc 0 s) := hG.mono (by
    intro x hx
    exact ⟨hx.1, hx.2.trans hsT⟩)
  have hGOnZeroTIntegrable : IntervalIntegrable G volume 0 s :=
    hGOnZeroT.intervalIntegrable_of_Icc h0s
  have hGOnZeroTNonneg : 0 ≤ ∫ x in 0..t, G x :=
    intervalIntegral.integral_nonneg h0t (fun x hx =>
      hGNonneg x ⟨hx.1, hx.2.trans (hts.trans hsT)⟩)
  have hGOnZeroTPartial :
      ∫ x in t..s, G x ≤ ∫ x in 0..s, G x := by
    have hGOnZeroTLeT : ContinuousOn G (Set.Icc 0 t) := hG.mono (by
      intro x hx
      exact ⟨hx.1, hx.2.trans (hts.trans hsT)⟩)
    have hGOnZeroTLeTIntegrable : IntervalIntegrable G volume 0 t :=
      hGOnZeroTLeT.intervalIntegrable_of_Icc h0t
    have hGOnTSIntegrable : IntervalIntegrable G volume t s :=
      hGOnTS.intervalIntegrable_of_Icc hts
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      hGOnZeroTLeTIntegrable hGOnTSIntegrable
    linarith only [hAdd, hGOnZeroTNonneg]
  calc
    |sidewaysVolterraOperator K f s t| =
        |∫ σ in t..s, J σ| := by rw [hOperatorEq]
    _ ≤ ∫ σ in t..s, |J σ| := hOuterNorm
    _ ≤ ∫ σ in t..s, A * T * G σ := hOuterCompare
    _ = A * T * (∫ σ in t..s, G σ) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ A * T * (∫ σ in 0..s, G σ) :=
      mul_le_mul_of_nonneg_left hGOnZeroTPartial (mul_nonneg hA hT)

end ExtensionPrinciple.Proofs
