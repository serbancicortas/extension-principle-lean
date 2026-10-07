import ExtensionPrinciple.Proofs.ClosedRegionInnerContinuity
import ExtensionPrinciple.Proofs.SidewaysVolterraOperator

/-! Additivity and scalar homogeneity of the literal double integral on a
closed source region, latest TeX1284–1305. All needed interval integrability
is derived from continuity on the actual integration carrier. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The literal closed-region Volterra integral is additive in its test
function. -/
theorem closedRegion_sidewaysVolterraOperator_add
    {S : Set Point} (hClosed : IsClosed S) {K f g : Point → ℝ}
    (hK : ContinuousOn K S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    {s t : ℝ} (hts : t ≤ s)
    (hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S) :
    sidewaysVolterraOperator K (fun p => f p + g p) s t =
      sidewaysVolterraOperator K f s t + sidewaysVolterraOperator K g s t := by
  let I := Set.Icc t s
  let H : Point → ℝ := fun p => K p * (f p + g p)
  let Hf : Point → ℝ := fun p => K p * f p
  let Hg : Point → ℝ := fun p => K p * g p
  let J : ℝ → ℝ := fun σ => ∫ z in t..σ, H (σ,z)
  let Jf : ℝ → ℝ := fun σ => ∫ z in t..σ, Hf (σ,z)
  let Jg : ℝ → ℝ := fun σ => ∫ z in t..σ, Hg (σ,z)
  have hHf : ContinuousOn Hf S := hK.mul hf
  have hHg : ContinuousOn Hg S := hK.mul hg
  have hJf : ContinuousOn Jf I :=
    closedRegion_inner_integral_continuousOn hClosed hHf hts hPoints
  have hJg : ContinuousOn Jg I :=
    closedRegion_inner_integral_continuousOn hClosed hHg hts hPoints
  have hJfint : IntervalIntegrable Jf volume t s := hJf.intervalIntegrable_of_Icc hts
  have hJgint : IntervalIntegrable Jg volume t s := hJg.intervalIntegrable_of_Icc hts
  have hInnerAdd : ∀ σ ∈ I, J σ = Jf σ + Jg σ := by
    intro σ hσ
    have hCurve : ContinuousOn (fun z : ℝ => (σ,z)) (Set.Icc t σ) :=
      continuousOn_const.prodMk continuousOn_id
    have hMaps : Set.MapsTo (fun z : ℝ => (σ,z)) (Set.Icc t σ) S := by
      intro z hz
      exact hPoints σ hσ z hz
    have hFint : IntervalIntegrable (fun z => Hf (σ,z)) volume t σ := by
      have hCont := hHf.comp hCurve hMaps
      exact hCont.intervalIntegrable_of_Icc hσ.1
    have hGint : IntervalIntegrable (fun z => Hg (σ,z)) volume t σ := by
      have hCont := hHg.comp hCurve hMaps
      exact hCont.intervalIntegrable_of_Icc hσ.1
    change (∫ z in t..σ, H (σ,z)) =
      (∫ z in t..σ, Hf (σ,z)) + (∫ z in t..σ, Hg (σ,z))
    calc
      (∫ z in t..σ, H (σ,z)) =
          ∫ z in t..σ, (Hf (σ,z) + Hg (σ,z)) := by
            apply intervalIntegral.integral_congr
            intro z hz
            simp only [H,Hf,Hg]
            ring
      _ = (∫ z in t..σ, Hf (σ,z)) + (∫ z in t..σ, Hg (σ,z)) :=
        intervalIntegral.integral_add hFint hGint
  calc
    sidewaysVolterraOperator K (fun p => f p + g p) s t =
        ∫ σ in t..s, J σ := by rfl
    _ = ∫ σ in t..s, (Jf σ + Jg σ) := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      rw [Set.uIcc_of_le hts] at hσ
      exact hInnerAdd σ hσ
    _ = (∫ σ in t..s, Jf σ) + (∫ σ in t..s, Jg σ) :=
      intervalIntegral.integral_add hJfint hJgint
    _ = sidewaysVolterraOperator K f s t + sidewaysVolterraOperator K g s t := by rfl

/-- Scalar homogeneity of the literal double integral; the integral
identities are unconditional, so no continuity premises are needed. -/
theorem sidewaysVolterraOperator_const_mul
    {K f : Point → ℝ} (a s t : ℝ) :
    sidewaysVolterraOperator K (fun p => a*f p) s t =
      a * sidewaysVolterraOperator K f s t := by
  unfold sidewaysVolterraOperator
  calc
    (∫ σ in t..s, ∫ z in t..σ, K (σ,z) * (a*f (σ,z))) =
        ∫ σ in t..s, a * (∫ z in t..σ, K (σ,z)*f (σ,z)) := by
          apply intervalIntegral.integral_congr
          intro σ hσ
          calc
            (∫ z in t..σ, K (σ,z) * (a*f (σ,z))) =
                ∫ z in t..σ, a * (K (σ,z)*f (σ,z)) := by
                  apply intervalIntegral.integral_congr
                  intro z hz
                  ring
            _ = a * (∫ z in t..σ, K (σ,z)*f (σ,z)) :=
              intervalIntegral.integral_const_mul _ _
    _ = a * (∫ σ in t..s, ∫ z in t..σ, K (σ,z)*f (σ,z)) :=
      intervalIntegral.integral_const_mul _ _

end ExtensionPrinciple.Proofs
