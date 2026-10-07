import ExtensionPrinciple.Proofs.SidewaysVolterraOperator
import Mathlib.Topology.TietzeExtension

/-! Continuity of the literal Volterra operator on a closed invariant region.
Latest TeX1261–1288: all integration points lie in the same entered region.
Tietze's proved extension theorem is used only to apply parametric integration;
every consumed integrand value is certified to agree on the original region. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem sidewaysVolterraOperator_continuousOn_closed_region
    {S : Set (ℝ × ℝ)} (hClosed : IsClosed S) {K f : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K S) (hf : ContinuousOn f S)
    (hOrder : ∀ p ∈ S, p.2 ≤ p.1)
    (hInvariant : ∀ p ∈ S, ∀ σ ∈ Set.Icc p.2 p.1,
      ∀ z ∈ Set.Icc p.2 σ, (σ,z) ∈ S) :
    ContinuousOn (fun p : ℝ × ℝ => sidewaysVolterraOperator K f p.1 p.2) S := by
  let KC : C(S,ℝ) := ⟨fun p => K p,continuousOn_iff_continuous_restrict.mp hK⟩
  let fC : C(S,ℝ) := ⟨fun p => f p,continuousOn_iff_continuous_restrict.mp hf⟩
  obtain ⟨Ke,hKe⟩ := ContinuousMap.exists_restrict_eq hClosed KC
  obtain ⟨fe,hfe⟩ := ContinuousMap.exists_restrict_eq hClosed fC
  have hKagree : ∀ p ∈ S, Ke p = K p := by
    intro p hp
    exact congrArg (fun g : C(S,ℝ) => g ⟨p,hp⟩) hKe
  have hfagree : ∀ p ∈ S, fe p = f p := by
    intro p hp
    exact congrArg (fun g : C(S,ℝ) => g ⟨p,hp⟩) hfe
  apply (sidewaysVolterraOperator_continuous Ke.continuous fe.continuous).continuousOn.congr
  intro p hp
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [Set.uIcc_of_le (hOrder p hp)] at hσ
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le hσ.1] at hz
  have hPoint := hInvariant p hp σ hσ z hz
  change K (σ,z)*f (σ,z) = Ke (σ,z)*fe (σ,z)
  rw [hKagree (σ,z) hPoint,hfagree (σ,z) hPoint]

end ExtensionPrinciple.Proofs
