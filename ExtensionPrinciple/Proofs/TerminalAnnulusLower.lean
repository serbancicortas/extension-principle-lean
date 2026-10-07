import ExtensionPrinciple.Proofs.TerminalDensityLower
import ExtensionPrinciple.Proofs.TerminalConeReciprocalRadius
import ExtensionPrinciple.Proofs.TerminalAnnulusAlgebra

/-! Source-facing annular energy lower bound, latest TeX1728–1741.
The radius doubling condition is local geometry to be discharged by P03
when choosing a shrinking interval; it is not a root theorem premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_terminal_annular_integral_lower
    {ui a b : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F)
    (hui : ui ≤ a) (hab : a ≤ b) (hb0 : b < 0)
    (hDouble : 2*F.r b 0 ≤ F.r a 0) :
    F.m b 0/F.r b 0 ≤ ∫ x in a..b, blueshiftDensity F x 0 := by
  have hSource := hOriginal.2.1
  have hp : ∀ x ∈ Set.Icc a b, (x,0) ∈ (originalTriangle ui).offAxis := by
    intro x hx
    exact (originalTriangle_offAxis_mem_iff ui (x,0)).mpr
      ⟨hui.trans hx.1,hx.2.trans_lt hb0,le_rfl⟩
  have hRpos := fun x hx => hSource.2.1.2.2.2.2 (x,0) (hp x hx)
  have hrb := hRpos b ⟨hab,le_rfl⟩
  have hqb := (hSource.2.2.1 (b,0) (hp b ⟨hab,le_rfl⟩).1).2.2.1
  rw [mu_eq_mass_ratio_on hSource (hp b ⟨hab,le_rfl⟩).1] at hqb
  have hNum := (le_div_iff₀ hrb).mp hqb
  have hM : 0 ≤ F.m b 0 := by nlinarith
  have hRcont := source_radius_continuousOn_uSegment hSource hui hb0 hb0.le le_rfl
  have hWcont := (source_nu_continuousOn_uSegment hSource hui hb0 hb0.le le_rfl).neg
  have hDcont : ContinuousOn (fun x => blueshiftDensity F x 0) (Set.Icc a b) :=
    (source_blueshiftDensity_continuousOn_offAxis hSource).comp
      (continuousOn_id.prodMk continuousOn_const) hp
  apply interval_annular_density_lower_bound hab hM hRpos hDouble hRcont hWcont hDcont
    (source_terminal_reciprocal_radius_integral hOriginal hui hab hb0)
  intro x hx
  exact source_terminal_density_mass_lower hOriginal ⟨hui.trans hab,hb0⟩
    ⟨hui.trans hx.1,hx.2⟩

end ExtensionPrinciple.Proofs
