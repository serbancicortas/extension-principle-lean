import ExtensionPrinciple.Proofs.TerminalConeMonotonicity
import ExtensionPrinciple.Proofs.BlueshiftIntegrals
import Mathlib.Tactic

/-! The mass-monotonicity form of the annular density lower bound,
latest TeX1728–1741. All signs and inequalities are produced from the
original solution rather than supplied as a new frozen premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

private theorem mass_density_algebra {r m M w q : ℝ}
    (hr : 0 < r) (hw : 0 ≤ w) (hM : 0 ≤ M) (hMm : M ≤ m)
    (hq : 0 ≤ q) (hqOne : q < 1) (hRatio : q = 2*m/r) :
    2*M*(w/r^2) ≤ q*w/((1-q)*r) := by
  have hDen : 0 < (1-q)*r := mul_pos (sub_pos.mpr hqOne) hr
  apply (le_div_iff₀ hDen).2
  have hMw : 0 ≤ 2*M*w/r := by positivity
  have hQw : 2*M*w/r ≤ q*w := by
    rw [hRatio]
    have hCmp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMm (by norm_num : (0:ℝ)≤2)) hw
    simpa only [div_mul_eq_mul_div] using (div_le_div_of_nonneg_right hCmp hr.le)
  have hSmall : (2*M*w/r)*(1-q) ≤ 2*M*w/r :=
    mul_le_of_le_one_right hMw (by linarith)
  have hEq : 2*M*(w/r^2)*((1-q)*r) = (2*M*w/r)*(1-q) := by
    field_simp [ne_of_gt hr]
  rw [hEq]
  exact hSmall.trans hQw

theorem source_terminal_density_mass_lower {ui b x : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F)
    (hb : b ∈ Set.Ico ui 0) (hx : x ∈ Set.Icc ui b) :
    2*F.m b 0*((-F.nu x 0)/(F.r x 0)^2) ≤ blueshiftDensity F x 0 := by
  have hSource := hOriginal.2.1
  have hx0 : x < 0 := hx.2.trans_lt hb.2
  have hp : (x,0) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (x,0)).mpr ⟨hx.1,hx0,le_rfl⟩
  have hpb : (b,0) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (b,0)).mpr ⟨hb.1,hb.2,le_rfl⟩
  have hr := hSource.2.1.2.2.2.2 (x,0) hp
  obtain ⟨_,hNu,hq,hqOne⟩ := hSource.2.2.1 (x,0) hp.1
  obtain ⟨_,_,hqb,_⟩ := hSource.2.2.1 (b,0) hpb.1
  have hRatio := mu_eq_mass_ratio_on hSource hp.1
  have hRatioB := mu_eq_mass_ratio_on hSource hpb.1
  have hrb := hSource.2.1.2.2.2.2 (b,0) hpb
  have hM : 0 ≤ F.m b 0 := by
    rw [hRatioB] at hqb
    have hNum := (le_div_iff₀ hrb).mp hqb
    nlinarith
  have hMm : F.m b 0 ≤ F.m x 0 :=
    source_terminal_mass_antitoneOn hOriginal ⟨hx.1,hx0⟩ hb hx.2
  exact mass_density_algebra hr (neg_nonneg.mpr hNu.le) hM hMm hq hqOne hRatio

end ExtensionPrinciple.Proofs
