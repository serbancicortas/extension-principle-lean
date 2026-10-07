import ExtensionPrinciple.Internal.TerminalCone
import Mathlib.Tactic

/-! The actual earlier cone label for the reciprocal-radius annulus,
latest TeX1728–1741. Its radius comparison is produced by P03 geometry,
not imposed on the frozen mass-decay proposition. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

def terminalAnnulusFactor (ℓ Λ : ℝ) : ℝ := max 2 (2*Λ/ℓ)

theorem geometry_terminal_annulus_radius_double {ui ℓ Λ κ u : ℝ} {F : NullFields}
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hu : u ∈ Set.Ico ui 0)
    (ha : ui ≤ terminalAnnulusFactor ℓ Λ*u) :
    terminalAnnulusFactor ℓ Λ*u < u ∧
      2*F.r u 0 ≤ F.r (terminalAnnulusFactor ℓ Λ*u) 0 := by
  let A := terminalAnnulusFactor ℓ Λ
  have hA : 2 ≤ A := le_max_left _ _
  have hAL : 2*Λ/ℓ ≤ A := le_max_right _ _
  have hScale : 2*Λ ≤ A*ℓ := (div_le_iff₀ hGeometry.1).mp hAL
  have hau : A*u < u := by nlinarith [hu.2]
  have hConeU := hGeometry.2.2.2.2 u hu
  have hConeA := hGeometry.2.2.2.2 (A*u) ⟨ha,hau.trans hu.2⟩
  refine ⟨hau,?_⟩
  have hScaled := mul_le_mul_of_nonneg_right hScale (neg_nonneg.mpr hu.2.le)
  calc
    2*F.r u 0 ≤ 2*(Λ*(-u)) := mul_le_mul_of_nonneg_left hConeU.2 (by norm_num)
    _ ≤ ℓ*(-(A*u)) := by nlinarith only [hScaled]
    _ ≤ F.r (A*u) 0 := hConeA.1

end ExtensionPrinciple.Proofs
