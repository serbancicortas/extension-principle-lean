import ExtensionPrinciple.Proofs.ScalarRectangleGeometry
import ExtensionPrinciple.Proofs.ScalarStripMass
import ExtensionPrinciple.Proofs.GenericReducedIdentities

/-! Conditional scalar concentration estimate for the final rectangle strip.
Latest TeX 683–697. The width and theta-variation certificates are premises
for this internal helper and must be discharged by the width/maximizer argument.
-/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A high final-time theta value forces a uniform scalar bound, provided the
future width argument supplies a narrow strip with controlled theta variation. -/
theorem selectedWedge_scalar_concentration
    {ui u vstar δ M ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (hδ : 0 < δ) (hM : 2 ≤ M)
    (hWidth : Λ * (δ * F.r u vstar / M) ≤ F.r u vstar / 2)
    (hThetaAtMax : |F.theta u vstar| = M - 1)
    (hThetaStrip : ∀ w ∈ Set.Icc (vstar - δ * F.r u vstar / M) vstar,
      |F.theta u w - F.theta u vstar| ≤ M / 4) :
    M < 16 * Λ / (κ * δ) := by
  let η : ℝ := δ * F.r u vstar / M
  have hu0 : u < 0 := lt_of_lt_of_le huvstar hvstar
  have hpStar : (u, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
  have hRStarPos : 0 < F.r u vstar := hSource.2.1.2.2.2.2 _ hpStar
  have hΛ : 0 < Λ := hG.2.1
  have hκ : 0 < κ := hG.2.2.1
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hηpos : 0 < η := by
    dsimp [η]
    exact div_pos (mul_pos hδ hRStarPos) hMpos
  have hηnonneg : 0 ≤ η := hηpos.le
  have hRectangle := selectedRectangle_offAxis_geometry hSource hG hui huvstar hvstar
    hηnonneg (by simpa [η] using hWidth)
  have hLeft : u < vstar - η := by simpa [η] using hRectangle.1
  have hThetaLower : ∀ w ∈ Set.Icc (vstar - η) vstar,
      M / 4 ≤ |F.theta u w| := by
    intro w hw
    have hVariation := hThetaStrip w (by simpa [η] using hw)
    have hTriangle : |F.theta u vstar| ≤
        |F.theta u w| + |F.theta u w - F.theta u vstar| := by
      calc
        |F.theta u vstar| = |F.theta u w + (F.theta u vstar - F.theta u w)| := by
          congr 1 <;> ring
        _ ≤ |F.theta u w| + |F.theta u vstar - F.theta u w| := abs_add_le _ _
        _ = |F.theta u w| + |-(F.theta u w - F.theta u vstar)| := by
          congr 2 <;> ring
        _ = |F.theta u w| + |F.theta u w - F.theta u vstar| := by rw [abs_neg]
    rw [hThetaAtMax] at hTriangle
    nlinarith only [hM, hVariation, hTriangle]
  have hMassLower := selectedStrip_mass_lower_bound hSource hG hui hLeft
    (by linarith only [hηnonneg]) hvstar (le_trans (by norm_num) hM) hThetaLower
  have hMassLower' : (κ * M^2 / (32 * Λ)) * η ≤ F.m u vstar := by
    simpa only [sub_sub_cancel] using hMassLower
  have hMuBelow : mu F u vstar < 1 :=
    (hSource.2.2.1 (u, vstar) hpStar.1).2.2.2
  have hMuRatio := mu_eq_mass_ratio_on_domain hSource hpStar.1
  rw [hMuRatio] at hMuBelow
  have hMassUpper : F.m u vstar < F.r u vstar / 2 := by
    have hCross := (div_lt_iff₀ hRStarPos).1 hMuBelow
    nlinarith only [hCross]
  have hMassStrict : (κ * M^2 / (32 * Λ)) * η < F.r u vstar / 2 :=
    lt_of_le_of_lt hMassLower' hMassUpper
  have hMassStrict' : (κ * M^2 / (32 * Λ)) *
      (δ * F.r u vstar / M) < F.r u vstar / 2 := by
    simpa only [η] using hMassStrict
  have hLeftEq : (κ * M^2 / (32 * Λ)) *
      (δ * F.r u vstar / M) =
      (κ * M^2 * δ * F.r u vstar) / (32 * Λ * M) := by
    field_simp [ne_of_gt hΛ, ne_of_gt hMpos]
    <;> ring
  rw [hLeftEq] at hMassStrict'
  have hDenPos : 0 < 32 * Λ * M := by positivity
  have hCleared : κ * M^2 * δ * F.r u vstar <
      (F.r u vstar / 2) * (32 * Λ * M) :=
    (div_lt_iff₀ hDenPos).1 hMassStrict'
  have hRadiusCancelled : (κ * δ * M^2) * F.r u vstar <
      (16 * Λ * M) * F.r u vstar := by
    calc
      (κ * δ * M^2) * F.r u vstar = κ * M^2 * δ * F.r u vstar := by ring
      _ < (F.r u vstar / 2) * (32 * Λ * M) := hCleared
      _ = (16 * Λ * M) * F.r u vstar := by ring
  have hCore : κ * δ * M < 16 * Λ := by
    have hCoreSq := lt_of_mul_lt_mul_right hRadiusCancelled hRStarPos.le
    have hMcancel : (κ * δ * M) * M < (16 * Λ) * M := by
      simpa [pow_two, mul_assoc] using hCoreSq
    exact lt_of_mul_lt_mul_right (by simpa [mul_assoc] using hMcancel) hMpos.le
  exact (lt_div_iff₀ (mul_pos hκ hδ)).2 (by simpa [mul_assoc, mul_comm, mul_left_comm] using hCore)

end ExtensionPrinciple.Proofs
