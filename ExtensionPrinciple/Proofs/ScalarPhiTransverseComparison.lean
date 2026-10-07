import ExtensionPrinciple.Proofs.ScalarTransverseMassScalar
import ExtensionPrinciple.Proofs.ScalarTransverseGeometry

/-! P04 transverse comparison of phi_u=zeta/r, latest TeX632–641.
Its theta premise is conditional local bootstrap control, not a root input. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Compare the concrete source scalar-U right-hand side on a selected wedge. -/
theorem selectedWedge_scalarU_difference_bound
    {ui u vstar v ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2)
    (hTheta : ∀ w ∈ Set.Icc v vstar, |F.theta u w| ≤ T) :
    |F.zeta u v / F.r u v - F.zeta u vstar / F.r u vstar| ≤
      4 * (-F.nu u vstar) * T * (vstar - v) / (F.r u vstar)^2 +
        (2 * Λ * (vstar - v) / F.r u vstar) * (|F.zeta u vstar| / F.r u vstar) := by
  have hW := selectedWedge_radius_geometry hSource hG hui huvstar hvstar huiv hvvstar hWidth
  have hZ := selectedWedge_zeta_difference_bound hSource hG hui huvstar hvstar huiv hvvstar hWidth hTheta
  have hRadiusLoss := selectedWedge_radius_difference_bound hSource hG hui huvstar hvstar huiv hvvstar hWidth
  have hr : 0 < F.r u v := hSource.2.1.2.2.2.2 _ hW.1
  have hpStar : (u, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
  have hR : 0 < F.r u vstar := hSource.2.1.2.2.2.2 _ hpStar
  have hNuStar : F.nu u vstar < 0 := (hSource.2.2.1 _ hpStar.1).2.1
  have hN : 0 < -F.nu u vstar := neg_pos.mpr hNuStar
  have hT : 0 ≤ T := (abs_nonneg _).trans (hTheta v ⟨le_rfl, hvvstar⟩)
  have hd : 0 ≤ vstar - v := sub_nonneg.mpr hvvstar
  have hΛ : 0 < Λ := hG.2.1
  have hA : |(F.zeta u v - F.zeta u vstar) / F.r u v| ≤
      4 * (-F.nu u vstar) * T * (vstar - v) / (F.r u vstar)^2 := by
    rw [abs_div, abs_of_pos hr]
    calc
      _ ≤ ((2 * (-F.nu u vstar) * T / F.r u vstar) * (vstar - v)) /
          (F.r u vstar / 2) :=
        div_le_div₀ (by positivity) hZ (half_pos hR) hW.2.1
      _ = _ := by
        field_simp [ne_of_gt hR]
        ring
  have hRadiusLoss' : |F.r u vstar - F.r u v| ≤ Λ * (vstar - v) := by
    rw [abs_sub_comm]
    exact hRadiusLoss
  have hDen : (F.r u vstar / 2) * F.r u vstar ≤ F.r u v * F.r u vstar :=
    mul_le_mul_of_nonneg_right hW.2.1 hR.le
  have hB : |F.zeta u vstar * (F.r u vstar - F.r u v) /
        (F.r u v * F.r u vstar)| ≤
      (2 * Λ * (vstar - v) / F.r u vstar) * (|F.zeta u vstar| / F.r u vstar) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hr hR)]
    calc
      _ ≤ (|F.zeta u vstar| * (Λ * (vstar - v))) /
          ((F.r u vstar / 2) * F.r u vstar) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hRadiusLoss' (abs_nonneg _))
          (mul_pos (half_pos hR) hR) hDen
      _ = _ := by
        field_simp [ne_of_gt hR]
  have hSplit : F.zeta u v / F.r u v - F.zeta u vstar / F.r u vstar =
      (F.zeta u v - F.zeta u vstar) / F.r u v +
        F.zeta u vstar * (F.r u vstar - F.r u v) / (F.r u v * F.r u vstar) := by
    field_simp [ne_of_gt hr, ne_of_gt hR]
    ring
  rw [hSplit]
  exact (abs_add_le _ _).trans (add_le_add hA hB)

end ExtensionPrinciple.Proofs
