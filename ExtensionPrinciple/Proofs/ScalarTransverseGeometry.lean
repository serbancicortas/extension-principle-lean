import ExtensionPrinciple.Proofs.ScalarLapseComparison

/-! P04 transverse radius and relative-lapse estimates, latest TeX 589–606.
Only geometry from proved P03 and the source-local selected-wedge condition
are used. No bound on the size of -nu is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Radius loss across an actual selected wedge is at most Lambda times its width. -/
theorem selectedWedge_radius_difference_bound
    {ui u vstar v ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2) :
    |F.r u v - F.r u vstar| ≤ Λ * (vstar - v) := by
  have hWedge := selectedWedge_radius_geometry hSource hG hui huvstar hvstar
    huiv hvvstar hWidth
  have hUV : u < v := hWedge.1.2
  have hPoints : ∀ w ∈ Set.Icc v vstar, (u, w) ∈ (originalTriangle ui).points := by
    intro w hw
    exact (originalTriangle_mem_iff ui (u, w)).mpr
      ⟨hui, hUV.le.trans hw.1, lt_of_lt_of_le huvstar hvstar, hw.2.trans hvstar⟩
  have hSlice : Set.Icc v vstar ⊆ (originalTriangle ui).vSlice u := hPoints
  have hDerivative : ∀ w ∈ Set.Icc v vstar,
      HasDerivWithinAt (F.r u) (F.lambda u w) (Set.Icc v vstar) w := by
    intro w hw
    exact (hSource.2.2.2.2.1 (u, w) (hPoints w hw)).mono hSlice
  have hBound : ∀ w ∈ Set.Icc v vstar, ‖F.lambda u w‖ ≤ Λ := by
    intro w hw
    have hp := hPoints w hw
    rw [Real.norm_eq_abs, abs_of_pos (hSource.2.2.1 (u, w) hp).1]
    exact (hG.2.2.2.1 (u, w) hp).2.1
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDerivative hBound
    (convex_Icc v vstar) (x := vstar) (y := v) ⟨hvvstar, le_rfl⟩ ⟨le_rfl, hvvstar⟩
  simpa only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hvvstar), neg_sub] using h

/-- Relative-lapse loss has a constant independent of the magnitude of -nu0. -/
theorem selectedWedge_nu_ratio_difference_bound
    {ui u vstar v ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2) :
    |F.nu u v / F.nu u vstar - 1| ≤
      (2 * Λ / (κ * F.r u vstar)) * (vstar - v) := by
  have hWedge := selectedWedge_radius_geometry hSource hG hui huvstar hvstar
    huiv hvvstar hWidth
  have hUV : u < v := hWedge.1.2
  have hκ : 0 < κ := hG.2.2.1
  have hΛ : 0 < Λ := hG.2.1
  have hpStar : (u, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
  have hrStar : 0 < F.r u vstar := hSource.2.1.2.2.2.2 _ hpStar
  have hNuStar : F.nu u vstar < 0 := (hSource.2.2.1 _ hpStar.1).2.1
  have hPoints : ∀ w ∈ Set.Icc v vstar, (u, w) ∈ (originalTriangle ui).points := by
    intro w hw
    exact (originalTriangle_mem_iff ui (u, w)).mpr
      ⟨hui, hUV.le.trans hw.1, lt_of_lt_of_le huvstar hvstar, hw.2.trans hvstar⟩
  have hSlice : Set.Icc v vstar ⊆ (originalTriangle ui).vSlice u := hPoints
  have hDerivative : ∀ w ∈ Set.Icc v vstar,
      HasDerivWithinAt (fun w => F.nu u w / F.nu u vstar)
        (focusingCoefficient F u w / F.nu u vstar) (Set.Icc v vstar) w := by
    intro w hw
    have hp : (u, w) ∈ (originalTriangle ui).offAxis :=
      ⟨hPoints w hw, lt_of_lt_of_le hUV hw.1⟩
    exact ((hSource.2.2.2.2.2.2.2.2.1 _ hp).div_const (F.nu u vstar)).mono hSlice
  have hBound : ∀ w ∈ Set.Icc v vstar,
      ‖focusingCoefficient F u w / F.nu u vstar‖ ≤ 2 * Λ / (κ * F.r u vstar) := by
    intro w hw
    have hp := hPoints w hw
    have hSigns := hSource.2.2.1 _ hp
    have hWidthW : Λ * (vstar - w) ≤ F.r u vstar / 2 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hw.1 vstar) hΛ.le).trans hWidth
    have hW := selectedWedge_radius_geometry hSource hG hui huvstar hvstar
      (huiv.trans hw.1) hw.2 hWidthW
    have hRatio := selectedWedge_nu_ratio_bounds hSource hG hui huvstar hvstar
      (huiv.trans hw.1) hw.2 hWidthW
    have hBounds := hG.2.2.2.1 _ hp
    have hMargin : 0 < 1 - mu F u w := sub_pos.mpr hSigns.2.2.2
    have hr : 0 < F.r u w := hSource.2.1.2.2.2.2 _ hW.1
    have hNum : mu F u w * F.lambda u w ≤ Λ := by
      have hMuLe : mu F u w ≤ 1 := hSigns.2.2.2.le
      exact (mul_le_mul_of_nonneg_right hMuLe hSigns.1.le).trans (by simpa using hBounds.2.1)
    have hDen : κ * (F.r u vstar / 2) ≤ (1 - mu F u w) * F.r u w :=
      mul_le_mul hBounds.2.2.1 hW.2.1 (half_pos hrStar).le hMargin.le
    have hQuotient : mu F u w * F.lambda u w / ((1 - mu F u w) * F.r u w) ≤
        Λ / (κ * (F.r u vstar / 2)) :=
      div_le_div₀ hΛ.le hNum (mul_pos hκ (half_pos hrStar)) hDen
    have hFactorNonneg : 0 ≤ mu F u w * F.lambda u w /
        ((1 - mu F u w) * F.r u w) :=
      div_nonneg (mul_nonneg hSigns.2.2.1 hSigns.1.le) (mul_pos hMargin hr).le
    have hRatioPos : 0 < F.nu u w / F.nu u vstar :=
      div_pos_of_neg_of_neg hSigns.2.1 hNuStar
    have hCoeff : focusingCoefficient F u w / F.nu u vstar =
        (mu F u w * F.lambda u w / ((1 - mu F u w) * F.r u w)) *
          (F.nu u w / F.nu u vstar) := by
      dsimp [focusingCoefficient]
      ring
    rw [hCoeff, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hFactorNonneg hRatioPos.le)]
    calc
      _ ≤ mu F u w * F.lambda u w / ((1 - mu F u w) * F.r u w) :=
        by simpa using mul_le_mul_of_nonneg_left hRatio.2 hFactorNonneg
      _ ≤ Λ / (κ * (F.r u vstar / 2)) := hQuotient
      _ = 2 * Λ / (κ * F.r u vstar) := by
        field_simp [ne_of_gt hκ, ne_of_gt hrStar]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDerivative hBound
    (convex_Icc v vstar) (x := vstar) (y := v) ⟨hvvstar, le_rfl⟩ ⟨le_rfl, hvvstar⟩
  simpa only [div_self (ne_of_lt hNuStar), Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hvvstar), neg_sub] using h

end ExtensionPrinciple.Proofs
