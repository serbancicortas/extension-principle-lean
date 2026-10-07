import ExtensionPrinciple.Proofs.ScalarCoefficientCalculus
import ExtensionPrinciple.Proofs.ScalarNormalizedLapseCalculus
import ExtensionPrinciple.Proofs.ScalarTransverseGeometry

/-! P04 coefficient comparisons, latest TeX606–616.
Conditional theta bounds are local bootstrap premises, to be discharged by
P04, and are never root hypotheses. All differential laws are proved internal
consequences of the explicit source equations. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

private theorem selectedWedge_coefficient_derivative_bounds
    {ui u vstar v ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2)
    (hTheta : |F.theta u v| ≤ T) :
    |(1 - mu F u v) * (F.theta u v)^2 / (F.lambda u v * F.r u v) -
        mu F u v * F.lambda u v / F.r u v| ≤
      2 * (T^2 / ℓ + Λ) / F.r u vstar ∧
    |(F.nu u v / F.nu u vstar) * (F.theta u v)^2 /
        (F.lambda u v * F.r u v * (1 - mu F u v))| ≤
      2 * T^2 / (ℓ * κ * F.r u vstar) ∧
    |F.nu u v * ((F.theta u v)^2 / F.lambda u v - 2 * mu F u v * F.lambda u v) /
        ((1 - mu F u v) * (F.r u v)^2)| ≤
      4 * (-F.nu u vstar) * (T^2 / ℓ + 2 * Λ) / (κ * (F.r u vstar)^2) := by
  have hW := selectedWedge_radius_geometry hSource hG hui huvstar hvstar huiv hvvstar hWidth
  have hp := hW.1.1
  have hs := hSource.2.2.1 _ hp
  have hb := hG.2.2.2.1 _ hp
  have hℓ : 0 < ℓ := hG.1
  have hΛ : 0 < Λ := hG.2.1
  have hκ : 0 < κ := hG.2.2.1
  have hr : 0 < F.r u v := hSource.2.1.2.2.2.2 _ hW.1
  have hpStar : (u, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
  have hR : 0 < F.r u vstar := hSource.2.1.2.2.2.2 _ hpStar
  have hνStar : F.nu u vstar < 0 := (hSource.2.2.1 _ hpStar.1).2.1
  have hMargin : 0 < 1 - mu F u v := sub_pos.mpr hs.2.2.2
  have hT : 0 ≤ T := (abs_nonneg _).trans hTheta
  have hSq : (F.theta u v)^2 ≤ T^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hT).mpr hTheta
  have hNum : mu F u v * F.lambda u v ≤ Λ :=
    (mul_le_mul_of_nonneg_right hs.2.2.2.le hs.1.le).trans (by simpa using hb.2.1)
  have hMarginNum : (1 - mu F u v) * (F.theta u v)^2 ≤ T^2 := by
    calc
      (1 - mu F u v) * (F.theta u v)^2 ≤ (F.theta u v)^2 := by
        simpa using mul_le_mul_of_nonneg_right hb.2.2.2.1 (sq_nonneg (F.theta u v))
      _ ≤ T^2 := hSq
  have hLambdaRadius : ℓ * (F.r u vstar / 2) ≤ F.lambda u v * F.r u v :=
    mul_le_mul hb.1 hW.2.1 (half_pos hR).le hs.1.le
  have hA : (1 - mu F u v) * (F.theta u v)^2 /
      (F.lambda u v * F.r u v) ≤ T^2 / (ℓ * (F.r u vstar / 2)) :=
    div_le_div₀ (sq_nonneg T) hMarginNum (mul_pos hℓ (half_pos hR)) hLambdaRadius
  have hB : mu F u v * F.lambda u v / F.r u v ≤ Λ / (F.r u vstar / 2) :=
    div_le_div₀ hΛ.le hNum (half_pos hR) hW.2.1
  have hANonneg : 0 ≤ (1 - mu F u v) * (F.theta u v)^2 /
      (F.lambda u v * F.r u v) :=
    div_nonneg (mul_nonneg hMargin.le (sq_nonneg _)) (mul_pos hs.1 hr).le
  have hBNonneg : 0 ≤ mu F u v * F.lambda u v / F.r u v :=
    div_nonneg (mul_nonneg hs.2.2.1 hs.1.le) hr.le
  have hMuBound : |(1 - mu F u v) * (F.theta u v)^2 /
        (F.lambda u v * F.r u v) - mu F u v * F.lambda u v / F.r u v| ≤
      2 * (T^2 / ℓ + Λ) / F.r u vstar := by
    calc
      _ ≤ (1 - mu F u v) * (F.theta u v)^2 / (F.lambda u v * F.r u v) +
          mu F u v * F.lambda u v / F.r u v := by
        exact abs_le.mpr ⟨by linarith [hANonneg, hBNonneg],
          by linarith [hANonneg, hBNonneg]⟩
      _ ≤ T^2 / (ℓ * (F.r u vstar / 2)) + Λ / (F.r u vstar / 2) := add_le_add hA hB
      _ = _ := by
        field_simp [ne_of_gt hℓ, ne_of_gt hR]
  have hRatio := selectedWedge_nu_ratio_bounds hSource hG hui huvstar hvstar huiv hvvstar hWidth
  have hRatioPos : 0 < F.nu u v / F.nu u vstar := div_pos_of_neg_of_neg hs.2.1 hνStar
  have hNuOrder : F.nu u vstar ≤ F.nu u v := (div_le_one_of_neg hνStar).mp hRatio.2
  have hNuAbs : |F.nu u v| ≤ -F.nu u vstar := by
    rw [abs_of_neg hs.2.1]
    exact neg_le_neg hNuOrder
  have hQNum : (F.nu u v / F.nu u vstar) * (F.theta u v)^2 ≤ T^2 := by
    calc
      _ ≤ (F.theta u v)^2 := by
        simpa using mul_le_mul_of_nonneg_right hRatio.2 (sq_nonneg (F.theta u v))
      _ ≤ T^2 := hSq
  have hQDen : ℓ * (F.r u vstar / 2) * κ ≤
      F.lambda u v * F.r u v * (1 - mu F u v) :=
    mul_le_mul hLambdaRadius hb.2.2.1 hκ.le (mul_pos hs.1 hr).le
  have hQBound : |(F.nu u v / F.nu u vstar) * (F.theta u v)^2 /
        (F.lambda u v * F.r u v * (1 - mu F u v))| ≤
      2 * T^2 / (ℓ * κ * F.r u vstar) := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hRatioPos.le (sq_nonneg _))
      (mul_pos (mul_pos hs.1 hr) hMargin).le)]
    calc
      _ ≤ T^2 / (ℓ * (F.r u vstar / 2) * κ) :=
        div_le_div₀ (sq_nonneg T) hQNum (mul_pos (mul_pos hℓ (half_pos hR)) hκ) hQDen
      _ = _ := by
        field_simp [ne_of_gt hℓ, ne_of_gt hκ, ne_of_gt hR]
  have hThetaQuotient : (F.theta u v)^2 / F.lambda u v ≤ T^2 / ℓ :=
    div_le_div₀ (sq_nonneg T) hSq hℓ hb.1
  have hCore : |(F.theta u v)^2 / F.lambda u v - 2 * mu F u v * F.lambda u v| ≤
      T^2 / ℓ + 2 * Λ := by
    calc
      _ ≤ (F.theta u v)^2 / F.lambda u v + 2 * mu F u v * F.lambda u v := by
        have hPosA : 0 ≤ (F.theta u v)^2 / F.lambda u v :=
          div_nonneg (sq_nonneg _) hs.1.le
        have hPosB : 0 ≤ 2 * mu F u v * F.lambda u v :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.2.2.1) hs.1.le
        exact abs_le.mpr ⟨by linarith [hPosA, hPosB], by linarith [hPosA, hPosB]⟩
      _ ≤ T^2 / ℓ + 2 * Λ := by nlinarith [hThetaQuotient, hNum]
  have hNumerator : |F.nu u v| *
      |(F.theta u v)^2 / F.lambda u v - 2 * mu F u v * F.lambda u v| ≤
      (-F.nu u vstar) * (T^2 / ℓ + 2 * Λ) :=
    mul_le_mul hNuAbs hCore (abs_nonneg _) (neg_pos.mpr hνStar).le
  have hSquare : (F.r u vstar / 2)^2 ≤ (F.r u v)^2 :=
    (sq_le_sq₀ (half_pos hR).le hr.le).mpr hW.2.1
  have hHDen : κ * (F.r u vstar / 2)^2 ≤ (1 - mu F u v) * (F.r u v)^2 :=
    mul_le_mul hb.2.2.1 hSquare (sq_nonneg _) hMargin.le
  have hHBound : |F.nu u v * ((F.theta u v)^2 / F.lambda u v - 2 * mu F u v * F.lambda u v) /
        ((1 - mu F u v) * (F.r u v)^2)| ≤
      4 * (-F.nu u vstar) * (T^2 / ℓ + 2 * Λ) / (κ * (F.r u vstar)^2) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hMargin (sq_pos_of_pos hr))]
    calc
      _ ≤ (-F.nu u vstar) * (T^2 / ℓ + 2 * Λ) / (κ * (F.r u vstar / 2)^2) :=
        div_le_div₀ (mul_nonneg (neg_pos.mpr hνStar).le
          (add_nonneg (div_nonneg (sq_nonneg T) hℓ.le) (mul_nonneg (by norm_num) hΛ.le)))
          hNumerator (mul_pos hκ (sq_pos_of_pos (half_pos hR))) hHDen
      _ = _ := by
        field_simp [ne_of_gt hκ, ne_of_gt hR]
        ring
  exact ⟨hMuBound, hQBound, hHBound⟩

/-- All three transverse coefficient comparisons, with no bound on -nu0.
The conditional local theta bound is discharged by the later strip bootstrap. -/
theorem selectedWedge_coefficient_difference_bounds
    {ui u vstar v ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2)
    (hTheta : ∀ w ∈ Set.Icc v vstar, |F.theta u w| ≤ T) :
    |mu F u v - mu F u vstar| ≤
      (2 * (T^2 / ℓ + Λ) / F.r u vstar) * (vstar - v) ∧
    |(F.nu u v / F.nu u vstar) / (1 - mu F u v) - 1 / (1 - mu F u vstar)| ≤
      (2 * T^2 / (ℓ * κ * F.r u vstar)) * (vstar - v) ∧
    |mu F u v * F.nu u v / ((1 - mu F u v) * F.r u v) -
        mu F u vstar * F.nu u vstar / ((1 - mu F u vstar) * F.r u vstar)| ≤
      (4 * (-F.nu u vstar) * (T^2 / ℓ + 2 * Λ) / (κ * (F.r u vstar)^2)) * (vstar - v) := by
  have hW := selectedWedge_radius_geometry hSource hG hui huvstar hvstar huiv hvvstar hWidth
  have hUV : u < v := hW.1.2
  have hpStar : (u, vstar) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u, vstar)).mpr
      ⟨hui, huvstar.le, lt_of_lt_of_le huvstar hvstar, hvstar⟩
  have hνStar : F.nu u vstar < 0 := (hSource.2.2.1 _ hpStar).2.1
  have hOff : ∀ w ∈ Set.Icc v vstar, (u, w) ∈ (originalTriangle ui).offAxis := by
    intro w hw
    exact (originalTriangle_offAxis_mem_iff ui (u, w)).mpr
      ⟨hui, lt_of_lt_of_le hUV hw.1, hw.2.trans hvstar⟩
  have hSlice : Set.Icc v vstar ⊆ (originalTriangle ui).vSlice u := fun w hw => (hOff w hw).1
  have hBounds : ∀ w ∈ Set.Icc v vstar,
      |(1 - mu F u w) * (F.theta u w)^2 / (F.lambda u w * F.r u w) -
          mu F u w * F.lambda u w / F.r u w| ≤
        2 * (T^2 / ℓ + Λ) / F.r u vstar ∧
      |(F.nu u w / F.nu u vstar) * (F.theta u w)^2 /
          (F.lambda u w * F.r u w * (1 - mu F u w))| ≤
        2 * T^2 / (ℓ * κ * F.r u vstar) ∧
      |F.nu u w * ((F.theta u w)^2 / F.lambda u w - 2 * mu F u w * F.lambda u w) /
          ((1 - mu F u w) * (F.r u w)^2)| ≤
        4 * (-F.nu u vstar) * (T^2 / ℓ + 2 * Λ) / (κ * (F.r u vstar)^2) := by
    intro w hw
    have hWidthW : Λ * (vstar - w) ≤ F.r u vstar / 2 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hw.1 vstar) hG.2.1.le).trans hWidth
    exact selectedWedge_coefficient_derivative_bounds hSource hG hui huvstar hvstar
      (huiv.trans hw.1) hw.2 hWidthW (hTheta w hw)
  have hMuLaw : ∀ w ∈ Set.Icc v vstar,
      HasDerivWithinAt (fun w => mu F u w)
        ((1 - mu F u w) * (F.theta u w)^2 / (F.lambda u w * F.r u w) -
          mu F u w * F.lambda u w / F.r u w) (Set.Icc v vstar) w := by
    intro w hw
    exact (mu_vLaw_from_source_on_domain hSource (hOff w hw)).mono hSlice
  have hQLaw : ∀ w ∈ Set.Icc v vstar,
      HasDerivWithinAt (fun w => (F.nu u w / F.nu u vstar) / (1 - mu F u w))
        ((F.nu u w / F.nu u vstar) * (F.theta u w)^2 /
          (F.lambda u w * F.r u w * (1 - mu F u w))) (Set.Icc v vstar) w := by
    intro w hw
    exact (normalizedNuMargin_vLaw_on_domain hSource (hOff w hw) hpStar).mono hSlice
  have hHLaw : ∀ w ∈ Set.Icc v vstar,
      HasDerivWithinAt (fun w => mu F u w * F.nu u w / ((1 - mu F u w) * F.r u w))
        (F.nu u w * ((F.theta u w)^2 / F.lambda u w - 2 * mu F u w * F.lambda u w) /
          ((1 - mu F u w) * (F.r u w)^2)) (Set.Icc v vstar) w := by
    intro w hw
    exact (logLambdaUCoefficient_vLaw_on_domain hSource (hOff w hw)).mono hSlice
  have hMu := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hMuLaw
    (fun w hw => by simpa only [Real.norm_eq_abs] using (hBounds w hw).1)
    (convex_Icc v vstar) (x := vstar) (y := v) ⟨hvvstar, le_rfl⟩ ⟨le_rfl, hvvstar⟩
  have hQ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hQLaw
    (fun w hw => by simpa only [Real.norm_eq_abs] using (hBounds w hw).2.1)
    (convex_Icc v vstar) (x := vstar) (y := v) ⟨hvvstar, le_rfl⟩ ⟨le_rfl, hvvstar⟩
  have hH := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hHLaw
    (fun w hw => by simpa only [Real.norm_eq_abs] using (hBounds w hw).2.2)
    (convex_Icc v vstar) (x := vstar) (y := v) ⟨hvvstar, le_rfl⟩ ⟨le_rfl, hvvstar⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hvvstar), neg_sub] using hMu
  · simpa only [Real.norm_eq_abs, div_self (ne_of_lt hνStar),
      abs_of_nonpos (sub_nonpos.mpr hvvstar), neg_sub] using hQ
  · simpa only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hvvstar), neg_sub] using hH

end ExtensionPrinciple.Proofs
