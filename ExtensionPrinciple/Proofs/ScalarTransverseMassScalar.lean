import ExtensionPrinciple.Proofs.ScalarLapseComparison
import ExtensionPrinciple.Proofs.CharacteristicCalculus

/-! Conditional transverse mass and scalar comparisons on an actual selected wedge.
Source: latest TeX lines 589–606. The local theta bound is an ordinary
bootstrap premise here; the P04 width argument must discharge it. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Under a local bound for theta, mass changes by at most the quadratic
bootstrap scale times the transverse width. -/
theorem selectedWedge_mass_difference_bound
    {ui u vstar v ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2)
    (hTheta : ∀ w ∈ Set.Icc v vstar, |F.theta u w| ≤ T) :
    |F.m u v - F.m u vstar| ≤ (T^2 / (2 * ℓ)) * (vstar - v) := by
  have hWedge := selectedWedge_radius_geometry hSource hG hui huvstar hvstar
    huiv hvvstar hWidth
  have hUV : u < v := hWedge.1.2
  have hu0 : u < 0 := lt_of_lt_of_le huvstar hvstar
  have hThetaNonneg : 0 ≤ T :=
    (abs_nonneg (F.theta u v)).trans (hTheta v ⟨le_rfl, hvvstar⟩)
  let I := Set.Icc v vstar
  have hPoints : ∀ w ∈ I, (u, w) ∈ (originalTriangle ui).points := by
    intro w hw
    exact (originalTriangle_mem_iff ui (u, w)).mpr
      ⟨hui, hUV.le.trans hw.1, hu0, hw.2.trans hvstar⟩
  have hOff : ∀ w ∈ I, (u, w) ∈ (originalTriangle ui).offAxis := by
    intro w hw
    exact (originalTriangle_offAxis_mem_iff ui (u, w)).mpr
      ⟨hui, lt_of_lt_of_le hUV hw.1, hw.2.trans hvstar⟩
  have hSlice : I ⊆ (originalTriangle ui).vSlice u := hPoints
  rcases hSource with ⟨_, _, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, _, _, hMassV, _, _⟩
  let rhs : ℝ → ℝ := fun w =>
    (1 - mu F u w) * (F.theta u w)^2 / (2 * F.lambda u w)
  have hRhsNonneg : ∀ w ∈ I, 0 ≤ rhs w := by
    intro w hw
    have hSignsW := hSigns (u, w) (hPoints w hw)
    have hBounds := hG.2.2.2.1 (u, w) (hPoints w hw)
    have hMargin : 0 ≤ 1 - mu F u w :=
      (le_of_lt hG.2.2.1).trans hBounds.2.2.1
    dsimp [rhs]
    exact div_nonneg (mul_nonneg hMargin (sq_nonneg _))
      (le_of_lt (mul_pos (by norm_num) hSignsW.1))
  have hDerivative : ∀ w ∈ I,
      HasDerivWithinAt (F.m u) (rhs w) I w := by
    intro w hw
    exact (hMassV (u, w) (hOff w hw)).mono hSlice
  have hBound : ∀ w ∈ I, ‖rhs w‖ ≤ T^2 / (2 * ℓ) := by
    intro w hw
    have hBounds := hG.2.2.2.1 (u, w) (hPoints w hw)
    have hThetaBound := hTheta w hw
    have hThetaSq : (F.theta u w)^2 ≤ T^2 := by
      have hSq := (sq_le_sq₀ (abs_nonneg (F.theta u w)) hThetaNonneg).2 hThetaBound
      simpa only [sq_abs] using hSq
    have hNumerator : (1 - mu F u w) * (F.theta u w)^2 ≤ T^2 := by
      calc
        (1 - mu F u w) * (F.theta u w)^2 ≤ (F.theta u w)^2 :=
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hBounds.2.2.2.1 (sq_nonneg _))
        _ ≤ T^2 := hThetaSq
    have hDenominator : 2 * ℓ ≤ 2 * F.lambda u w :=
      mul_le_mul_of_nonneg_left hBounds.1 (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (hRhsNonneg w hw)]
    exact div_le_div₀ (sq_nonneg T) hNumerator
      (mul_pos (by norm_num) hG.1) hDenominator
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hDerivative hBound (convex_Icc v vstar) (x := vstar) (y := v)
    ⟨hvvstar, le_rfl⟩ ⟨le_rfl, hvvstar⟩
  simpa only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hvvstar), neg_sub]
    using hMVT

/-- Under the same theta bootstrap, the scalar derivative law and the selected
wedge geometry give the transverse zeta comparison. -/
theorem selectedWedge_zeta_difference_bound
    {ui u vstar v ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2)
    (hTheta : ∀ w ∈ Set.Icc v vstar, |F.theta u w| ≤ T) :
    |F.zeta u v - F.zeta u vstar| ≤
      (2 * (-F.nu u vstar) * T / F.r u vstar) * (vstar - v) := by
  have hWedge := selectedWedge_radius_geometry hSource hG hui huvstar hvstar
    huiv hvvstar hWidth
  have hUV : u < v := hWedge.1.2
  have hu0 : u < 0 := lt_of_lt_of_le huvstar hvstar
  have hThetaNonneg : 0 ≤ T :=
    (abs_nonneg (F.theta u v)).trans (hTheta v ⟨le_rfl, hvvstar⟩)
  have hpStar : (u, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
  have hNuStar : F.nu u vstar < 0 := (hSource.2.2.1 _ hpStar.1).2.1
  have hrStar : 0 < F.r u vstar := hSource.2.1.2.2.2.2 _ hpStar
  let I := Set.Icc v vstar
  have hPoints : ∀ w ∈ I, (u, w) ∈ (originalTriangle ui).points := by
    intro w hw
    exact (originalTriangle_mem_iff ui (u, w)).mpr
      ⟨hui, hUV.le.trans hw.1, hu0, hw.2.trans hvstar⟩
  have hOff : ∀ w ∈ I, (u, w) ∈ (originalTriangle ui).offAxis := by
    intro w hw
    exact (originalTriangle_offAxis_mem_iff ui (u, w)).mpr
      ⟨hui, lt_of_lt_of_le hUV hw.1, hw.2.trans hvstar⟩
  have hSlice : I ⊆ (originalTriangle ui).vSlice u := hPoints
  have hSourceOriginal := hSource
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, _, _, _, _, hZetaV⟩
  have hNuNeg : ∀ w ∈ I, F.nu u w < 0 := by
    intro w hw
    exact (hSigns (u, w) (hPoints w hw)).2.1
  have hRadiusPos : ∀ w ∈ I, 0 < F.r u w := by
    intro w hw
    exact hCentre.2.2.2.2 _ (hOff w hw)
  let hRhs : ℝ → ℝ := fun w => -F.nu u w * F.theta u w / F.r u w
  have hDerivative : ∀ w ∈ I,
      HasDerivWithinAt (F.zeta u) (hRhs w) I w := by
    intro w hw
    have hAt := hZetaV (u, w) (hOff w hw)
    change HasDerivWithinAt (F.zeta u)
      (-F.nu u w * F.theta u w / F.r u w) ((originalTriangle ui).vSlice u) w at hAt
    exact hAt.mono hSlice
  have hLambdaPos : 0 < Λ := hG.2.1
  have hNuMagnitude : 0 < -F.nu u vstar := neg_pos.mpr hNuStar
  have hBound : ∀ w ∈ I,
      ‖hRhs w‖ ≤ 2 * (-F.nu u vstar) * T / F.r u vstar := by
    intro w hw
    have hWidthW : Λ * (vstar - w) ≤ F.r u vstar / 2 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hw.1 vstar) hLambdaPos.le).trans hWidth
    have hWedgeW := selectedWedge_radius_geometry hSourceOriginal hG hui huvstar hvstar
      (huiv.trans hw.1) hw.2 hWidthW
    have hRatio := selectedWedge_nu_ratio_bounds hSourceOriginal hG hui huvstar hvstar
      (huiv.trans hw.1) hw.2 hWidthW
    have hNuOrder : F.nu u vstar ≤ F.nu u w :=
      (div_le_one_of_neg hNuStar).mp hRatio.2
    have hNuMagnitudeLe : -F.nu u w ≤ -F.nu u vstar := neg_le_neg hNuOrder
    have hThetaBound := hTheta w hw
    have hNumerator : (-F.nu u w) * |F.theta u w| ≤
        (-F.nu u vstar) * T :=
      mul_le_mul hNuMagnitudeLe hThetaBound (abs_nonneg _) hNuMagnitude.le
    have hRadiusLower : F.r u vstar / 2 ≤ F.r u w := hWedgeW.2.1
    have hRadiusWPos : 0 < F.r u w := hRadiusPos w hw
    have hQuotient :
        ((-F.nu u w) * |F.theta u w|) / F.r u w ≤
          ((-F.nu u vstar) * T) / (F.r u vstar / 2) :=
      div_le_div₀ (mul_nonneg hNuMagnitude.le hThetaNonneg)
        hNumerator (half_pos hrStar) hRadiusLower
    have hRhsEq :
        |hRhs w| = ((-F.nu u w) * |F.theta u w|) / F.r u w := by
      dsimp [hRhs]
      rw [abs_div, abs_mul, abs_neg, abs_of_neg (hNuNeg w hw), abs_of_pos (hRadiusPos w hw)]
    rw [Real.norm_eq_abs, hRhsEq]
    calc
      ((-F.nu u w) * |F.theta u w|) / F.r u w ≤
          ((-F.nu u vstar) * T) / (F.r u vstar / 2) := hQuotient
      _ = 2 * (-F.nu u vstar) * T / F.r u vstar := by
        field_simp [ne_of_gt hrStar]
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hDerivative hBound (convex_Icc v vstar) (x := vstar) (y := v)
    ⟨hvvstar, le_rfl⟩ ⟨le_rfl, hvvstar⟩
  simpa only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hvvstar), neg_sub]
    using hMVT

end ExtensionPrinciple.Proofs
