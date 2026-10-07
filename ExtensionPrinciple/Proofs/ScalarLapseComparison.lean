import ExtensionPrinciple.Proofs.ScalarWedgeGeometry
import ExtensionPrinciple.Proofs.RayLapseVCalculus

/-! Lapse-ratio comparison on the selected wedge.
Source: latest TeX lines 535–552. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- On the selected wedge, the incoming lapse ratio is bounded below by the
exponential of the radial logarithmic comparison and above by one. -/
theorem selectedWedge_nu_ratio_bounds
    {ui u vstar v ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2) :
    (2 : ℝ) ^ (-((1 - κ) / κ)) ≤ F.nu u v / F.nu u vstar ∧
      F.nu u v / F.nu u vstar ≤ 1 := by
  have hWedge := selectedWedge_radius_geometry hSource hG hui huvstar hvstar
    huiv hvvstar hWidth
  have hUV : u < v := hWedge.1.2
  have hu0 : u < 0 := lt_of_lt_of_le huvstar hvstar
  have hv0 : v ≤ 0 := hvvstar.trans hvstar
  have hSegmentSubset : Set.Icc v vstar ⊆ Set.Icc u 0 :=
    Set.Icc_subset_Icc hUV.le hvstar
  have hNuContinuous0 : ContinuousOn (F.nu u) (Set.Icc u 0) := by
    have hJoint := hSource.1.2.1.continuousOn
    refine hJoint.comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro w hw
    exact (originalTriangle_mem_iff ui (u, w)).mpr
      ⟨hui, hw.1, hu0, hw.2⟩
  have hRadiusContinuous0 := source_radius_continuousOn_vSegment hSource hui hu0
  have hNuContinuous := hNuContinuous0.mono hSegmentSubset
  have hRadiusContinuous := hRadiusContinuous0.mono hSegmentSubset
  have hNuNeg : ∀ w ∈ Set.Icc v vstar, F.nu u w < 0 := by
    intro w hw
    have hp : (u, w) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (u, w)).mpr
        ⟨hui, hUV.le.trans hw.1, hu0, hw.2.trans hvstar⟩
    exact (hSource.2.2.1 (u, w) hp).2.1
  have hRadiusPos : ∀ w ∈ Set.Icc v vstar, 0 < F.r u w := by
    intro w hw
    have hp : (u, w) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, w)).mpr
        ⟨hui, lt_of_lt_of_le hUV hw.1, hw.2.trans hvstar⟩
    exact hSource.2.1.2.2.2.2 (u, w) hp
  have hLogNuContinuous : ContinuousOn (fun w => Real.log (-F.nu u w))
      (Set.Icc v vstar) := by
    exact hNuContinuous.neg.log (fun w hw => ne_of_gt (neg_pos.mpr (hNuNeg w hw)))
  have hLogRadiusContinuous : ContinuousOn (fun w => Real.log (F.r u w))
      (Set.Icc v vstar) :=
    hRadiusContinuous.log (fun w hw => ne_of_gt (hRadiusPos w hw))
  let c : ℝ := (1 - κ) / κ
  let f : ℝ → ℝ := fun w => Real.log (-F.nu u w) - c * Real.log (F.r u w)
  let f' : ℝ → ℝ := fun w => F.lambda u w / F.r u w *
    (mu F u w / (1 - mu F u w) - c)
  have hFContinuous : ContinuousOn f (Set.Icc v vstar) := by
    exact hLogNuContinuous.sub (continuousOn_const.mul hLogRadiusContinuous)
  have hTerminalRadiusPositive : 0 < F.r u vstar := by
    have hp : (u, vstar) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
    exact hSource.2.1.2.2.2.2 (u, vstar) hp
  have hWedgeRadiusPositive : 0 < F.r u v :=
    lt_of_lt_of_le (half_pos hTerminalRadiusPositive) hWedge.2.1
  have hCNonneg : 0 ≤ c := by
    have hp : (u, v) ∈ (originalTriangle ui).points := hWedge.1.1
    have hBounds := hG.2.2.2.1 (u, v) hp
    have hSigns := hSource.2.2.1 (u, v) hp
    have hκLe : κ ≤ 1 := by linarith [hBounds.2.2.1, hBounds.2.2.2.1, hSigns.2.2.1]
    dsimp [c]
    exact div_nonneg (sub_nonneg.mpr hκLe) hG.2.2.1.le
  have hAntitone : AntitoneOn f (Set.Icc v vstar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (D := Set.Icc v vstar) (f' := f') (convex_Icc v vstar) hFContinuous ?_ ?_
    · intro w hw
      have hw' : w ∈ Set.Ioo v vstar := by simpa [interior_Icc] using hw
      have hpOff : (u, w) ∈ (originalTriangle ui).offAxis :=
        (originalTriangle_offAxis_mem_iff ui (u, w)).mpr
          ⟨hui, lt_trans hUV hw'.1, le_of_lt (lt_of_lt_of_le hw'.2 hvstar)⟩
      have hp := hpOff.1
      have hSigns := hSource.2.2.1 (u, w) hp
      have hBounds := hG.2.2.2.1 (u, w) hp
      have hMargin : 0 < 1 - mu F u w := lt_of_lt_of_le hG.2.2.1 hBounds.2.2.1
      have hRadPos := hRadiusPos w (interior_subset hw)
      have hLamPos : 0 < F.lambda u w := hSigns.1
      have hMuQuotient : mu F u w / (1 - mu F u w) ≤ c := by
        dsimp [c]
        apply (div_le_div_iff₀ hMargin hG.2.2.1).2
        nlinarith [hBounds.2.2.1, hSigns.2.2.1]
      have hNuLaw := log_negNu_vLaw_on_domain hSource hpOff
      have hRadiusLaw := log_radius_vLaw_on_domain hSource hpOff
      rw [originalTriangle_vSlice_eq_Icc ui u hui hu0] at hNuLaw hRadiusLaw
      have hInteriorSub : interior (Set.Icc v vstar) ⊆ Set.Icc u 0 :=
        interior_subset.trans hSegmentSubset
      have hNuDeriv := hNuLaw.mono (s := interior (Set.Icc v vstar)) hInteriorSub
      have hRadiusDeriv := hRadiusLaw.mono
        (s := interior (Set.Icc v vstar)) hInteriorSub
      have hCoefficient :
          mu F u w * F.lambda u w / ((1 - mu F u w) * F.r u w) -
            c * (F.lambda u w / F.r u w) =
            F.lambda u w / F.r u w *
            (mu F u w / (1 - mu F u w) - c) := by
        field_simp [ne_of_gt hMargin, ne_of_gt hRadPos]
      have hCombined := hNuDeriv.sub (hRadiusDeriv.const_mul c)
      have hDerivative : HasDerivWithinAt f (f' w)
          (interior (Set.Icc v vstar)) w := by
        change HasDerivWithinAt f
          (mu F u w * F.lambda u w / ((1 - mu F u w) * F.r u w) -
            c * (F.lambda u w / F.r u w))
          (interior (Set.Icc v vstar)) w at hCombined
        exact hCombined.congr_deriv hCoefficient
      exact hDerivative
    · intro w hw
      have hw' : w ∈ Set.Ioo v vstar := by simpa [interior_Icc] using hw
      have hp : (u, w) ∈ (originalTriangle ui).points :=
        (originalTriangle_mem_iff ui (u, w)).mpr
          ⟨hui, (lt_of_lt_of_le hUV hw'.1.le).le, hu0,
            (lt_of_lt_of_le hw'.2 hvstar).le⟩
      have hSigns := hSource.2.2.1 (u, w) hp
      have hBounds := hG.2.2.2.1 (u, w) hp
      have hRadPos := hRadiusPos w (interior_subset hw)
      have hLamPos : 0 < F.lambda u w := hSigns.1
      have hMargin : 0 < 1 - mu F u w := lt_of_lt_of_le hG.2.2.1 hBounds.2.2.1
      have hMuQuotient : mu F u w / (1 - mu F u w) ≤ c := by
        dsimp [c]
        apply (div_le_div_iff₀ hMargin hG.2.2.1).2
        nlinarith [hBounds.2.2.1, hSigns.2.2.1]
      dsimp [f']
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg hLamPos.le hRadPos.le) (sub_nonpos.mpr hMuQuotient)
  have hLogRadiusBound : Real.log (F.r u vstar) - Real.log (F.r u v) ≤ Real.log 2 := by
    have hRatio : F.r u vstar / F.r u v ≤ 2 :=
      (div_le_iff₀ hWedgeRadiusPositive).2 (by nlinarith [hWedge.2.1])
    rw [← Real.log_div (ne_of_gt hTerminalRadiusPositive) (ne_of_gt hWedgeRadiusPositive)]
    exact Real.log_le_log (div_pos hTerminalRadiusPositive hWedgeRadiusPositive) hRatio
  have hLogNuBound : Real.log (-F.nu u vstar) - Real.log (-F.nu u v) ≤
      c * Real.log 2 := by
    have hCmp := hAntitone ⟨le_rfl, hvvstar⟩ ⟨hvvstar, le_rfl⟩ hvvstar
    dsimp [f] at hCmp
    calc
      Real.log (-F.nu u vstar) - Real.log (-F.nu u v) ≤
          c * (Real.log (F.r u vstar) - Real.log (F.r u v)) := by
        linarith [hCmp]
      _ ≤ c * Real.log 2 := mul_le_mul_of_nonneg_left hLogRadiusBound hCNonneg
  have hNuVPos : 0 < -F.nu u v := neg_pos.mpr (hNuNeg v ⟨le_rfl, hvvstar⟩)
  have hNuStarPos : 0 < -F.nu u vstar := neg_pos.mpr
    (hNuNeg vstar ⟨hvvstar, le_rfl⟩)
  have hExpCompare : Real.exp (-c * Real.log 2) ≤
      Real.exp (Real.log (-F.nu u v) - Real.log (-F.nu u vstar)) :=
    Real.exp_le_exp.mpr (by linarith [hLogNuBound])
  have hExpRatio : Real.exp (Real.log (-F.nu u v) - Real.log (-F.nu u vstar)) =
      F.nu u v / F.nu u vstar := by
    rw [Real.exp_sub, Real.exp_log hNuVPos, Real.exp_log hNuStarPos]
    ring
  have hRpow : (2 : ℝ) ^ (-c) = Real.exp (-c * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hLower : (2 : ℝ) ^ (-c) ≤ F.nu u v / F.nu u vstar := by
    rw [hRpow, ← hExpRatio]
    exact hExpCompare
  have hNuAntitone := source_nu_outgoing_antitoneOn hSource hui hu0
  have hNuOrder := hNuAntitone ⟨hUV.le, hv0⟩ ⟨huvstar.le, hvstar⟩ hvvstar
  have hNegOrder : -F.nu u v ≤ -F.nu u vstar := by linarith
  have hUpper : F.nu u v / F.nu u vstar ≤ 1 := by
    rw [show F.nu u v / F.nu u vstar =
      (-F.nu u v) / (-F.nu u vstar) by ring]
    apply (div_le_iff₀ hNuStarPos).2
    nlinarith [hNegOrder]
  simpa only [c] using And.intro hLower hUpper

end ExtensionPrinciple.Proofs
