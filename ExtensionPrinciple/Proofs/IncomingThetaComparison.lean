import ExtensionPrinciple.Proofs.ScalarThetaTransport
import ExtensionPrinciple.Proofs.SelectedThetaFTC
import ExtensionPrinciple.Proofs.WeightedScalarIntegral
import ExtensionPrinciple.Proofs.IncomingRadiusWeights
import ExtensionPrinciple.Proofs.InitialTransverseBounds
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Conditional incoming theta comparison on a selected bootstrap rectangle.
Source: latest TeX lines 632–655. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Filter Topology

/-- A fixed source-dependent constant controls theta across every actual selected
rectangle. The rectangular theta bound remains an internal bootstrap premise for
the later width argument. -/
theorem selectedWedge_theta_difference_bound
    {ui B ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGauge : InitialGauge ui (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hGeometry : Internal.GeometryWitness ui F B ℓ Λ κ)
    (hSourceAxis : ui < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u vstar v T : ℝ,
      ui ≤ u → u < vstar → vstar ≤ 0 → ui ≤ v → v ≤ vstar →
      Λ * (vstar - v) ≤ F.r u vstar / 2 → 1 ≤ T →
      (∀ s ∈ Set.Icc ui u, ∀ w ∈ Set.Icc v vstar, |F.theta s w| ≤ T) →
      |F.theta u v - F.theta u vstar| ≤
        C * T^2 * (vstar - v) / F.r u vstar := by
  obtain ⟨Cinit, hCinit, hInitialLip⟩ := initial_lambda_theta_lipschitz_bounds hSource hSourceAxis
  let K : ℝ := (B + Real.log (1 / κ)) / 2 + 1 / 4
  let D0 : ℝ := 2 * Λ^2 + 4 * Λ / κ * (1 / ℓ + 2 * Λ)
  let C : ℝ := 1 + Cinit * (-ui / 2) + 4 * Λ + D0 * K
  have hℓ : 0 < ℓ := hGeometry.1.1
  have hΛ : 0 < Λ := hGeometry.1.2.1
  have hκ : 0 < κ := hGeometry.1.2.2.1
  have hUiAxisPoint : (ui, ui) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (ui, ui)).mpr
      ⟨le_rfl, le_rfl, hSourceAxis, hSourceAxis.le⟩
  have hUiAxisData := hSource.2.1.2.2.2.1 ui hUiAxisPoint
  have hMuUiAxis : mu F ui ui = 0 := by
    rw [mu_eq_mass_ratio_on hSource hUiAxisPoint, hUiAxisData.1, hUiAxisData.2.1]
    norm_num
  have hGeometryAtAxis := hGeometry.1.2.2.2.1 (ui, ui) hUiAxisPoint
  have hκMargin : κ ≤ 1 - mu F ui ui := hGeometryAtAxis.2.2.1
  have hκLeOne : κ ≤ 1 := by
    rw [hMuUiAxis] at hκMargin
    simpa only [sub_zero] using hκMargin
  have hInvκOne : 1 ≤ 1 / κ := by
    rw [one_div]
    have hκInvPos : 0 < κ⁻¹ := inv_pos.mpr hκ
    have hmul : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ.ne'
    calc
      1 = κ * κ⁻¹ := hmul.symm
      _ ≤ 1 * κ⁻¹ := mul_le_mul_of_nonneg_right hκLeOne hκInvPos.le
      _ = κ⁻¹ := one_mul _
  have hLogInvκNonneg : 0 ≤ Real.log (1 / κ) := Real.log_nonneg hInvκOne
  have hKNonneg : 0 ≤ K := by dsimp [K]; positivity
  have hD0Nonneg : 0 ≤ D0 := by dsimp [D0]; positivity
  have hCpos : 0 < C := by
    dsimp [C]
    have hUiNeg : 0 < -ui := neg_pos.mpr hSourceAxis
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro u vstar v T hui huvstar hvstar huiv hvvstar hWidth hT hTheta
  have hWedge := selectedWedge_radius_geometry hSource hGeometry.1 hui huvstar hvstar
    huiv hvvstar hWidth
  have hUV : u < v := hWedge.1.2
  have hu0 : u < 0 := lt_of_lt_of_le huvstar hvstar
  let I := Set.Icc ui u
  let d : ℝ := vstar - v
  have hDNonneg : 0 ≤ d := by dsimp [d]; exact sub_nonneg.mpr hvvstar
  have hPointsV : ∀ s ∈ I, (s, v) ∈ (originalTriangle ui).points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, hs.2.trans hUV.le, lt_of_le_of_lt hs.2 hu0, hvvstar.trans hvstar⟩
  have hPointsVStar : ∀ s ∈ I, (s, vstar) ∈ (originalTriangle ui).points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, vstar)).mpr
      ⟨hs.1, hs.2.trans huvstar.le, lt_of_le_of_lt hs.2 hu0, hvstar⟩
  have hOffV : ∀ s ∈ I, (s, v) ∈ (originalTriangle ui).offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 hUV, hvvstar.trans hvstar⟩
  have hOffVStar : ∀ s ∈ I, (s, vstar) ∈ (originalTriangle ui).offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, vstar)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 huvstar, hvstar⟩
  have hIncoming := source_radius_incoming_strictAntiOn_domain hSource
    le_rfl hui huvstar.le hvstar hu0
  have hRowRadius : ∀ s ∈ I, F.r u vstar ≤ F.r s vstar := by
    intro s hs
    exact hIncoming.antitoneOn hs ⟨hui, le_rfl⟩ hs.2
  have hLambdaV : ContinuousOn (fun s => F.lambda s v) I :=
    hSource.1.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPointsV
  have hZetaV : ContinuousOn (fun s => F.zeta s v) I :=
    hSource.1.2.2.2.2.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hPointsV
  have hRadiusV : ContinuousOn (fun s => F.r s v) I :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPointsV
  have hThetaRhsVCont : ContinuousOn
      (fun s => -F.lambda s v * F.zeta s v / F.r s v) I := by
    refine (hLambdaV.neg.mul hZetaV).div hRadiusV ?_
    intro s hs
    exact ne_of_gt (hSource.2.1.2.2.2.2 (s, v) (hOffV s hs))
  have hLambdaVStar : ContinuousOn (fun s => F.lambda s vstar) I :=
    hSource.1.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPointsVStar
  have hZetaVStar : ContinuousOn (fun s => F.zeta s vstar) I :=
    hSource.1.2.2.2.2.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hPointsVStar
  have hRadiusVStar : ContinuousOn (fun s => F.r s vstar) I :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPointsVStar
  have hThetaRhsVStarCont : ContinuousOn
      (fun s => -F.lambda s vstar * F.zeta s vstar / F.r s vstar) I := by
    refine (hLambdaVStar.neg.mul hZetaVStar).div hRadiusVStar ?_
    intro s hs
    exact ne_of_gt (hSource.2.1.2.2.2.2 (s, vstar) (hOffVStar s hs))
  let thetaRhs : ℝ → ℝ → ℝ := fun s w => -F.lambda s w * F.zeta s w / F.r s w
  let delta : ℝ → ℝ := fun s => thetaRhs s v - thetaRhs s vstar
  have hDeltaCont : ContinuousOn delta I := hThetaRhsVCont.sub hThetaRhsVStarCont
  have hDeltaInt : IntervalIntegrable delta volume ui u := hDeltaCont.intervalIntegrable_of_Icc hui
  have hAbsDeltaInt : IntervalIntegrable (fun s => |delta s|) volume ui u :=
    hDeltaCont.abs.intervalIntegrable_of_Icc hui
  have hNuCont : ContinuousOn (fun s => F.nu s vstar) I :=
    hSource.1.2.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPointsVStar
  have hRhoContinuous : ContinuousOn
      (fun s => -F.nu s vstar / (F.r s vstar)^2) I := by
    refine hNuCont.neg.div (hRadiusVStar.pow 2) ?_
    intro s hs
    exact pow_ne_zero 2 (ne_of_gt (hSource.2.1.2.2.2.2 (s, vstar) (hOffVStar s hs)))
  have hZetaAbsContinuous : ContinuousOn
      (fun s => |F.zeta s vstar| / (F.r s vstar)^2) I := by
    refine hZetaVStar.abs.div (hRadiusVStar.pow 2) ?_
    intro s hs
    exact pow_ne_zero 2 (ne_of_gt (hSource.2.1.2.2.2.2 (s, vstar) (hOffVStar s hs)))
  have hComparisonBound : ∀ s ∈ I,
      |delta s| ≤ T^2 * d *
        (4 * Λ * (-F.nu s vstar / (F.r s vstar)^2) +
          D0 * (|F.zeta s vstar| / (F.r s vstar)^2)) := by
    intro s hs
    have hWidthRow : Λ * d ≤ F.r s vstar / 2 := by
      dsimp [d]
      calc
        Λ * (vstar - v) ≤ F.r u vstar / 2 := hWidth
        _ ≤ F.r s vstar / 2 :=
          div_le_div_of_nonneg_right (hRowRadius s hs) (by norm_num)
    have hThetaRow : ∀ t ∈ Set.Icc ui s, ∀ w ∈ Set.Icc v vstar,
        |F.theta t w| ≤ T := by
      intro t ht w hw
      exact hTheta t ⟨ht.1, ht.2.trans hs.2⟩ w hw
    have hTransport := selectedWedge_thetaU_difference_bound hSource hGauge hGeometry.1
      hs.1 (lt_of_le_of_lt hs.2 huvstar) hvstar huiv hvvstar hWidthRow hThetaRow
    have hRhoNonneg : 0 ≤ -F.nu s vstar / (F.r s vstar)^2 :=
      div_nonneg (neg_nonneg.mpr (hSource.2.2.1 (s, vstar) (hPointsVStar s hs)).2.1.le)
        (sq_nonneg _)
    have hZetaWeightNonneg : 0 ≤ |F.zeta s vstar| / (F.r s vstar)^2 :=
      div_nonneg (abs_nonneg _) (sq_nonneg _)
    have hTle : T ≤ T^2 := by nlinarith only [hT]
    have hCoefficient :
        2 * Λ^2 + Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ) ≤ D0 * T^2 := by
      dsimp [D0]
      have hT2 : 1 ≤ T^2 := by nlinarith only [hT]
      have hA : T^2 / ℓ + 2 * Λ ≤ T^2 * (1 / ℓ + 2 * Λ) := by
        have hTwoΛ : 2 * Λ ≤ T^2 * (2 * Λ) := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right hT2 (by positivity : 0 ≤ 2 * Λ))
        calc
          _ ≤ T^2 / ℓ + T^2 * (2 * Λ) :=
            add_le_add (le_rfl : T^2 / ℓ ≤ T^2 / ℓ) hTwoΛ
          _ = T^2 * (1 / ℓ + 2 * Λ) := by ring
      have hFirst : 2 * Λ^2 ≤ (2 * Λ^2) * T^2 := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ 2 * Λ^2))
      have hSecond : Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ) ≤
          (4 * Λ / κ) * (1 / ℓ + 2 * Λ) * T^2 := by
        have hScale := mul_le_mul_of_nonneg_left hA
          (mul_nonneg hΛ.le (by positivity : 0 ≤ 4 / κ))
        calc
          _ = Λ * (4 / κ) * (T^2 / ℓ + 2 * Λ) := by
            field_simp [ne_of_gt hκ]
          _ ≤ Λ * (4 / κ) * (T^2 * (1 / ℓ + 2 * Λ)) := hScale
          _ = (4 * Λ / κ) * (1 / ℓ + 2 * Λ) * T^2 := by
            field_simp [ne_of_gt hκ]
      calc
        _ ≤ (2 * Λ^2) * T^2 + (4 * Λ / κ) * (1 / ℓ + 2 * Λ) * T^2 :=
          add_le_add hFirst hSecond
        _ = (2 * Λ^2 + 4 * Λ / κ * (1 / ℓ + 2 * Λ)) * T^2 := by ring
    have hFirst :
        4 * Λ * (-F.nu s vstar) * T * d / (F.r s vstar)^2 ≤
          T^2 * d * (4 * Λ * (-F.nu s vstar / (F.r s vstar)^2)) := by
      have hNuNonneg : 0 ≤ -F.nu s vstar :=
        neg_nonneg.mpr (hSource.2.2.1 (s, vstar) (hPointsVStar s hs)).2.1.le
      have hRadiusPos := hSource.2.1.2.2.2.2 (s, vstar) (hOffVStar s hs)
      have hScale := mul_le_mul_of_nonneg_right hTle
        (mul_nonneg (mul_nonneg hΛ.le hNuNonneg) hDNonneg)
      dsimp [d]
      have hRadiusSq : 0 < (F.r s vstar)^2 := sq_pos_of_pos hRadiusPos
      have hNum :
          (4 * Λ * (-F.nu s vstar)) * T * d ≤
            T^2 * d * (4 * Λ * (-F.nu s vstar)) := by
        calc
          _ = T * (4 * Λ * (-F.nu s vstar) * d) := by ring
          _ ≤ T^2 * (4 * Λ * (-F.nu s vstar) * d) :=
            mul_le_mul_of_nonneg_right hTle
              (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * Λ) hNuNonneg) hDNonneg)
          _ = _ := by ring
      calc
        _ = ((4 * Λ * (-F.nu s vstar)) * T * d) / (F.r s vstar)^2 := by ring
        _ ≤ (T^2 * d * (4 * Λ * (-F.nu s vstar))) / (F.r s vstar)^2 :=
          div_le_div_of_nonneg_right hNum (sq_nonneg _)
        _ = _ := by ring
    have hSecond :
        ((2 * Λ^2 + Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ)) * d /
          F.r s vstar) * (|F.zeta s vstar| / F.r s vstar) ≤
        T^2 * d * (D0 * (|F.zeta s vstar| / (F.r s vstar)^2)) := by
      have hRadiusPos := hSource.2.1.2.2.2.2 (s, vstar) (hOffVStar s hs)
      have hScale := mul_le_mul_of_nonneg_right hCoefficient
        (mul_nonneg hDNonneg hZetaWeightNonneg)
      dsimp [d]
      calc
        _ = (2 * Λ^2 + Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ)) *
            d * (|F.zeta s vstar| / (F.r s vstar)^2) := by
          field_simp [ne_of_gt hRadiusPos]
          ring
        _ ≤ (D0 * T^2) * d * (|F.zeta s vstar| / (F.r s vstar)^2) := by
          simpa [mul_assoc] using hScale
        _ = _ := by ring
    have hTransport' :
        |delta s| ≤
          4 * Λ * (-F.nu s vstar) * T * d / (F.r s vstar)^2 +
          ((2 * Λ^2 + Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ)) * d /
            F.r s vstar) * (|F.zeta s vstar| / F.r s vstar) := by
      simpa only [delta, thetaRhs] using hTransport
    calc
      |delta s| ≤
          4 * Λ * (-F.nu s vstar) * T * d / (F.r s vstar)^2 +
            ((2 * Λ^2 + Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ)) * d /
              F.r s vstar) * (|F.zeta s vstar| / F.r s vstar) := hTransport'
      _ ≤ T^2 * d * (4 * Λ * (-F.nu s vstar / (F.r s vstar)^2)) +
          T^2 * d * (D0 * (|F.zeta s vstar| / (F.r s vstar)^2)) :=
        add_le_add hFirst hSecond
      _ = T^2 * d *
          (4 * Λ * (-F.nu s vstar / (F.r s vstar)^2) +
            D0 * (|F.zeta s vstar| / (F.r s vstar)^2)) := by ring
  have hRhoWeightedCont : ContinuousOn
      (fun s => 4 * Λ * (-F.nu s vstar / (F.r s vstar)^2)) I :=
    continuousOn_const.mul hRhoContinuous
  have hZetaWeightedCont : ContinuousOn
      (fun s => D0 * (|F.zeta s vstar| / (F.r s vstar)^2)) I :=
    continuousOn_const.mul hZetaAbsContinuous
  have hSumWeightedCont : ContinuousOn
      (fun s => 4 * Λ * (-F.nu s vstar / (F.r s vstar)^2) +
        D0 * (|F.zeta s vstar| / (F.r s vstar)^2)) I := by
    exact hRhoWeightedCont.add hZetaWeightedCont
  have hWeightedCont : ContinuousOn
      (fun s => T^2 * d *
        (4 * Λ * (-F.nu s vstar / (F.r s vstar)^2) +
          D0 * (|F.zeta s vstar| / (F.r s vstar)^2))) I :=
    continuousOn_const.mul hSumWeightedCont
  have hWeightedInt : IntervalIntegrable
      (fun s => T^2 * d *
        (4 * Λ * (-F.nu s vstar / (F.r s vstar)^2) +
          D0 * (|F.zeta s vstar| / (F.r s vstar)^2))) volume ui u := by
    exact (show ContinuousOn _ (Set.Icc ui u) from hWeightedCont).intervalIntegrable_of_Icc hui
  have hPointwiseIntegral :
      (∫ s in ui..u, |delta s|) ≤
        ∫ s in ui..u, T^2 * d *
          (4 * Λ * (-F.nu s vstar / (F.r s vstar)^2) +
            D0 * (|F.zeta s vstar| / (F.r s vstar)^2)) := by
    apply intervalIntegral.integral_mono_on hui hAbsDeltaInt hWeightedInt
    intro s hs
    exact hComparisonBound s (show s ∈ I from hs)
  have hNormIntegral := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) hui (f := delta)
  have hRhoInt : IntervalIntegrable
      (fun s => -F.nu s vstar / (F.r s vstar)^2) volume ui u :=
    hRhoContinuous.intervalIntegrable_of_Icc hui
  have hZetaAbsInt : IntervalIntegrable
      (fun s => |F.zeta s vstar| / (F.r s vstar)^2) volume ui u :=
    hZetaAbsContinuous.intervalIntegrable_of_Icc hui
  have hRhoScaledInt := hRhoInt.const_mul (4 * Λ)
  have hZetaScaledInt := hZetaAbsInt.const_mul D0
  have hDynamicBound :
      ‖∫ s in ui..u, delta s‖ ≤
        T^2 * d *
          (4 * Λ * (∫ s in ui..u, -F.nu s vstar / (F.r s vstar)^2) +
            D0 * (∫ s in ui..u, |F.zeta s vstar| / (F.r s vstar)^2)) := by
    calc
      ‖∫ s in ui..u, delta s‖ ≤ ∫ s in ui..u, |delta s| := by
        simpa only [Real.norm_eq_abs] using hNormIntegral
      _ ≤ ∫ s in ui..u, T^2 * d *
          (4 * Λ * (-F.nu s vstar / (F.r s vstar)^2) +
            D0 * (|F.zeta s vstar| / (F.r s vstar)^2)) := hPointwiseIntegral
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hRhoScaledInt hZetaScaledInt]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hInvSquare := selectedRay_inverse_square_integral hSource hui huvstar hvstar
  have hRhoIntegral :
      (∫ s in ui..u, -F.nu s vstar / (F.r s vstar)^2) ≤ 1 / F.r u vstar := by
    rw [hInvSquare]
    have hInitialOff : (ui, vstar) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (ui, vstar)).mpr
        ⟨le_rfl, lt_of_le_of_lt hui huvstar, hvstar⟩
    have hInitialRadiusPos := hSource.2.1.2.2.2.2 (ui, vstar) hInitialOff
    have hInitialInv : 0 ≤ (F.r ui vstar)⁻¹ := inv_nonneg.mpr hInitialRadiusPos.le
    calc
      (F.r u vstar)⁻¹ - (F.r ui vstar)⁻¹ ≤ (F.r u vstar)⁻¹ :=
        sub_le_self _ hInitialInv
      _ = 1 / F.r u vstar := by rw [one_div]
  have hZetaIntegral := selectedRay_weighted_scalar_integral_bound
    hSource hBlueshift hB hGeometry hui huvstar hvstar
  have hInitialOff : (ui, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (ui, vstar)).mpr
      ⟨le_rfl, lt_of_le_of_lt hui huvstar, hvstar⟩
  have hInitialGauge := hGauge.2 vstar
    ((originalTriangle_mem_iff ui (ui, vstar)).mpr
      ⟨le_rfl, huiv.trans hvvstar, hSourceAxis, hvstar⟩)
  have hRadiusInitial : F.r ui vstar = (vstar - ui) / 2 := hInitialGauge.1
  have hRadiusCap : F.r u vstar ≤ -ui / 2 := by
    calc
      F.r u vstar ≤ F.r ui vstar := hRowRadius ui ⟨le_rfl, hui⟩
      _ = (vstar - ui) / 2 := hRadiusInitial
      _ ≤ -ui / 2 := by linarith only [hvstar]
  have hInitialLipBound := hInitialLip v
    ⟨huiv, hvvstar.trans hvstar⟩ vstar ⟨huiv.trans hvvstar, hvstar⟩
  have hInitialThetaBound : |F.theta ui v - F.theta ui vstar| ≤ Cinit * d := by
    have hFirstNonneg : 0 ≤ |F.lambda ui v - F.lambda ui vstar| := abs_nonneg _
    have hAbsCoordinate : |v - vstar| = d := by
      dsimp [d]
      rw [abs_of_nonpos (sub_nonpos.mpr hvvstar)]
      ring
    rw [hAbsCoordinate] at hInitialLipBound
    exact le_trans (le_add_of_nonneg_left hFirstNonneg) hInitialLipBound
  have hRadiusUPos : 0 < F.r u vstar :=
    hSource.2.1.2.2.2.2 (u, vstar) (hOffVStar u ⟨hui, le_rfl⟩)
  have hRadiusFactor : 1 ≤ (-ui / 2) / F.r u vstar := by
    apply (le_div_iff₀ hRadiusUPos).2
    simpa only [one_mul] using hRadiusCap
  have hT2 : 1 ≤ T^2 := by nlinarith only [hT]
  have hInitScale : Cinit * d ≤ Cinit * (-ui / 2) * T^2 * d / F.r u vstar := by
    have hScale : 1 ≤ T^2 * ((-ui / 2) / F.r u vstar) := by
      calc
        1 = (1 : ℝ) * 1 := by norm_num
        _ ≤ T^2 * ((-ui / 2) / F.r u vstar) :=
          mul_le_mul hT2 hRadiusFactor (by norm_num) (sq_nonneg T)
    calc
      Cinit * d = Cinit * d * 1 := by ring
      _ ≤ Cinit * d * (T^2 * ((-ui / 2) / F.r u vstar)) :=
        mul_le_mul_of_nonneg_left hScale (mul_nonneg hCinit hDNonneg)
      _ = Cinit * (-ui / 2) * T^2 * d / F.r u vstar := by
        field_simp [ne_of_gt hRadiusUPos]
  have hInvBound := hRhoIntegral
  have hScalarBound := hZetaIntegral
  have hCombinedIntegral :
      4 * Λ * (∫ s in ui..u, -F.nu s vstar / (F.r s vstar)^2) +
        D0 * (∫ s in ui..u, |F.zeta s vstar| / (F.r s vstar)^2) ≤
        (4 * Λ + D0 * K) / F.r u vstar := by
    have hFirst := mul_le_mul_of_nonneg_left hInvBound (by positivity : 0 ≤ 4 * Λ)
    have hSecond := mul_le_mul_of_nonneg_left hScalarBound hD0Nonneg
    have hKnonnegRhs := div_nonneg hKNonneg (le_of_lt hRadiusUPos)
    calc
      _ ≤ 4 * Λ * (1 / F.r u vstar) + D0 * (K / F.r u vstar) := add_le_add hFirst hSecond
      _ = (4 * Λ + D0 * K) / F.r u vstar := by
        field_simp [ne_of_gt hRadiusUPos]
  have hDynamicFinal :
      ‖∫ s in ui..u, delta s‖ ≤
        (4 * Λ + D0 * K) * T^2 * d / F.r u vstar := by
    calc
      ‖∫ s in ui..u, delta s‖ ≤
          T^2 * d *
            (4 * Λ * (∫ s in ui..u, -F.nu s vstar / (F.r s vstar)^2) +
              D0 * (∫ s in ui..u, |F.zeta s vstar| / (F.r s vstar)^2)) := hDynamicBound
      _ ≤ T^2 * d * ((4 * Λ + D0 * K) / F.r u vstar) :=
        mul_le_mul_of_nonneg_left hCombinedIntegral (by positivity)
      _ = (4 * Λ + D0 * K) * T^2 * d / F.r u vstar := by ring
  have hInitialAndDynamic :
      |F.theta u v - F.theta u vstar| ≤
        Cinit * (-ui / 2) * T^2 * d / F.r u vstar +
          (4 * Λ + D0 * K) * T^2 * d / F.r u vstar := by
    have hFTCv := source_theta_ray_integral_closed hSource hui hUV (hvvstar.trans hvstar)
    have hFTCVStar := source_theta_ray_integral_closed hSource hui huvstar hvstar
    have hThetaDiff : F.theta u v - F.theta u vstar =
        (F.theta ui v - F.theta ui vstar) + ∫ s in ui..u, delta s := by
      calc
        _ = (F.theta ui v - F.theta ui vstar) +
            (F.theta u v - F.theta ui v) - (F.theta u vstar - F.theta ui vstar) := by ring
        _ = (F.theta ui v - F.theta ui vstar) +
            (∫ s in ui..u, thetaRhs s v) - (∫ s in ui..u, thetaRhs s vstar) := by
          rw [hFTCv, hFTCVStar]
        _ = (F.theta ui v - F.theta ui vstar) + ∫ s in ui..u, delta s := by
          dsimp [delta, thetaRhs]
          rw [intervalIntegral.integral_sub
            ((hThetaRhsVCont.intervalIntegrable_of_Icc hui))
            ((hThetaRhsVStarCont.intervalIntegrable_of_Icc hui))]
          ring
    calc
      _ ≤ |F.theta ui v - F.theta ui vstar| + ‖∫ s in ui..u, delta s‖ := by
        rw [hThetaDiff]
        exact abs_add_le _ _
      _ ≤ Cinit * d +
          (4 * Λ + D0 * K) * T^2 * d / F.r u vstar :=
        add_le_add hInitialThetaBound hDynamicFinal
      _ ≤ Cinit * (-ui / 2) * T^2 * d / F.r u vstar +
          (4 * Λ + D0 * K) * T^2 * d / F.r u vstar := by
        exact add_le_add hInitScale (le_rfl)
  calc
    |F.theta u v - F.theta u vstar| ≤
        Cinit * (-ui / 2) * T^2 * d / F.r u vstar +
          (4 * Λ + D0 * K) * T^2 * d / F.r u vstar := hInitialAndDynamic
    _ ≤ C * T^2 * d / F.r u vstar := by
      dsimp [C]
      rw [show Cinit * (-ui / 2) * T^2 * d / F.r u vstar +
          (4 * Λ + D0 * K) * T^2 * d / F.r u vstar =
          (Cinit * (-ui / 2) + 4 * Λ + D0 * K) *
            (T^2 * d / F.r u vstar) by ring]
      have hBase : 0 ≤ T^2 * d / F.r u vstar :=
        div_nonneg (mul_nonneg (sq_nonneg T) hDNonneg) hRadiusUPos.le
      have hCoeff : Cinit * (-ui / 2) + 4 * Λ + D0 * K ≤
          1 + Cinit * (-ui / 2) + 4 * Λ + D0 * K := by
        linarith only []
      calc
        _ ≤ (1 + Cinit * (-ui / 2) + 4 * Λ + D0 * K) *
            (T^2 * d / F.r u vstar) :=
          mul_le_mul_of_nonneg_right hCoeff hBase
        _ = _ := by ring
    _ = (1 + Cinit * (-ui / 2) + 4 * Λ + D0 * K) * T^2 *
        (vstar - v) / F.r u vstar := by dsimp [C, d]

end ExtensionPrinciple.Proofs
