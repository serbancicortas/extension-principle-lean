import ExtensionPrinciple.Proofs.ScalarCoefficientComparison
import ExtensionPrinciple.Proofs.IncomingRadiusWeights
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity
import ExtensionPrinciple.Proofs.GeometryRayCalculus
import ExtensionPrinciple.Proofs.CharacteristicCalculus
import ExtensionPrinciple.Proofs.BlueshiftIntegrals

/-! Incoming logarithmic lapse comparison on a selected bootstrap rectangle.
Source: latest TeX lines 611–630, with the initial gauge at line 70. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Filter Topology

private theorem source_logLambda_ray_integral_closed
    {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    Real.log (F.lambda u v) - Real.log (F.lambda ui v) =
      - ∫ s in ui..u, blueshiftDensity F s v := by
  let Q := originalTriangle ui
  let I := Set.Icc ui u
  have hPoints : ∀ s ∈ I, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, hs.2.trans huv.le,
        lt_of_le_of_lt hs.2 (lt_of_lt_of_le huv hv0), hv0⟩
  have hOff : ∀ s ∈ I, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 huv, hv0⟩
  have hSlice : I ⊆ Q.uSlice v := hPoints
  have hLambdaCont : ContinuousOn (fun s => F.lambda s v) I :=
    hSource.1.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hLambdaPos : ∀ s ∈ I, 0 < F.lambda s v := by
    intro s hs
    exact (hSource.2.2.1 (s, v) (hPoints s hs)).1
  have hLogCont : ContinuousOn (fun s => Real.log (F.lambda s v)) I :=
    hLambdaCont.log (fun s hs => ne_of_gt (hLambdaPos s hs))
  have hDensityCont : ContinuousOn (fun s => blueshiftDensity F s v) I :=
    (source_blueshiftDensity_continuousOn_offAxis hSource).comp
      (continuousOn_id.prodMk continuousOn_const) hOff
  have hLaw : HasULaw Q
      (fun x y => Real.log (F.lambda x y))
      (fun x y => -blueshiftDensity F x y) Q.offAxis := by
    intro p hp
    exact source_logLambda_uLaw_on_domain hSource hp
  have hFTC := intervalIntegral_of_hasULaw
    (D := Q) (f := fun x y => Real.log (F.lambda x y))
    (rhs := fun x y => -blueshiftDensity F x y) (S := Q.offAxis)
    (a := ui) (b := u) (v := v) hui hSlice hOff hLogCont
    hDensityCont.neg hLaw
  change Real.log (F.lambda u v) - Real.log (F.lambda ui v) = _ at hFTC
  simpa [intervalIntegral.integral_neg] using hFTC

/-- Under a local rectangular theta bootstrap, the incoming log-lapse
variation is controlled by the inverse-square radius weight. The hypothesis
is conditional local control, not a source-level estimate. -/
theorem selectedWedge_logLambda_difference_bound
    {ui u vstar v ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGauge : InitialGauge ui (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2)
    (hTheta : ∀ s ∈ Set.Icc ui u, ∀ w ∈ Set.Icc v vstar,
      |F.theta s w| ≤ T) :
    |Real.log (F.lambda u v) - Real.log (F.lambda u vstar)| ≤
      (4 * (T^2 / ℓ + 2 * Λ) / κ) * (vstar - v) / F.r u vstar := by
  have hWedge := selectedWedge_radius_geometry hSource hG hui huvstar hvstar
    huiv hvvstar hWidth
  have hUV : u < v := hWedge.1.2
  have hu0 : u < 0 := lt_of_lt_of_le huvstar hvstar
  let I := Set.Icc ui u
  let d : ℝ := vstar - v
  let C : ℝ := 4 * (T^2 / ℓ + 2 * Λ) / κ
  have hDNonneg : 0 ≤ d := by dsimp [d]; linarith
  have hℓ : 0 < ℓ := hG.1
  have hΛ : 0 < Λ := hG.2.1
  have hκ : 0 < κ := hG.2.2.1
  have hCNonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hVPoints : ∀ s ∈ I, (s, v) ∈ (originalTriangle ui).points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, hs.2.trans hUV.le,
        lt_of_le_of_lt hs.2 hu0, hvvstar.trans hvstar⟩
  have hVStarPoints : ∀ s ∈ I, (s, vstar) ∈ (originalTriangle ui).points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, vstar)).mpr
      ⟨hs.1, hs.2.trans huvstar.le,
        lt_of_le_of_lt hs.2 hu0, hvstar⟩
  have hVOff : ∀ s ∈ I, (s, v) ∈ (originalTriangle ui).offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 hUV, hvvstar.trans hvstar⟩
  have hVStarOff : ∀ s ∈ I, (s, vstar) ∈ (originalTriangle ui).offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, vstar)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 huvstar, hvstar⟩
  have hIncoming := source_radius_incoming_strictAntiOn_domain hSource
    le_rfl hui huvstar.le hvstar hu0
  have hRowRadius : ∀ s ∈ I, F.r u vstar ≤ F.r s vstar := by
    intro s hs
    exact hIncoming.antitoneOn hs ⟨hui, le_rfl⟩ hs.2
  have hThetaAt : ∀ s ∈ I, ∀ w ∈ Set.Icc v vstar, |F.theta s w| ≤ T := hTheta
  have hDensityContV : ContinuousOn (fun s => blueshiftDensity F s v) I :=
    (source_blueshiftDensity_continuousOn_offAxis hSource).comp
      (continuousOn_id.prodMk continuousOn_const) hVOff
  have hDensityContVStar : ContinuousOn (fun s => blueshiftDensity F s vstar) I :=
    (source_blueshiftDensity_continuousOn_offAxis hSource).comp
      (continuousOn_id.prodMk continuousOn_const) hVStarOff
  let delta : ℝ → ℝ := fun s => blueshiftDensity F s v - blueshiftDensity F s vstar
  have hDeltaCont : ContinuousOn delta I := hDensityContV.sub hDensityContVStar
  have hDeltaInt : IntervalIntegrable delta volume ui u :=
    hDeltaCont.intervalIntegrable_of_Icc hui
  have hAbsDeltaInt : IntervalIntegrable (fun s => |delta s|) volume ui u :=
    hDeltaCont.abs.intervalIntegrable_of_Icc hui
  have hWeightCont : ContinuousOn
      (fun s => C * d * (-F.nu s vstar / (F.r s vstar)^2)) I := by
    have hNuCont : ContinuousOn (fun s => F.nu s vstar) I :=
      hSource.1.2.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hVStarPoints
    have hRadiusCont : ContinuousOn (fun s => F.r s vstar) I :=
      hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hVStarPoints
    have hRadiusPos : ∀ s ∈ I, 0 < F.r s vstar := by
      intro s hs
      exact hSource.2.1.2.2.2.2 (s, vstar) (hVStarOff s hs)
    have hRatioCont : ContinuousOn (fun s => -F.nu s vstar / (F.r s vstar)^2) I :=
      hNuCont.neg.div (hRadiusCont.pow 2)
        (fun s hs => pow_ne_zero 2 (ne_of_gt (hRadiusPos s hs)))
    exact continuousOn_const.mul hRatioCont
  have hWeightInt : IntervalIntegrable
      (fun s => C * d * (-F.nu s vstar / (F.r s vstar)^2)) volume ui u :=
    hWeightCont.intervalIntegrable_of_Icc hui
  have hDeltaBound : ∀ s ∈ I,
      |delta s| ≤ C * d * (-F.nu s vstar / (F.r s vstar)^2) := by
    intro s hs
    have hRowWidth : Λ * d ≤ F.r s vstar / 2 := by
      dsimp [d]
      calc
        Λ * (vstar - v) ≤ F.r u vstar / 2 := hWidth
        _ ≤ F.r s vstar / 2 := by nlinarith [hRowRadius s hs]
    have hCoef := selectedWedge_coefficient_difference_bounds hSource hG hs.1
      (lt_of_le_of_lt hs.2 huvstar) hvstar huiv hvvstar hRowWidth (hThetaAt s hs)
    have hCoeffEq :
        blueshiftDensity F s v - blueshiftDensity F s vstar =
          -(mu F s v * F.nu s v / ((1 - mu F s v) * F.r s v) -
            mu F s vstar * F.nu s vstar /
              ((1 - mu F s vstar) * F.r s vstar)) := by
      dsimp [blueshiftDensity]
      ring
    dsimp [delta]
    rw [hCoeffEq, abs_neg]
    have hRadiusPos : 0 < F.r s vstar := hSource.2.1.2.2.2.2 (s, vstar) (hVStarOff s hs)
    have hCoeffScale :
        4 * (-F.nu s vstar) * (T^2 / ℓ + 2 * Λ) /
            (κ * (F.r s vstar)^2) * d =
          C * d * (-F.nu s vstar / (F.r s vstar)^2) := by
      dsimp [C]
      field_simp [ne_of_gt hκ, ne_of_gt hRadiusPos]
      <;> ring
    rw [← hCoeffScale]
    exact hCoef.2.2
  have hAbsBound := intervalIntegral.integral_mono_on hui hAbsDeltaInt hWeightInt hDeltaBound
  have hNorm := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) hui (f := delta)
  have hNormLeWeight :
      ‖∫ s in ui..u, delta s‖ ≤
        ∫ s in ui..u, C * d * (-F.nu s vstar / (F.r s vstar)^2) := by
    calc
      ‖∫ s in ui..u, delta s‖ ≤ ∫ s in ui..u, |delta s| := by
        simpa only [Real.norm_eq_abs] using hNorm
      _ ≤ ∫ s in ui..u, C * d * (-F.nu s vstar / (F.r s vstar)^2) := hAbsBound
  have hWeightIntegral :
      (∫ s in ui..u, C * d * (-F.nu s vstar / (F.r s vstar)^2)) =
        C * d * (∫ s in ui..u, -F.nu s vstar / (F.r s vstar)^2) := by
    rw [intervalIntegral.integral_const_mul]
  have hInverseSquare := selectedRay_inverse_square_integral hSource hui huvstar hvstar
  have hInitialOff : (ui, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (ui, vstar)).mpr ⟨le_rfl, lt_of_le_of_lt hui huvstar,
      hvstar⟩
  have hInitialRadiusPos : 0 < F.r ui vstar :=
    hSource.2.1.2.2.2.2 (ui, vstar) hInitialOff
  have hInverseUpper :
      (F.r u vstar)⁻¹ - (F.r ui vstar)⁻¹ ≤ (F.r u vstar)⁻¹ := by
    have hInitialInv : 0 ≤ (F.r ui vstar)⁻¹ := (inv_nonneg.mpr hInitialRadiusPos.le)
    linarith
  have hWeightUpper :
      (∫ s in ui..u, C * d * (-F.nu s vstar / (F.r s vstar)^2)) ≤
        C * d / F.r u vstar := by
    calc
      (∫ s in ui..u, C * d * (-F.nu s vstar / (F.r s vstar)^2)) =
          C * d * ((F.r u vstar)⁻¹ - (F.r ui vstar)⁻¹) := by
        rw [hWeightIntegral, hInverseSquare]
      _ ≤ C * d * (F.r u vstar)⁻¹ :=
        mul_le_mul_of_nonneg_left hInverseUpper (mul_nonneg hCNonneg hDNonneg)
      _ = C * d / F.r u vstar := by rw [div_eq_mul_inv]
  have hInitialVLabels : v ∈ (originalTriangle ui).initialLabels := by
    change (ui, v) ∈ (originalTriangle ui).points
    exact (originalTriangle_mem_iff ui (ui, v)).mpr
      ⟨le_rfl, huiv, lt_of_le_of_lt hui hu0, hvvstar.trans hvstar⟩
  have hInitialVStarLabels : vstar ∈ (originalTriangle ui).initialLabels := by
    change (ui, vstar) ∈ (originalTriangle ui).points
    exact (originalTriangle_mem_iff ui (ui, vstar)).mpr
      ⟨le_rfl, huiv.trans hvvstar, lt_of_le_of_lt hui hu0, hvstar⟩
  have hGaugeV := hGauge.2 v hInitialVLabels
  have hGaugeVStar := hGauge.2 vstar hInitialVStarLabels
  have hInitialLogs : Real.log (F.lambda ui v) = Real.log (F.lambda ui vstar) := by
    rw [hGaugeV.2, hGaugeVStar.2]
  have hRayV := source_logLambda_ray_integral_closed hSource hui hUV (hvvstar.trans hvstar)
  have hRayVStar := source_logLambda_ray_integral_closed hSource hui huvstar hvstar
  have hLogDelta :
      Real.log (F.lambda u v) - Real.log (F.lambda u vstar) =
        -(∫ s in ui..u, delta s) := by
    calc
      _ = (Real.log (F.lambda u v) - Real.log (F.lambda ui v)) -
          (Real.log (F.lambda u vstar) - Real.log (F.lambda ui vstar)) := by
        rw [hInitialLogs]
        ring
      _ = (-(∫ s in ui..u, blueshiftDensity F s v)) -
          (-(∫ s in ui..u, blueshiftDensity F s vstar)) := by rw [hRayV, hRayVStar]
      _ = -(∫ s in ui..u, delta s) := by
        dsimp [delta]
        rw [intervalIntegral.integral_sub
          (hDensityContV.intervalIntegrable_of_Icc hui)
          (hDensityContVStar.intervalIntegrable_of_Icc hui)]
        ring
  have hLogNorm :
      |Real.log (F.lambda u v) - Real.log (F.lambda u vstar)| =
        ‖∫ s in ui..u, delta s‖ := by
    rw [hLogDelta, abs_neg, Real.norm_eq_abs]
  have hFinal :
      |Real.log (F.lambda u v) - Real.log (F.lambda u vstar)| ≤ C * d / F.r u vstar :=
    calc
      |Real.log (F.lambda u v) - Real.log (F.lambda u vstar)| =
          ‖∫ s in ui..u, delta s‖ := hLogNorm
      _ ≤ C * d / F.r u vstar := hNormLeWeight.trans hWeightUpper
  calc
    |Real.log (F.lambda u v) - Real.log (F.lambda u vstar)| ≤
        (4 * (T^2 / ℓ + 2 * Λ) / κ) * (vstar - v) / F.r u vstar := by
      simpa [C, d] using hFinal

end ExtensionPrinciple.Proofs
