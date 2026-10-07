import ExtensionPrinciple.Proofs.JointMassCalculus
import ExtensionPrinciple.Proofs.CharacteristicCalculus
import ExtensionPrinciple.Proofs.GenericReducedIdentities
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Quantitative mass gain on a certified actual outgoing label segment.
Source: latest TeX 775–783. The margin and half-height conditions are
conditional inputs for later geometric consumers, not solution assumptions. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A lower bound for the mass gained along an actual outgoing segment on
which the scalar ratio stays above half its selected value. -/
theorem source_cubicInterpolation_mass_lower_bound
    {ui u a b κ A : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hκ : 0 < κ) (hA : 0 ≤ A)
    (ha : (u, a) ∈ (originalTriangle ui).offAxis)
    (hb : (u, b) ∈ (originalTriangle ui).offAxis)
    (hab : a ≤ b)
    (hMargin : ∀ v ∈ Set.Icc a b, κ ≤ 1 - mu F u v)
    (hHalfHeight : ∀ v ∈ Set.Icc a b,
      A / 2 ≤ |scalarRatio F u v|) :
    κ * A ^ 2 / 8 * (F.r u b - F.r u a) ≤ F.m u b := by
  let Q := originalTriangle ui
  let I := Set.Icc a b
  rcases (originalTriangle_offAxis_mem_iff ui (u, a)).mp ha with
    ⟨hui, hua, _⟩
  rcases (originalTriangle_offAxis_mem_iff ui (u, b)).mp hb with
    ⟨_, _, hb0⟩
  have hu0 : u < 0 := lt_of_lt_of_le hua (hab.trans hb0)
  have hIccUV : I ⊆ Set.Icc u 0 := Set.Icc_subset_Icc hua.le hb0
  have hPoints : ∀ v ∈ I, (u, v) ∈ Q.points := by
    intro v hv
    exact (originalTriangle_mem_iff ui (u, v)).mpr
      ⟨hui, le_trans hua.le hv.1, hu0, hv.2.trans hb0⟩
  have hOffAxis : ∀ v ∈ I, (u, v) ∈ Q.offAxis := by
    intro v hv
    exact (originalTriangle_offAxis_mem_iff ui (u, v)).mpr
      ⟨hui, lt_of_lt_of_le hua hv.1, hv.2.trans hb0⟩
  have hMassCont : ContinuousOn (F.m u) I :=
    (source_mass_continuousOn_vSegment hSource hui hu0).mono hIccUV
  have hGradientCont := source_massGradientV_continuousOn hSource
  let density : ℝ → ℝ := fun v =>
    (1 - mu F u v) * (F.theta u v) ^ 2 / (2 * F.lambda u v)
  have hDensityCont : ContinuousOn density I := by
    change ContinuousOn (fun v => massGradientV F (u, v)) I
    exact hGradientCont.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  have hMassLaw : MassVLaw Q F := by
    rcases hSource.2.2.2 with ⟨_, _, _, _, _, _, _, hMassV, _, _⟩
    exact hMassV
  have hFTC := intervalIntegral_of_hasVLaw hab hPoints hOffAxis
    hMassCont hDensityCont hMassLaw
  have hRadiusCont : ContinuousOn (F.lambda u) I :=
    (source_lambda_continuousOn_vSegment hSource hui hu0).mono hIccUV
  have hDensityLower : ∀ v ∈ I,
      (κ * A ^ 2 / 8) * F.lambda u v ≤ density v := by
    intro v hv
    have hPointsAt := hPoints v hv
    have hLambdaPos := (hSource.2.2.1 (u, v) hPointsAt).1
    have hMarginAt := hMargin v hv
    have hTLower := hHalfHeight v hv
    have hScalarSq : (A / 2) ^ 2 ≤ (scalarRatio F u v) ^ 2 := by
      have hSq := (sq_le_sq₀ (by positivity : 0 ≤ A / 2)
        (abs_nonneg (scalarRatio F u v))).mpr hTLower
      simpa only [sq_abs] using hSq
    have hProductLower : κ * (A / 2) ^ 2 ≤
        (1 - mu F u v) * (scalarRatio F u v) ^ 2 :=
      mul_le_mul hMarginAt hScalarSq (sq_nonneg (A / 2))
        (le_trans hκ.le hMarginAt)
    have hCoefficientLower : κ * A ^ 2 / 8 ≤
        (1 - mu F u v) * (scalarRatio F u v) ^ 2 / 2 := by
      calc
        κ * A ^ 2 / 8 = κ * (A / 2) ^ 2 / 2 := by ring
        _ ≤ ((1 - mu F u v) * (scalarRatio F u v) ^ 2) / 2 :=
          div_le_div_of_nonneg_right hProductLower (by norm_num)
    have hDensityIdentity : density v = F.lambda u v *
        ((1 - mu F u v) * (scalarRatio F u v) ^ 2 / 2) := by
      dsimp [density, scalarRatio]
      field_simp [ne_of_gt hLambdaPos]
    rw [hDensityIdentity]
    calc
      (κ * A ^ 2 / 8) * F.lambda u v =
          F.lambda u v * (κ * A ^ 2 / 8) := mul_comm _ _
      _ ≤ F.lambda u v *
          ((1 - mu F u v) * (scalarRatio F u v) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hCoefficientLower hLambdaPos.le
  have hDensityIntegrable : IntervalIntegrable density volume a b :=
    hDensityCont.intervalIntegrable_of_Icc hab
  have hScaledRadiusCont : ContinuousOn
      (fun v => (κ * A ^ 2 / 8) * F.lambda u v) I :=
    continuousOn_const.mul hRadiusCont
  have hScaledRadiusIntegrable :
      IntervalIntegrable (fun v => (κ * A ^ 2 / 8) * F.lambda u v)
        volume a b := hScaledRadiusCont.intervalIntegrable_of_Icc hab
  have hIntegralLower := intervalIntegral.integral_mono_on hab
    hScaledRadiusIntegrable hDensityIntegrable hDensityLower
  have hRadiusFTC := radius_v_integral hSource hui hu0 hua.le hab hb0
  have hMassDifferenceLower :
      κ * A ^ 2 / 8 * (F.r u b - F.r u a) ≤ F.m u b - F.m u a := by
    calc
      κ * A ^ 2 / 8 * (F.r u b - F.r u a) =
          ∫ v in a..b, (κ * A ^ 2 / 8) * F.lambda u v := by
        rw [hRadiusFTC]
        exact (intervalIntegral.integral_const_mul (κ * A ^ 2 / 8)
          (F.lambda u)).symm
      _ ≤ ∫ v in a..b, density v := hIntegralLower
      _ = F.m u b - F.m u a := hFTC.symm
  have hStart : (u, a) ∈ Q.offAxis := ha
  have hStartRadius : 0 < F.r u a := hSource.2.1.2.2.2.2 (u, a) hStart
  have hMuNonneg := (hSource.2.2.1 (u, a) hStart.1).2.2.1
  rw [mu_eq_mass_ratio_on_domain hSource hStart.1] at hMuNonneg
  have hMassMul := mul_nonneg hMuNonneg hStartRadius.le
  rw [div_mul_cancel₀ _ (ne_of_gt hStartRadius)] at hMassMul
  have hStartMass : 0 ≤ F.m u a := by linarith only [hMassMul]
  linarith only [hMassDifferenceLower, hStartMass]

end ExtensionPrinciple.Proofs
