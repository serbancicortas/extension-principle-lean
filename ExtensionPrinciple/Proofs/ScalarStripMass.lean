import ExtensionPrinciple.Proofs.ScalarTransverseMassScalar
import ExtensionPrinciple.Proofs.GenericReducedIdentities

/-! P04 mass lower bound under a conditional final-strip theta witness.
Latest TeX 683–692. The width bootstrap and maximizer must supply the witness
internally; this is not a source or frozen-root premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem selectedStrip_mass_lower_bound
    {ui u a b ℓ Λ κ M : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (hua : u < a) (hab : a ≤ b) (hb0 : b ≤ 0)
    (hM : 0 ≤ M) (hTheta : ∀ w ∈ Set.Icc a b, M / 4 ≤ |F.theta u w|) :
    (κ * M^2 / (32 * Λ)) * (b - a) ≤ F.m u b := by
  let Q := originalTriangle ui
  let I := Set.Icc a b
  have hu0 : u < 0 := lt_of_lt_of_le (lt_of_lt_of_le hua hab) hb0
  have hPoints : ∀ w ∈ I, (u, w) ∈ Q.points := by
    intro w hw
    exact (originalTriangle_mem_iff ui (u,w)).mpr
      ⟨hui, hua.le.trans hw.1, hu0, hw.2.trans hb0⟩
  have hOff : ∀ w ∈ I, (u,w) ∈ Q.offAxis := by
    intro w hw
    exact ⟨hPoints w hw, lt_of_lt_of_le hua hw.1⟩
  have hMassCont : ContinuousOn (F.m u) I :=
    hSource.2.1.2.1.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  have hMuCont : ContinuousOn (fun w => mu F u w) I :=
    hSource.2.1.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  have hThetaCont : ContinuousOn (F.theta u) I :=
    hSource.1.2.2.2.1.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hPoints
  have hLambdaCont : ContinuousOn (F.lambda u) I :=
    hSource.1.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  let rhs : ℝ → ℝ := fun w =>
    (1 - mu F u w) * (F.theta u w)^2 / (2 * F.lambda u w)
  have hRhsCont : ContinuousOn rhs I :=
    ((continuousOn_const.sub hMuCont).mul (hThetaCont.pow 2)).div
      (continuousOn_const.mul hLambdaCont)
      (fun w hw => ne_of_gt (mul_pos (by norm_num) (hSource.2.2.1 _ (hPoints w hw)).1))
  have hLaw : MassVLaw Q F := by
    rcases hSource.2.2.2 with ⟨_, _, _, _, _, _, _, hMassV, _, _⟩
    exact hMassV
  have hFTC := intervalIntegral_of_hasVLaw hab hPoints hOff hMassCont hRhsCont hLaw
  have hLower : ∀ w ∈ I, κ * M^2 / (32 * Λ) ≤ rhs w := by
    intro w hw
    have hBounds := hG.2.2.2.1 _ (hPoints w hw)
    have hPos := (hSource.2.2.1 _ (hPoints w hw)).1
    have hThetaSq : (M / 4)^2 ≤ (F.theta u w)^2 := by
      have h := (sq_le_sq₀ (by positivity : 0 ≤ M / 4) (abs_nonneg _)).mpr (hTheta w hw)
      simpa only [sq_abs] using h
    have hNumerator : κ * (M / 4)^2 ≤ (1 - mu F u w) * (F.theta u w)^2 :=
      mul_le_mul hBounds.2.2.1 hThetaSq (sq_nonneg _) (hG.2.2.1.le.trans hBounds.2.2.1)
    have hDen : 2 * F.lambda u w ≤ 2 * Λ := by linarith [hBounds.2.1]
    have hMarginNonneg : 0 ≤ 1 - mu F u w := hG.2.2.1.le.trans hBounds.2.2.1
    have hRatio := div_le_div₀ (mul_nonneg hMarginNonneg (sq_nonneg (F.theta u w)))
      hNumerator (by positivity : 0 < 2 * F.lambda u w) hDen
    calc
      κ * M^2 / (32 * Λ) = κ * (M / 4)^2 / (2 * Λ) := by ring
      _ ≤ rhs w := hRatio
  have hIntegral := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (μ := volume)) (hRhsCont.intervalIntegrable_of_Icc hab) hLower
  have hIntegralLower : (κ * M^2 / (32 * Λ)) * (b-a) ≤ F.m u b - F.m u a := by
    rw [← hFTC] at hIntegral
    rw [intervalIntegral.integral_const] at hIntegral
    convert hIntegral using 1 <;> ring
  have hpA := hOff a ⟨le_rfl, hab⟩
  have hR : 0 < F.r u a := hSource.2.1.2.2.2.2 _ hpA
  have hRatio := mu_eq_mass_ratio_on_domain hSource hpA.1
  have hMuNonneg := (hSource.2.2.1 _ hpA.1).2.2.1
  rw [hRatio] at hMuNonneg
  have hMassNonneg : 0 ≤ F.m u a := by
    have hMassMul := mul_nonneg hMuNonneg hR.le
    rw [div_mul_cancel₀ _ (ne_of_gt hR)] at hMassMul
    linarith
  linarith

end ExtensionPrinciple.Proofs
