import ExtensionPrinciple.Proofs.LogarithmicScaleComparison
import ExtensionPrinciple.Proofs.ThresholdScaledOrders
import ExtensionPrinciple.Proofs.ThresholdObservationConstants
import ExtensionPrinciple.Proofs.ThresholdDeficitScale
import Mathlib.Tactic

/-! Scalar scale selection at latest TeX 1505–1519. The observation
threshold and its duration are the literal P11 constants; the coefficient
χ is an ordinary nonnegative scalar to be supplied by the source consumer. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Choose the small scalar scale so the error profile is dominated by the
quantitative observation lower bound. All choices depend only on κ, K, χ,
and the prescribed lower cutoff. -/
theorem exists_small_mass_observation_scale
    {κ K χ ell₀ : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hχ : 0 ≤ χ) :
    ∃ ell D : ℝ, max 64 ell₀ ≤ ell ∧ 0 < D ∧
      let A := 2 + κ⁻¹
      let B := κ / (2 * A)
      let δ := κ / 8
      let c0 := thresholdPreliminaryFluxConstant δ
      let ε := B / ell
      let Cε := thresholdObservationDuration δ K ε
      let η := thresholdObservationAmplitude c0 ε Cε
      let e := thresholdObservationScale c0 ε K Cε η
      let H := 2 * Cε
      let q := 1 / (D * ell^2 * (1 + Real.log ell)^2)
      0 < ε ∧ ε < 1 ∧ 0 < H ∧ 0 < q ∧ q ≤ e * ell ∧
        χ * H / ell^3 < q / 4 := by
  let A : ℝ := 2 + κ⁻¹
  let B : ℝ := κ / (2 * A)
  let δ : ℝ := κ / 8
  let c0 : ℝ := thresholdPreliminaryFluxConstant δ
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc0 : 0 < c0 := (threshold_preliminary_flux_constant_bounds hδ).1
  obtain ⟨D, ellMin, hD, hEllMin, hOrders⟩ :=
    threshold_scaled_observation_orders hκ hK
  let cutoff : ℝ := max ell₀ ellMin
  let Bscale : ℝ := max 1 (χ * D^2)
  have hBscale : 0 < Bscale := by
    dsimp [Bscale]
    exact lt_max_of_lt_left (by norm_num)
  have hScaleCoeff : χ * D^2 ≤ Bscale := by
    dsimp [Bscale]
    exact le_max_right _ _
  obtain ⟨ell, hEllProfile, hSmallProfile⟩ :=
    exists_large_logarithmic_scale (ell₀ := cutoff) hBscale
      (by norm_num : (0:ℝ) < 1/4)
  have h64 : 64 ≤ ell := by
    exact (le_max_left 64 cutoff).trans hEllProfile
  have hEll₀ : ell₀ ≤ ell := by
    exact (le_max_left ell₀ ellMin).trans
      ((le_max_right 64 cutoff).trans hEllProfile)
  have hEllMin' : ellMin ≤ ell := by
    exact (le_max_right ell₀ ellMin).trans
      ((le_max_right 64 cutoff).trans hEllProfile)
  have hEllPos : 0 < ell := by linarith
  let ε : ℝ := B / ell
  let Cε : ℝ := thresholdObservationDuration δ K ε
  let η : ℝ := thresholdObservationAmplitude c0 ε Cε
  let e : ℝ := thresholdObservationScale c0 ε K Cε η
  let H : ℝ := 2 * Cε
  let Y : ℝ := 1 + Real.log ell
  let q : ℝ := 1 / (D * ell^2 * Y^2)
  have hScaled := hOrders ell hEllMin'
  change 0 < ε ∧ ε < 1 ∧ H ≤ D * Y ∧ q ≤ e * ell at hScaled
  rcases hScaled with ⟨hε, hεOne, hH, hqScale⟩
  have hLogEll : 0 ≤ Real.log ell := Real.log_nonneg (by linarith)
  have hYpos : 0 < Y := by dsimp [Y]; linarith
  have hYnonneg : 0 ≤ Y := hYpos.le
  have hCεpos : 0 < Cε := by
    dsimp [Cε, thresholdObservationDuration]
    have hKplus : 0 < K + 1 := by linarith
    exact lt_of_lt_of_le hKplus (le_max_right _ _)
  have hHpos : 0 < H := by dsimp [H]; positivity
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hProfileBound :
      Bscale * Y^3 / ell < 1/4 := by
    change Bscale * (1 + Real.log ell)^3 / ell < 1/4 at hSmallProfile
    exact hSmallProfile
  have hCoefficientProfile :
      χ * D^2 * Y^3 / ell ≤ Bscale * Y^3 / ell := by
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hScaleCoeff (by positivity)
    · exact hEllPos.le
  have hFourRatio : (4 * χ * D^2 * Y^3) / ell < 1 := by
    calc
      (4 * χ * D^2 * Y^3) / ell = 4 * (χ * D^2 * Y^3 / ell) := by ring
      _ ≤ 4 * (Bscale * Y^3 / ell) :=
        mul_le_mul_of_nonneg_left hCoefficientProfile (by norm_num)
      _ < 4 * (1/4) := mul_lt_mul_of_pos_left hProfileBound (by norm_num)
      _ = 1 := by norm_num
  have hFour : 4 * χ * D^2 * Y^3 < ell := by
    simpa only [one_mul] using (div_lt_iff₀ hEllPos).mp hFourRatio
  have hDenRight : 0 < 4 * D * ell^2 * Y^2 := by positivity
  have hDominant :
      χ * (D * Y) / ell^3 < 1 / (4 * D * ell^2 * Y^2) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < ell^3) hDenRight).2
    calc
      χ * (D * Y) * (4 * D * ell^2 * Y^2) =
          (4 * χ * D^2 * Y^3) * ell^2 := by ring
      _ < ell * ell^2 := mul_lt_mul_of_pos_right hFour (sq_pos_of_pos hEllPos)
      _ = 1 * ell^3 := by ring
  have hqQuarter : q / 4 = 1 / (4 * D * ell^2 * Y^2) := by
    dsimp [q]
    field_simp [ne_of_gt hD, ne_of_gt hEllPos, ne_of_gt hYpos]
    <;> ring
  refine ⟨ell, D, max_le h64 hEll₀, hD, ?_⟩
  change 0 < ε ∧ ε < 1 ∧ 0 < H ∧ 0 < q ∧ q ≤ e * ell ∧
    χ * H / ell^3 < q / 4
  refine ⟨hε, hεOne, hHpos, hqpos, hqScale, ?_⟩
  have hErrorUpper : χ * H / ell^3 ≤ χ * (D * Y) / ell^3 := by
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ ell^3)
    exact mul_le_mul_of_nonneg_left hH hχ
  calc
    χ * H / ell^3 ≤ χ * (D * Y) / ell^3 := hErrorUpper
    _ < 1 / (4 * D * ell^2 * Y^2) := hDominant
    _ = q / 4 := hqQuarter.symm

end ExtensionPrinciple.Proofs
