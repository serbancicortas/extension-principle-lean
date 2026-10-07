import ExtensionPrinciple.Proofs.ThresholdObservationConstants
import ExtensionPrinciple.Proofs.ThresholdQuantitativeOrders
import ExtensionPrinciple.Proofs.ThresholdDeficitScale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Scalar rescaling of the threshold orders, latest TeX 1505–1514.
The coefficient and lower cutoff depend only on κ and K and are selected
before the large scale ell. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The κ,K-only threshold orders after setting ε=B/ell. -/
theorem threshold_scaled_observation_orders
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ D ellMin : ℝ, 0 < D ∧ 64 ≤ ellMin ∧
      ∀ ell : ℝ, ellMin ≤ ell →
        let A := 2 + κ⁻¹
        let B := κ / (2 * A)
        let δ := κ / 8
        let c0 := thresholdPreliminaryFluxConstant δ
        let ε := B / ell
        let Cε := thresholdObservationDuration δ K ε
        let η := thresholdObservationAmplitude c0 ε Cε
        let e := thresholdObservationScale c0 ε K Cε η
        let H := 2 * Cε
        0 < ε ∧ ε < 1 ∧ H ≤ D * (1 + Real.log ell) ∧
          1 / (D * ell^2 * (1 + Real.log ell)^2) ≤ e * ell := by
  let A : ℝ := 2 + κ⁻¹
  let B : ℝ := κ / (2 * A)
  let δ : ℝ := κ / 8
  let c0 : ℝ := thresholdPreliminaryFluxConstant δ
  let Corder : ℝ := thresholdObservationOrderCoefficient δ c0 K
  let Clog : ℝ := 1 + |Real.log B|
  let D : ℝ := max (2 * Corder * Clog)
      (Corder * Clog^2 / B^3) + 1
  let ellMin : ℝ := max 64 (2 * B)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc0 : 0 < c0 := by
    exact (threshold_preliminary_flux_constant_bounds hδ).1
  have hOrders := thresholdObservationConstants_quantitative_orders hδ hc0 hK
  have hCorder : 0 < Corder := by
    change 0 < thresholdObservationOrderCoefficient δ c0 K
    exact hOrders.1
  have hClog : 0 < Clog := by
    dsimp [Clog]
    positivity
  have hDleft : 2 * Corder * Clog ≤ D := by
    dsimp [D]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right (by norm_num))
  have hDright : Corder * Clog^2 / B^3 ≤ D := by
    dsimp [D]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (by norm_num))
  have hDpos : 0 < D := by
    have hMax : 0 < max (2 * Corder * Clog) (Corder * Clog^2 / B^3) :=
      lt_max_of_lt_left (by positivity)
    dsimp [D]
    linarith
  have hEllMin : 64 ≤ ellMin := by
    dsimp [ellMin]
    exact le_max_left _ _
  refine ⟨D, ellMin, hDpos, hEllMin, ?_⟩
  intro ell hEll
  let ε : ℝ := B / ell
  let Cε : ℝ := thresholdObservationDuration δ K ε
  let η : ℝ := thresholdObservationAmplitude c0 ε Cε
  let e : ℝ := thresholdObservationScale c0 ε K Cε η
  let H : ℝ := 2 * Cε
  have hEll64 : 64 ≤ ell := hEllMin.trans hEll
  have hEllPos : 0 < ell := by linarith
  have hLogEll : 0 ≤ Real.log ell := Real.log_nonneg (by linarith)
  have hY : 0 < 1 + Real.log ell := by linarith
  have hEpsPos : 0 < ε := by
    dsimp [ε]
    exact div_pos hB hEllPos
  have hEpsLt : ε < 1 := by
    have hTwoB : 0 < 2 * B := by positivity
    have hScale : 2 * B ≤ ell := (le_max_right _ _).trans hEll
    dsimp [ε]
    rw [div_lt_one hEllPos]
    linarith
  have hLogSplit : Real.log ε = Real.log B - Real.log ell := by
    dsimp [ε]
    rw [Real.log_div (ne_of_gt hB) (ne_of_gt hEllPos)]
  have hAbsSplit : |Real.log ε| ≤ |Real.log B| + Real.log ell := by
    rw [hLogSplit]
    apply abs_le.mpr
    constructor
    · have hu : -|Real.log B| ≤ Real.log B := neg_abs_le _
      have hv : -Real.log ell ≤ Real.log ell := by linarith
      linarith
    · have hu : Real.log B ≤ |Real.log B| := le_abs_self _
      have hv : -Real.log ell ≤ Real.log ell := by linarith
      linarith
  have hX : 1 + |Real.log ε| ≤ Clog * (1 + Real.log ell) := by
    calc
      1 + |Real.log ε| ≤ (1 + |Real.log B|) + Real.log ell := by
        linarith
      _ ≤ Clog * (1 + Real.log ell) := by
        dsimp [Clog]
        have hCross := mul_nonneg (abs_nonneg (Real.log B)) hLogEll
        nlinarith only [hCross]
  have hXnonneg : 0 ≤ 1 + |Real.log ε| := by positivity
  have hYnonneg : 0 ≤ 1 + Real.log ell := le_of_lt hY
  have hCεOrders := hOrders.2 ε hEpsPos hEpsLt
  have hDuration : Cε ≤ Corder * (1 + |Real.log ε|) := by
    change thresholdObservationDuration δ K ε ≤
      thresholdObservationOrderCoefficient δ c0 K * (1 + |Real.log ε|)
    exact hCεOrders.1
  have hScale :
      ε^3 / (Corder * (1 + |Real.log ε|)^2) ≤ e := by
    change ε^3 /
      (thresholdObservationOrderCoefficient δ c0 K * (1 + |Real.log ε|)^2) ≤
      thresholdObservationScale c0 ε K
        (thresholdObservationDuration δ K ε)
        (thresholdObservationAmplitude c0 ε (thresholdObservationDuration δ K ε))
    exact hCεOrders.2
  have hCoeff : Corder * Clog^2 ≤ D * B^3 := by
    have hB3 : 0 < B^3 := by positivity
    exact (div_le_iff₀ hB3).mp hDright
  have hXupperNonneg : 0 ≤ Clog * (1 + Real.log ell) := by positivity
  have hXsq : (1 + |Real.log ε|)^2 ≤ (Clog * (1 + Real.log ell))^2 := by
    have hmul := mul_le_mul hX hX hXnonneg hXupperNonneg
    simpa only [pow_two] using hmul
  have hComp :
      Corder * (1 + |Real.log ε|)^2 ≤
        D * B^3 * (1 + Real.log ell)^2 := by
    calc
      Corder * (1 + |Real.log ε|)^2 ≤
          Corder * (Clog * (1 + Real.log ell))^2 :=
        mul_le_mul_of_nonneg_left hXsq hCorder.le
      _ = Corder * Clog^2 * (1 + Real.log ell)^2 := by ring
      _ ≤ D * B^3 * (1 + Real.log ell)^2 := by
        calc
          Corder * Clog^2 * (1 + Real.log ell)^2 ≤
              (D * B^3) * (1 + Real.log ell)^2 :=
            mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)
          _ = D * B^3 * (1 + Real.log ell)^2 := by ring
  have hDenRatio :
      1 / (D * ell^2 * (1 + Real.log ell)^2) ≤
        B^3 / (Corder * ell^2 * (1 + |Real.log ε|)^2) := by
    have hdenL : 0 < D * ell^2 * (1 + Real.log ell)^2 := by positivity
    have hdenR : 0 < Corder * ell^2 * (1 + |Real.log ε|)^2 := by positivity
    apply (div_le_div_iff₀ hdenL hdenR).2
    calc
      1 * (Corder * ell^2 * (1 + |Real.log ε|)^2) =
          Corder * ell^2 * (1 + |Real.log ε|)^2 := by ring
      _ =
          Corder * (1 + |Real.log ε|)^2 * ell^2 := by ring
      _ ≤ (D * B^3 * (1 + Real.log ell)^2) * ell^2 :=
        mul_le_mul_of_nonneg_right hComp (sq_nonneg ell)
      _ = B^3 * (D * ell^2 * (1 + Real.log ell)^2) := by ring
  have hScaleEll :
      (ε^3 / (Corder * (1 + |Real.log ε|)^2)) * ell ≤ e * ell :=
    mul_le_mul_of_nonneg_right hScale hEllPos.le
  have hRatioEq :
      B^3 / (Corder * ell^2 * (1 + |Real.log ε|)^2) =
        (ε^3 / (Corder * (1 + |Real.log ε|)^2)) * ell := by
    dsimp [ε]
    field_simp [ne_of_gt hEllPos]
    <;> ring
  refine ⟨hEpsPos, hEpsLt, ?_, ?_⟩
  · change H ≤ D * (1 + Real.log ell)
    calc
      2 * Cε ≤ 2 * (Corder * (1 + |Real.log ε|)) :=
        mul_le_mul_of_nonneg_left hDuration (by norm_num)
      _ ≤ 2 * (Corder * (Clog * (1 + Real.log ell))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hX hCorder.le
      _ = (2 * Corder * Clog) * (1 + Real.log ell) := by ring
      _ ≤ D * (1 + Real.log ell) :=
        mul_le_mul_of_nonneg_right hDleft hYnonneg
  · change 1 / (D * ell^2 * (1 + Real.log ell)^2) ≤ e * ell
    exact hDenRatio.trans (by rw [hRatioEq]; exact hScaleEll)

end ExtensionPrinciple.Proofs
