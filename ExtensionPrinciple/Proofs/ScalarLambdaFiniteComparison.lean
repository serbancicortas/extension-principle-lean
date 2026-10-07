import ExtensionPrinciple.Proofs.ScalarLambdaComparison
import ExtensionPrinciple.Proofs.BoundedExponentialCalculus

/-! Finite lapse comparison from the logarithmic estimate, latest TeX 624–630.
No smallness assumption is imposed on the logarithmic difference. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The ordinary lapse difference follows from the logarithmic comparison and
uniform endpoint lapse bounds. -/
theorem selectedWedge_lambda_difference_bound
    {ui u vstar v ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGauge : InitialGauge ui (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2)
    (hTheta : ∀ s ∈ Set.Icc ui u, ∀ w ∈ Set.Icc v vstar,
      |F.theta s w| ≤ T) :
    |F.lambda u v - F.lambda u vstar| ≤
      (Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ)) * (vstar - v) / F.r u vstar := by
  have hWedge := selectedWedge_radius_geometry hSource hG hui huvstar hvstar
    huiv hvvstar hWidth
  have hpStar : (u, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
  have hSignsU := hSource.2.2.1 (u, v) hWedge.1.1
  have hSignsStar := hSource.2.2.1 (u, vstar) hpStar.1
  have hBoundsU := hG.2.2.2.1 (u, v) hWedge.1.1
  have hBoundsStar := hG.2.2.2.1 (u, vstar) hpStar.1
  have hLambdaPosU : 0 < F.lambda u v := hSignsU.1
  have hLambdaPosStar : 0 < F.lambda u vstar := hSignsStar.1
  have hLambdaUpperU : F.lambda u v ≤ Λ := hBoundsU.2.1
  have hLambdaUpperStar : F.lambda u vstar ≤ Λ := hBoundsStar.2.1
  have hExpBound := abs_exp_sub_le_of_endpoint_bounds
    (a := Real.log (F.lambda u v)) (b := Real.log (F.lambda u vstar)) (L := Λ)
    (by rw [Real.exp_log hLambdaPosU]; exact hLambdaUpperU)
    (by rw [Real.exp_log hLambdaPosStar]; exact hLambdaUpperStar)
  rw [Real.exp_log hLambdaPosU, Real.exp_log hLambdaPosStar] at hExpBound
  have hLog := selectedWedge_logLambda_difference_bound hSource hGauge hG
    hui huvstar hvstar huiv hvvstar hWidth hTheta
  calc
    |F.lambda u v - F.lambda u vstar| ≤
        Λ * |Real.log (F.lambda u v) - Real.log (F.lambda u vstar)| := hExpBound
    _ ≤ Λ * ((4 * (T^2 / ℓ + 2 * Λ) / κ) * (vstar - v) / F.r u vstar) :=
      mul_le_mul_of_nonneg_left hLog hG.2.1.le
    _ = (Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ)) * (vstar - v) / F.r u vstar := by ring

end ExtensionPrinciple.Proofs
