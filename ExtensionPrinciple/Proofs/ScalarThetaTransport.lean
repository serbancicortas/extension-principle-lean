import ExtensionPrinciple.Proofs.ScalarLambdaFiniteComparison
import ExtensionPrinciple.Proofs.ScalarPhiTransverseComparison

/-! P04 transverse comparison of the concrete theta-U transport term.
Latest TeX632–659. The rectangular theta bound is conditional bootstrap
control, which the P04 width argument must prove rather than assume at root. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Combine the scalar and lapse comparisons in the theta transport equation. -/
theorem selectedWedge_thetaU_difference_bound
    {ui u vstar v ℓ Λ κ T : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGauge : InitialGauge ui (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2)
    (hTheta : ∀ s ∈ Set.Icc ui u, ∀ w ∈ Set.Icc v vstar, |F.theta s w| ≤ T) :
    |-F.lambda u v * F.zeta u v / F.r u v -
        (-F.lambda u vstar * F.zeta u vstar / F.r u vstar)| ≤
      4 * Λ * (-F.nu u vstar) * T * (vstar - v) / (F.r u vstar)^2 +
        ((2 * Λ^2 + Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ)) *
          (vstar - v) / F.r u vstar) * (|F.zeta u vstar| / F.r u vstar) := by
  have hW := selectedWedge_radius_geometry hSource hG hui huvstar hvstar huiv hvvstar hWidth
  have hp := hW.1.1
  have hpStar : (u, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
  have hR : 0 < F.r u vstar := hSource.2.1.2.2.2.2 _ hpStar
  have hLambdaPos : 0 < F.lambda u v := (hSource.2.2.1 _ hp).1
  have hLambdaUpper : F.lambda u v ≤ Λ := (hG.2.2.2.1 _ hp).2.1
  have hPhi := selectedWedge_scalarU_difference_bound hSource hG hui huvstar hvstar
    huiv hvvstar hWidth (hTheta u ⟨hui, le_rfl⟩)
  have hLambda := selectedWedge_lambda_difference_bound hSource hGauge hG
    hui huvstar hvstar huiv hvvstar hWidth hTheta
  have hA : |-F.lambda u v * (F.zeta u v / F.r u v - F.zeta u vstar / F.r u vstar)| ≤
      Λ * (4 * (-F.nu u vstar) * T * (vstar - v) / (F.r u vstar)^2 +
        (2 * Λ * (vstar - v) / F.r u vstar) * (|F.zeta u vstar| / F.r u vstar)) := by
    rw [abs_mul, abs_neg, abs_of_pos hLambdaPos]
    exact mul_le_mul hLambdaUpper hPhi (abs_nonneg _) hG.2.1.le
  have hB : |-(F.lambda u v - F.lambda u vstar) * (F.zeta u vstar / F.r u vstar)| ≤
      ((Λ * (4 * (T^2 / ℓ + 2 * Λ) / κ)) * (vstar - v) / F.r u vstar) *
        (|F.zeta u vstar| / F.r u vstar) := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_right hLambda (div_nonneg (abs_nonneg _) hR.le)
  have hSplit : -F.lambda u v * F.zeta u v / F.r u v -
      (-F.lambda u vstar * F.zeta u vstar / F.r u vstar) =
      -F.lambda u v * (F.zeta u v / F.r u v - F.zeta u vstar / F.r u vstar) +
        -(F.lambda u v - F.lambda u vstar) * (F.zeta u vstar / F.r u vstar) := by ring
  rw [hSplit]
  calc
    _ ≤ |-F.lambda u v * (F.zeta u v / F.r u v - F.zeta u vstar / F.r u vstar)| +
        |-(F.lambda u v - F.lambda u vstar) * (F.zeta u vstar / F.r u vstar)| := abs_add_le _ _
    _ ≤ _ := add_le_add hA hB
    _ = _ := by ring

end ExtensionPrinciple.Proofs
