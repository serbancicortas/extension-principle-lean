import ExtensionPrinciple.Proofs.ThresholdLargeScalarComparison
import ExtensionPrinciple.Proofs.ScalarSignReversal

/-! Internal absolute-value branch at latest TeX1109–1111. Scalar sign
reversal is proved from the explicit source laws. Conditional branch
premises are discharged by the full threshold proof, never root assumptions. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_large_absolute_boundary_impossible
    {ui κ η K : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hη : 0 < η) (hK : 1 ≤ K) (c : ℝ)
    (hBudget : K * C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hInitial : η * C.radius ≤ |radiusCylinderChartShiftedBoundary F C c 0|)
    (hSmallObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      η^2/(16*K)*C.radius)
    (hEnergy : K*Internal.boundaryObservation F C c C.a0 C.a1 ≤ C.radius) :
    False := by
  by_cases hSign : 0 ≤ radiusCylinderChartShiftedBoundary F C c 0
  · rw [abs_of_nonneg hSign] at hInitial
    exact source_radiusCylinder_large_positive_boundary_impossible
      hSource hC hGeometry hκ hη hK c hBudget hInitial hSmallObservation hEnergy
  · rw [abs_of_neg (lt_of_not_ge hSign)] at hInitial
    have hNegSource := source_solution_negatedScalarFields hSource
    have hNegC : Internal.IsRadiusCylinder (originalTriangle ui) (negatedScalarFields F) C := hC
    have hNegGeometry : Internal.CylinderGeometry (originalTriangle ui)
        (negatedScalarFields F) C κ K := hGeometry
    have hNegInitial : η*C.radius ≤
        radiusCylinderChartShiftedBoundary (negatedScalarFields F) C (-c) 0 := by
      rw [chartShiftedBoundary_negatedScalarFields]
      exact hInitial
    have hNegObservation : Internal.boundaryObservation (negatedScalarFields F) C (-c) C.a0 C.a1 ≤
        η^2/(16*K)*C.radius := by
      rw [boundaryObservation_negatedScalarFields]
      exact hSmallObservation
    have hNegEnergy : K*Internal.boundaryObservation (negatedScalarFields F) C (-c) C.a0 C.a1 ≤
        C.radius := by
      rw [boundaryObservation_negatedScalarFields]
      exact hEnergy
    exact source_radiusCylinder_large_positive_boundary_impossible
      hNegSource hNegC hNegGeometry hκ hη hK (-c) hBudget
      hNegInitial hNegObservation hNegEnergy

end ExtensionPrinciple.Proofs
