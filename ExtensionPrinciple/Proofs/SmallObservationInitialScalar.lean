import ExtensionPrinciple.Proofs.ThresholdAbsoluteScalarComparison

/-! The first small-observation contradiction step, latest TeX1165–1189.
The positive-kernel comparison is reused as calculus infrastructure, with
its amplitude threshold chosen from the actual initial mass. No mass-ratio
lower bound or threshold-observation theorem is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_initial_scalar
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0) :
    (radiusCylinderChartShiftedBoundary F C c 0)^2 <
      Internal.boundaryTrace C F.m C.a0*C.radius := by
  let M := Internal.boundaryTrace C F.m C.a0
  let η := Real.sqrt (M/C.radius)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hRatio : 0 < M/C.radius := div_pos hMass hC.2.1
  have hη : 0 < η := Real.sqrt_pos.2 hRatio
  have hSquare : η^2 = M/C.radius := Real.sq_sqrt hRatio.le
  have hScale : η^2*C.radius = M := by
    rw [hSquare]
    exact div_mul_cancel₀ M (ne_of_gt hC.2.1)
  have hAmplitudeSquare : (η*C.radius)^2 = M*C.radius := by
    rw [mul_pow,hSquare]
    field_simp [ne_of_gt hC.2.1]
  have hSmall : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      η^2/(16*K)*C.radius := by
    calc
      Internal.boundaryObservation F C c C.a0 C.a1 ≤ δ*M := hObservation
      _ ≤ (1/(16*K))*M := mul_le_mul_of_nonneg_right hδ hMass.le
      _ = η^2/(16*K)*C.radius := by rw [← hScale]; ring
  have hUntrapped : 2*M < C.radius := by
    have hFace := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
    have hMu := (hSource.2.2.1 _ hFace.1.1).2.2.2
    rw [mu_eq_mass_ratio_on hSource hFace.1.1,hFace.2] at hMu
    exact (div_lt_one hC.2.1).1 hMu
  have hEnergy : K*Internal.boundaryObservation F C c C.a0 C.a1 ≤ C.radius := by
    have hScaled := mul_le_mul_of_nonneg_left hSmall hKpos.le
    have hSimplify : K*(η^2/(16*K)*C.radius) = M/16 := by
      rw [← hScale]
      field_simp [ne_of_gt hKpos]
    rw [hSimplify] at hScaled
    linarith only [hScaled,hUntrapped,hC.2.1]
  by_contra hNot
  have hSquareLower := le_of_not_gt hNot
  have hInitial : η*C.radius ≤ |radiusCylinderChartShiftedBoundary F C c 0| := by
    have hAbsSquare := sq_abs (radiusCylinderChartShiftedBoundary F C c 0)
    have hηRadius := mul_pos hη hC.2.1
    nlinarith only [hSquareLower,hAmplitudeSquare,hAbsSquare,
      abs_nonneg (radiusCylinderChartShiftedBoundary F C c 0),hηRadius]
  exact source_radiusCylinder_large_absolute_boundary_impossible
    hSource hC hGeometry hκ hη hK c hBudget hInitial hSmall hEnergy

end ExtensionPrinciple.Proofs
