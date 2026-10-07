import ExtensionPrinciple.Internal.BoundaryEnergy
import ExtensionPrinciple.Internal.ScalarBounds

/-! P20a endpoint energy control, latest TeX 1716–1718.
The constants are chosen from the already-produced uniform geometry and scalar
conclusions, before the cylinder and its boundary label are quantified. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_intrinsicBoundaryEnergy_uniform_bound
    {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F) :
    ∃ CQ : ℝ, 0 < CQ ∧
      ∀ (C : Internal.RadiusCylinder),
        Internal.IsRadiusCylinder (originalTriangle ui) F C →
        ∀ u ∈ Set.Icc C.a0 C.a1,
          Internal.intrinsicBoundaryEnergy F C u ≤ CQ * C.radius := by
  obtain ⟨Cscalar, hCscalarPos, hScalarBound⟩ := hScalar
  let CQ : ℝ := (Cscalar ^ 2 + |Real.log κ|) / 2 + 1
  have hCQpos : 0 < CQ := by
    dsimp [CQ]
    positivity
  refine ⟨CQ, hCQpos, ?_⟩
  intro C hC u hu
  have hκpos : 0 < κ := hGeometry.2.2.1
  have hRadiusPos : 0 < C.radius := hC.2.1
  have hBoundary := hC.2.2 u hu
  have hPoint : (u, C.boundary u) ∈ (originalTriangle ui).points := hBoundary.1.1
  have hGeomAt := hGeometry.2.2.2.1 (u, C.boundary u) hPoint
  have hMuMargin : κ ≤ 1 - mu F u (C.boundary u) := hGeomAt.2.2.1
  have hScalarAt : |scalarRatio F u (C.boundary u)| ≤ Cscalar := by
    have h := hScalarBound (u, C.boundary u) hPoint
    linarith only [h, abs_nonneg (alphaRatio F u (C.boundary u)),
      abs_nonneg (F.phi u (C.boundary u))]
  have hLog : -Real.log (1 - mu F u (C.boundary u)) ≤ |Real.log κ| := by
    have hMonotone := Real.log_le_log hκpos hMuMargin
    calc
      -Real.log (1 - mu F u (C.boundary u)) ≤ -Real.log κ := by linarith
      _ ≤ |Real.log κ| := neg_le_abs _
  have hBracket :
      (scalarRatio F u (C.boundary u)) ^ 2 -
          Real.log (1 - mu F u (C.boundary u)) ≤
        Cscalar ^ 2 + |Real.log κ| := by
    have hScalarSq : (scalarRatio F u (C.boundary u)) ^ 2 ≤ Cscalar ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg (scalarRatio F u (C.boundary u)))
          hCscalarPos.le).2 hScalarAt
    linarith only [hScalarSq, hLog]
  have hEnergy := mul_le_mul_of_nonneg_left hBracket (by positivity : 0 ≤ C.radius / 2)
  change C.radius / 2 *
      ((scalarRatio F u (C.boundary u)) ^ 2 -
        Real.log (1 - mu F u (C.boundary u))) ≤ CQ * C.radius
  dsimp [CQ]
  nlinarith only [hEnergy, hRadiusPos]

end ExtensionPrinciple.Proofs
