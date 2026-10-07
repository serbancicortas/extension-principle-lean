import ExtensionPrinciple.Proofs.WeightedAlphaBound

/-! P06: shared scalar/radial derivative constant for cubic interpolation,
sole latest TeX762–770. Bounds are produced from the proved weighted-alpha
estimate and scalar predecessor, rather than added to source assumptions. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- One constant controls the scalar value and weighted radial derivative on
all actual off-axis points, before any cone or interpolation interval is chosen. -/
theorem source_uniformWeightedScalarRatio_bound {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ p ∈ (originalTriangle ui).offAxis,
      |scalarRatio F p.1 p.2| +
        |F.r p.1 p.2 * radialDerivative (originalTriangle ui) F (scalarRatio F) p.1 p.2| ≤ C0 := by
  obtain ⟨P0,hP0,hPBound⟩ := source_weightedAlphaDerivative_uniform_bound hData hBV52 hGeometry hScalar
  obtain ⟨S,hS,hScalarBound⟩ := hScalar
  refine ⟨P0+2*S+1,by linarith only [hP0,hS],?_⟩
  intro p hp
  have hSum := hScalarBound p hp.1
  have hT : |scalarRatio F p.1 p.2| ≤ S := by
    have hA := abs_nonneg (alphaRatio F p.1 p.2)
    have hPhi := abs_nonneg (F.phi p.1 p.2)
    linarith only [hSum,hA,hPhi]
  have hP := hPBound p hp
  have hIdentity := source_weightedScalarRatio_identity hData.2.1 hp
  have hDifference : |weightedAlphaDerivative (originalTriangle ui) F p.1 p.2 -
      scalarRatio F p.1 p.2| ≤ |weightedAlphaDerivative (originalTriangle ui) F p.1 p.2| +
        |scalarRatio F p.1 p.2| := by
    simpa only [sub_zero,zero_sub,abs_neg] using
      abs_sub_le (weightedAlphaDerivative (originalTriangle ui) F p.1 p.2) 0
        (scalarRatio F p.1 p.2)
  rw [hIdentity]
  linarith only [hDifference,hP,hT]

end ExtensionPrinciple.Proofs
