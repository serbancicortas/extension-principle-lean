import ExtensionPrinciple.Proofs.SmallExteriorRayIntegral
import ExtensionPrinciple.Proofs.SmallExteriorForceIntegralBound

/-! Weighted-alpha control at the end of any small-exterior incoming segment,
source TeX 1764–1777. BV52 remains an explicit input, and the mass-ratio
smallness premise is local to the displayed actual segment. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The exact integrating-factor identity and the source-derived forcing
integral estimate yield a uniform weighted-alpha endpoint bound. -/
theorem source_smallExterior_weightedAlpha_ray_bound
    {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F)
    (hInterpolation : Internal.RadialInterpolationConclusion ui F) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε a b v : ℝ}, 0 ≤ ε → ui ≤ a → a ≤ b → b < v → v ≤ 0 →
      (∀ s ∈ Set.Icc a b, mu F s v ≤ ε) →
      |weightedAlphaDerivative (originalTriangle ui) F b v| ≤
        C * (F.r b v / F.r a v + ε) := by
  let hSource := hData.2.1
  obtain ⟨D, hDpos, hForcingBound⟩ :=
    source_smallExterior_lapseWeightedAlpha_forcing_integral_bound
      hData hGeometry hScalar hInterpolation
  obtain ⟨Kp, hKpPos, hPBound⟩ := hInterpolation
  have hℓpos := hGeometry.1
  let C := (Λ ^ 2 * Kp + D) / ℓ ^ 2 + 1
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro ε a b v hε huiA hab hbv hv0 hMuSmall
  let Q := originalTriangle ui
  let P := weightedAlphaDerivative Q F
  let z := fun s : ℝ => P s v / F.r s v
  let force := fun s : ℝ =>
    (F.lambda s v)^2 * (-F.nu s v) /
      ((1 - mu F s v) * (F.r s v)^2) *
        scalarRatio F s v * ((scalarRatio F s v)^2 - 3 * mu F s v)
  have hAPoint : (a, v) ∈ Q.points := by
    exact (originalTriangle_mem_iff ui (a, v)).mpr
      ⟨huiA, hab.trans hbv.le,
        lt_of_lt_of_le (lt_of_le_of_lt hab hbv) hv0, hv0⟩
  have hBPoint : (b, v) ∈ Q.points := by
    exact (originalTriangle_mem_iff ui (b, v)).mpr
      ⟨huiA.trans hab, hbv.le, lt_of_lt_of_le hbv hv0, hv0⟩
  have hAOff : (a, v) ∈ Q.offAxis := by
    exact (originalTriangle_offAxis_mem_iff ui (a, v)).mpr
      ⟨huiA, lt_of_le_of_lt hab hbv, hv0⟩
  have hBOff : (b, v) ∈ Q.offAxis := by
    exact (originalTriangle_offAxis_mem_iff ui (b, v)).mpr
      ⟨huiA.trans hab, hbv, hv0⟩
  have hRadiusA : 0 < F.r a v := hSource.2.1.2.2.2.2 (a, v) hAOff
  have hRadiusB : 0 < F.r b v := hSource.2.1.2.2.2.2 (b, v) hBOff
  have hLambdaSignsA := hSource.2.2.1 (a, v) hAPoint
  have hLambdaSignsB := hSource.2.2.1 (b, v) hBPoint
  have hLambdaBoundsA := hGeometry.2.2.2.1 (a, v) hAPoint
  have hLambdaBoundsB := hGeometry.2.2.2.1 (b, v) hBPoint
  have hLambdaASq : (F.lambda a v)^2 ≤ Λ^2 :=
    pow_le_pow_left₀ hLambdaSignsA.1.le hLambdaBoundsA.2.1 2
  have hLambdaBSq : ℓ^2 ≤ (F.lambda b v)^2 :=
    pow_le_pow_left₀ hℓpos.le hLambdaBoundsB.1 2
  have hRatioNonneg : 0 ≤ F.r b v / F.r a v :=
    div_nonneg hRadiusB.le hRadiusA.le
  have hRatioDropLeOne : F.r b v * ((F.r b v)⁻¹ - (F.r a v)⁻¹) ≤ 1 := by
    have hIdentity : F.r b v * ((F.r b v)⁻¹ - (F.r a v)⁻¹) =
        1 - F.r b v / F.r a v := by
      field_simp [ne_of_gt hRadiusA, ne_of_gt hRadiusB]
    rw [hIdentity]
    exact sub_le_self 1 hRatioNonneg
  have hPAtA : |P a v| ≤ Kp := (hPBound (a, v) hAPoint).1
  have hThetaA : |z a| ≤ Kp / F.r a v := by
    dsimp [z, P]
    rw [abs_div, abs_of_pos hRadiusA]
    exact div_le_div_of_nonneg_right hPAtA hRadiusA.le
  have hInitialTerm :
      (F.lambda a v)^2 * |z a| ≤ Λ^2 * Kp / F.r a v := by
    have hProduct := mul_le_mul hLambdaASq hThetaA
      (abs_nonneg _) (sq_nonneg Λ)
    calc
      (F.lambda a v)^2 * |z a| ≤ Λ^2 * (Kp / F.r a v) := hProduct
      _ = Λ^2 * Kp / F.r a v := by ring
  have hFTC := source_smallExterior_lapseWeightedAlpha_ray_integral
    hSource hBV52 huiA hab hbv hv0
  have hForcing := hForcingBound hε huiA hab hbv hv0 hMuSmall
  have hLambdaBPos : 0 < F.lambda b v := hLambdaSignsB.1
  have hFactorNonneg : 0 ≤ F.r b v / (F.lambda b v)^2 :=
    div_nonneg hRadiusB.le (sq_nonneg _)
  have hFactorBound : F.r b v / (F.lambda b v)^2 ≤ F.r b v / ℓ^2 :=
    div_le_div₀ hRadiusB.le le_rfl (sq_pos_of_pos hℓpos) hLambdaBSq
  have hEquation : (F.lambda b v)^2 * z b - (F.lambda a v)^2 * z a =
      ∫ s in a..b, force s := by
    simpa [z, P, force, Q] using hFTC
  have hEquationAdd : (F.lambda b v)^2 * z b =
      (F.lambda a v)^2 * z a + ∫ s in a..b, force s := by
    linarith only [hEquation]
  have hEquationAbs : |(F.lambda b v)^2 * z b| ≤
      (F.lambda a v)^2 * |z a| + |∫ s in a..b, force s| := by
    rw [hEquationAdd]
    calc
      |(F.lambda a v)^2 * z a + ∫ s in a..b, force s| ≤
          |(F.lambda a v)^2 * z a| + |∫ s in a..b, force s| := abs_add_le _ _
      _ = (F.lambda a v)^2 * |z a| + |∫ s in a..b, force s| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hScaleEq : |P b v| =
      (F.r b v / (F.lambda b v)^2) * |(F.lambda b v)^2 * z b| := by
    have hValue : P b v =
        (F.r b v / (F.lambda b v)^2) * ((F.lambda b v)^2 * z b) := by
      dsimp [z, P]
      field_simp [ne_of_gt hRadiusB, ne_of_gt hLambdaBPos]
    rw [hValue, abs_mul, abs_of_nonneg hFactorNonneg]
  have hInitialEstimate :
      (F.r b v / (F.lambda b v)^2) * ((F.lambda a v)^2 * |z a|) ≤
        (Λ^2 * Kp / ℓ^2) * (F.r b v / F.r a v) := by
    calc
      _ ≤ (F.r b v / ℓ^2) * ((F.lambda a v)^2 * |z a|) :=
        mul_le_mul_of_nonneg_right hFactorBound
          (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      _ ≤ (F.r b v / ℓ^2) * (Λ^2 * Kp / F.r a v) :=
        mul_le_mul_of_nonneg_left hInitialTerm
          (div_nonneg hRadiusB.le (sq_nonneg ℓ))
      _ = (Λ^2 * Kp / ℓ^2) * (F.r b v / F.r a v) := by
        ring
  have hForcingEstimate :
      (F.r b v / (F.lambda b v)^2) * |∫ s in a..b, force s| ≤
        D * ε / ℓ^2 := by
    calc
      _ ≤ (F.r b v / ℓ^2) * |∫ s in a..b, force s| :=
        mul_le_mul_of_nonneg_right hFactorBound (abs_nonneg _)
      _ ≤ (F.r b v / ℓ^2) *
          (D * ε * ((F.r b v)⁻¹ - (F.r a v)⁻¹)) :=
        mul_le_mul_of_nonneg_left hForcing (div_nonneg hRadiusB.le (sq_nonneg ℓ))
      _ = D * ε / ℓ^2 *
          (F.r b v * ((F.r b v)⁻¹ - (F.r a v)⁻¹)) := by
        ring
      _ ≤ D * ε / ℓ^2 * 1 :=
        mul_le_mul_of_nonneg_left hRatioDropLeOne
          (div_nonneg (mul_nonneg hDpos.le hε) (sq_nonneg ℓ))
      _ = D * ε / ℓ^2 := by ring
  have hEndpoint : |P b v| ≤
      (Λ^2 * Kp / ℓ^2) * (F.r b v / F.r a v) + D * ε / ℓ^2 := by
    rw [hScaleEq]
    calc
      (F.r b v / (F.lambda b v)^2) * |(F.lambda b v)^2 * z b| ≤
          (F.r b v / (F.lambda b v)^2) *
            ((F.lambda a v)^2 * |z a| + |∫ s in a..b, force s|) :=
        mul_le_mul_of_nonneg_left hEquationAbs hFactorNonneg
      _ = (F.r b v / (F.lambda b v)^2) * ((F.lambda a v)^2 * |z a|) +
            (F.r b v / (F.lambda b v)^2) * |∫ s in a..b, force s| := by ring
      _ ≤ (Λ^2 * Kp / ℓ^2) * (F.r b v / F.r a v) + D * ε / ℓ^2 :=
        add_le_add hInitialEstimate hForcingEstimate
  have hCoeff1 : Λ^2 * Kp / ℓ^2 ≤ C := by
    dsimp [C]
    rw [add_div]
    linarith only [div_nonneg hDpos.le (sq_nonneg ℓ)]
  have hCoeff2 : D / ℓ^2 ≤ C := by
    dsimp [C]
    rw [add_div]
    linarith only
      [div_nonneg (mul_nonneg (sq_nonneg Λ) hKpPos.le) (sq_nonneg ℓ)]
  calc
    |P b v| ≤ (Λ^2 * Kp / ℓ^2) * (F.r b v / F.r a v) + D * ε / ℓ^2 :=
      hEndpoint
    _ ≤ C * (F.r b v / F.r a v) + C * ε := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hCoeff1 hRatioNonneg
      · calc
          D * ε / ℓ^2 = (D / ℓ^2) * ε := by ring
          _ ≤ C * ε := mul_le_mul_of_nonneg_right hCoeff2 hε
    _ = C * (F.r b v / F.r a v + ε) := by ring

end ExtensionPrinciple.Proofs
