import ExtensionPrinciple.Proofs.WeightedAlphaRayIntegral
import ExtensionPrinciple.Proofs.WeightedAlphaForcingBounds
import ExtensionPrinciple.Proofs.IncomingRadiusWeights
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity
import ExtensionPrinciple.Proofs.InitialDataCalculus

/-! Uniform bound for the weighted alpha derivative, sourceTeX745–759.
The initial and forcing bounds are produced internally; BV52 stays explicit. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Uniform off-axis control of the weighted alpha derivative from the exact
integrating-factor identity, its source-derived initial bound, and the scalar
and geometry outputs. -/
theorem source_weightedAlphaDerivative_uniform_bound {ui ℓ Λ κ : ℝ}
    {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ (originalTriangle ui).offAxis,
      |weightedAlphaDerivative (originalTriangle ui) F p.1 p.2| ≤ K := by
  let Q := originalTriangle ui
  let hSource := hData.2.1
  have hℓ := hGeometry.1
  have hΛ := hGeometry.2.1
  have hκ := hGeometry.2.2.1
  obtain ⟨C, hCpos, hScalarBound⟩ := hScalar
  obtain ⟨P0, hP0pos, hInitial⟩ := initial_weightedAlphaDerivative_bound hData
  have hScalarRatioBound : ∀ q ∈ Q.points, |scalarRatio F q.1 q.2| ≤ C := by
    intro q hq
    have h := hScalarBound q hq
    have hAlphaNonneg := abs_nonneg (alphaRatio F q.1 q.2)
    have hPhiNonneg := abs_nonneg (F.phi q.1 q.2)
    linarith only [h, hAlphaNonneg, hPhiNonneg]
  let A := (Λ ^ 2 / κ) * C * (C ^ 2 + 3)
  let K := (Λ ^ 2 / ℓ ^ 2) * (P0 + C * (C ^ 2 + 3) / κ) + 1
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K, hKpos, ?_⟩
  intro p hp
  rcases (originalTriangle_offAxis_mem_iff ui p).mp hp with ⟨hui, huv, hv0⟩
  let u := p.1
  let v := p.2
  let I := Set.Icc ui u
  let z := fun s => weightedAlphaDerivative Q F s v / F.r s v
  let force := fun s => (F.lambda s v) ^ 2 * (-F.nu s v) /
      ((1 - mu F s v) * (F.r s v) ^ 2) *
        scalarRatio F s v * ((scalarRatio F s v) ^ 2 - 3 * mu F s v)
  let rho := fun s => -F.nu s v / (F.r s v) ^ 2
  have huv' : u < v := by dsimp [u, v]; exact huv
  have hv0' : v ≤ 0 := by dsimp [v]; exact hv0
  have hui' : ui ≤ u := by dsimp [u]; exact hui
  have hPoints : ∀ s ∈ I, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, hs.2.trans huv'.le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 huv') hv0', hv0'⟩
  have hOff : ∀ s ∈ I, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 huv', hv0'⟩
  have hSourceOriginal : Internal.SourceSolution Q F := hSource
  have hFTC := source_lapseWeightedAlpha_ray_integral hSourceOriginal hBV52
    hui' huv' hv0'
  have hAnti := source_radius_incoming_strictAntiOn_domain hSourceOriginal
    le_rfl hui' huv'.le hv0' (lt_of_lt_of_le huv' hv0')
  have hRadiusOrder : F.r u v ≤ F.r ui v := by
    exact hAnti.antitoneOn ⟨le_rfl, hui'⟩ ⟨hui', le_rfl⟩ hui'
  have hRPosU := hSource.2.1.2.2.2.2 (u, v) hp
  have hRPos0 := hSource.2.1.2.2.2.2 (ui, v)
    ((originalTriangle_offAxis_mem_iff ui (ui, v)).mpr
      ⟨le_rfl, lt_of_le_of_lt hui' huv', hv0'⟩)
  have hLambdaSignsU := hSource.2.2.1 (u, v) hp.1
  have hLambdaSigns0 := hSource.2.2.1 (ui, v)
    ((originalTriangle_mem_iff ui (ui, v)).mpr
      ⟨le_rfl, hui'.trans huv'.le,
        lt_of_le_of_lt hui' (lt_of_lt_of_le huv' hv0'), hv0'⟩)
  have hLambdaLowerU : ℓ ≤ F.lambda u v := (hGeometry.2.2.2.1 p hp.1).1
  have hLambdaUpperU : F.lambda u v ≤ Λ := (hGeometry.2.2.2.1 p hp.1).2.1
  have hLambdaUpper0 : F.lambda ui v ≤ Λ := by
    exact (hGeometry.2.2.2.1 (ui, v)
      ((originalTriangle_mem_iff ui (ui, v)).mpr
        ⟨le_rfl, hui'.trans huv'.le,
          lt_of_le_of_lt hui' (lt_of_lt_of_le huv' hv0'), hv0'⟩)).2.1
  have hP0 : |weightedAlphaDerivative Q F ui v| ≤ P0 :=
    hInitial v ⟨hui'.trans huv'.le, hv0'⟩
  have hPointForce : ∀ s ∈ I,
      |force s| ≤ A * rho s := by
    intro s hs
    have h := source_lapseWeightedAlpha_forcing_bound hSourceOriginal hGeometry
      hCpos.le hScalarRatioBound (hOff s hs)
    simpa [force, rho, A] using h
  have hLambdaJoint : ContinuousOn (fun q : Point => F.lambda q.1 q.2) Q.points :=
    hSource.1.1.continuousOn
  have hNuJoint : ContinuousOn (fun q : Point => F.nu q.1 q.2) Q.points :=
    hSource.1.2.1.continuousOn
  have hRadiusJoint : ContinuousOn (fun q : Point => F.r q.1 q.2) Q.points :=
    hSource.2.1.1
  have hMuJoint : ContinuousOn (fun q : Point => mu F q.1 q.2) Q.points :=
    hSource.2.1.2.2.1
  have hScalarJoint : ContinuousOn
      (fun q : Point => scalarRatio F q.1 q.2) Q.points :=
    (source_ratios_C1On hSourceOriginal).1.continuousOn
  have hCurve : ContinuousOn (fun s : ℝ => (s, v)) I :=
    continuousOn_id.prodMk continuousOn_const
  have hLambda : ContinuousOn (fun s => F.lambda s v) I :=
    hLambdaJoint.comp hCurve hPoints
  have hNu : ContinuousOn (fun s => F.nu s v) I :=
    hNuJoint.comp hCurve hPoints
  have hRadius : ContinuousOn (fun s => F.r s v) I :=
    hRadiusJoint.comp hCurve hPoints
  have hMu : ContinuousOn (fun s => mu F s v) I :=
    hMuJoint.comp hCurve hPoints
  have hScalar : ContinuousOn (fun s => scalarRatio F s v) I :=
    hScalarJoint.comp hCurve hPoints
  have hRhoContinuous : ContinuousOn rho I := by
    dsimp [rho]
    refine hNu.neg.div (hRadius.pow 2) ?_
    intro s hs
    exact pow_ne_zero 2 (ne_of_gt (hSource.2.1.2.2.2.2 (s, v) (hOff s hs)))
  have hDen : ContinuousOn
      (fun s => (1 - mu F s v) * (F.r s v) ^ 2) I :=
    (continuousOn_const.sub hMu).mul (hRadius.pow 2)
  have hNum : ContinuousOn
      (fun s => (F.lambda s v) ^ 2 * (-F.nu s v)) I :=
    (hLambda.pow 2).mul hNu.neg
  have hFrac : ContinuousOn
      (fun s => (F.lambda s v) ^ 2 * (-F.nu s v) /
        ((1 - mu F s v) * (F.r s v) ^ 2)) I := by
    refine hNum.div hDen ?_
    intro s hs
    have hsSign := hSource.2.2.1 (s, v) (hOff s hs).1
    have hsRadius := hSource.2.1.2.2.2.2 (s, v) (hOff s hs)
    exact ne_of_gt (mul_pos (sub_pos.mpr hsSign.2.2.2) (sq_pos_of_pos hsRadius))
  have hPoly : ContinuousOn
      (fun s => scalarRatio F s v *
        ((scalarRatio F s v) ^ 2 - 3 * mu F s v)) I :=
    hScalar.mul (hScalar.pow 2 |>.sub (continuousOn_const.mul hMu))
  have hForceContinuous : ContinuousOn force I := by
    have hGrouped : ContinuousOn (fun s => force s) I := by
      have hProduct := hFrac.mul hPoly
      have hEq : (fun s => force s) = fun s =>
          ((F.lambda s v) ^ 2 * (-F.nu s v) /
            ((1 - mu F s v) * (F.r s v) ^ 2)) *
              (scalarRatio F s v *
                ((scalarRatio F s v) ^ 2 - 3 * mu F s v)) := by
        funext s
        simp only [force]
        ring
      rw [hEq]
      exact hProduct
    exact hGrouped
  have hAbsIntegrable : IntervalIntegrable (fun s => |force s|) volume ui u :=
    hForceContinuous.abs.intervalIntegrable_of_Icc hui'
  have hUpperIntegrable : IntervalIntegrable (fun s => A * rho s) volume ui u :=
    (continuousOn_const.mul hRhoContinuous).intervalIntegrable_of_Icc hui'
  have hMono := intervalIntegral.integral_mono_on hui' hAbsIntegrable hUpperIntegrable hPointForce
  have hForceNorm : |∫ s in ui..u, force s| ≤ ∫ s in ui..u, |force s| := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm (f := force) (μ := volume) hui')
  have hRhoIntegral := selectedRay_inverse_square_integral hSourceOriginal hui' huv' hv0'
  have hRhoIntegralUpper : (∫ s in ui..u, rho s) ≤ (F.r u v)⁻¹ := by
    rw [hRhoIntegral]
    have hInv0 : 0 ≤ (F.r ui v)⁻¹ := (inv_pos.mpr hRPos0).le
    linarith only [hInv0]
  have hForceIntegral : |∫ s in ui..u, force s| ≤ A / F.r u v := by
    calc
      |∫ s in ui..u, force s| ≤ ∫ s in ui..u, |force s| := hForceNorm
      _ ≤ ∫ s in ui..u, A * rho s := hMono
      _ = A * ∫ s in ui..u, rho s := by
        exact intervalIntegral.integral_const_mul A rho
      _ ≤ A * (F.r u v)⁻¹ := mul_le_mul_of_nonneg_left hRhoIntegralUpper hApos.le
      _ = A / F.r u v := by
        rw [div_eq_mul_inv]
  let ZU := z u
  let Z0 := z ui
  have hEquation : (F.lambda u v)^2 * ZU - (F.lambda ui v)^2 * Z0 =
      ∫ s in ui..u, force s := by
    simpa [ZU, Z0, z, force, Q] using hFTC
  have hEquationAdd : (F.lambda u v)^2 * ZU =
      (F.lambda ui v)^2 * Z0 + ∫ s in ui..u, force s := by
    linarith only [hEquation]
  have hEquationAbs : |(F.lambda u v)^2 * ZU| ≤
      (F.lambda ui v)^2 * |Z0| + |∫ s in ui..u, force s| := by
    rw [hEquationAdd]
    calc
      |(F.lambda ui v)^2 * Z0 + ∫ s in ui..u, force s| ≤
          |(F.lambda ui v)^2 * Z0| + |∫ s in ui..u, force s| := abs_add_le _ _
      _ = (F.lambda ui v)^2 * |Z0| + |∫ s in ui..u, force s| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hScaleEq : |weightedAlphaDerivative Q F u v| =
      (F.r u v / (F.lambda u v)^2) * |(F.lambda u v)^2 * ZU| := by
    have hVal : weightedAlphaDerivative Q F u v =
        (F.r u v / (F.lambda u v)^2) * ((F.lambda u v)^2 * ZU) := by
      dsimp [ZU, z]
      field_simp [ne_of_gt hRPosU, ne_of_gt hLambdaSignsU.1]
    rw [hVal, abs_mul, abs_of_nonneg
      (div_nonneg hRPosU.le (sq_nonneg (F.lambda u v)))]
  have hFactorU : F.r u v / (F.lambda u v)^2 ≤ F.r u v / ℓ^2 := by
    have hLower := (hGeometry.2.2.2.1 p hp.1).1
    have hSq : ℓ ^ 2 ≤ (F.lambda u v) ^ 2 := pow_le_pow_left₀ hℓ.le hLower 2
    exact div_le_div₀ hRPosU.le le_rfl (sq_pos_of_pos hℓ) hSq
  have hFactorInitial : F.r u v / (F.lambda u v)^2 ≤ F.r ui v / ℓ^2 := by
    have hLower := (hGeometry.2.2.2.1 p hp.1).1
    have hSq : ℓ ^ 2 ≤ (F.lambda u v) ^ 2 := pow_le_pow_left₀ hℓ.le hLower 2
    apply (div_le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le hℓ hLower))
      (sq_pos_of_pos hℓ)).mpr
    calc
      F.r u v * ℓ ^ 2 ≤ F.r ui v * ℓ ^ 2 :=
        mul_le_mul_of_nonneg_right hRadiusOrder (sq_nonneg ℓ)
      _ ≤ F.r ui v * (F.lambda u v) ^ 2 :=
        mul_le_mul_of_nonneg_left hSq hRPos0.le
  have hLambda0Sq : (F.lambda ui v) ^ 2 ≤ Λ ^ 2 := by
    exact pow_le_pow_left₀ hLambdaSigns0.1.le hLambdaUpper0 2
  have hZ0Bound : |Z0| ≤ P0 / F.r ui v := by
    dsimp [Z0, z]
    rw [abs_div, abs_of_pos hRPos0]
    exact div_le_div_of_nonneg_right hP0 (le_of_lt hRPos0)
  have hInitialTerm :
      (F.r u v / (F.lambda u v) ^ 2) *
          ((F.lambda ui v) ^ 2 * |Z0|) ≤ (Λ ^ 2 / ℓ ^ 2) * P0 := by
    have hInner := mul_le_mul hLambda0Sq hZ0Bound (abs_nonneg _) (sq_nonneg Λ)
    calc
      (F.r u v / (F.lambda u v) ^ 2) *
          ((F.lambda ui v) ^ 2 * |Z0|) ≤
        (F.r ui v / ℓ ^ 2) * (Λ ^ 2 * (P0 / F.r ui v)) :=
          mul_le_mul hFactorInitial hInner (mul_nonneg (sq_nonneg _) (abs_nonneg _))
            (div_nonneg hRPos0.le (sq_nonneg ℓ))
      _ = (Λ ^ 2 / ℓ ^ 2) * P0 := by
        field_simp [ne_of_gt hRPos0, ne_of_gt hℓ]
  have hForcingTerm :
      (F.r u v / (F.lambda u v) ^ 2) * |∫ s in ui..u, force s| ≤ A / ℓ ^ 2 := by
    have hScale : F.r u v / (F.lambda u v) ^ 2 ≤ F.r u v / ℓ ^ 2 := hFactorU
    calc
      (F.r u v / (F.lambda u v) ^ 2) * |∫ s in ui..u, force s| ≤
          (F.r u v / ℓ ^ 2) * (A / F.r u v) :=
        mul_le_mul hScale hForceIntegral (abs_nonneg _)
          (div_nonneg hRPosU.le (sq_nonneg ℓ))
      _ = A / ℓ ^ 2 := by
        field_simp [ne_of_gt hRPosU, ne_of_gt hℓ]
  have hFinal : |weightedAlphaDerivative Q F u v| ≤
      (Λ ^ 2 / ℓ ^ 2) * (P0 + C * (C ^ 2 + 3) / κ) := by
    rw [hScaleEq]
    calc
      (F.r u v / (F.lambda u v) ^ 2) *
          |(F.lambda u v) ^ 2 * ZU| ≤
        (F.r u v / (F.lambda u v) ^ 2) *
          ((F.lambda ui v) ^ 2 * |Z0| + |∫ s in ui..u, force s|) :=
        mul_le_mul_of_nonneg_left hEquationAbs
          (div_nonneg hRPosU.le (sq_nonneg _))
      _ = (F.r u v / (F.lambda u v) ^ 2) *
          ((F.lambda ui v) ^ 2 * |Z0|) +
            (F.r u v / (F.lambda u v) ^ 2) * |∫ s in ui..u, force s| := by ring
      _ ≤ (Λ ^ 2 / ℓ ^ 2) * P0 + A / ℓ ^ 2 :=
        add_le_add hInitialTerm hForcingTerm
      _ = (Λ ^ 2 / ℓ ^ 2) * (P0 + C * (C ^ 2 + 3) / κ) := by
        dsimp [A]
        ring
  dsimp [K]
  linarith only [hFinal]

end ExtensionPrinciple.Proofs
