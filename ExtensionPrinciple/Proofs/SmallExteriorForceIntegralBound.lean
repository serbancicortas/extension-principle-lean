import ExtensionPrinciple.Proofs.SmallExteriorForcingBound
import ExtensionPrinciple.Proofs.IncomingSubsegmentRadiusWeights

/-! Integrate the produced pointwise exterior forcing estimate on an arbitrary
actual incoming subsegment, source TeX 1759–1777. The small-mass condition is
only a local segment premise and is discharged by later source geometry. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A source-derived constant controls the exact lapse-weighted forcing
integral by the inverse-radius drop whenever the mass ratio is small on the
actual subsegment. -/
theorem source_smallExterior_lapseWeightedAlpha_forcing_integral_bound
    {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F)
    (hInterpolation : Internal.RadialInterpolationConclusion ui F) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ε a b v : ℝ}, 0 ≤ ε → ui ≤ a → a ≤ b → b < v → v ≤ 0 →
      (∀ s ∈ Set.Icc a b, mu F s v ≤ ε) →
      |∫ s in a..b,
        (F.lambda s v)^2 * (-F.nu s v) /
          ((1 - mu F s v) * (F.r s v)^2) *
            scalarRatio F s v * ((scalarRatio F s v)^2 - 3 * mu F s v)| ≤
        D * ε * ((F.r b v)⁻¹ - (F.r a v)⁻¹) := by
  obtain ⟨D, hDpos, hPointwise⟩ :=
    source_smallExterior_lapseWeightedAlpha_forcing_bound
      hData hGeometry hScalar hInterpolation
  refine ⟨D, hDpos, ?_⟩
  intro ε a b v _hε huiA hab hbv hv0 hMuSmall
  let Q := originalTriangle ui
  let I := Set.Icc a b
  let hSource := hData.2.1
  let force := fun s : ℝ =>
    (F.lambda s v)^2 * (-F.nu s v) /
      ((1 - mu F s v) * (F.r s v)^2) *
        scalarRatio F s v * ((scalarRatio F s v)^2 - 3 * mu F s v)
  let rho := fun s : ℝ => -F.nu s v / (F.r s v)^2
  have hPoints : ∀ s ∈ I, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨huiA.trans hs.1, hs.2.trans hbv.le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 hbv) hv0, hv0⟩
  have hOff : ∀ s ∈ I, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact ⟨hPoints s hs, lt_of_le_of_lt hs.2 hbv⟩
  have hLambdaJoint : ContinuousOn (fun p : Point => F.lambda p.1 p.2) Q.points :=
    hSource.1.1.continuousOn
  have hNuJoint : ContinuousOn (fun p : Point => F.nu p.1 p.2) Q.points :=
    hSource.1.2.1.continuousOn
  have hRadiusJoint : ContinuousOn (fun p : Point => F.r p.1 p.2) Q.points :=
    hSource.2.1.1
  have hMuJoint : ContinuousOn (fun p : Point => mu F p.1 p.2) Q.points :=
    hSource.2.1.2.2.1
  have hScalarJoint : ContinuousOn
      (fun p : Point => scalarRatio F p.1 p.2) Q.points :=
    (source_ratios_C1On hSource).1.continuousOn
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
    exact pow_ne_zero 2
      (ne_of_gt (hSource.2.1.2.2.2.2 (s, v) (hOff s hs)))
  have hDenominator : ContinuousOn
      (fun s => (1 - mu F s v) * (F.r s v)^2) I :=
    (continuousOn_const.sub hMu).mul (hRadius.pow 2)
  have hNumerator : ContinuousOn
      (fun s => (F.lambda s v)^2 * (-F.nu s v)) I :=
    (hLambda.pow 2).mul hNu.neg
  have hFraction : ContinuousOn
      (fun s => (F.lambda s v)^2 * (-F.nu s v) /
        ((1 - mu F s v) * (F.r s v)^2)) I := by
    refine hNumerator.div hDenominator ?_
    intro s hs
    have hSigns := hSource.2.2.1 (s, v) (hOff s hs).1
    have hRadiusPos := hSource.2.1.2.2.2.2 (s, v) (hOff s hs)
    exact ne_of_gt (mul_pos (sub_pos.mpr hSigns.2.2.2)
      (sq_pos_of_pos hRadiusPos))
  have hPolynomial : ContinuousOn
      (fun s => scalarRatio F s v *
        ((scalarRatio F s v)^2 - 3 * mu F s v)) I :=
    hScalar.mul (hScalar.pow 2 |>.sub (continuousOn_const.mul hMu))
  have hForceContinuous : ContinuousOn force I := by
    have hProduct := hFraction.mul hPolynomial
    have hPointwise : force = fun s =>
        ((F.lambda s v)^2 * (-F.nu s v) /
          ((1 - mu F s v) * (F.r s v)^2)) *
            (scalarRatio F s v * ((scalarRatio F s v)^2 - 3 * mu F s v)) := by
      funext s
      dsimp [force]
      ring
    exact hProduct.congr fun s _hs => congrFun hPointwise s
  have hRhoNonneg : ∀ s ∈ I, 0 ≤ rho s := by
    intro s hs
    have hSigns := hSource.2.2.1 (s, v) (hOff s hs).1
    dsimp [rho]
    exact div_nonneg (neg_pos.mpr hSigns.2.1).le (sq_nonneg _)
  have hPointBound : ∀ s ∈ I, |force s| ≤ D * ε * rho s := by
    intro s hs
    have hSourceBound := hPointwise (s, v) (hOff s hs)
    have hMassBound := hMuSmall s hs
    have hScaled := mul_le_mul_of_nonneg_left hMassBound hDpos.le
    have hBound : |force s| ≤ D * mu F s v * rho s := by
      simpa [force, rho] using hSourceBound
    calc
      |force s| ≤ D * mu F s v * rho s := hBound
      _ ≤ D * ε * rho s := by
        calc
          D * mu F s v * rho s = (D * mu F s v) * rho s := rfl
          _ ≤ (D * ε) * rho s := by
            exact mul_le_mul_of_nonneg_right hScaled (hRhoNonneg s hs)
          _ = D * ε * rho s := rfl
  have hForceAbsIntegrable : IntervalIntegrable (fun s => |force s|) volume a b :=
    hForceContinuous.abs.intervalIntegrable_of_Icc hab
  have hUpperContinuous : ContinuousOn (fun s => D * ε * rho s) I := by
    have hUpperBase : ContinuousOn (fun s => D * (ε * rho s)) I :=
      continuousOn_const.mul (continuousOn_const.mul hRhoContinuous)
    exact hUpperBase.congr fun s _hs => by ring
  have hUpperIntegrable : IntervalIntegrable (fun s => D * ε * rho s) volume a b :=
    hUpperContinuous.intervalIntegrable_of_Icc hab
  have hIntegralMono :=
    intervalIntegral.integral_mono_on hab hForceAbsIntegrable hUpperIntegrable hPointBound
  have hNormIntegral : |∫ s in a..b, force s| ≤ ∫ s in a..b, |force s| := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm (f := force) (μ := volume) hab)
  have hWeightFTC := source_incoming_subsegment_inverse_square_integral
    hData.2.1 huiA hab hbv hv0
  calc
    |∫ s in a..b, force s| ≤ ∫ s in a..b, |force s| := hNormIntegral
    _ ≤ ∫ s in a..b, D * ε * rho s := hIntegralMono
    _ = D * ε * ∫ s in a..b, rho s := by
      exact intervalIntegral.integral_const_mul (D * ε) rho
    _ = D * ε * ((F.r b v)⁻¹ - (F.r a v)⁻¹) := by rw [hWeightFTC]

end ExtensionPrinciple.Proofs
