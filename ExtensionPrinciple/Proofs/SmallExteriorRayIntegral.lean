import ExtensionPrinciple.Proofs.WeightedAlphaLapseTransport
import ExtensionPrinciple.Proofs.CharacteristicCalculus
import ExtensionPrinciple.Proofs.RadialCalculus

/-! Exact lambda-squared integrating-factor identity on an arbitrary compact
incoming subsegment, source TeX 1752–1777.  The explicit BV52 law remains an
input; continuity and interval integrability are derived from the source. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The weighted-alpha variation-of-constants identity on any actual incoming
ray subsegment `[a,b]` with `ui ≤ a ≤ b < v ≤ 0`. -/
theorem source_smallExterior_lapseWeightedAlpha_ray_integral
    {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (huiA : ui ≤ a) (hab : a ≤ b) (hbv : b < v) (hv0 : v ≤ 0) :
    F.lambda b v ^ 2 *
        (weightedAlphaDerivative (originalTriangle ui) F b v / F.r b v) -
      F.lambda a v ^ 2 *
        (weightedAlphaDerivative (originalTriangle ui) F a v / F.r a v) =
    ∫ s in a..b,
      F.lambda s v ^ 2 * (-F.nu s v) /
        ((1 - mu F s v) * F.r s v ^ 2) *
          scalarRatio F s v * ((scalarRatio F s v) ^ 2 - 3 * mu F s v) := by
  let Q := originalTriangle ui
  let I := Set.Icc a b
  let g : ScalarField := fun s w => F.lambda s w ^ 2 *
    (weightedAlphaDerivative Q F s w / F.r s w)
  let k : ScalarField := fun s w =>
    F.lambda s w ^ 2 * (-F.nu s w) /
      ((1 - mu F s w) * F.r s w ^ 2) *
        scalarRatio F s w * ((scalarRatio F s w) ^ 2 - 3 * mu F s w)
  have hPoints : ∀ s ∈ I, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨huiA.trans hs.1, hs.2.trans hbv.le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 hbv) hv0, hv0⟩
  have hOff : ∀ s ∈ I, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨huiA.trans hs.1, lt_of_le_of_lt hs.2 hbv, hv0⟩
  have hSlice : I ⊆ Q.uSlice v := by
    intro s hs
    exact (originalTriangle_uSlice_mem_iff ui v s hv0).mpr
      ⟨huiA.trans hs.1, hs.2.trans hbv.le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 hbv) hv0⟩
  have hLaw : HasULaw Q g k Q.offAxis := by
    intro p hp
    simpa [g, k, Q] using
      source_lapseWeightedAlpha_hasDerivWithinAt hSource hBV52 hp
  have hGContinuous : ContinuousOn (fun s => g s v) I := by
    intro s hs
    exact (hLaw (s, v) (hOff s hs)).continuousWithinAt.mono hSlice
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
  have hLambda : ContinuousOn (fun s => F.lambda s v) I := by
    change ContinuousOn (fun s => (fun p : Point => F.lambda p.1 p.2) (s, v)) I
    exact hLambdaJoint.comp hCurve hPoints
  have hNu : ContinuousOn (fun s => F.nu s v) I := by
    change ContinuousOn (fun s => (fun p : Point => F.nu p.1 p.2) (s, v)) I
    exact hNuJoint.comp hCurve hPoints
  have hRadius : ContinuousOn (fun s => F.r s v) I := by
    change ContinuousOn (fun s => (fun p : Point => F.r p.1 p.2) (s, v)) I
    exact hRadiusJoint.comp hCurve hPoints
  have hMu : ContinuousOn (fun s => mu F s v) I := by
    change ContinuousOn (fun s => (fun p : Point => mu F p.1 p.2) (s, v)) I
    exact hMuJoint.comp hCurve hPoints
  have hScalar : ContinuousOn (fun s => scalarRatio F s v) I := by
    change ContinuousOn (fun s => (fun p : Point => scalarRatio F p.1 p.2) (s, v)) I
    exact hScalarJoint.comp hCurve hPoints
  have hDenominator : ContinuousOn
      (fun s => (1 - mu F s v) * (F.r s v) ^ 2) I :=
    (continuousOn_const.sub hMu).mul (hRadius.pow 2)
  have hNumerator : ContinuousOn
      (fun s => (F.lambda s v) ^ 2 * (-F.nu s v)) I :=
    (hLambda.pow 2).mul hNu.neg
  have hFraction : ContinuousOn
      (fun s => (F.lambda s v) ^ 2 * (-F.nu s v) /
        ((1 - mu F s v) * (F.r s v) ^ 2)) I := by
    refine hNumerator.div hDenominator ?_
    intro s hs
    have hSign := hSource.2.2.1 (s, v) (hOff s hs).1
    have hRadiusPos := hSource.2.1.2.2.2.2 (s, v) (hOff s hs)
    exact ne_of_gt (mul_pos (sub_pos.mpr hSign.2.2.2) (sq_pos_of_pos hRadiusPos))
  have hScalarPolynomial : ContinuousOn
      (fun s => scalarRatio F s v *
        ((scalarRatio F s v) ^ 2 - 3 * mu F s v)) I := by
    exact hScalar.mul (hScalar.pow 2 |>.sub (continuousOn_const.mul hMu))
  have hKContinuous : ContinuousOn (fun s => k s v) I := by
    have hPointwise : (fun s => k s v) = fun s =>
        ((F.lambda s v) ^ 2 * (-F.nu s v) /
          ((1 - mu F s v) * (F.r s v) ^ 2)) *
            (scalarRatio F s v * ((scalarRatio F s v) ^ 2 - 3 * mu F s v)) := by
      funext s
      simp only [k]
      ring
    rw [hPointwise]
    exact hFraction.mul hScalarPolynomial
  exact intervalIntegral_of_hasULaw (D := Q) (f := g) (rhs := k)
    (S := Q.offAxis) (a := a) (b := b) (v := v) hab hSlice hOff
    hGContinuous hKContinuous hLaw

end ExtensionPrinciple.Proofs
