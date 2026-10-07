import ExtensionPrinciple.Proofs.WeightedAlphaLapseTransport
import ExtensionPrinciple.Proofs.CharacteristicCalculus
import ExtensionPrinciple.Proofs.RadialCalculus

/-! Exact original-coordinate variation-of-constants identity for the weighted
alpha derivative, sourceTeX729–759. BV52 remains an explicit input. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The lambda-squared integrating factor gives the exact weighted-alpha ray
integral on the actual compact characteristic segment, including v=0. -/
theorem source_lapseWeightedAlpha_ray_integral
    {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    F.lambda u v ^ 2 *
        (weightedAlphaDerivative (originalTriangle ui) F u v / F.r u v) -
      F.lambda ui v ^ 2 *
        (weightedAlphaDerivative (originalTriangle ui) F ui v / F.r ui v) =
    ∫ s in ui..u,
      F.lambda s v ^ 2 * (-F.nu s v) /
        ((1 - mu F s v) * F.r s v ^ 2) *
          scalarRatio F s v * ((scalarRatio F s v) ^ 2 - 3 * mu F s v) := by
  let Q := originalTriangle ui
  let I := Set.Icc ui u
  let g : ScalarField := fun s w => F.lambda s w ^ 2 *
    (weightedAlphaDerivative Q F s w / F.r s w)
  let k : ScalarField := fun s w =>
    F.lambda s w ^ 2 * (-F.nu s w) /
      ((1 - mu F s w) * F.r s w ^ 2) *
        scalarRatio F s w * ((scalarRatio F s w) ^ 2 - 3 * mu F s w)
  have hPoints : ∀ s ∈ I, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, hs.2.trans huv.le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 huv) hv0, hv0⟩
  have hOff : ∀ s ∈ I, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 huv, hv0⟩
  have hSlice : I ⊆ Q.uSlice v := by
    intro s hs
    exact (originalTriangle_uSlice_mem_iff ui v s hv0).mpr
      ⟨hs.1, hs.2.trans huv.le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 huv) hv0⟩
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
    (S := Q.offAxis) (a := ui) (b := u) (v := v) hui hSlice hOff
    hGContinuous hKContinuous hLaw

end ExtensionPrinciple.Proofs
