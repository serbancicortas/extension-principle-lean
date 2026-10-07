import ExtensionPrinciple.Proofs.SmallMassVolterra
import ExtensionPrinciple.Proofs.SmallMassChargeBound

/-! The leading Volterra/charge term is controlled pointwise on the actual
small-mass source region, latest TeX 1421–1430. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Pointwise control of the leading term in the late radial mass equation.
The resolvent bounds and the charge bound are produced from the source data. -/
theorem source_radiusCylinder_small_observation_leading_term_bound
    {ui κ K δ s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : (K+2)*C.radius ≤ s)
    (hSize : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let S := smallMassVolterraRegion ui F C K (32*M)
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
    let We := closedRegionContinuousExtension hClosed W
    let r := radiusCylinderChartRadius F C s t
    let Wr := -(∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t*We (σ,t)) /
        radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t)
    let a := radiusCylinderBoundaryCoefficient F C c
    |a s*(Wr-We (s,t)/r)| ≤
      18*smallMassAnnulusChargeConstant κ K*M/r := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let S := smallMassVolterraRegion ui F C K (32*M)
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let r := radiusCylinderChartRadius F C s t
  let Wr := -(∫ σ in t..s,
    radiusCylinderChartWavePotential F C σ t*We (σ,t)) /
      radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C s)
        (radiusCylinderIncomingTimeInverse F C t)
  let a := radiusCylinderBoundaryCoefficient F C c
  let Q := smallMassAnnulusChargeConstant κ K
  change |a s*(Wr-We (s,t)/r)| ≤ 18*Q*M/r

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hRadius : 0 < r := by
    have hCutoff := hp.2.2
    change 32*M ≤ r at hCutoff
    have hCutoffPos : 0 < 32*M := by positivity
    exact hCutoffPos.trans_le hCutoff
  have hQ : 0 < Q := smallMassAnnulusChargeConstant_pos hκ hK

  have hActual := source_smallMassVolterra_actual_data
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hWeBounds : 1 ≤ We (s,t) ∧ We (s,t) ≤ 2 := by
    change 1 ≤ We (s,t) ∧ We (s,t) ≤ 2
    exact hActual.1
  have hWrBounds : 0 ≤ -Wr ∧ -Wr ≤ 16*M/r^2 := by
    have h := hActual.2.2.2
    change 0 ≤ -Wr ∧ -Wr ≤ 16*M/r^2 at h
    exact h

  have hCutoff : 32*M ≤ r := by
    change 32*M ≤ r
    exact hp.2.2
  have hMleR : M ≤ r := by linarith only [hCutoff,hM]
  have hWeRatioNonneg : 0 ≤ We (s,t)/r :=
    div_nonneg (zero_le_one.trans hWeBounds.1) hRadius.le
  have hWeRatioUpper : We (s,t)/r ≤ 2/r :=
    div_le_div_of_nonneg_right hWeBounds.2 hRadius.le
  have hWrMagnitudeUpper : -Wr ≤ 16/r := by
    have hScale := mul_le_mul_of_nonneg_right hMleR
      (div_nonneg (by norm_num : (0:ℝ) ≤ 16) (sq_nonneg r))
    have hScale' : 16*M/r^2 ≤ 16/r := by
      calc
        16*M/r^2 = M*(16/r^2) := by ring
        _ ≤ r*(16/r^2) := hScale
        _ = 16/r := by field_simp [ne_of_gt hRadius] <;> ring
    exact hWrBounds.2.trans hScale'

  have hDeltaNonneg : 0 ≤ We (s,t)/r-Wr :=
    by linarith only [hWeRatioNonneg,hWrBounds.1]
  have hDeltaUpper : We (s,t)/r-Wr ≤ 18/r := by
    have hSum := add_le_add hWeRatioUpper hWrMagnitudeUpper
    calc
      We (s,t)/r-Wr = We (s,t)/r+(-Wr) := by ring
      _ ≤ 2/r+16/r := hSum
      _ = 18/r := by ring

  have hCharge := source_radiusCylinder_small_observation_annulus_charge_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize
  have hChargeBound : |a s| ≤ Q*M := by
    simpa only [a,Q,M] using hCharge.2
  have hTerm : abs (a s*(Wr-We (s,t)/r)) = abs (a s)*(We (s,t)/r-Wr) := by
    rw [abs_mul, show Wr-We (s,t)/r = -(We (s,t)/r-Wr) by ring,
      abs_neg, abs_of_nonneg hDeltaNonneg]
  calc
    abs (a s*(Wr-We (s,t)/r)) = abs (a s)*(We (s,t)/r-Wr) := hTerm
    _ ≤ (Q*M)*(18/r) :=
      mul_le_mul hChargeBound hDeltaUpper hDeltaNonneg (mul_nonneg hQ.le hM.le)
    _ = 18*Q*M/r := by ring

end ExtensionPrinciple.Proofs
