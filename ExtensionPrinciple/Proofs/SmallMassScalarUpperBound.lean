import ExtensionPrinciple.Proofs.SmallMassLeadingBound
import ExtensionPrinciple.Proofs.SmallMassThetaDecomposition

/-! The pointwise scalar-square estimate obtained by combining the physical
theta decomposition with the leading charge/resolvent bound, latest TeX
1421–1430. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem square_le_four_sum_squares
    {x l b p e : ℝ}
    (hError : |x-l-b+p| ≤ e) (he : 0 ≤ e) :
    x^2 ≤ 4*(l^2+b^2+p^2+e^2) := by
  let z := x-l-b+p
  have hz : |z| ≤ e := hError
  have hx : x = z+l+b-p := by dsimp [z]; ring
  have hTriangle : |l+b-p| ≤ |l|+|b|+|p| := by
    calc
      |l+b-p| = |(l+b)+(-p)| := by congr 1 <;> ring
      _ ≤ |l+b|+|-p| := abs_add_le _ _
      _ ≤ (|l|+|b|)+|p| := by
        simpa only [abs_neg] using
          add_le_add (abs_add_le l b) (le_rfl : |p| ≤ |p|)
      _ = |l|+|b|+|p| := by ring
  have hAbsX : |x| ≤ |l|+|b|+|p|+e := by
    rw [hx]
    calc
      |z+l+b-p| = |z+(l+b-p)| := by congr 1 <;> ring
      _ ≤ |z|+|l+b-p| := abs_add_le _ _
      _ ≤ e+(|l|+|b|+|p|) := add_le_add hz hTriangle
      _ = |l|+|b|+|p|+e := by ring
  have hSum : (|l|+|b|+|p|+e)^2 ≤
      4*(|l|^2+|b|^2+|p|^2+e^2) := by
    nlinarith [sq_nonneg (|l|-|b|), sq_nonneg (|l|-|p|),
      sq_nonneg (|l|-e), sq_nonneg (|b|-|p|),
      sq_nonneg (|b|-e), sq_nonneg (|p|-e)]
  have hAbsSq : |x|^2 ≤
      4*(|l|^2+|b|^2+|p|^2+e^2) := by
    have hAbsNonneg : 0 ≤ |x| := abs_nonneg x
    have hSumNonneg : 0 ≤ |l|+|b|+|p|+e := by positivity
    have hSqMono := (sq_le_sq₀ hAbsNonneg hSumNonneg).2 hAbsX
    exact hSqMono.trans hSum
  simpa only [sq_abs] using hAbsSq

/-- The actual physical scalar ratio has the pointwise square bound from
the charge, boundary derivative, primitive, and source remainder. -/
theorem source_radiusCylinder_small_observation_scalar_square_bound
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
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let Q := smallMassAnnulusChargeConstant κ K
    let Cθ := smallMassThetaDecompositionConstant K
    let r := radiusCylinderChartRadius F C s t
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C t
    let γ := radiusCylinderChartAxisTime F C s
    let β := radiusCylinderChartRadialBoundary F C c
    let P := ∫ σ in γ..t, β σ
    let d := radiusCylinderIncomingRate F C u v
    (scalarRatio F u v)^2 ≤
      4*((18*Q*M/r)^2+(β t/d)^2+(P/r)^2+
        (Cθ*M*Real.sqrt E*r^(-(3:ℝ)/2))^2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Q := smallMassAnnulusChargeConstant κ K
  let Cθ := smallMassThetaDecompositionConstant K
  let r := radiusCylinderChartRadius F C s t
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  let γ := radiusCylinderChartAxisTime F C s
  let β := radiusCylinderChartRadialBoundary F C c
  let P := ∫ σ in γ..t, β σ
  let d := radiusCylinderIncomingRate F C u v
  let S := smallMassVolterraRegion ui F C K (32*M)
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  let Wr := -(∫ σ in t..s,
    radiusCylinderChartWavePotential F C σ t*We (σ,t))/d
  let a := radiusCylinderBoundaryCoefficient F C c
  let errorScale := Cθ*M*Real.sqrt E*r^(-(3:ℝ)/2)
  change (scalarRatio F u v)^2 ≤
    4*((18*Q*M/r)^2+(β t/d)^2+(P/r)^2+errorScale^2)

  have hDecomposition := source_smallMassVolterra_theta_over_lambda_decomposition
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hError :
      |scalarRatio F u v-a s*(Wr-We (s,t)/r)-β t/d+P/r| ≤ errorScale := by
    have h := hDecomposition.2.2
    change |F.theta u v/F.lambda u v-a s*(Wr-We (s,t)/r)-β t/d+D (s,t)/r| ≤
      smallMassThetaDecompositionConstant K*M*Real.sqrt E*r^(-(3:ℝ)/2) at h
    have hD : D (s,t) = P := by rfl
    rw [hD] at h
    simpa only [scalarRatio,Cθ,errorScale] using h

  have hLeading := source_radiusCylinder_small_observation_leading_term_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize hp
  have hLeading' : |a s*(Wr-We (s,t)/r)| ≤ 18*Q*M/r := by
    simpa only [a,Q,M,r] using hLeading

  have hM : 0 < M := by dsimp [M]; exact mul_pos (by positivity) hMass
  have hRadius : 0 < r := by
    have hCutoff : 32*M ≤ r := by simpa only [M] using hp.2.2
    exact (by positivity : 0 < 32*M).trans_le hCutoff
  have hQ : 0 < Q := by
    dsimp [Q]
    exact smallMassAnnulusChargeConstant_pos hκ hK
  have hTheta : 0 < Cθ := by
    dsimp [Cθ]
    exact smallMassThetaDecompositionConstant_pos hK
  have hScaleNonneg : 0 ≤ errorScale := by
    dsimp [errorScale]
    exact mul_nonneg (mul_nonneg (mul_nonneg hTheta.le hM.le)
      (Real.sqrt_nonneg E)) (Real.rpow_nonneg hRadius.le _)
  have hChargeNonneg : 0 ≤ 18*Q*M/r := by positivity
  have hLeadingSq : (a s*(Wr-We (s,t)/r))^2 ≤ (18*Q*M/r)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg (a s*(Wr-We (s,t)/r)))
      hChargeNonneg).2 hLeading'
    simpa only [sq_abs] using h
  have hFour := square_le_four_sum_squares hError hScaleNonneg
  have hSum : (a s*(Wr-We (s,t)/r))^2+(β t/d)^2+(P/r)^2+errorScale^2 ≤
      (18*Q*M/r)^2+(β t/d)^2+(P/r)^2+errorScale^2 := by
    nlinarith only [hLeadingSq]
  calc
    (scalarRatio F u v)^2 ≤
        4*((a s*(Wr-We (s,t)/r))^2+(β t/d)^2+(P/r)^2+errorScale^2) := hFour
    _ ≤ 4*((18*Q*M/r)^2+(β t/d)^2+(P/r)^2+errorScale^2) := by
      exact mul_le_mul_of_nonneg_left hSum (by norm_num)

end ExtensionPrinciple.Proofs
