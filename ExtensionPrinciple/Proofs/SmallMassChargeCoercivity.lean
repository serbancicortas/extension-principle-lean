import ExtensionPrinciple.Proofs.SmallMassThetaDecomposition

/-! Pointwise coercivity of the physical scalar ratio on the certified
small-mass chart, latest TeX 1376–1398. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

private theorem square_sum_lower_three_noise
    (x y z w A : ℝ) (hw : |w| ≤ A) :
    (x+y+z+w)^2 ≥ x^2/2-3*y^2-3*z^2-3*A^2 := by
  have hA : 0 ≤ A := le_trans (abs_nonneg w) hw
  rcases abs_le.mp hw with ⟨hwLower,hwUpper⟩
  have hwSq : w^2 ≤ A^2 := by nlinarith
  have hNoise : (y+z+w)^2 ≤ 3*(y^2+z^2+w^2) := by
    nlinarith [sq_nonneg (y-z),sq_nonneg (y-w),sq_nonneg (z-w)]
  have hMain : (x+(y+z+w))^2 ≥ x^2/2-(y+z+w)^2 := by
    nlinarith [sq_nonneg (x+2*(y+z+w))]
  nlinarith

/-- On an actual small-mass point, the incoming resolvent term supplies the
coercive `a(s)^2/(2r^2)` contribution; the remaining terms are controlled by
the boundary trace, its primitive, and the P14a error. -/
theorem source_smallMassVolterra_charge_coercivity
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
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let S := smallMassVolterraRegion ui F C K (32*M)
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
    let We := closedRegionContinuousExtension hClosed W
    let D : Point → ℝ := fun q =>
      ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
        radiusCylinderChartRadialBoundary F C c σ
    let r := radiusCylinderChartRadius F C s t
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C t
    let d := radiusCylinderIncomingRate F C u v
    let Wr := -(∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t*We (σ,t))/d
    let Rb := radiusCylinderChartRadialBoundary F C c t/d
    let A := smallMassThetaDecompositionConstant K*M*Real.sqrt E*r^(-(3:ℝ)/2)
    1/r ≤ We (s,t)/r-Wr ∧
    (F.theta u v/F.lambda u v)^2 ≥
      (radiusCylinderBoundaryCoefficient F C c s)^2/(2*r^2)-
        3*Rb^2-3*(D (s,t)/r)^2-3*A^2 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let S := smallMassVolterraRegion ui F C K (32*M)
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let a := radiusCylinderBoundaryCoefficient F C c
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  let r := radiusCylinderChartRadius F C s t
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  let d := radiusCylinderIncomingRate F C u v
  let Wr := -(∫ σ in t..s,
    radiusCylinderChartWavePotential F C σ t*We (σ,t))/d
  let Rb := radiusCylinderChartRadialBoundary F C c t/d
  let A := smallMassThetaDecompositionConstant K*M*Real.sqrt E*r^(-(3:ℝ)/2)
  change 1/r ≤ We (s,t)/r-Wr ∧
    (F.theta u v/F.lambda u v)^2 ≥ (a s)^2/(2*r^2)-
      3*Rb^2-3*(D (s,t)/r)^2-3*A^2

  have hTheta := source_smallMassVolterra_theta_over_lambda_decomposition
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hThetaError :
      |F.theta u v/F.lambda u v-a s*(Wr-We (s,t)/r)-Rb+D (s,t)/r| ≤ A := by
    have hBound := hTheta.2.2
    change |F.theta u v/F.lambda u v-a s*(Wr-We (s,t)/r)-Rb+D (s,t)/r| ≤ A at hBound
    exact hBound
  have hActual := source_smallMassVolterra_actual_data
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hRadius : 0 < r := by
    have hM : 0 < M := mul_pos (by positivity) hMass
    have hb0 : 0 < 32*M := by positivity
    exact hb0.trans_le hp.2.2
  have hWrSign : 0 ≤ -Wr := by
    have hSign := hActual.2.2.2
    change 0 ≤ -Wr ∧ -Wr ≤ 16*M/r^2 at hSign
    exact hSign.1
  have hWeLower : 1 ≤ We (s,t) := by
    have hBounds := hActual.1
    change 1 ≤ We (s,t) ∧ We (s,t) ≤ 2 at hBounds
    exact hBounds.1
  have hWeRatio : 1/r ≤ We (s,t)/r :=
    div_le_div_of_nonneg_right hWeLower hRadius.le
  have hDominant : 1/r ≤ We (s,t)/r-Wr := by linarith

  let q := We (s,t)/r-Wr
  let x := a s*(Wr-We (s,t)/r)
  let y := Rb
  let z := -(D (s,t)/r)
  let e := F.theta u v/F.lambda u v-a s*(Wr-We (s,t)/r)-Rb+D (s,t)/r
  have hRepresentation : F.theta u v/F.lambda u v=x+y+z+e := by
    dsimp [x,y,z,e]
    ring
  have hError : |e| ≤ A := by simpa only [e] using hThetaError
  have hSquare := square_sum_lower_three_noise x y z e A hError
  have hInvPos : 0 < 1/r := one_div_pos.mpr hRadius
  have hQPos : 0 ≤ q := le_trans hInvPos.le hDominant
  have hQSquare : (1/r)^2 ≤ q^2 := by
    have hProduct := mul_nonneg (sub_nonneg.mpr hDominant)
      (add_nonneg hQPos hInvPos.le)
    dsimp [q] at hProduct ⊢
    nlinarith
  have hInvSquare : (1/r)^2=1/r^2 := by
    field_simp [hRadius.ne']
  have hDominantSquare : (a s)^2/(2*r^2) ≤ x^2/2 := by
    have hProduct := mul_le_mul_of_nonneg_left hQSquare (sq_nonneg (a s))
    have hx : x^2=(a s)^2*q^2 := by
      dsimp [x,q]
      ring
    have hProduct' : (a s)^2*(1/r)^2 ≤ x^2 := by
      simpa only [hx] using hProduct
    have hFactor : (a s)^2/r^2=(a s)^2*(1/r)^2 := by
      field_simp [hRadius.ne']
    have hRadialSquare : (a s)^2/r^2 ≤ x^2 := by
      rw [hFactor]
      exact hProduct'
    calc
      (a s)^2/(2*r^2) = ((a s)^2/r^2)/2 := by ring
      _ ≤ x^2/2 := div_le_div_of_nonneg_right hRadialSquare (by norm_num)
  refine ⟨hDominant,?_⟩
  rw [hRepresentation]
  change (x+Rb-D (s,t)/r+e)^2 ≥
    (a s)^2/(2*r^2)-3*Rb^2-3*(D (s,t)/r)^2-3*A^2
  have hSquare' := hSquare
  simp only [y,z,neg_sq] at hSquare'
  nlinarith [hSquare',hDominantSquare]

end ExtensionPrinciple.Proofs
