import ExtensionPrinciple.Proofs.SmallMassVolterra
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingRadialDecomposition

/-! Physical theta-over-lambda decomposition and error bound on the actual
small-mass source region, latest TeX 1376–1388. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A literal K-only coefficient for the physical theta decomposition. -/
def smallMassThetaDecompositionConstant (K : ℝ) : ℝ :=
  smallMassVolterraIncomingDerivativeConstant K+
    smallMassVolterraRemainderConstant K

theorem smallMassThetaDecompositionConstant_pos {K : ℝ} (hK : 1 ≤ K) :
    0 < smallMassThetaDecompositionConstant K := by
  unfold smallMassThetaDecompositionConstant
  exact add_pos (smallMassVolterraIncomingDerivativeConstant_pos hK)
    (smallMassVolterraRemainderConstant_pos hK)

private theorem remainder_div_radius_bound
    {R C M E r : ℝ} (hr : 0 < r)
    (hR : |R| ≤ C*M/Real.sqrt r*Real.sqrt E) :
    |R/r| ≤ C*M*Real.sqrt E*r^(-(3:ℝ)/2) := by
  have hsqrt : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hhalf : Real.sqrt r = r^((1:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow]
  have hexp : -(3:ℝ)/2 = (-1:ℝ) - (1:ℝ)/2 := by ring
  have hpower : r^(-(3:ℝ)/2) = 1/(r*Real.sqrt r) := by
    rw [hexp, Real.rpow_sub hr, Real.rpow_neg hr.le (1:ℝ), Real.rpow_one, ← hhalf]
    field_simp [hr.ne', hsqrt.ne']
  calc
    |R/r| = |R|/r := by rw [abs_div, abs_of_pos hr]
    _ ≤ (C*M/Real.sqrt r*Real.sqrt E)/r :=
      div_le_div_of_nonneg_right hR hr.le
    _ = C*M*Real.sqrt E*r^(-(3:ℝ)/2) := by
      rw [hpower]
      field_simp [hr.ne', hsqrt.ne']

/-- The physical scalar ratio differs from its Volterra and charge
decomposition by the sum of the incoming derivative error and the scaled
literal source remainder. -/
theorem source_smallMassVolterra_theta_over_lambda_decomposition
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
    let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let D : Point → ℝ := fun q =>
      ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
        radiusCylinderChartRadialBoundary F C c σ
    let r := radiusCylinderChartRadius F C s t
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C t
    let d := radiusCylinderIncomingRate F C u v
    let ψr := radiusCylinderChartShiftedScalarT F C c s t/d
    let Wr := -(∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t*We (σ,t))/d
    let err := ψr-radiusCylinderChartRadialBoundary F C c t/d-
      radiusCylinderBoundaryCoefficient F C c s*Wr
    radiusCylinderChartShiftedScalar F C c s t =
      radiusCylinderBoundaryCoefficient F C c s*We (s,t)+D (s,t)+
        Rem ⟨(s,t),hp⟩ ∧
    F.theta u v/F.lambda u v-
        radiusCylinderBoundaryCoefficient F C c s*(Wr-We (s,t)/r)-
          radiusCylinderChartRadialBoundary F C c t/d+D (s,t)/r =
      err-Rem ⟨(s,t),hp⟩/r ∧
    |F.theta u v/F.lambda u v-
        radiusCylinderBoundaryCoefficient F C c s*(Wr-We (s,t)/r)-
          radiusCylinderChartRadialBoundary F C c t/d+D (s,t)/r| ≤
      smallMassThetaDecompositionConstant K*M*Real.sqrt E*r^(-(3:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let S := smallMassVolterraRegion ui F C K (32*M)
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let a := radiusCylinderBoundaryCoefficient F C c
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  let ψ := radiusCylinderChartShiftedScalar F C c
  let r := radiusCylinderChartRadius F C s t
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  let d := radiusCylinderIncomingRate F C u v
  let ψr := radiusCylinderChartShiftedScalarT F C c s t/d
  let J := ∫ σ in t..s,
    radiusCylinderChartWavePotential F C σ t*We (σ,t)
  let Wr := -J/d
  let err := ψr-radiusCylinderChartRadialBoundary F C c t/d-a s*Wr
  change ψ s t = a s*We (s,t)+D (s,t)+Rem ⟨(s,t),hp⟩ ∧
    F.theta u v/F.lambda u v-a s*(Wr-We (s,t)/r)-
      radiusCylinderChartRadialBoundary F C c t/d+D (s,t)/r =
        err-Rem ⟨(s,t),hp⟩/r ∧
    |F.theta u v/F.lambda u v-a s*(Wr-We (s,t)/r)-
      radiusCylinderChartRadialBoundary F C c t/d+D (s,t)/r| ≤
      smallMassThetaDecompositionConstant K*M*Real.sqrt E*r^(-(3:ℝ)/2)

  have hActual := source_smallMassVolterra_actual_data
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hLiteral := hActual.2.1
  change ψ s t = a s*We (s,t)+D (s,t)+Rem ⟨(s,t),hp⟩ at hLiteral
  have hScale := hActual.2.2.1
  change |Rem ⟨(s,t),hp⟩| ≤
    smallMassVolterraRemainderConstant K*M/Real.sqrt r*Real.sqrt E at hScale
  have hCV := source_smallMassVolterraRegion_incoming_radial_decomposition
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hPhysical := hCV.2.2.2.1
  change ψr-ψ s t/r = F.theta u v/F.lambda u v at hPhysical
  have hIncomingError := hCV.2.2.2.2
  change |err| ≤ smallMassVolterraIncomingDerivativeConstant K*
      M*Real.sqrt E*r^(-(3:ℝ)/2) at hIncomingError
  have hRadius : 0 < r := by
    have hM : 0 < M := mul_pos (by positivity) hMass
    have hb0 : 0 < 32*M := by positivity
    exact hb0.trans_le hp.2.2
  have hRemDiv := remainder_div_radius_bound hRadius hScale
  have hExact : F.theta u v/F.lambda u v-a s*(Wr-We (s,t)/r)-
      radiusCylinderChartRadialBoundary F C c t/d+D (s,t)/r =
        err-Rem ⟨(s,t),hp⟩/r := by
    rw [← hPhysical,hLiteral]
    dsimp [err]
    ring
  refine ⟨hLiteral,hExact,?_⟩
  rw [hExact]
  have hAbsSub := abs_sub_le err 0 (Rem ⟨(s,t),hp⟩/r)
  calc
    |err-Rem ⟨(s,t),hp⟩/r| ≤ |err|+|Rem ⟨(s,t),hp⟩/r| := by
      simpa only [sub_zero,zero_sub,abs_neg] using hAbsSub
    _ ≤ smallMassVolterraIncomingDerivativeConstant K*M*Real.sqrt E*r^(-(3:ℝ)/2)+
        smallMassVolterraRemainderConstant K*M*Real.sqrt E*r^(-(3:ℝ)/2) :=
      add_le_add hIncomingError hRemDiv
    _ = smallMassThetaDecompositionConstant K*M*Real.sqrt E*r^(-(3:ℝ)/2) := by
      dsimp [smallMassThetaDecompositionConstant]
      ring

end ExtensionPrinciple.Proofs
