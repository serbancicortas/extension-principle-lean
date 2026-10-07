import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingRadialDecomposition
import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingDecomposition
import ExtensionPrinciple.Proofs.SmallMassVolterra
import ExtensionPrinciple.Proofs.SmallMassChargeBound
import Mathlib.Tactic

/-! Joint pointwise control of the actual incoming and outgoing chart
partials, latest TeX1363–1373 and 1472–1489. All resolvent, charge, and
boundary-derivative estimates are consumed from proved source providers. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Actual derivative errors on the same certified small-mass point. -/
theorem source_smallMassVolterraRegion_inner_derivative_bounds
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
    let Cin := smallMassVolterraIncomingDerivativeConstant K
    let Cout := smallMassVolterraOutgoingErrorConstant K
    let r := radiusCylinderChartRadius F C s t
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C t
    let d := radiusCylinderIncomingRate F C u v
    let β := radiusCylinderChartRadialBoundary F C c
    let ψr := alphaRatio F u v-c
    let ψs := radiusCylinderChartShiftedScalarS F C c s t
    |ψr-β t/d| ≤ 16*Q*M^2/r^2+Cin*M*Real.sqrt E*r^(-(3:ℝ)/2) ∧
    |ψs-radiusCylinderChartShiftedScalarS F C c s s| ≤
      Cout*(Q*M^2/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2)) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Q := smallMassAnnulusChargeConstant κ K
  let Cin := smallMassVolterraIncomingDerivativeConstant K
  let Cout := smallMassVolterraOutgoingErrorConstant K
  let r := radiusCylinderChartRadius F C s t
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  let d := radiusCylinderIncomingRate F C u v
  let β := radiusCylinderChartRadialBoundary F C c
  let ψr := alphaRatio F u v-c
  let ψs := radiusCylinderChartShiftedScalarS F C c s t
  let a := radiusCylinderBoundaryCoefficient F C c
  let Wr := -(∫ σ in t..s,
    radiusCylinderChartWavePotential F C σ t *
      closedRegionContinuousExtension
        (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
        (smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
          hMass hBudget hδ hObservation) (σ,t))/d
  change |ψr-β t/d| ≤ 16*Q*M^2/r^2+Cin*M*Real.sqrt E*r^(-(3:ℝ)/2) ∧
    |ψs-radiusCylinderChartShiftedScalarS F C c s s| ≤
      Cout*(Q*M^2/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2))

  have hCharge := source_radiusCylinder_small_observation_annulus_charge_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hQ : 0 < Q := smallMassAnnulusChargeConstant_pos hκ hK
  have hRadius : 0 < r := by
    exact lt_of_lt_of_le (by positivity : 0 < 32*M) hp.2.2
  have hRadiusSq : 0 < r^2 := sq_pos_of_pos hRadius
  have hChargeBound : |a s| ≤ Q*M := by
    simpa only [a,Q,M] using hCharge.2

  have hActual := source_smallMassVolterra_actual_data
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hWrBounds : 0 ≤ -Wr ∧ -Wr ≤ 16*M/r^2 := by
    have h := hActual.2.2.2
    simpa only [M,E,r,d,Wr] using h
  have hWrNonpos : Wr ≤ 0 := (neg_nonneg.mp hWrBounds.1)
  have hWrAbs : |Wr| ≤ 16*M/r^2 := by
    rw [abs_of_nonpos hWrNonpos]
    exact hWrBounds.2
  have hChargeProduct : |a s*Wr| ≤ 16*Q*M^2/r^2 := by
    have hFirst := mul_le_mul_of_nonneg_right hChargeBound (abs_nonneg Wr)
    have hSecond := mul_le_mul_of_nonneg_left hWrAbs (mul_nonneg hQ.le hM.le)
    calc
      |a s*Wr| = |a s| * |Wr| := abs_mul _ _
      _ ≤ (Q*M) * |Wr| := hFirst
      _ ≤ (Q*M) * (16*M/r^2) := hSecond
      _ = 16*Q*M^2/r^2 := by ring

  have hIncoming := source_smallMassVolterraRegion_incoming_radial_decomposition
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hIncomingError :
      |radiusCylinderChartShiftedScalarT F C c s t/d-
        β t/d-a s*Wr| ≤ Cin*M*Real.sqrt E*r^(-(3:ℝ)/2) := by
    have h := hIncoming.2.2.2.2
    simpa only [M,E,r,u,v,d,β,Cin,a,Wr] using h
  have hIncomingValue :
      radiusCylinderChartShiftedScalarT F C c s t/d = ψr := by
    have h := hIncoming.2.2.1
    simpa only [u,v,d,ψr] using h
  have hIncomingAlgebra : ψr-β t/d =
      (radiusCylinderChartShiftedScalarT F C c s t/d-β t/d-a s*Wr)+a s*Wr := by
    rw [← hIncomingValue]
    ring
  have hIncomingBound : |ψr-β t/d| ≤
      16*Q*M^2/r^2+Cin*M*Real.sqrt E*r^(-(3:ℝ)/2) := by
    rw [hIncomingAlgebra]
    calc
      |(radiusCylinderChartShiftedScalarT F C c s t/d-β t/d-a s*Wr)+a s*Wr|
          ≤ |radiusCylinderChartShiftedScalarT F C c s t/d-β t/d-a s*Wr|+
            |a s*Wr| := abs_add_le _ _
      _ ≤ Cin*M*Real.sqrt E*r^(-(3:ℝ)/2)+16*Q*M^2/r^2 :=
        add_le_add hIncomingError hChargeProduct
      _ = 16*Q*M^2/r^2+Cin*M*Real.sqrt E*r^(-(3:ℝ)/2) := by ring

  have hOutgoing := source_smallMassVolterraRegion_outgoing_decomposition
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hOutgoingRaw :
      |radiusCylinderChartShiftedScalarS F C c s t-
        (radiusCylinderChartShiftedScalarS F C c s s+β s)+β s| ≤
      Cout*(M*|a s|/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2)) := by
    have h := hOutgoing.2.2.2.2.2
    simpa only [M,E,r,Cout,β,a] using h
  have hOutgoingCancel :
      radiusCylinderChartShiftedScalarS F C c s t-
        (radiusCylinderChartShiftedScalarS F C c s s+β s)+β s =
      radiusCylinderChartShiftedScalarS F C c s t-
        radiusCylinderChartShiftedScalarS F C c s s := by
    dsimp only [β]
    ring
  rw [hOutgoingCancel] at hOutgoingRaw
  have hOutgoingError :
      |ψs-radiusCylinderChartShiftedScalarS F C c s s| ≤
        Cout*(M*|a s|/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2)) := by
    simpa only [ψs] using hOutgoingRaw
  have hChargeTerm : M*|a s|/r^2 ≤ Q*M^2/r^2 := by
    have hFactor : 0 ≤ M/r^2 := div_nonneg hM.le hRadiusSq.le
    calc
      M*|a s|/r^2 = (M/r^2)*|a s| := by ring
      _ ≤ (M/r^2)*(Q*M) := mul_le_mul_of_nonneg_left hChargeBound hFactor
      _ = Q*M^2/r^2 := by ring
  have hOutgoingBound : |ψs-radiusCylinderChartShiftedScalarS F C c s s| ≤
      Cout*(Q*M^2/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2)) := by
    calc
      |ψs-radiusCylinderChartShiftedScalarS F C c s s| ≤
          Cout*(M*|a s|/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2)) := hOutgoingError
      _ ≤ Cout*(Q*M^2/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2)) := by
        apply mul_le_mul_of_nonneg_left _
          (smallMassVolterraOutgoingErrorConstant_pos hK).le
        exact add_le_add hChargeTerm le_rfl

  exact ⟨hIncomingBound,hOutgoingBound⟩

end ExtensionPrinciple.Proofs
