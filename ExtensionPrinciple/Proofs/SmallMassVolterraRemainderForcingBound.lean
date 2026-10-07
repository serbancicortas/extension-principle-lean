import ExtensionPrinciple.Proofs.SmallMassVolterraRemainderEquation
import ExtensionPrinciple.Proofs.SmallMassVolterraPrimitiveForcing
import ExtensionPrinciple.Proofs.SmallMassVolterraChargeForcing
import ExtensionPrinciple.Proofs.ClosedRegionVolterraLinearity

/-! Bound the actual forcing in the small-mass remainder equation by adding
the source-derived primitive and charge estimates, latest TeX 1333–1340. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_remainder_forcing_bound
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
    let b0 := 32*M
    let S := smallMassVolterraRegion ui F C K b0
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
    let We := closedRegionContinuousExtension hClosed W
    let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let Re := closedRegionContinuousExtension hClosed Rem
    let V : Point → ℝ := fun q => radiusCylinderChartWavePotential F C q.1 q.2
    |Re (s,t)-sidewaysVolterraOperator V Re s t| ≤
      M*((32/3:ℝ)*Real.sqrt (K*E)+
        16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*
        (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let Re := closedRegionContinuousExtension hClosed Rem
  let V : Point → ℝ := fun q => radiusCylinderChartWavePotential F C q.1 q.2
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  let a : Point → ℝ := fun q => radiusCylinderBoundaryCoefficient F C c q.1
  let G : Point → ℝ := fun q => (a q-a (s,t))*We q
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hBoundary := source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
    hSource hC hGeometry hK hb0 c
  have hV : ContinuousOn V S := hFields.2.2.2.2.1
  have hD : ContinuousOn D S := by
    change ContinuousOn (fun q : Point =>
      ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
        radiusCylinderChartRadialBoundary F C c σ) S
    exact hBoundary.2
  have hG : ContinuousOn G S := by
    change ContinuousOn
      (fun q : Point => (radiusCylinderBoundaryCoefficient F C c q.1 -
        radiusCylinderBoundaryCoefficient F C c s)*We q) S
    exact (hBoundary.1.sub continuousOn_const).mul We.continuous.continuousOn
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S := by
    intro σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1
  have hAdd : sidewaysVolterraOperator V (fun q => D q+G q) s t =
      sidewaysVolterraOperator V D s t+sidewaysVolterraOperator V G s t :=
    closedRegion_sidewaysVolterraOperator_add (K := V) hClosed hV hD hG hts hPoints
  have hEquation := source_smallMassVolterraRegion_remainder_equation
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change |Re (s,t)-sidewaysVolterraOperator V Re s t| ≤
      M*((32/3:ℝ)*Real.sqrt (K*E)+
        16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*
        (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2)
  have hRadius : 0 < radiusCylinderChartRadius F C s t :=
    lt_of_lt_of_le hb0 hp.2.2
  have hReEquation : Re (s,t)-sidewaysVolterraOperator V Re s t =
      sidewaysVolterraOperator V (fun q => D q+G q) s t := by
    simpa only [D,a,G] using hEquation
  have hPrimitive := source_smallMassVolterraRegion_primitive_forcing_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hCharge := source_smallMassVolterraRegion_charge_forcing_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hPrimitive' : |sidewaysVolterraOperator V D s t| ≤
      ((32/3:ℝ)*M*Real.sqrt (K*E)) *
        (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2) := by
    simpa only [D,V,E,M] using hPrimitive
  have hCharge' : |sidewaysVolterraOperator V G s t| ≤
      (16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)*M) /
        Real.sqrt (radiusCylinderChartRadius F C s t) := by
    simpa only [G,V,E,M,a] using hCharge
  have hPower : (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2) =
      1/Real.sqrt (radiusCylinderChartRadius F C s t) := by
    have hExp : -(1:ℝ)/2 = -((1:ℝ)/2) := by ring
    rw [hExp,Real.rpow_neg hRadius.le,← Real.sqrt_eq_rpow (radiusCylinderChartRadius F C s t)]
    simp only [one_div]
  have hInvSqrt : (Real.sqrt (radiusCylinderChartRadius F C s t))⁻¹ =
      (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2) := by
    simpa only [one_div] using hPower.symm
  rw [div_eq_mul_inv,hInvSqrt] at hCharge'
  calc
    |Re (s,t)-sidewaysVolterraOperator V Re s t| =
        |sidewaysVolterraOperator V (fun q => D q+G q) s t| := by rw [hReEquation]
    _ = |sidewaysVolterraOperator V D s t+sidewaysVolterraOperator V G s t| :=
      congrArg abs hAdd
    _ ≤ |sidewaysVolterraOperator V D s t|+|sidewaysVolterraOperator V G s t| :=
      abs_add_le _ _
    _ ≤ ((32/3:ℝ)*M*Real.sqrt (K*E))*
          (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2) +
        (16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)*M)*
          (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2) :=
      add_le_add hPrimitive' hCharge'
    _ = M*((32/3:ℝ)*Real.sqrt (K*E)+
          16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*
          (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2) := by ring

end ExtensionPrinciple.Proofs
