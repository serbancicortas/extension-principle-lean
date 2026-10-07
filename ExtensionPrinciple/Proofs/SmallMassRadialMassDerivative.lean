import ExtensionPrinciple.Proofs.SmallMassChargeCoercivity
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SidewaysChartMass
import ExtensionPrinciple.Proofs.CylinderRadialCoordinateCalculus
import ExtensionPrinciple.Proofs.ClosedCoordinatePullbackDerivative

/-! Actual radial mass derivative in the source cylinder chart and its
small-observation coercive lower bound, latest TeX 1388–1398. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The source mass transport law pulls back to the actual chart-radius
coordinate on each certified small-mass row. -/
theorem source_smallMassVolterra_chartMass_radial_derivative
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hb0 : 0 < b0)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    let S := smallMassVolterraRegion ui F C K b0
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let T : Set ℝ := {x | (s,x) ∈ S}
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C t
    HasDerivWithinAt
      (fun R => radiusCylinderChartMass F C s
        (closedIntervalCoordinateInverse γ s row R))
      ((1-mu F u v)*(scalarRatio F u v)^2/2)
      (row '' T) (row t) := by
  let S := smallMassVolterraRegion ui F C K b0
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let T : Set ℝ := {x | (s,x) ∈ S}
  let I := Set.Icc γ s
  let u := radiusCylinderOutgoingTimeInverse F C s
  let vInv := radiusCylinderIncomingTimeInverse F C
  let v := vInv t
  let rate : ℝ → ℝ := fun x => radiusCylinderIncomingRate F C u (vInv x)
  let coeff := (1-mu F u v)*(scalarRatio F u v)^2/2
  change HasDerivWithinAt
    (fun R => radiusCylinderChartMass F C s
      (closedIntervalCoordinateInverse γ s row R))
    coeff (row '' T) (row t)

  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hRadial := radiusCylinder_chart_radial_coordinate_calculus hSource hC hChart.1
  rcases hRadial with
    ⟨hWidth,_,_,hRowContinuous,hRowStrict,hRateData,hRateContinuous⟩
  have hTinterval : T ⊆ Set.Icc γ s := by
    intro x hx
    have hAtChart :=
      (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s x).mp hx.1
    exact ⟨hAtChart.2.1,hAtChart.2.2⟩
  have hTslice : T ⊆ radiusCylinderChartTSlice (originalTriangle ui) F C s := by
    intro x hx
    change (s,x) ∈ radiusCylinderChartPoints (originalTriangle ui) F C
    exact hx.1
  have htT : t ∈ T := hp
  have htI : t ∈ Set.Icc γ s := hTinterval htT
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) (b0 := b0) hSource hC hb0 0
  have hOff : (u,v) ∈ (originalTriangle ui).offAxis := by
    change radiusCylinderChartInverse F C (s,t) ∈ (originalTriangle ui).offAxis
    exact hFields.2.1 (s,t) hp
  have hMassPartial := radiusCylinder_chartMass_partialDerivative
    hSource hC s t hp.1 hOff
  have hMassPartialT := hMassPartial.mono hTslice
  have hRowDerivative : ∀ x ∈ Set.Icc γ s,
      HasDerivWithinAt row (rate x) (Set.Icc γ s) x :=
    fun x hx => (hRateData x hx).1
  have hRateNonzero : ∀ x ∈ Set.Icc γ s, rate x ≠ 0 := by
    intro x hx
    exact ne_of_gt (hRateData x hx).2
  have hMassPartialNormalized :
      HasDerivWithinAt (fun y => radiusCylinderChartMass F C s y)
        (rate t*coeff) T t := by
    convert hMassPartialT using 1 <;> ring
  have hPull := closedIntervalCoordinateInverse_pullback_derivative
    hWidth hRowContinuous hRowStrict hRowDerivative hRateContinuous hRateNonzero
    hTinterval htT hMassPartialNormalized
  have hRateAt : 0 < rate t := (hRateData t htI).2
  have hCancel : (rate t*coeff)/(rate t)=coeff := by
    field_simp [ne_of_gt hRateAt]
  rw [hCancel] at hPull
  exact hPull

/-- The actual chart mass has the source radial derivative and the coercive
lower bound supplied by the physical theta decomposition. -/
theorem source_smallMassVolterra_chartMass_coercive_derivative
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
    let b0 := 32*M
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let S := smallMassVolterraRegion ui F C K b0
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let T : Set ℝ := {x | (s,x) ∈ S}
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let We := closedRegionContinuousExtension (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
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
    let coeff := (1-mu F u v)*(scalarRatio F u v)^2/2
    HasDerivWithinAt
      (fun R => radiusCylinderChartMass F C s
        (closedIntervalCoordinateInverse γ s row R))
      coeff (row '' T) (row t) ∧
    coeff ≥ κ/2*((radiusCylinderBoundaryCoefficient F C c s)^2/(2*r^2)-
      3*Rb^2-3*(D (s,t)/r)^2-3*A^2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let S := smallMassVolterraRegion ui F C K b0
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
  let coeff := (1-mu F u v)*(scalarRatio F u v)^2/2
  change HasDerivWithinAt
      (fun R => radiusCylinderChartMass F C s
        (closedIntervalCoordinateInverse (radiusCylinderChartAxisTime F C s) s
          (radiusCylinderChartRadius F C s) R))
      coeff ((radiusCylinderChartRadius F C s) ''
        {x | (s,x) ∈ S}) (radiusCylinderChartRadius F C s t) ∧
    coeff ≥ κ/2*((a s)^2/(2*r^2)-3*Rb^2-3*(D (s,t)/r)^2-3*A^2)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hDerivative := source_smallMassVolterra_chartMass_radial_derivative
    hSource hC hb0 hp
  have hCoercivity := source_smallMassVolterra_charge_coercivity
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hOld : (u,v) ∈ Internal.cylinderPoints (originalTriangle ui) F C := by
    have hPoint := hp.1
    change s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
      t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1) ∧
      (u,v) ∈ Internal.cylinderPoints (originalTriangle ui) F C at hPoint
    exact hPoint.2.2
  have hGap : κ ≤ 1-mu F u v := hGeometry.1 (u,v) hOld
  have hThetaSqNonneg : 0 ≤ (F.theta u v/F.lambda u v)^2 := sq_nonneg _
  have hMarginSq := mul_le_mul_of_nonneg_right hGap hThetaSqNonneg
  have hCoerciveSq :
      (F.theta u v/F.lambda u v)^2 ≥
        (a s)^2/(2*r^2)-3*Rb^2-3*(D (s,t)/r)^2-3*A^2 := by
    have hBound := hCoercivity.2
    change (F.theta u v/F.lambda u v)^2 ≥
      (a s)^2/(2*r^2)-3*Rb^2-3*(D (s,t)/r)^2-3*A^2 at hBound
    exact hBound
  refine ⟨?_,?_⟩
  · change HasDerivWithinAt
      (fun R => radiusCylinderChartMass F C s
        (closedIntervalCoordinateInverse (radiusCylinderChartAxisTime F C s) s
          (radiusCylinderChartRadius F C s) R))
      coeff ((radiusCylinderChartRadius F C s) ''
        {x | (s,x) ∈ S}) (radiusCylinderChartRadius F C s t)
    exact hDerivative
  · calc
      κ/2*((a s)^2/(2*r^2)-3*Rb^2-3*(D (s,t)/r)^2-3*A^2) =
          (κ*((a s)^2/(2*r^2)-3*Rb^2-3*(D (s,t)/r)^2-3*A^2))/2 := by ring
      _ ≤ (κ*(F.theta u v/F.lambda u v)^2)/2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCoerciveSq hκ.le) (by norm_num)
      _ ≤ ((1-mu F u v)*(F.theta u v/F.lambda u v)^2)/2 :=
        div_le_div_of_nonneg_right hMarginSq (by norm_num)
      _ = coeff := by dsimp [coeff,scalarRatio]

end ExtensionPrinciple.Proofs
