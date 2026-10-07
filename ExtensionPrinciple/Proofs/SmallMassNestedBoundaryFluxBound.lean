import ExtensionPrinciple.Proofs.SmallMassNestedBoundaryCoordinates
import ExtensionPrinciple.Proofs.SmallMassAnnulusCoordinates
import ExtensionPrinciple.Proofs.SmallMassInnerDerivativeBounds
import ExtensionPrinciple.Proofs.SmallMassDerivativeProfileSquares
import ExtensionPrinciple.Proofs.NestedBoundaryScalarFluxIdentity
import ExtensionPrinciple.Proofs.WeightedScalarFluxArithmetic

/-! Pointwise two-lapse control of the actual nested-boundary flux,
latest TeX1460–1489. The nested point, its chart inverse, and both error
profiles are obtained from the source and accepted source estimates. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The actual nested-boundary observation density is controlled by its
outer-chart diagonal profile and the two source-derived derivative errors. -/
theorem source_smallMass_nested_boundary_flux_bound
    {ui κ K δ : ℝ} {F : NullFields} {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hC' : Internal.IsRadiusCylinder (originalTriangle ui) F C')
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1)
    (hRadius : C'.radius ≤ C.radius)
    (hSize : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C'.radius)
    (hLate : (K+2)*C.radius ≤ radiusCylinderBoundaryTime F C C'.a0) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let Q := smallMassAnnulusChargeConstant κ K
    let Cin := smallMassVolterraIncomingDerivativeConstant K
    let Cout := smallMassVolterraOutgoingErrorConstant K
    let χ := 4096*(1+Q^2)*(1+Cin^2+Cout^2)
    let s0 := radiusCylinderBoundaryTime F C C'.a0
    let s1 := radiusCylinderBoundaryTime F C C'.a1
    let J := Set.Icc s0 s1
    let u := radiusCylinderOutgoingTimeInverse F C
    let v := fun s => C'.boundary (u s)
    let t := fun s => radiusCylinderIncomingTimeExtension F C (v s)
    let γ := radiusCylinderChartAxisTime F C
    let row := radiusCylinderChartRadius F C
    let rowInverse := fun s R => closedIntervalCoordinateInverse (γ s) s (row s) R
    let S := smallMassVolterraRegion ui F C K (32*M)
    let rho := nestedBoundaryDurationDensity F C C'
    let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
    let β := radiusCylinderChartRadialBoundary F C c
    let ψS := radiusCylinderChartShiftedScalarS F C c
    let b := C'.radius
    ∀ s ∈ J,
      nestedBoundaryObservationDensity F C C' c s ≤
        6*rho s*(β (t s)/d s)^2+8*(ψS s s)^2+
          χ*(M^4/b^4+M^2*E/b^3) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Q := smallMassAnnulusChargeConstant κ K
  let Cin := smallMassVolterraIncomingDerivativeConstant K
  let Cout := smallMassVolterraOutgoingErrorConstant K
  let χ := 4096*(1+Q^2)*(1+Cin^2+Cout^2)
  let s0 := radiusCylinderBoundaryTime F C C'.a0
  let s1 := radiusCylinderBoundaryTime F C C'.a1
  let J := Set.Icc s0 s1
  let u := radiusCylinderOutgoingTimeInverse F C
  let v := fun s => C'.boundary (u s)
  let t := fun s => radiusCylinderIncomingTimeExtension F C (v s)
  let γ := radiusCylinderChartAxisTime F C
  let row := radiusCylinderChartRadius F C
  let rowInverse := fun s R => closedIntervalCoordinateInverse (γ s) s (row s) R
  let S := smallMassVolterraRegion ui F C K (32*M)
  let rho := nestedBoundaryDurationDensity F C C'
  let d := fun s => radiusCylinderIncomingRate F C (u s) (v s)
  let β := radiusCylinderChartRadialBoundary F C c
  let ψS := radiusCylinderChartShiftedScalarS F C c
  let b := C'.radius
  change ∀ s ∈ J,
      nestedBoundaryObservationDensity F C C' c s ≤
        6*rho s*(β (t s)/d s)^2+8*(ψS s s)^2+
          χ*(M^4/b^4+M^2*E/b^3)

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hB : 0 < b := hC'.2.1
  have hCutoff32 : 32*M ≤ b := by
    dsimp [b]
    nlinarith only [hM, hSize]
  have hOuterCutoff32 : 32*M ≤ C.radius := hCutoff32.trans hRadius
  have hOuterCutoff64 : 64*M ≤ C.radius := by
    dsimp [M]
    exact hSize.trans hRadius

  have hNestedCoordinates := source_smallMass_nested_boundary_coordinates
    hSource hC hGeometry hC' hκ hK c hMass hBudget hδ hObservation
      hStart hEnd hRadius hCutoff32 hLate

  have hClock := radiusCylinder_boundaryTime_calculus hSource hC
  have hNormalization := radiusCylinder_chart_boundary_normalization hSource hC
  have hInnerStart : C'.a0 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart, hC'.1.le.trans hEnd⟩
  have hInnerEnd : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hC'.1.le, hEnd⟩
  have hS0Nonneg : 0 ≤ s0 := by
    rw [← hNormalization.1]
    exact hClock.2.2.monotoneOn ⟨le_rfl,hC.1.le⟩ hInnerStart hStart
  have hS1Upper : s1 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hClock.2.2.monotoneOn hInnerEnd ⟨hC.1.le,le_rfl⟩ hEnd
  have hJSubset : J ⊆ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro s hs
    exact ⟨hS0Nonneg.trans hs.1, hs.2.trans hS1Upper⟩
  have hOutProperties := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1
  rcases hOutProperties with ⟨_,hOutMaps,_,hOutRight⟩
  have hUOuter : ∀ s ∈ J, u s ∈ Set.Icc C.a0 C.a1 := by
    intro s hs
    exact hOutMaps s (hJSubset hs)
  have hUTime : ∀ s ∈ J, radiusCylinderBoundaryTime F C (u s) = s := by
    intro s hs
    exact hOutRight s (hJSubset hs)
  have hUInner : ∀ s ∈ J, u s ∈ Set.Icc C'.a0 C'.a1 := by
    intro s hs
    have huOuter := hUOuter s hs
    have hLower : C'.a0 ≤ u s := by
      by_contra hnot
      have hlt : u s < C'.a0 := lt_of_not_ge hnot
      have hTimeLt := hClock.2.2 huOuter hInnerStart hlt
      have hTimeLt' : s < s0 := by simpa only [s0,hUTime s hs] using hTimeLt
      exact (not_lt_of_ge hs.1) hTimeLt'
    have hUpper : u s ≤ C'.a1 := by
      by_contra hnot
      have hlt : C'.a1 < u s := lt_of_not_ge hnot
      have hTimeLt := hClock.2.2 hInnerEnd huOuter hlt
      have hTimeLt' : s1 < s := by simpa only [s1,hUTime s hs] using hTimeLt
      exact (not_lt_of_ge hs.2) hTimeLt'
    exact ⟨hLower,hUpper⟩

  have hObservationNormalization := radiusCylinder_chart_boundary_normalization hSource hC
  have hFullTimePos : 0 < radiusCylinderBoundaryTime F C C.a1 :=
    hObservationNormalization.2.1
  have hWholeObservation := radiusCylinder_boundaryObservation_chart hSource hC c
  let H := radiusCylinderChartObservationDensity F C c
  have hWhole :
      (∫ s in 0..radiusCylinderBoundaryTime F C C.a1, H s) = E := by
    simpa only [H,E] using hWholeObservation
  have hE : 0 ≤ E := by
    rw [← hWhole]
    apply intervalIntegral.integral_nonneg hFullTimePos.le
    intro s hs
    change 0 ≤ _ ^ 2 + _ ^ 2
    positivity

  have hQ : 0 < Q := smallMassAnnulusChargeConstant_pos hκ hK
  have hCin : 0 < Cin := by
    simpa only [Cin] using smallMassVolterraIncomingDerivativeConstant_pos hK
  have hCout : 0 < Cout := by
    simpa only [Cout] using smallMassVolterraOutgoingErrorConstant_pos hK

  have hLateAt : ∀ s ∈ J, (K+2)*C.radius ≤ s := by
    intro s hs
    exact hLate.trans hs.1
  have hNestedAt := hNestedCoordinates.2.2
  intro s hs
  rcases hNestedAt s hs with
    ⟨hChart, htNonneg, htS, hsTop, hRowValue, hRowInverseValue,
      hRhoLower, hRhoUpper, hDLower, hDUpper⟩

  have hAnnulusCoordinates := source_radiusCylinder_small_observation_annulus_coordinates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
      (hJSubset hs) (hLateAt s hs) hOuterCutoff32
  have hAtRadius : b ∈ Set.Icc (32*M) C.radius := ⟨hCutoff32,hRadius⟩
  have hAnnulusAt := hAnnulusCoordinates.2.1 b (by simpa only [b] using hAtRadius)
  have hAnnulusPoint := hAnnulusAt.2.2
  have hCurrentRowInverse :
      closedIntervalCoordinateInverse (radiusCylinderChartAxisTime F C s) s
        (radiusCylinderChartRadius F C s) b = t s := by
    change rowInverse s b = t s
    simpa only [rowInverse,b,γ,row] using hRowInverseValue
  have hActualPoint : (s,t s) ∈ smallMassVolterraRegion ui F C K (32*M) := by
    have hAnnulusPoint' :
        (s,closedIntervalCoordinateInverse (radiusCylinderChartAxisTime F C s) s
          (radiusCylinderChartRadius F C s) b) ∈ S := by
      simpa only [rowInverse,γ,row] using hAnnulusPoint
    rw [hCurrentRowInverse] at hAnnulusPoint'
    simpa only [S] using hAnnulusPoint'

  have hInnerDerivatives := source_smallMassVolterraRegion_inner_derivative_bounds
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
      (hJSubset hs) (hLateAt s hs)
      hOuterCutoff64 hActualPoint
  have hRowActual : radiusCylinderChartRadius F C s (t s) = b := by
    simpa only [b] using hRowValue
  have hOuterTime : radiusCylinderBoundaryTime F C (u s) = s := by
    exact hUTime s hs
  have hInnerLabel : radiusCylinderIncomingTimeInverse F C (t s) = v s := by
    have hInnerFace := hC'.2.2 (u s) (hUInner s hs)
    have hNativePoint : (u s,C'.boundary (u s)) ∈ Internal.cylinderPoints
        (originalTriangle ui) F C := by
      exact ⟨hInnerFace.1.1,hUOuter s hs,hInnerFace.2.trans_le hRadius⟩
    have hBij := (radiusCylinder_chart_bijection hSource hC).1
      (u s,C'.boundary (u s)) hNativePoint
    have hPair := congrArg Prod.snd hBij.2
    change radiusCylinderIncomingTimeInverse F C
      (radiusCylinderIncomingTimeExtension F C (C'.boundary (u s))) =
        C'.boundary (u s) at hPair
    simpa only [v,t] using hPair
  have hIncomingError :
      |alphaRatio F (u s) (v s)-c-
          β (t s)/d s| ≤
        16*Q*M^2/b^2+Cin*M*Real.sqrt E*b^(-(3:ℝ)/2) := by
    have h := hInnerDerivatives.1
    rw [hRowActual] at h
    rw [hInnerLabel] at h
    simpa only [M,E,Q,Cin,Cout,b,u,v,t,rho,d,β,ψS] using h
  have hOutgoingError :
      |radiusCylinderChartShiftedScalarS F C c s (t s)-
          radiusCylinderChartShiftedScalarS F C c s s| ≤
        Cout*(Q*M^2/b^2+M*Real.sqrt E*b^(-(3:ℝ)/2)) := by
    have h := hInnerDerivatives.2
    rw [hRowActual] at h
    simpa only [M,E,Q,Cin,Cout,b,u,v,t,rho,d,β,ψS] using h

  have hFlux := radiusCylinder_nested_boundary_scalar_flux_identity
    hSource hC hC' hStart hEnd hRadius c (u s) (hUInner s hs)
  have hFluxIdentity :
      nestedBoundaryObservationDensity F C C' c s =
        rho s*(alphaRatio F (u s) (v s)-c)^2+
          (radiusCylinderChartShiftedScalarS F C c s (t s)+
            rho s*(alphaRatio F (u s) (v s)-c))^2/rho s := by
    have h := hFlux.2.2
    change nestedBoundaryObservationDensity F C C' c
        (radiusCylinderBoundaryTime F C (u s)) =
      nestedBoundaryDurationDensity F C C'
          (radiusCylinderBoundaryTime F C (u s)) *
          (alphaRatio F (u s) (C'.boundary (u s))-c)^2+
        (radiusCylinderChartShiftedScalarS F C c
            (radiusCylinderBoundaryTime F C (u s))
            (radiusCylinderIncomingTimeExtension F C (C'.boundary (u s)))+
          nestedBoundaryDurationDensity F C C'
            (radiusCylinderBoundaryTime F C (u s)) *
            (alphaRatio F (u s) (C'.boundary (u s))-c))^2 /
          nestedBoundaryDurationDensity F C C'
            (radiusCylinderBoundaryTime F C (u s)) at h
    rw [hOuterTime] at h
    simpa only [rho,v,t] using h

  let er := 16*Q*M^2/b^2+Cin*M*Real.sqrt E*b^(-(3:ℝ)/2)
  let es := Cout*(Q*M^2/b^2+M*Real.sqrt E*b^(-(3:ℝ)/2))
  have her : 0 ≤ er := by
    dsimp [er]
    positivity
  have hes : 0 ≤ es := by
    dsimp [es]
    positivity
  have hFluxAlgebra := weighted_scalar_flux_error_bound
    hRhoLower hRhoUpper her hes hIncomingError hOutgoingError
  have hProfile := smallMass_derivative_profile_squares_bound
    (Q := Q) (Cin := Cin) (Cout := Cout) (M := M) (E := E) (b := b)
    hB hE
  have hProfileScaled :
      6*er^2+8*es^2 ≤ χ*(M^4/b^4+M^2*E/b^3) := by
    simpa only [er,es,χ] using hProfile
  rw [hFluxIdentity]
  have hFluxBound :
      rho s*(alphaRatio F (u s) (v s)-c)^2+
          (radiusCylinderChartShiftedScalarS F C c s (t s)+
            rho s*(alphaRatio F (u s) (v s)-c))^2/rho s ≤
        6*rho s*(β (t s)/d s)^2+
          8*(radiusCylinderChartShiftedScalarS F C c s s)^2+
            χ*(M^4/b^4+M^2*E/b^3) := by
    have hWeighted := hFluxAlgebra
    have hWeighted' :
        rho s*(alphaRatio F (u s) (v s)-c)^2+
            (radiusCylinderChartShiftedScalarS F C c s (t s)+
              rho s*(alphaRatio F (u s) (v s)-c))^2/rho s ≤
          6*rho s*(β (t s)/d s)^2+8*(radiusCylinderChartShiftedScalarS F C c s s)^2+
            (6*er^2+8*es^2) := by
      simpa only [β,d,er,es,add_assoc] using hWeighted
    exact hWeighted'.trans (add_le_add le_rfl hProfileScaled)
  exact hFluxBound

end ExtensionPrinciple.Proofs
