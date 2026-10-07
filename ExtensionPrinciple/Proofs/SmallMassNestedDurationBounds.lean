import ExtensionPrinciple.Proofs.SmallMassNestedBoundaryCoordinates
import ExtensionPrinciple.Proofs.NestedBoundaryIntegralTransport
import ExtensionPrinciple.Proofs.CylinderChartNormalization

/-! Bounds for the actual nested boundary duration in the unchanged outer
chart, latest TeX 1376–1380 and 1460–1475. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The source-derived nested proper-time density lies between one half and
one, so its actual duration is comparable to the outer-clock span. -/
theorem source_smallMass_nested_boundary_duration_bounds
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
    (hSize : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C'.radius)
    (hLate : (K+2)*C.radius ≤ radiusCylinderBoundaryTime F C C'.a0) :
    let s0 := radiusCylinderBoundaryTime F C C'.a0
    let s1 := radiusCylinderBoundaryTime F C C'.a1
    (s1-s0)/2 ≤ Internal.boundaryDuration F C' C'.a0 C'.a1 ∧
      Internal.boundaryDuration F C' C'.a0 C'.a1 ≤ s1-s0 := by
  let s0 := radiusCylinderBoundaryTime F C C'.a0
  let s1 := radiusCylinderBoundaryTime F C C'.a1
  let J := Set.Icc s0 s1
  let rho := nestedBoundaryDurationDensity F C C'
  change (s1-s0)/2 ≤ Internal.boundaryDuration F C' C'.a0 C'.a1 ∧
    Internal.boundaryDuration F C' C'.a0 C'.a1 ≤ s1-s0

  have hCoordinates := source_smallMass_nested_boundary_coordinates
    hSource hC hGeometry hC' hκ hK c hMass hBudget hδ hObservation
      hStart hEnd hRadius hSize hLate
  have hClock := radiusCylinder_nested_boundary_incoming_clock
    hSource hC hC' hStart hEnd hRadius
  have hRhoContinuous : ContinuousOn rho J := hClock.2.1
  have hRhoBounds : ∀ s ∈ J, (1/2:ℝ) ≤ rho s ∧ rho s ≤ 1 := by
    intro s hs
    rcases hCoordinates.2.2 s hs with
      ⟨_,_,_,_,_,_,hLower,hUpper,_,_⟩
    exact ⟨hLower,hUpper⟩

  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hInnerStart : C'.a0 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart,hC'.1.le.trans hEnd⟩
  have hInnerEnd : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hC'.1.le,hEnd⟩
  have hsStrict : s0 < s1 := by
    exact hTime.2.2 hInnerStart hInnerEnd hC'.1
  have hs01 : s0 ≤ s1 := hsStrict.le
  have hRhoIntegrable : IntervalIntegrable rho volume s0 s1 :=
    hRhoContinuous.intervalIntegrable_of_Icc hs01
  have hHalfIntegrable :
      IntervalIntegrable (fun _ : ℝ => (1/2:ℝ)) volume s0 s1 :=
    continuousOn_const.intervalIntegrable_of_Icc hs01
  have hOneIntegrable :
      IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume s0 s1 :=
    continuousOn_const.intervalIntegrable_of_Icc hs01

  have hInnerStart' : C'.a0 ∈ Set.Icc C'.a0 C'.a1 :=
    ⟨le_rfl,hC'.1.le⟩
  have hInnerEnd' : C'.a1 ∈ Set.Icc C'.a0 C'.a1 :=
    ⟨hC'.1.le,le_rfl⟩
  have hTransport :=
    (radiusCylinder_nestedBoundary_integrals hSource hC hC' hStart hEnd c
      hInnerStart' hInnerEnd' hC'.1.le).1
  have hDurationIntegral :
      (∫ s in s0..s1, rho s) =
        Internal.boundaryDuration F C' C'.a0 C'.a1 := by
    simpa only [s0,s1,rho] using hTransport

  have hLowerIntegral := intervalIntegral.integral_mono_on hs01
    hHalfIntegrable hRhoIntegrable (fun s hs => (hRhoBounds s hs).1)
  have hUpperIntegral := intervalIntegral.integral_mono_on hs01
    hRhoIntegrable hOneIntegrable (fun s hs => (hRhoBounds s hs).2)
  have hHalfValue :
      (∫ s in s0..s1, (1/2:ℝ)) = (s1-s0)/2 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    <;> ring
  have hOneValue : (∫ s in s0..s1, (1:ℝ)) = s1-s0 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  constructor
  · rw [← hHalfValue]
    exact hLowerIntegral.trans_eq hDurationIntegral
  · rw [← hOneValue]
    rw [hDurationIntegral] at hUpperIntegral
    exact hUpperIntegral

end ExtensionPrinciple.Proofs
