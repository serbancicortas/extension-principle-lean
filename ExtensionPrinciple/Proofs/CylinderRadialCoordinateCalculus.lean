import ExtensionPrinciple.Proofs.CylinderChartOuterBoundary
import ExtensionPrinciple.Proofs.CylinderChartAxis
import ExtensionPrinciple.Proofs.CylinderChartDomain
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus
import ExtensionPrinciple.Proofs.CylinderChartRadiusTransport
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual radial coordinate on each certified chart row, source
TeX831–844 and the resolvent derivative estimates at TeX1313–1319. Every
regularity and monotonicity assertion is restricted to the true row interval. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On an actual incoming row, the pulled-back radius is a strictly increasing
coordinate from zero to the cylinder radius, with its positive source rate. -/
theorem radiusCylinder_chart_radial_coordinate_calculus
    {ui s : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    radiusCylinderChartAxisTime F C s < s ∧
    radiusCylinderChartRadius F C s (radiusCylinderChartAxisTime F C s) = 0 ∧
    radiusCylinderChartRadius F C s s = C.radius ∧
    ContinuousOn (radiusCylinderChartRadius F C s)
      (Set.Icc (radiusCylinderChartAxisTime F C s) s) ∧
    StrictMonoOn (radiusCylinderChartRadius F C s)
      (Set.Icc (radiusCylinderChartAxisTime F C s) s) ∧
    (∀ t ∈ Set.Icc (radiusCylinderChartAxisTime F C s) s,
      HasDerivWithinAt (radiusCylinderChartRadius F C s)
        (radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t))
        (Set.Icc (radiusCylinderChartAxisTime F C s) s) t ∧
      0 < radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t)) ∧
    ContinuousOn (fun t => radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C s)
        (radiusCylinderIncomingTimeInverse F C t))
      (Set.Icc (radiusCylinderChartAxisTime F C s) s) := by
  let γ := radiusCylinderChartAxisTime F C s
  let I := Set.Icc γ s
  let u := radiusCylinderOutgoingTimeInverse F C s
  let vInv := radiusCylinderIncomingTimeInverse F C
  let row := radiusCylinderChartRadius F C s
  let rate := fun t => radiusCylinderIncomingRate F C u (vInv t)
  have hAxisRow := radiusCylinder_chartAxis_timeSlice hSource hC s hs
  have hI : radiusCylinderChartTSlice (originalTriangle ui) F C s = I := by
    simpa [γ,I] using hAxisRow.2
  have hAxisData := radiusCylinder_chartAxis_properties hSource hC
  have hAxisPoint := hAxisData.2 s hs
  have hOuter := radiusCylinder_chart_outer_boundary hSource hC s hs
  have hZero : row γ = 0 := by
    simpa [row,γ] using hAxisPoint.2.1
  have hEnd : row s = C.radius := by
    simpa [row] using hOuter.2.1
  have hRowPoint : ∀ t ∈ I, (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C := by
    intro t ht
    have hmem : t ∈ radiusCylinderChartTSlice (originalTriangle ui) F C s := by
      rw [hI]
      exact ht
    change (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C at hmem
    exact hmem
  have hRowTimeRange : I ⊆ Set.Icc
      (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) := by
    intro t ht
    have hq := hRowPoint t ht
    change s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
      t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1) ∧ _ at hq
    exact hq.2.1
  have hRowDerivative : ∀ t ∈ I,
      HasDerivWithinAt row (rate t) I t := by
    intro t ht
    have hPartial := (radiusCylinder_chartRadius_partialDerivatives hSource hC s t
      (hRowPoint t ht)).2
    have hSubset : I ⊆ radiusCylinderChartTSlice (originalTriangle ui) F C s := by
      rw [← hI]
    have hDeriv := hPartial.mono hSubset
    simpa [row,rate,radiusCylinderIncomingRate,u,vInv] using hDeriv
  have hRadiusContinuous : ContinuousOn row I := by
    intro t ht
    exact (hRowDerivative t ht).continuousWithinAt
  have hRatePositive : ∀ t ∈ I, 0 < rate t := by
    intro t ht
    have hInverse := radiusCylinder_coordinate_inverse_properties hSource hC
    have htRange : t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1) := by
      have hq := hRowPoint t ht
      change s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
        t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1) ∧ _ at hq
      exact hq.2.1
    have vRange : vInv t ∈ Set.Icc C.a0 (C.boundary C.a1) :=
      hInverse.2.2.2.1 t htRange
    have hOld := (radiusCylinder_chart_bijection hSource hC).2
      (s,t) (hRowPoint t ht)
    have hSigns := hSource.2.2.1 (u,vInv t) hOld.1.1
    have hDensityPositive :=
      (radiusCylinder_incomingTime_extension_properties hSource hC).2.1
        (vInv t) vRange.2
    dsimp [rate,radiusCylinderIncomingRate,u,vInv]
    exact div_pos hSigns.1 hDensityPositive.2
  have hStrict : StrictMonoOn row I := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := rate) (convex_Icc γ s)
      hRadiusContinuous ?_ ?_
    · intro t ht
      exact (hRowDerivative t (interior_subset ht)).mono interior_subset
    · intro t ht
      exact hRatePositive t (interior_subset ht)
  have hInverseContinuous := radiusCylinder_coordinate_inverse_continuousOn hSource hC
  have hLambdaContinuous : ContinuousOn (fun t => F.lambda u (vInv t)) I := by
    have hVSliceContinuous := (C1On_vSlice hSource.1.1 u).continuousOn
    have hVMaps : Set.MapsTo vInv I ((originalTriangle ui).vSlice u) := by
      intro t ht
      have hOld := (radiusCylinder_chart_bijection hSource hC).2
        (s,t) (hRowPoint t ht)
      change (u,vInv t) ∈ (originalTriangle ui).points
      exact hOld.1.1
    exact hVSliceContinuous.comp (hInverseContinuous.2.mono hRowTimeRange) hVMaps
  have hDensityContinuous : ContinuousOn
      (fun t => radiusCylinderEntryDensityExtension F C (vInv t)) I := by
    have hDensity := radiusCylinder_entryDensityExtension_continuousOn hSource hC
    have hVMaps : Set.MapsTo vInv I (Set.Iic (C.boundary C.a1)) := by
      intro t ht
      have hOld := (radiusCylinder_coordinate_inverse_properties hSource hC).2.2.2.1
        t (by
          have hq := hRowPoint t ht
          change s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
            t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
              (radiusCylinderBoundaryTime F C C.a1) ∧ _ at hq
          exact hq.2.1)
      exact hOld.2
    exact hDensity.comp (hInverseContinuous.2.mono hRowTimeRange) hVMaps
  have hDensityPositive : ∀ t ∈ I,
      0 < radiusCylinderEntryDensityExtension F C (vInv t) := by
    intro t ht
    have hOld := (radiusCylinder_coordinate_inverse_properties hSource hC).2.2.2.1
      t (by
        have hq := hRowPoint t ht
        change s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
          t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
            (radiusCylinderBoundaryTime F C C.a1) ∧ _ at hq
        exact hq.2.1)
    exact ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1
      (vInv t) hOld.2).2
  have hRateContinuous : ContinuousOn rate I := by
    dsimp [rate]
    refine hLambdaContinuous.div hDensityContinuous ?_
    intro t ht
    exact ne_of_gt (hDensityPositive t ht)
  refine ⟨hAxisRow.1, hZero, hEnd, hRadiusContinuous, hStrict, ?_, ?_⟩
  · intro t ht
    exact ⟨hRowDerivative t ht, hRatePositive t ht⟩
  · exact hRateContinuous

end ExtensionPrinciple.Proofs
