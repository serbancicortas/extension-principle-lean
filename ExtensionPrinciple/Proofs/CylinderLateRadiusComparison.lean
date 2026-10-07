import ExtensionPrinciple.Proofs.CylinderLateIncomingBounds
import ExtensionPrinciple.Proofs.CylinderChartAxis
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Radius comparison on the actual incoming chart slice after the late-time
threshold. Source: latest TeX 1199–1211. Derivatives and continuity are
derived from the source partial laws on the clipped chart domain. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On a late incoming chart slice, radius lies between its time above the
axis divided by the ray constant and that time itself. -/
theorem radiusCylinder_chartLate_radius_bounds
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {κ K s t : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hGeometry : Internal.CylinderGeometry D F C κ K)
    (hq : (s,t) ∈ radiusCylinderChartPoints D F C)
    (hLate : K * C.radius ≤ s) :
    (t - radiusCylinderChartAxisTime F C s) / K ≤
        radiusCylinderChartRadius F C s t ∧
      radiusCylinderChartRadius F C s t ≤
        t - radiusCylinderChartAxisTime F C s := by
  let gamma := radiusCylinderChartAxisTime F C
  let f := fun y => radiusCylinderChartRadius F C s y
  let I := Set.Icc (gamma s) s
  have hChartDomain :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hq
  have hSliceFacts := radiusCylinder_chartAxis_timeSlice hSource hC s hChartDomain.1
  have hWidth : gamma s < s := by
    simpa [gamma] using hSliceFacts.1
  have htI : t ∈ I := ⟨hChartDomain.2.1, hChartDomain.2.2⟩
  have hLateRates : ∀ y ∈ I,
      1 / K ≤ radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C y) ∧
      radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C y) ≤ 1 := by
    intro y hy
    have hySlice : y ∈ radiusCylinderChartTSlice D F C s := by
      rw [hSliceFacts.2]
      exact hy
    have hPoint : (s,y) ∈ radiusCylinderChartPoints D F C := by
      change y ∈ radiusCylinderChartTSlice D F C s at hySlice
      exact hySlice
    have hBounds := radiusCylinder_chartLate_incomingRate_bounds
      hSource hC hGeometry hPoint hLate
    exact ⟨hBounds.2.1, hBounds.2.2⟩
  have hDeriv : ∀ y ∈ I,
      HasDerivWithinAt f
        (radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C y)) I y := by
    intro y hy
    have hySlice : y ∈ radiusCylinderChartTSlice D F C s := by
      rw [hSliceFacts.2]
      exact hy
    have hPoint : (s,y) ∈ radiusCylinderChartPoints D F C := by
      change y ∈ radiusCylinderChartTSlice D F C s at hySlice
      exact hySlice
    have hPartial :=
      (radiusCylinder_chartRadius_partialDerivatives hSource hC s y hPoint).2
    rw [hSliceFacts.2] at hPartial
    simpa [f, radiusCylinderIncomingRate] using hPartial
  have hContinuous : ContinuousOn f I := by
    intro y hy
    exact (hDeriv y hy).continuousWithinAt
  have hDifferentiable : DifferentiableOn ℝ f (interior I) := by
    intro y hy
    have hyI : y ∈ I := interior_subset hy
    have hyOpen : y ∈ Set.Ioo (gamma s) s := by
      simpa [I, interior_Icc] using hy
    have hAt := (hDeriv y hyI).hasDerivAt (Icc_mem_nhds hyOpen.1 hyOpen.2)
    exact hAt.differentiableAt.differentiableWithinAt
  have hDerivLower : ∀ y ∈ interior I, (1 / K) ≤ deriv f y := by
    intro y hy
    have hyOpen : y ∈ Set.Ioo (gamma s) s := by
      simpa [I, interior_Icc] using hy
    have hyI : y ∈ I := interior_subset hy
    have hAt := (hDeriv y hyI).hasDerivAt (Icc_mem_nhds hyOpen.1 hyOpen.2)
    rw [hAt.deriv]
    exact (hLateRates y hyI).1
  have hDerivUpper : ∀ y ∈ interior I, deriv f y ≤ 1 := by
    intro y hy
    have hyOpen : y ∈ Set.Ioo (gamma s) s := by
      simpa [I, interior_Icc] using hy
    have hyI : y ∈ I := interior_subset hy
    have hAt := (hDeriv y hyI).hasDerivAt (Icc_mem_nhds hyOpen.1 hyOpen.2)
    rw [hAt.deriv]
    exact (hLateRates y hyI).2
  have hLowerChange := (convex_Icc (gamma s) s).mul_sub_le_image_sub_of_le_deriv
    hContinuous hDifferentiable hDerivLower (gamma s) ⟨le_rfl, hWidth.le⟩ t htI htI.1
  have hUpperChange := (convex_Icc (gamma s) s).image_sub_le_mul_sub_of_deriv_le
    hContinuous hDifferentiable hDerivUpper (gamma s) ⟨le_rfl, hWidth.le⟩ t htI htI.1
  have hAxisFacts := (radiusCylinder_chartAxis_properties hSource hC).2 s hChartDomain.1
  have hZero : f (gamma s) = 0 := by
    change radiusCylinderChartRadius F C s (radiusCylinderChartAxisTime F C s) = 0
    exact hAxisFacts.2.1
  rw [hZero, sub_zero] at hLowerChange hUpperChange
  have hLower : (t - gamma s) / K ≤ f t := by
    calc
      (t - gamma s) / K = (1 / K) * (t - gamma s) := by
        ring
      _ ≤ f t := hLowerChange
  have hUpper : f t ≤ t - gamma s := by
    simpa using hUpperChange
  simpa [gamma, f] using And.intro hLower hUpper

end ExtensionPrinciple.Proofs
