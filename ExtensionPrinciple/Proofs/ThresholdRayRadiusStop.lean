import ExtensionPrinciple.Proofs.BasicCalculus
import ExtensionPrinciple.Proofs.BoundaryTime
import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import ExtensionPrinciple.Internal.CylinderChart
import Mathlib.Topology.Order.IntermediateValue

/-! A source incoming ray reaches any prescribed positive radius below the
cylinder radius before its outer endpoint. Source correspondence:
latest TeX1118–1120. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_incoming_ray_radius_stop
    {ui κ K rstar : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hrstar : 0 < rstar) (hrstarL : rstar < C.radius)
    (hBudget : K * C.radius ≤
      Internal.boundaryDuration F C C.a0 C.a1) :
    ∃ U, C.a0 < U ∧ U < C.boundary C.a0 ∧
      U ∈ Set.Icc C.a0 C.a1 ∧
      (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C ∧
      (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis ∧
      F.r U (C.boundary C.a0) = rstar ∧
      radiusCylinderBoundaryTime F C U ≤ K * C.radius := by
  let v₀ := C.boundary C.a0
  have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartOff : (C.a0,v₀) ∈ (originalTriangle ui).offAxis := by
    simpa [v₀] using hStart.1
  have hStartCoords :=
    (originalTriangle_offAxis_mem_iff ui (C.a0,v₀)).mp hStartOff
  have hui : ui ≤ C.a0 := hStartCoords.1
  have ha0v : C.a0 < v₀ := hStartCoords.2.1
  have hv₀0 : v₀ ≤ 0 := hStartCoords.2.2
  have hRadiusStart : F.r C.a0 v₀ = C.radius := by simpa [v₀] using hStart.2
  have hRay := hGeometry.2 C hC le_rfl le_rfl le_rfl
  have hArrival := hRay.2 C.a0 ⟨le_rfl,hC.1.le⟩ hBudget
  have hV₀Interval : v₀ ∈ Set.Icc C.a0 C.a1 := by simpa [v₀] using hArrival.1
  have hA1End := hC.2.2 C.a1 ⟨hC.1.le,le_rfl⟩
  have hA1Coords :=
    (originalTriangle_offAxis_mem_iff ui (C.a1,C.boundary C.a1)).mp hA1End.1
  have hA1Negative : C.a1 < 0 := lt_of_lt_of_le hA1Coords.2.1 hA1Coords.2.2
  have hv₀Negative : v₀ < 0 := lt_of_le_of_lt hV₀Interval.2 hA1Negative
  have hAxisPoint : (v₀,v₀) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (v₀,v₀)).mpr
      ⟨hui.trans hV₀Interval.1,le_rfl,hv₀Negative,hv₀0⟩
  have hAxisRadius : F.r v₀ v₀ = 0 :=
    (hSource.2.1.2.2.2.1 v₀ hAxisPoint).1
  have hRadiusContinuous : ContinuousOn (fun u => F.r u v₀)
      (Set.Icc C.a0 v₀) :=
    source_radius_continuousOn_uSegment hSource hui hv₀Negative le_rfl hv₀0
  have hNegativeContinuous : ContinuousOn (fun u => -F.r u v₀)
      (Set.Icc C.a0 v₀) := hRadiusContinuous.neg
  have hLevel : -rstar ∈ Set.Icc (-F.r C.a0 v₀) (-F.r v₀ v₀) := by
    rw [hRadiusStart,hAxisRadius]
    exact ⟨neg_le_neg hrstarL.le,neg_le_neg hrstar.le⟩
  obtain ⟨U,hURay,hNegativeRadius⟩ :=
    intermediate_value_Icc ha0v.le hNegativeContinuous hLevel
  have hRadius : F.r U v₀ = rstar := by linarith
  have hA0Strict : C.a0 < U := by
    by_contra hNot
    have hEq : U = C.a0 := le_antisymm (le_of_not_gt hNot) hURay.1
    rw [hEq,hRadiusStart] at hRadius
    linarith
  have hV0Strict : U < v₀ := by
    by_contra hNot
    have hEq : U = v₀ := le_antisymm hURay.2 (le_of_not_gt hNot)
    rw [hEq,hAxisRadius] at hRadius
    linarith
  have hUInterval : U ∈ Set.Icc C.a0 C.a1 :=
    ⟨hURay.1,hURay.2.trans hV₀Interval.2⟩
  have hOffAxis : (U,v₀) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (U,v₀)).mpr
      ⟨hui.trans hUInterval.1,hV0Strict,hv₀0⟩
  have hCylinder : (U,v₀) ∈ Internal.cylinderPoints (originalTriangle ui) F C := by
    refine ⟨hOffAxis.1,hUInterval,?_⟩
    rw [hRadius]
    exact hrstarL.le
  have hTimeCalc := radiusCylinder_boundaryTime_calculus hSource hC
  have hTimeMonotone := hTimeCalc.2.2.monotoneOn
  have hUTimeLE : radiusCylinderBoundaryTime F C U ≤
      radiusCylinderBoundaryTime F C v₀ :=
    hTimeMonotone hUInterval hV₀Interval hV0Strict.le
  have hDurationTime := radiusCylinder_boundaryDuration_eq_time_difference hSource hC
    ⟨le_rfl,hC.1.le⟩ hV₀Interval hV₀Interval.1
  have hInitialTime : radiusCylinderBoundaryTime F C C.a0 = 0 := by
    simp [radiusCylinderBoundaryTime]
  have hDurationBound :
      radiusCylinderBoundaryTime F C v₀ ≤ K * C.radius := by
    calc
      radiusCylinderBoundaryTime F C v₀ =
          radiusCylinderBoundaryTime F C v₀ -
            radiusCylinderBoundaryTime F C C.a0 := by rw [hInitialTime]; ring
      _ = Internal.boundaryDuration F C C.a0 v₀ := hDurationTime.symm
      _ ≤ K * C.radius := hArrival.2
  refine ⟨U,hA0Strict,hV0Strict,hUInterval,hCylinder,hOffAxis,hRadius,?_⟩
  exact hUTimeLE.trans hDurationBound

end ExtensionPrinciple.Proofs
