import ExtensionPrinciple.Proofs.CollarRayTimeComparison
import ExtensionPrinciple.Proofs.CollarTimeMonotonicity
import ExtensionPrinciple.Proofs.ReducedIdentities
import ExtensionPrinciple.Proofs.BasicCalculus
import Mathlib.Topology.Order.IntermediateValue

/-! Actual arrival at a prescribed collar radius from the sharp duration
budget, latest TeX 961–967 and 1000–1004. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- If the cylinder persists for the exact model-time budget, the incoming
ray through its initial boundary point reaches radius `b`.  The ray point,
its cylinder membership, and its elapsed-time bound are all conclusions. -/
theorem source_radiusCylinder_collar_sharp_arrival
    {ui b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGap : 2 * (Internal.boundaryTrace C F.m C.a0 +
        radiusCylinderIncomingFluxTotal F C) < b)
    (hbL : b < C.radius)
    (hBudget :
      (C.radius - b) +
        2 * (Internal.boundaryTrace C F.m C.a0 +
          radiusCylinderIncomingFluxTotal F C) *
          Real.log ((C.radius - 2 * (Internal.boundaryTrace C F.m C.a0 +
            radiusCylinderIncomingFluxTotal F C)) /
            (b - 2 * (Internal.boundaryTrace C F.m C.a0 +
              radiusCylinderIncomingFluxTotal F C))) ≤
        Internal.boundaryDuration F C C.a0 C.a1) :
    ∃ u ∈ Set.Icc C.a0 C.a1,
      (u,C.boundary C.a0) ∈ (originalTriangle ui).offAxis ∧
      (u,C.boundary C.a0) ∈
        Internal.cylinderPoints (originalTriangle ui) F C ∧
      F.r u (C.boundary C.a0) = b ∧
      Internal.boundaryDuration F C C.a0 u ≤
        (C.radius - b) +
          2 * (Internal.boundaryTrace C F.m C.a0 +
            radiusCylinderIncomingFluxTotal F C) *
            Real.log ((C.radius - 2 * (Internal.boundaryTrace C F.m C.a0 +
              radiusCylinderIncomingFluxTotal F C)) /
              (b - 2 * (Internal.boundaryTrace C F.m C.a0 +
                radiusCylinderIncomingFluxTotal F C))) := by
  let M : ℝ := Internal.boundaryTrace C F.m C.a0 +
    radiusCylinderIncomingFluxTotal F C
  let v₀ : ℝ := C.boundary C.a0
  let P : ℝ → ℝ := fun x => x + 2 * M * Real.log (x - 2 * M)
  have hGapM : 2 * M < b := by simpa [M] using hGap
  have hBudgetM :
      (C.radius - b) + 2 * M * Real.log ((C.radius - 2 * M) / (b - 2 * M)) ≤
        Internal.boundaryDuration F C C.a0 C.a1 := by
    simpa [M] using hBudget
  have hStart : (C.a0,v₀) ∈ (originalTriangle ui).offAxis ∧
      F.r C.a0 v₀ = C.radius := by
    simpa [v₀] using hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords :=
    (originalTriangle_offAxis_mem_iff ui (C.a0,v₀)).mp hStart.1
  have hui : ui ≤ C.a0 := hStartCoords.1
  have ha0v : C.a0 < v₀ := hStartCoords.2.1
  have hv0 : v₀ ≤ 0 := hStartCoords.2.2
  have ha10 : C.a1 < 0 := by
    have hEnd := hC.2.2 C.a1 ⟨hC.1.le,le_rfl⟩
    have hEndCoords :=
      (originalTriangle_offAxis_mem_iff ui (C.a1,C.boundary C.a1)).mp hEnd.1
    exact lt_of_lt_of_le hEndCoords.2.1 hEndCoords.2.2
  have hA0E : C.a0 < min C.a1 v₀ := lt_min hC.1 ha0v
  have hE0 : min C.a1 v₀ < 0 := lt_of_le_of_lt (min_le_left _ _) ha10
  have hEv : min C.a1 v₀ ≤ v₀ := min_le_right _ _
  have hIncoming := radius_incoming_strictAntiOn hSource hui hA0E.le
    hEv hv0 hE0
  let I : Set ℝ := Set.Icc C.a0 (min C.a1 v₀)
  have hRayFacts : ∀ s ∈ I,
      (s,v₀) ∈ (originalTriangle ui).points ∧
      (s,v₀) ∈ Internal.cylinderPoints (originalTriangle ui) F C ∧
      F.r s v₀ ≤ C.radius := by
    intro s hs
    have hsDomain : (s,v₀) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (s,v₀)).mpr
        ⟨hui.trans hs.1,hs.2.trans hEv,lt_of_le_of_lt hs.2 hE0,hv0⟩
    have hsRadius : F.r s v₀ ≤ F.r C.a0 v₀ :=
      hIncoming.antitoneOn ⟨le_rfl,hA0E.le⟩ hs hs.1
    have hsCylinder : (s,v₀) ∈ Internal.cylinderPoints
        (originalTriangle ui) F C :=
      ⟨hsDomain,⟨hs.1,hs.2.trans (min_le_left _ _)⟩,
        by simpa only [hStart.2] using hsRadius⟩
    exact ⟨hsDomain,hsCylinder,by simpa only [hStart.2] using hsRadius⟩

  have hStartCylinder : (C.a0,v₀) ∈
      Internal.cylinderPoints (originalTriangle ui) F C :=
    (hRayFacts C.a0 ⟨le_rfl,hA0E.le⟩).2.1
  have hMassStart := source_radiusCylinder_interiorMass_collar_bound
    hSource hC hStartCylinder
  have hMNonneg : 0 ≤ M := by simpa [M] using hMassStart.1.trans hMassStart.2
  have hEndRadius : F.r (min C.a1 v₀) v₀ ≤ b := by
    by_cases hvA1 : v₀ ≤ C.a1
    · have hv0Strict : v₀ < 0 := lt_of_le_of_lt hvA1 ha10
      have hAxisPoint : (v₀,v₀) ∈ (originalTriangle ui).points :=
        (originalTriangle_mem_iff ui (v₀,v₀)).mpr
          ⟨hui.trans ha0v.le,le_rfl,hv0Strict,hv0⟩
      have hAxisRadius : F.r v₀ v₀ = 0 :=
        (hSource.2.1.2.2.2.1 v₀ hAxisPoint).1
      rw [min_eq_right hvA1,hAxisRadius]
      have hbPos : 0 < b := by nlinarith only [hGapM,hMNonneg]
      exact hbPos.le
    · have ha1v : C.a1 ≤ v₀ := (lt_of_not_ge hvA1).le
      rw [min_eq_left ha1v]
      by_contra hNot
      have hbR : b < F.r C.a1 v₀ := lt_of_not_ge hNot
      have hGapEnd : 2 * M < F.r C.a1 v₀ := hGapM.trans hbR
      have hEndI : C.a1 ∈ I := ⟨hC.1.le,by rw [min_eq_left ha1v]⟩
      have hEndCylinder := (hRayFacts C.a1 hEndI).2.1
      have hEndTime := source_radiusCylinder_incomingRay_time_bound hSource hC
        ⟨hC.1.le,le_rfl⟩ hEndCylinder (by simpa [M,v₀] using hGapEnd)
      have hEndTimeModel : Internal.boundaryDuration F C C.a0 C.a1 ≤
          P C.radius - P (F.r C.a1 v₀) := by
        simpa [M,v₀,P] using hEndTime
      have hExactBudget := collarTimePrimitive_difference hGapM hbL.le
      have hPStrict := collarTimePrimitive_strictMonoOn (L := C.radius)
        hMNonneg hGapM
      have hPOrder : P b < P (F.r C.a1 v₀) :=
        hPStrict ⟨le_rfl,hbL.le⟩
          ⟨hbR.le,(hRayFacts C.a1 hEndI).2.2⟩ hbR
      have hStrictTime : P C.radius - P (F.r C.a1 v₀) <
          (C.radius - b) + 2 * M * Real.log ((C.radius - 2 * M) /
            (b - 2 * M)) := by
        rw [← hExactBudget]
        exact sub_lt_sub_left hPOrder (P C.radius)
      have hContradiction :
          Internal.boundaryDuration F C C.a0 C.a1 <
            (C.radius - b) + 2 * M * Real.log ((C.radius - 2 * M) /
              (b - 2 * M)) := lt_of_le_of_lt hEndTimeModel hStrictTime
      linarith only [hBudgetM,hContradiction]

  have hRadiusContinuous : ContinuousOn (fun s => F.r s v₀) I :=
    source_radius_continuousOn_uSegment hSource hui hE0 hEv hv0
  have hNegativeContinuous : ContinuousOn (fun s => -F.r s v₀) I :=
    hRadiusContinuous.neg
  have hNegativeLevel : -b ∈ Set.Icc (-F.r C.a0 v₀)
      (-F.r (min C.a1 v₀) v₀) := by
    exact ⟨neg_le_neg (by simpa only [hStart.2] using hbL.le),
      neg_le_neg hEndRadius⟩
  obtain ⟨u,huI,hNegRadius⟩ :=
    intermediate_value_Icc hA0E.le hNegativeContinuous hNegativeLevel
  have hRadius : F.r u v₀ = b := by linarith
  have huInterval : u ∈ Set.Icc C.a0 C.a1 :=
    ⟨huI.1,huI.2.trans (min_le_left _ _)⟩
  have huLeV : u ≤ v₀ := huI.2.trans hEv
  have huLtV : u < v₀ := by
    by_contra hNot
    have huEq : u = v₀ := le_antisymm huLeV (le_of_not_gt hNot)
    have hv0Strict : v₀ < 0 := by rw [← huEq]; exact lt_of_le_of_lt huI.2 hE0
    have hAxisPoint : (v₀,v₀) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (v₀,v₀)).mpr
        ⟨hui.trans ha0v.le,le_rfl,hv0Strict,hv0⟩
    have hAxisRadius : F.r v₀ v₀ = 0 :=
      (hSource.2.1.2.2.2.1 v₀ hAxisPoint).1
    rw [huEq,hAxisRadius] at hRadius
    have hbPos : 0 < b := by nlinarith only [hGapM,hMNonneg]
    linarith
  have hOffAxis : (u,v₀) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u,v₀)).mpr
      ⟨hui.trans huInterval.1,huLtV,hv0⟩
  have hCylinder : (u,v₀) ∈ Internal.cylinderPoints
      (originalTriangle ui) F C := by
    refine ⟨hOffAxis.1,huInterval,?_⟩
    rw [hRadius]
    exact hbL.le
  have hArrivalGap : 2 * M < F.r u v₀ := by rw [hRadius]; exact hGapM
  have hArrivalTime := source_radiusCylinder_incomingRay_time_bound hSource hC
    huInterval hCylinder (by simpa [M,v₀] using hArrivalGap)
  have hExactBudget := collarTimePrimitive_difference hGapM hbL.le
  have hArrivalModel : Internal.boundaryDuration F C C.a0 u ≤
      P C.radius - P b := by
    simpa [M,v₀,P,hRadius] using hArrivalTime
  have hDuration : Internal.boundaryDuration F C C.a0 u ≤
      (C.radius - b) + 2 * M * Real.log ((C.radius - 2 * M) /
        (b - 2 * M)) := by
    rw [← hExactBudget]
    exact hArrivalModel
  refine ⟨u,huInterval,hOffAxis,hCylinder,hRadius,?_⟩
  simpa [M] using hDuration

end ExtensionPrinciple.Proofs
