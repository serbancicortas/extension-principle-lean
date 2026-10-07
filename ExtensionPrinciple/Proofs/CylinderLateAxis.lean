import ExtensionPrinciple.Proofs.CylinderChartAxis
import ExtensionPrinciple.Proofs.BoundaryTimeDuration

/-! Late slices have only entered incoming rays: the axis label is nonnegative,
source TeX1197–1201. The time-to-axis estimate is consumed from proved P03
geometry on an internally constructed truncated cylinder. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual late axis label is nonnegative. The duration condition is local
typing for a slice; it is never an assumption on the frozen root. -/
theorem radiusCylinder_late_axis_nonnegative {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} {κ K s : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hGeometry : Internal.CylinderGeometry D F C κ K)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : K * C.radius ≤ s) : 0 ≤ radiusCylinderChartAxisTime F C s := by
  have hRay := hGeometry.2 C hC le_rfl le_rfl le_rfl
  have hEntry := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hSameRay : C.a0 ∈ Set.Icc C.a0 (min C.a1 (C.boundary C.a0)) :=
    ⟨le_rfl,le_min hC.1.le hEntry.1.2.le⟩
  have hK : 1 ≤ K := by
    have h := hRay.1 C.a0 ⟨le_rfl,hC.1.le⟩ C.a0 hSameRay
    rw [div_self (hSource.2.2.1 _ hEntry.1.1).1.ne'] at h
    exact h
  have hsPositive : 0 < s :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one hK) hC.2.1) hLate
  let u := radiusCylinderOutgoingTimeInverse F C s
  have hInv := radiusCylinder_coordinate_inverse_properties hSource hC
  have hu : u ∈ Set.Icc C.a0 C.a1 := hInv.2.1.2.1 s hs
  have hTau : radiusCylinderBoundaryTime F C u = s := hInv.2.1.2.2.2 s hs
  have hStartTime := (radiusCylinder_chart_boundary_normalization hSource hC).1
  have huLt : C.a0 < u := by
    by_contra h
    have huEq : u = C.a0 := le_antisymm (not_lt.mp h) hu.1
    rw [huEq,hStartTime] at hTau
    exact (ne_of_gt hsPositive) hTau.symm
  let C0 : Internal.RadiusCylinder := ⟨C.a0,u,C.radius,C.boundary⟩
  have hC0 : Internal.IsRadiusCylinder D F C0 := by
    refine ⟨huLt,hC.2.1,?_⟩
    intro w hw
    exact hC.2.2 w ⟨hw.1,hw.2.trans hu.2⟩
  have hRay0 := hGeometry.2 C0 hC0 le_rfl hu.2 le_rfl
  have hDuration : Internal.boundaryDuration F C0 C.a0 u = s := by
    change Internal.boundaryDuration F C C.a0 u = s
    rw [radiusCylinder_boundaryDuration_eq_time_difference hSource hC
      ⟨le_rfl,hC.1.le⟩ hu hu.1,hTau,hStartTime,sub_zero]
  have hArrival := hRay0.2 C.a0 ⟨le_rfl,huLt.le⟩ (by
    change K*C.radius ≤ Internal.boundaryDuration F C0 C.a0 u
    rw [hDuration]
    exact hLate)
  have hEntryLe : C.boundary C.a0 ≤ u := hArrival.1.2
  have hMono := (radiusCylinder_incomingTimeExtension_strictMono hSource hC).1.monotoneOn
  have hBoundaryEnd := (radiusCylinder_boundary_label_inverse hSource hC).1.monotoneOn
    ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le
  have huEnd : u ≤ C.boundary C.a1 :=
    hu.2.trans (hC.2.2 C.a1 ⟨hC.1.le,le_rfl⟩).1.2.le
  have hTimeLe := hMono hBoundaryEnd huEnd hEntryLe
  have hNorm := (radiusCylinder_chart_boundary_normalization hSource hC).2.2
    C.a0 ⟨le_rfl,hC.1.le⟩
  rw [hNorm.1,hStartTime] at hTimeLe
  exact hTimeLe

end ExtensionPrinciple.Proofs
