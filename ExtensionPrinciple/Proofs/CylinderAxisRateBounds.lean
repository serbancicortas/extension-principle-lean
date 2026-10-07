import ExtensionPrinciple.Proofs.CylinderLateAxis
import ExtensionPrinciple.Proofs.GeometryBoundaryCalculus

/-! Late-axis derivative bound in the single characteristic chart,
source TeX1197–1211. The axis lapse comparison and P03 entering-ray bound
are consumed as proved internal results. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The coefficient of the actual axis derivative is at most the same P03 K
on late slices. No bound on the auxiliary earlier-label density is assumed. -/
theorem radiusCylinder_late_axis_derivative_bound {ui : ℝ} {F : NullFields}
    {C : Internal.RadiusCylinder} {κ K s : ℝ}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : K * C.radius ≤ s) :
    radiusCylinderEntryDensityExtension F C (radiusCylinderOutgoingTimeInverse F C s) /
      (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
        (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) ≤ K := by
  let u := radiusCylinderOutgoingTimeInverse F C s
  have hu := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.1 s hs
  have hBoundary := hC.2.2 u hu
  have hBounds := (originalTriangle_mem_iff ui (u,C.boundary u)).mp hBoundary.1.1
  have hAxisPoint : (u,u) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u,u)).mpr ⟨hBounds.1,le_rfl,hBounds.2.2.1,hBounds.2.2.1.le⟩
  have hAxisLambda := (hSource.2.2.1 _ hAxisPoint).1
  have hGamma := radiusCylinder_late_axis_nonnegative hSource hC hGeometry hs hLate
  have hvEntry : u ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1) := by
    refine ⟨?_,hu.2.trans (hC.2.2 C.a1 ⟨hC.1.le,le_rfl⟩).1.2.le⟩
    by_contra h
    have hNegative := (radiusCylinder_incomingTimeExtension_strictMono hSource hC).2 u
      (lt_of_not_ge h)
    exact (not_lt_of_ge hGamma) hNegative
  let u0 := radiusCylinderBoundaryInverse C u
  have hInverse := radiusCylinder_boundary_label_inverse hSource hC
  have hu0 : u0 ∈ Set.Icc C.a0 C.a1 := hInverse.2.2.1 u hvEntry
  have hRight : C.boundary u0 = u := hInverse.2.2.2.2 u hvEntry
  have hu0u : u0 ≤ u := by
    have hOff : u0 < C.boundary u0 := (hC.2.2 u0 hu0).1.2
    rw [hRight] at hOff
    exact hOff.le
  have huRay : u ∈ Set.Icc u0 (min C.a1 (C.boundary u0)) := by
    refine ⟨hu0u,le_min hu.2 ?_⟩
    exact hRight.ge
  have hRatio := (hGeometry.2 C hC le_rfl le_rfl le_rfl).1 u0 hu0 u huRay
  rw [hRight] at hRatio
  have hEntryPositive : 0 < F.lambda u0 u := by
    have h := (hSource.2.2.1 _ (hC.2.2 u0 hu0).1.1).1
    rw [hRight] at h
    exact h
  have hK : 0 ≤ K := (div_pos hEntryPositive hAxisLambda).le.trans hRatio
  have hDensity : radiusCylinderEntryDensityExtension F C u = F.lambda u0 u := by
    dsimp [radiusCylinderEntryDensityExtension,positiveDensityExtension]
    rw [if_neg (not_lt.mpr hvEntry.1)]
    rfl
  have hAxisCompare := source_negNu_ge_axisLambda hSource hBounds.1 hBounds.2.2.1
    ⟨hBoundary.1.2.le,hBounds.2.2.2⟩
  have hProduct : radiusCylinderEntryDensityExtension F C u ≤
      K * (-F.nu u (C.boundary u)) := by
    rw [hDensity]
    exact ((div_le_iff₀ hAxisLambda).mp hRatio).trans
      (mul_le_mul_of_nonneg_left hAxisCompare hK)
  exact (div_le_iff₀ (neg_pos.mpr (hSource.2.2.1 _ hBoundary.1.1).2.1)).mpr hProduct

end ExtensionPrinciple.Proofs
