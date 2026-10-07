import ExtensionPrinciple.Proofs.CylinderChartBijection
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus
import ExtensionPrinciple.Proofs.IncomingTimeExtension
import ExtensionPrinciple.Proofs.CylinderChartRadiusTransport
import ExtensionPrinciple.Proofs.CylinderChartNormalization
import ExtensionPrinciple.Proofs.CylinderChartContainment
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The actual regular axis in the fixed P07 characteristic chart, source
TeX824–850 and 1199–1211. Only axis points certified by the cylinder are used;
no sign or duration estimate for the chart curve is asserted. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open scoped ContDiff

/-- Incoming time along the actual regular axis in the fixed outer chart. -/
def radiusCylinderChartAxisTime (F : NullFields)
    (C : Internal.RadiusCylinder) (s : ℝ) : ℝ :=
  radiusCylinderIncomingTimeExtension F C
    (radiusCylinderOutgoingTimeInverse F C s)

private theorem radiusCylinder_axisPoint_mem {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hC : Internal.IsRadiusCylinder D F C) {u : ℝ}
    (hu : u ∈ Set.Icc C.a0 C.a1) : (u,u) ∈ D.points := by
  have hBoundaryOff := (hC.2.2 u hu).1
  have hBoundaryPoint : (u,C.boundary u) ∈ D.points := hBoundaryOff.1
  cases hFuture : D.future
  · simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq] at hBoundaryPoint ⊢
    exact ⟨hBoundaryPoint.1, le_rfl, hBoundaryPoint.2.2.1,
      hBoundaryPoint.2.2.1.le⟩
  · simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq] at hBoundaryPoint ⊢
    exact ⟨hBoundaryPoint.1, le_rfl, hBoundaryPoint.2.2.1,
      hBoundaryPoint.2.2.1⟩

/-- The chart's axis graph is C¹, consists of actual source axis points with
zero pulled-back radius, and has its source-derived positive derivative. -/
theorem radiusCylinder_chartAxis_properties {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ContDiffOn ℝ 1 (radiusCylinderChartAxisTime F C)
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) ∧
    (∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
      (s, radiusCylinderChartAxisTime F C s) ∈ radiusCylinderChartPoints D F C ∧
      radiusCylinderChartRadius F C s (radiusCylinderChartAxisTime F C s) = 0 ∧
      HasDerivWithinAt (radiusCylinderChartAxisTime F C)
        (radiusCylinderEntryDensityExtension F C
            (radiusCylinderOutgoingTimeInverse F C s) /
          (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s))))
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
      0 < radiusCylinderEntryDensityExtension F C
          (radiusCylinderOutgoingTimeInverse F C s) /
        (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
          (C.boundary (radiusCylinderOutgoingTimeInverse F C s)))) := by
  let T := radiusCylinderBoundaryTime F C C.a1
  let uInv := radiusCylinderOutgoingTimeInverse F C
  let tExt := radiusCylinderIncomingTimeExtension F C
  let gamma := radiusCylinderChartAxisTime F C
  have hInverseProperties := radiusCylinder_coordinate_inverse_properties hSource hC
  have hInverseCalculus := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hExtension := radiusCylinder_incomingTime_extension_properties hSource hC
  have hEndOff := (hC.2.2 C.a1 ⟨hC.1.le, le_rfl⟩).1
  have hEndLt : C.a1 < C.boundary C.a1 := hEndOff.2
  have hUMap : Set.MapsTo uInv (Set.Icc 0 T) (Set.Iic (C.boundary C.a1)) := by
    intro s hs
    have hu := hInverseProperties.2.1.2.1 s hs
    exact le_of_lt (lt_of_le_of_lt hu.2 hEndLt)
  have hExtensionC1 : ContDiffOn ℝ 1 tExt (Set.Iic (C.boundary C.a1)) :=
    hExtension.2.2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hGammaC1 : ContDiffOn ℝ 1 gamma (Set.Icc 0 T) := by
    change ContDiffOn ℝ 1 (tExt ∘ uInv) (Set.Icc 0 T)
    exact hExtensionC1.comp hInverseCalculus.1.2 hUMap
  refine ⟨?_, ?_⟩
  · simpa [T, gamma, radiusCylinderChartAxisTime] using hGammaC1
  · intro s hs
    let u := uInv s
    have hu : u ∈ Set.Icc C.a0 C.a1 := hInverseProperties.2.1.2.1 s hs
    have hAxisPoint : (u,u) ∈ D.points := radiusCylinder_axisPoint_mem hC hu
    have hCentre := hSource.2.1
    have hAxisRadius : F.r u u = 0 := (hCentre.2.2.2.1 u hAxisPoint).1
    have hAxisCylinder : (u,u) ∈ Internal.cylinderPoints D F C := by
      refine ⟨hAxisPoint, hu, ?_⟩
      rw [hAxisRadius]
      exact hC.2.1.le
    have hBijection := radiusCylinder_chart_bijection hSource hC
    have hTau : radiusCylinderBoundaryTime F C u = s :=
      hInverseProperties.2.1.2.2.2 s hs
    have hChartPoint :
        radiusCylinderChartMap F C (u,u) =
          (s, radiusCylinderChartAxisTime F C s) := by
      apply Prod.ext
      · exact hTau
      · rfl
    have hForward := hBijection.1 (u,u) hAxisCylinder
    rw [hChartPoint] at hForward
    have hUInverse : uInv s = u := by
      have h := congrArg Prod.fst hForward.2
      simpa [radiusCylinderChartInverse] using h
    have hTInverse : radiusCylinderIncomingTimeInverse F C
        (radiusCylinderChartAxisTime F C s) = u := by
      have h := congrArg Prod.snd hForward.2
      simpa [radiusCylinderChartInverse] using h
    have hChartRadius :
        radiusCylinderChartRadius F C s (radiusCylinderChartAxisTime F C s) = 0 := by
      change F.r (uInv s)
        (radiusCylinderIncomingTimeInverse F C
          (radiusCylinderChartAxisTime F C s)) = 0
      rw [hUInverse, hTInverse, hAxisRadius]
    have hUInvDerivative := hInverseCalculus.1.1 s hs
    have hExtDerivative := hExtension.2.1 u
      (hUMap hs)
    have hDerivative := hExtDerivative.1.comp s hUInvDerivative hUMap
    have hSigns := hSource.2.2.1 (u,C.boundary u) (hC.2.2 u hu).1.1
    have hDensityPositive := hExtDerivative.2
    refine ⟨hForward.1, hChartRadius, ?_, ?_⟩
    · change HasDerivWithinAt (fun x => tExt (uInv x))
        (radiusCylinderEntryDensityExtension F C (uInv s) /
          (-F.nu (uInv s) (C.boundary (uInv s))))
        (Set.Icc 0 T) s
      simpa [uInv, tExt, u, Function.comp_def, div_eq_mul_inv] using hDerivative
    · exact div_pos hDensityPositive (neg_pos.mpr hSigns.2.1)

end ExtensionPrinciple.Proofs
