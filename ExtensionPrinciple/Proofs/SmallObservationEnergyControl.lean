import ExtensionPrinciple.Proofs.BoundaryEnergyIntegrals
import ExtensionPrinciple.Proofs.CylinderBoundaryObservationTransport
import ExtensionPrinciple.Proofs.SquareObservationEnergyBound

/-! Absolute energy change controlled by the actual complete square observation,
latest TeX1184–1197. Trace continuity and the chart domain are consequences
of the source solution and certified cylinder, not extra hypotheses. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_energy_change_le_observation
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (c : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    |Internal.shiftedBoundaryEnergy F C c
        (radiusCylinderOutgoingTimeInverse F C s) -
      Internal.shiftedBoundaryEnergy F C c
        (radiusCylinderOutgoingTimeInverse F C 0)| ≤
      Internal.boundaryObservation F C c C.a0 C.a1 := by
  have hMap := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.1
  have hInv := (radiusCylinder_coordinate_inverse_calculus hSource hC).1.2.continuousOn
  have hRatios := source_ratios_C1On hSource
  have hA := ((radiusCylinder_trace_contDiffOn hSource hC hRatios.2).continuousOn).comp hInv hMap
  have hT := ((radiusCylinder_trace_contDiffOn hSource hC hRatios.1).continuousOn).comp hInv hMap
  have hZ := (radiusCylinder_trace_continuousOn hSource hC hSource.1.2.2.2.2.continuousOn).comp hInv hMap
  have hN := (radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn).comp hInv hMap
  have hQ := (hZ.div hN.neg (by
    intro t ht
    have hNu : Internal.boundaryTrace C F.nu (radiusCylinderOutgoingTimeInverse F C t) < 0 :=
      (hSource.2.2.1 _ (hC.2.2 _ (hMap t ht)).1.1).2.1
    exact neg_ne_zero.mpr hNu.ne)).add hT
  have hBound := interval_energy_integral_abs_le_square_observation
    (hA.sub (continuousOn_const (c := c))) hQ hs
  have hEnergy := radiusCylinder_chartShiftedEnergy_integral hSource hC c
    (a := 0) (b := s) le_rfl hs.1 hs.2
  have hObs := radiusCylinder_boundaryObservation_chart hSource hC c
  have hIntegrals : (∫ t in 0..s,
      (Internal.boundaryTrace C (alphaRatio F) (radiusCylinderOutgoingTimeInverse F C t)-c) *
        (Internal.boundaryTrace C F.zeta (radiusCylinderOutgoingTimeInverse F C t) /
          (-Internal.boundaryTrace C F.nu (radiusCylinderOutgoingTimeInverse F C t)) +
          Internal.boundaryTrace C (scalarRatio F) (radiusCylinderOutgoingTimeInverse F C t)) -
        (Internal.boundaryTrace C F.zeta (radiusCylinderOutgoingTimeInverse F C t) /
          (-Internal.boundaryTrace C F.nu (radiusCylinderOutgoingTimeInverse F C t)) +
          Internal.boundaryTrace C (scalarRatio F) (radiusCylinderOutgoingTimeInverse F C t))^2/2) =
      Internal.shiftedBoundaryEnergy F C c (radiusCylinderOutgoingTimeInverse F C s) -
        Internal.shiftedBoundaryEnergy F C c (radiusCylinderOutgoingTimeInverse F C 0) := by
    calc
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = _ := hEnergy
  simp only [Function.comp_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.add_apply] at hBound
  rw [hIntegrals] at hBound
  simpa only [radiusCylinderChartObservationDensity,Internal.boundaryTrace] using
    hBound.trans_eq hObs

end ExtensionPrinciple.Proofs
