import ExtensionPrinciple.Proofs.BoundaryInverseContinuity
import ExtensionPrinciple.Proofs.BoundaryInverseDerivative
import ExtensionPrinciple.Proofs.BoundaryInverseRegularity
import ExtensionPrinciple.Proofs.BoundaryLabelInverse
import ExtensionPrinciple.Proofs.BoundaryObservationContinuity
import ExtensionPrinciple.Proofs.BoundaryObservationDerivatives
import ExtensionPrinciple.Proofs.BoundaryScalarDerivative
import ExtensionPrinciple.Proofs.BoundaryTime
import ExtensionPrinciple.Proofs.BoundaryTimeC2
import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.BoundaryVariationChart
import ExtensionPrinciple.Proofs.CharacteristicDerivativeUniqueness
import ExtensionPrinciple.Proofs.CharacteristicJointDerivative
import ExtensionPrinciple.Proofs.ClosedCoordinateInverse
import ExtensionPrinciple.Proofs.ClosedCoordinateInverseDerivative
import ExtensionPrinciple.Proofs.ClosedCoordinateInverseRegularity
import ExtensionPrinciple.Proofs.CoordinateDerivativeTransport
import ExtensionPrinciple.Proofs.CoordinateIntegralTransport
import ExtensionPrinciple.Proofs.CoordinateInverseIntegralTransport
import ExtensionPrinciple.Proofs.CoordinateMeasureTransport
import ExtensionPrinciple.Proofs.CoordinateSubintervalTransport
import ExtensionPrinciple.Proofs.CoordinateVariationTransport
import ExtensionPrinciple.Proofs.CoordinateWeightedMeasureTransport
import ExtensionPrinciple.Proofs.CylinderAxisRateBounds
import ExtensionPrinciple.Proofs.CylinderBoundaryObservationTransport
import ExtensionPrinciple.Proofs.CylinderChartArrivalTransport
import ExtensionPrinciple.Proofs.CylinderChartAxis
import ExtensionPrinciple.Proofs.CylinderChartAxisIdentity
import ExtensionPrinciple.Proofs.CylinderChartBijection
import ExtensionPrinciple.Proofs.CylinderChartContainment
import ExtensionPrinciple.Proofs.CylinderChartDomain
import ExtensionPrinciple.Proofs.CylinderChartGeometryTransport
import ExtensionPrinciple.Proofs.CylinderChartMonotonicity
import ExtensionPrinciple.Proofs.CylinderChartNormalization
import ExtensionPrinciple.Proofs.CylinderChartOuterBoundary
import ExtensionPrinciple.Proofs.CylinderChartRadialRatios
import ExtensionPrinciple.Proofs.CylinderChartRadiusTransport
import ExtensionPrinciple.Proofs.CylinderChartScalarTransport
import ExtensionPrinciple.Proofs.CylinderCoordinateInverse
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus
import ExtensionPrinciple.Proofs.CylinderEnteredRayBounds
import ExtensionPrinciple.Proofs.CylinderLateAxis
import ExtensionPrinciple.Proofs.CylinderLateIncomingBounds
import ExtensionPrinciple.Proofs.CylinderLateRadiusComparison
import ExtensionPrinciple.Proofs.GenericAxisLapseRelation
import ExtensionPrinciple.Proofs.GenericLambdaMonotonicity
import ExtensionPrinciple.Proofs.Geometry
import ExtensionPrinciple.Proofs.IncomingTimeExtension
import ExtensionPrinciple.Proofs.NestedBoundaryChart
import ExtensionPrinciple.Proofs.NestedBoundaryIntegralTransport
import ExtensionPrinciple.Proofs.NestedBoundaryMeasureTransport
import ExtensionPrinciple.Proofs.NullRateRescaling
import ExtensionPrinciple.Proofs.PositiveDensityExtension
import ExtensionPrinciple.Proofs.PositiveTimeAgreement
import ExtensionPrinciple.Proofs.PositiveTimePrimitive

/-! Integrated P07 provider closure, source TeX437–505,801–893,1199–1211.
Uniform geometric constants are obtained from the exact proved P03 target,
then supplied internally to the late-chart estimates for every cylinder. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- P03 supplies shared constants before all cylinder and chart-point
quantifiers. The late-axis and radius estimates consume these proved constants
internally, without adding a geometric estimate to the source hypotheses. -/
theorem source_fixedCylinder_lateChart_bounds (ui : ℝ) (F : NullFields)
    (hOriginal : Internal.OriginalData ui F) (B : ℝ) (hB : 0 ≤ B)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) :
    ∃ ℓ Λ κ : ℝ, Internal.GeometryWitness ui F B ℓ Λ κ ∧
      ∀ C : Internal.RadiusCylinder,
        Internal.IsRadiusCylinder (originalTriangle ui) F C →
        (∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
          (Λ/ℓ) * C.radius ≤ s →
          0 ≤ radiusCylinderChartAxisTime F C s ∧
          HasDerivWithinAt (radiusCylinderChartAxisTime F C)
            (-radiusCylinderOutgoingRate F C (radiusCylinderOutgoingTimeInverse F C s)
                (radiusCylinderOutgoingTimeInverse F C s) /
              radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C s)
                (radiusCylinderOutgoingTimeInverse F C s))
            (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
          0 < -radiusCylinderOutgoingRate F C (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderOutgoingTimeInverse F C s) /
            radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderOutgoingTimeInverse F C s) ∧
          -radiusCylinderOutgoingRate F C (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderOutgoingTimeInverse F C s) /
            radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderOutgoingTimeInverse F C s) ≤ Λ/ℓ) ∧
        (∀ s t, (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C →
          (Λ/ℓ) * C.radius ≤ s →
          1/(Λ/ℓ) ≤ radiusCylinderIncomingRate F C
              (radiusCylinderOutgoingTimeInverse F C s) (radiusCylinderIncomingTimeInverse F C t) ∧
          radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderIncomingTimeInverse F C t) ≤ 1 ∧
          (t-radiusCylinderChartAxisTime F C s)/(Λ/ℓ) ≤ radiusCylinderChartRadius F C s t ∧
          radiusCylinderChartRadius F C s t ≤ t-radiusCylinderChartAxisTime F C s) := by
  obtain ⟨ℓ,Λ,κ,hGeometry⟩ := uniformGeometry_proved ui F hOriginal B hB hBlueshift
  refine ⟨ℓ,Λ,κ,hGeometry,?_⟩
  intro C hC
  have hCylinderGeometry := hGeometry.2.2.2 C hC
  constructor
  · intro s hs hLate
    have hAxis := radiusCylinder_late_axis_slope_identity hOriginal.2.1 hC hCylinderGeometry hs hLate
    exact ⟨radiusCylinder_late_axis_nonnegative hOriginal.2.1 hC hCylinderGeometry hs hLate,
      hAxis.1,hAxis.2.1,hAxis.2.2⟩
  · intro s t hq hLate
    have hRates := radiusCylinder_chartLate_incomingRate_bounds hOriginal.2.1 hC hCylinderGeometry hq hLate
    have hRadius := radiusCylinder_chartLate_radius_bounds hOriginal.2.1 hC hCylinderGeometry hq hLate
    exact ⟨hRates.2.1,hRates.2.2,hRadius.1,hRadius.2⟩

end ExtensionPrinciple.Proofs
