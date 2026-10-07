import ExtensionPrinciple.Proofs.ShiftedBoundaryEnergyDerivative
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus

/-! P08: shifted boundary balance in the one proved normalized chart.
Sole latest TeX920–931, with boundary time and inverses fromP07. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Exact normalized shifted-energy balance on the actual closed time image. -/
theorem radiusCylinder_chartShiftedEnergy_hasDerivWithinAt {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (c : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    HasDerivWithinAt
      (fun z => Internal.shiftedBoundaryEnergy F C c (radiusCylinderOutgoingTimeInverse F C z))
      ((alphaRatio F (radiusCylinderOutgoingTimeInverse F C s)
          (C.boundary (radiusCylinderOutgoingTimeInverse F C s))-c) *
        (F.zeta (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) /
          (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) +
          scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) -
        1/2 * (F.zeta (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) /
          (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) +
          scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s)))^2)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s := by
  have hMap := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.1
  have hu := hMap s hs
  have hEnergy := radiusCylinder_shiftedBoundaryEnergy_hasDerivWithinAt hSource hC c hu
  have hInv := (radiusCylinder_coordinate_inverse_calculus hSource hC).1.1 s hs
  have hComp := hEnergy.comp s hInv hMap
  apply hComp.congr_deriv
  have hNuNe : F.nu (radiusCylinderOutgoingTimeInverse F C s)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) ≠ 0 :=
    ne_of_lt (hSource.2.2.1 _ (hC.2.2 _ hu).1.1).2.1
  field_simp [hNuNe] <;> ring

end ExtensionPrinciple.Proofs
