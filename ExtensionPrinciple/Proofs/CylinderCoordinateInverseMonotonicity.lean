import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Order of the actual inverse characteristic coordinates used in the
weighted Volterra domain, latest TeX1261–1277. Positivity follows from the
source rates and the internally constructed entry density. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem radiusCylinder_coordinate_inverse_strictMonoOn
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    StrictMonoOn (radiusCylinderOutgoingTimeInverse F C)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) ∧
    StrictMonoOn (radiusCylinderIncomingTimeInverse F C)
      (Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1)) := by
  have hCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  constructor
  · refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun s => (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
        (C.boundary (radiusCylinderOutgoingTimeInverse F C s)))⁻¹)
      (convex_Icc 0 (radiusCylinderBoundaryTime F C C.a1)) hCalc.1.2.continuousOn ?_ ?_
    · intro s hs
      exact (hCalc.1.1 s (interior_subset hs)).mono interior_subset
    · intro s hs
      have hu := hProps.2.1.2.1 s (interior_subset hs)
      exact inv_pos.mpr (neg_pos.mpr
        (hSource.2.2.1 _ (hC.2.2 _ hu).1.1).2.1)
  · refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun t => (radiusCylinderEntryDensityExtension F C (radiusCylinderIncomingTimeInverse F C t))⁻¹)
      (convex_Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1)) hCalc.2.2.continuousOn ?_ ?_
    · intro t ht
      exact (hCalc.2.1 t (interior_subset ht)).mono interior_subset
    · intro t ht
      have hv := hProps.2.2.2.1 t (interior_subset ht)
      exact inv_pos.mpr ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1 _ hv.2).2

end ExtensionPrinciple.Proofs
