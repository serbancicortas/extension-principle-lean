import ExtensionPrinciple.Proofs.CoordinateSubintervalTransport
import ExtensionPrinciple.Proofs.CylinderCoordinateInverse
import ExtensionPrinciple.Proofs.BoundaryTime
import ExtensionPrinciple.Internal.BoundaryEnergy

/-! Exact extended-real variation transport from a contained radius boundary
into the one fixed outer-boundary time chart. Source TeX801–850,1199–1211.
No finiteness assumption or real conversion is used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The smaller boundary's alpha-ratio variation on `[a,b]` equals the
variation of its trace composed with the outer cylinder's global time inverse
on the corresponding time interval. -/
theorem radiusCylinder_boundaryVariation_chart_restriction {D : TriangleDomain}
    {F : NullFields} {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hC' : Internal.IsRadiusCylinder D F C')
    (hOuterStart : C.a0 ≤ C'.a0) (hOuterEnd : C'.a1 ≤ C.a1)
    {a b : ℝ} (ha : a ∈ Set.Icc C'.a0 C'.a1)
    (hb : b ∈ Set.Icc C'.a0 C'.a1) (hab : a ≤ b) :
    eVariationOn
      (fun s => Internal.boundaryTrace C' (alphaRatio F)
        (radiusCylinderOutgoingTimeInverse F C s))
      (Set.Icc (radiusCylinderBoundaryTime F C a)
        (radiusCylinderBoundaryTime F C b)) =
      Internal.boundaryVariation F C' a b := by
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hOuterAB : C.a0 < C.a1 :=
    lt_of_le_of_lt hOuterStart (lt_of_lt_of_le hC'.1 hOuterEnd)
  have haOuter : a ∈ Set.Icc C.a0 C.a1 :=
    ⟨hOuterStart.trans ha.1, ha.2.trans hOuterEnd⟩
  have hbOuter : b ∈ Set.Icc C.a0 C.a1 :=
    ⟨hOuterStart.trans hb.1, hb.2.trans hOuterEnd⟩
  have hTransport := coordinate_globalInverse_subinterval_variation
    (g := Internal.boundaryTrace C' (alphaRatio F))
    hOuterAB haOuter hbOuter hab hTime.2.1.continuousOn hTime.2.2
  simpa only [radiusCylinderOutgoingTimeInverse,
    Internal.boundaryVariation] using hTransport

end ExtensionPrinciple.Proofs
