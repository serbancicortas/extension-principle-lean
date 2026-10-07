import ExtensionPrinciple.Proofs.CylinderChartMonotonicity
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity

/-! Actual radius-cylinder points lie within the one auxiliary chart,
source TeX824–850. No containment estimate is introduced as a premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

private theorem triangle_point_bounds {D : TriangleDomain} {p : Point}
    (hp : p ∈ D.points) : D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ D.endpoint := by
  cases h : D.future <;> simp only [TriangleDomain.points,h,Set.mem_setOf_eq] at hp
  · exact ⟨hp.1,hp.2.1,hp.2.2.2⟩
  · exact ⟨hp.1,hp.2.1,hp.2.2.2⟩

/-- Every cylinder point has incoming label between its initial outgoing
label and its actual radius boundary, hence within the fixed chart interval. -/
theorem radiusCylinder_point_label_bounds {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C)
    {p : Point} (hp : p ∈ Internal.cylinderPoints D F C) :
    C.a0 ≤ p.2 ∧ p.2 ≤ C.boundary p.1 ∧ p.2 ≤ C.boundary C.a1 := by
  have hP := triangle_point_bounds hp.1
  have hB := hC.2.2 p.1 hp.2.1
  have hBP := triangle_point_bounds hB.1.1
  have hUEnd : p.1 < D.endpoint := lt_of_lt_of_le hB.1.2 hBP.2.2
  have hMono := source_radius_outgoing_strictMonoOn_domain hSource hP.1 hUEnd
  have hLess : p.2 ≤ C.boundary p.1 := by
    by_contra h
    have hlt : C.boundary p.1 < p.2 := lt_of_not_ge h
    have hR := hMono ⟨hBP.2.1,hBP.2.2⟩ ⟨hP.2.1,hP.2.2⟩ hlt
    rw [hB.2] at hR
    exact (not_lt_of_ge hp.2.2) hR
  have hBoundaryMono := (radiusCylinder_boundary_label_inverse hSource hC).1.monotoneOn
  have hUpper := hBoundaryMono hp.2.1 ⟨hC.1.le,le_rfl⟩ hp.2.1.2
  exact ⟨hp.2.1.1.trans hP.2.1,hLess,hLess.trans hUpper⟩

end ExtensionPrinciple.Proofs
