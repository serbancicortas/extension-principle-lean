import ExtensionPrinciple.Proofs.AxisCalculus
import ExtensionPrinciple.Proofs.DomainJointRegularity

/-! The already proved regular-axis relation on an arbitrary development
chart, sourceTeX58–117,1199–1211. Restriction/translation is internal. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Before the future corner, the axis lapse relation holds in either domain
policy, by restricting and translating the proved punctured-triangle identity. -/
theorem source_axis_nu_add_lambda_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {u : ℝ}
    (hui : D.initial ≤ u) (huEnd : u < D.endpoint) : F.nu u u + F.lambda u u = 0 := by
  let E := puncturedTriangle D.initial D.endpoint
  have hSourceE : Internal.SourceSolution E F :=
    source_solution_restrict (puncturedTriangle_subset_domain D) hSource
  have hSourceZero : Internal.SourceSolution (originalTriangle (D.initial-D.endpoint))
      (translatedFields D.endpoint F) := by
    simpa only [E,translatedDomain_endpoint_normalization] using source_solution_translated D.endpoint hSourceE
  have hAxis := source_axis_nu_add_lambda hSourceZero (sub_le_sub_right hui D.endpoint)
    (sub_neg.mpr huEnd)
  simpa only [translatedFields,translatedField,sub_add_cancel] using hAxis

end ExtensionPrinciple.Proofs
