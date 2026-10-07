import ExtensionPrinciple.Proofs.DomainTranslation

/-! Exact inverse and endpoint normalization identities for the coordinate
translation from TeX lines 58–117. These are algebraic identities for the
already-defined translated objects; no source-solution transport is used. -/

namespace ExtensionPrinciple.Proofs

theorem translatedDomain_roundtrip (c : ℝ) (D : TriangleDomain) :
    translatedDomain (-c) (translatedDomain c D) = D := by
  cases D with
  | mk a b future =>
    cases future <;> simp [translatedDomain] <;> ring

theorem translatedField_roundtrip (c : ℝ) (f : ScalarField) :
    translatedField (-c) (translatedField c f) = f := by
  funext u v
  change f ((u + (-c)) + c) ((v + (-c)) + c) = f u v
  congr 1 <;> ring

theorem translatedFields_roundtrip (c : ℝ) (F : NullFields) :
    translatedFields (-c) (translatedFields c F) = F := by
  cases F
  simp only [translatedFields, translatedField_roundtrip]

theorem translatedDomain_endpoint_normalization (D : TriangleDomain) :
    translatedDomain D.endpoint (puncturedTriangle D.initial D.endpoint) =
      originalTriangle (D.initial - D.endpoint) := by
  simp [translatedDomain, puncturedTriangle, originalTriangle]

end ExtensionPrinciple.Proofs
