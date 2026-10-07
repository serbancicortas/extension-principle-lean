import ExtensionPrinciple.Proofs.DomainRestriction

/-! Translation of the actual source domains and field representatives.
Source: latest TeX lines 58–117 and 1931–1945. The new coordinates sample
old coordinates `(u+c,v+c)`; taking `c=ui` normalizes the initial label to zero.
Both boundary policies are preserved. This packet does not apply a BV theorem. -/

namespace ExtensionPrinciple.Proofs

def translatedDomain (c : ℝ) (D : TriangleDomain) : TriangleDomain :=
  ⟨D.initial - c, D.endpoint - c, D.future⟩

def shiftPoint (c : ℝ) (p : Point) : Point := (p.1 + c, p.2 + c)

def translatedField (c : ℝ) (f : ScalarField) : ScalarField :=
  fun u v => f (u + c) (v + c)

def translatedFields (c : ℝ) (F : NullFields) : NullFields :=
  ⟨translatedField c F.r, translatedField c F.m,
    translatedField c F.phi, translatedField c F.lambda,
    translatedField c F.nu, translatedField c F.theta,
    translatedField c F.zeta⟩

theorem translatedDomain_points_iff (c : ℝ) (D : TriangleDomain) (p : Point) :
    p ∈ (translatedDomain c D).points ↔ shiftPoint c p ∈ D.points := by
  rcases D with ⟨a, b, future⟩
  cases future <;>
    dsimp [translatedDomain, TriangleDomain.points, shiftPoint] <;>
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem translatedDomain_offAxis_iff (c : ℝ) (D : TriangleDomain) (p : Point) :
    p ∈ (translatedDomain c D).offAxis ↔ shiftPoint c p ∈ D.offAxis := by
  change (p ∈ (translatedDomain c D).points ∧ p.1 < p.2) ↔
    (shiftPoint c p ∈ D.points ∧ p.1 + c < p.2 + c)
  rw [translatedDomain_points_iff]
  constructor
  · rintro ⟨hp, huv⟩
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, huv⟩
    exact ⟨hp, by linarith⟩

theorem translatedDomain_uSlice_iff (c : ℝ) (D : TriangleDomain) (u v : ℝ) :
    u ∈ (translatedDomain c D).uSlice v ↔ u + c ∈ D.uSlice (v + c) :=
  translatedDomain_points_iff c D (u, v)

theorem translatedDomain_vSlice_iff (c : ℝ) (D : TriangleDomain) (u v : ℝ) :
    v ∈ (translatedDomain c D).vSlice u ↔ v + c ∈ D.vSlice (u + c) :=
  translatedDomain_points_iff c D (u, v)

@[simp] theorem mu_translatedFields (c : ℝ) (F : NullFields) (u v : ℝ) :
    mu (translatedFields c F) u v = mu F (u + c) (v + c) := by
  have hcond : u + c = v + c ↔ u = v := by
    constructor <;> intro h <;> linarith
  simp only [mu, translatedFields, translatedField, hcond]

@[simp] theorem alpha_translatedFields (c : ℝ) (F : NullFields) (u v : ℝ) :
    alpha (translatedFields c F) u v = alpha F (u + c) (v + c) := rfl

theorem translatedDomain_originalTriangle (ui : ℝ) :
    translatedDomain ui (originalTriangle ui) = puncturedTriangle 0 (-ui) := by
  simp [translatedDomain, originalTriangle, puncturedTriangle]

end ExtensionPrinciple.Proofs
