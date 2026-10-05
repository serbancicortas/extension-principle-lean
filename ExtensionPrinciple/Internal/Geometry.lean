import ExtensionPrinciple.Internal.CylinderChart

/-! P03 statement only. Source: TeX 422–505; dependencies S,P01,P02.
All geometric bounds and boundary constructions below are conclusions, not source premises. -/

noncomputable section
namespace ExtensionPrinciple.Internal

/-- Uniform geometry with shared constants throughout the punctured original domain. -/
def PointwiseGeometry (ui : ℝ) (F : NullFields) (ℓ Λ κ : ℝ) : Prop :=
  0 < ℓ ∧ 0 < Λ ∧ 0 < κ ∧
  (∀ p ∈ (originalTriangle ui).points,
    ℓ ≤ F.lambda p.1 p.2 ∧ F.lambda p.1 p.2 ≤ Λ ∧
    κ ≤ 1 - mu F p.1 p.2 ∧ 1 - mu F p.1 p.2 ≤ 1 ∧ ℓ ≤ -F.nu p.1 p.2) ∧
  ∀ u ∈ Set.Ico ui 0, ℓ * (-u) ≤ F.r u 0 ∧ F.r u 0 ≤ Λ * (-u)

/-- Same B on the limiting cone; its missing endpoint is excluded from integration. -/
def LimitingConeBlueshiftBound (ui : ℝ) (F : NullFields) (B : ℝ) : Prop :=
  (∫⁻ u in Set.Ioo ui 0, ENNReal.ofReal (blueshiftDensity F u 0)) ≤ ENNReal.ofReal B

/-- Shared P03 witness, including construction at every available positive radius. -/
def GeometryWitness (ui : ℝ) (F : NullFields) (B ℓ Λ κ : ℝ) : Prop :=
  PointwiseGeometry ui F ℓ Λ κ ∧ LimitingConeBlueshiftBound ui F B ∧
  (∀ a0 a1 b : ℝ, ui ≤ a0 → a0 < a1 → a1 < 0 → 0 < b → b ≤ F.r a1 0 →
    ∃ vb : ℝ → ℝ, IsRadiusCylinder (originalTriangle ui) F ⟨a0, a1, b, vb⟩) ∧
  (∀ C : RadiusCylinder, IsRadiusCylinder (originalTriangle ui) F C →
    CylinderGeometry (originalTriangle ui) F C κ (Λ / ℓ))

/-- Exact predecessor-node output; witnesses precede all point/cylinder quantifiers. -/
def GeometryConclusion (ui : ℝ) (F : NullFields) (B : ℝ) : Prop :=
  ∃ ℓ Λ κ : ℝ, GeometryWitness ui F B ℓ Λ κ

/-- P03: source assumptions plus specified finite cone bound yield uniform geometry.
Source TeX 422–505; dependencies S,P01,P02, with no BV transport input. -/
def uniformGeometry (ui : ℝ) (F : NullFields) : Prop :=
  ∀ (_hSource : OriginalData ui F) (B : ℝ) (_hB : 0 ≤ B)
    (_hBlueshift : CompleteBlueshiftBound ui F B), GeometryConclusion ui F B

end ExtensionPrinciple.Internal
