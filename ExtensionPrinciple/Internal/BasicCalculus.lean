import ExtensionPrinciple.StatementInterface

/-! Statement-layer source vocabulary only; no analytical lemma is proved.
Source: bounded-blueshift-extension.tex:58–117,379–415. Graph ownership: P01.
The conjunctions below contain only the existing source standing assumptions. -/

noncomputable section
namespace ExtensionPrinciple.Internal
open MeasureTheory

/-- Source C¹ Einstein–scalar class on the stated domain, without global bounds or gauge. -/
def SourceSolution (D : TriangleDomain) (F : NullFields) : Prop :=
  LocalC1Fields D F ∧ RegularCentre D F ∧ UntrappedSigns D F ∧
    PrimitiveFieldEquations D F

/-- Existing original-solution assumptions; no blueshift bound or BV transport is hidden. -/
def OriginalData (ui : ℝ) (F : NullFields) : Prop :=
  ui < 0 ∧ SourceSolution (originalTriangle ui) F ∧
    InitialGauge ui (originalTriangle ui) F ∧ C1InitialAlphaOnNeighborhood ui F

/-- The specified witness B of the frozen extended-real complete blueshift bound. -/
def CompleteBlueshiftBound (ui : ℝ) (F : NullFields) (B : ℝ) : Prop :=
  ∀ v ∈ Set.Ioo ui 0,
    (∫⁻ u in Set.Ioo ui v, ENNReal.ofReal (blueshiftDensity F u v)) ≤ ENNReal.ofReal B

/-- Endpoint approach stays inside the original labels. -/
def endpointFilter (ui : ℝ) : Filter ℝ := nhdsWithin 0 (Set.Ioo ui 0)

end ExtensionPrinciple.Internal
