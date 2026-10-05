import ExtensionPrinciple.Internal.Geometry

/-! P18 statement only. TeX 1720–1743; dependencies S,P01,P02,P03.
The instability paper's annular argument is reproduced internally, not imported. -/
noncomputable section
namespace ExtensionPrinciple.Internal

/-- Terminal-cone decay and mass monotonicity; all filters stay before the endpoint. -/
def TerminalMassConclusion (ui : ℝ) (F : NullFields) : Prop :=
  Filter.Tendsto (fun u => F.m u 0 / F.r u 0) (endpointFilter ui) (nhds 0) ∧
  Filter.Tendsto (fun u => F.m u 0 / (-u)) (endpointFilter ui) (nhds 0) ∧
  Filter.Tendsto (fun u => mu F u 0) (endpointFilter ui) (nhds 0) ∧
  AntitoneOn (fun u => F.m u 0) (Set.Ico ui 0)

/-- P18: consume the P03 output; no terminal-cone decay is itself a premise. -/
def terminalConeMassDecay (ui : ℝ) (F : NullFields) : Prop :=
  ∀ (_hSource : OriginalData ui F) (B : ℝ) (_hB : 0 ≤ B)
    (_hBlueshift : CompleteBlueshiftBound ui F B) (_hP03 : GeometryConclusion ui F B),
    TerminalMassConclusion ui F

end ExtensionPrinciple.Internal
