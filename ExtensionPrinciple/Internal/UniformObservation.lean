import ExtensionPrinciple.Internal.ThresholdObservation

/-! P15 statement only. TeX 1152–1543; dependencies P03,P07,P11,P12,P14.
P12–P14 small-mass localization, resolvent and inner flux arguments are internal,
not hypotheses. Observation constants precede every field/cylinder/mass/shift. -/
noncomputable section
namespace ExtensionPrinciple.Internal

/-- P15: observation remains uniform as the initial mass/radius ratio tends to zero. -/
def uniformMassObservation : Prop :=
  ∀ (κ K : ℝ), 0 < κ → K ≥ 1 →
    ∃ Cobs δm : ℝ, 0 < Cobs ∧ 0 < δm ∧
      ∀ (D : TriangleDomain) (F : NullFields) (C : RadiusCylinder),
        SourceSolution D F → IsRadiusCylinder D F C → CylinderGeometry D F C κ K →
        0 < boundaryTrace C F.m C.a0 →
        boundaryDuration F C C.a0 C.a1 = Cobs * C.radius →
        ∀ c : ℝ, δm * boundaryTrace C F.m C.a0 <
          boundaryObservation F C c C.a0 C.a1

end ExtensionPrinciple.Internal
