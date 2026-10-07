import ExtensionPrinciple.Proofs.CylinderExistence
import ExtensionPrinciple.Internal.CylinderChart

/-! Construction and inherited geometry for a contained smaller radius
cylinder. Source: latest TeX 433–505, 859–891, 1491–1495. The radius-level
curve is produced from the actual source solution; its geometry is inherited
from the outer cylinder. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- A smaller level radius on a contained outgoing interval gives an actual
regular cylinder, with the same geometric constants as the outer cylinder. -/
theorem source_contained_radius_cylinder_exists
    {ui κ K a0 a1 b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hStart : C.a0 ≤ a0) (ha01 : a0 < a1) (hEnd : a1 ≤ C.a1)
    (hb : 0 < b) (hbRadius : b ≤ C.radius) :
    ∃ C' : Internal.RadiusCylinder,
      C'.a0 = a0 ∧ C'.a1 = a1 ∧ C'.radius = b ∧
        Internal.IsRadiusCylinder (originalTriangle ui) F C' ∧
        Internal.CylinderGeometry (originalTriangle ui) F C' κ K := by
  have hOuterStart := hC.2.2 C.a0 ⟨le_rfl, hC.1.le⟩
  have hOuterStartCoords :=
    (originalTriangle_offAxis_mem_iff ui (C.a0, C.boundary C.a0)).mp hOuterStart.1
  have hui : ui ≤ a0 := hOuterStartCoords.1.trans hStart
  have ha1InOuter : a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans ha01.le, hEnd⟩
  have hOuterAtA1 := hC.2.2 a1 ha1InOuter
  have hOuterAtA1Coords :=
    (originalTriangle_offAxis_mem_iff ui (a1, C.boundary a1)).mp hOuterAtA1.1
  have ha10 : a1 < 0 :=
    lt_of_lt_of_le hOuterAtA1Coords.2.1 hOuterAtA1Coords.2.2
  have huiA1 : ui ≤ a1 := hui.trans ha01.le
  have hRadiusMonotone := radius_outgoing_strictMonoOn hSource huiA1 ha10
  have hBoundaryInterval : C.boundary a1 ∈ Set.Icc a1 0 :=
    ⟨hOuterAtA1Coords.2.1.le, hOuterAtA1Coords.2.2⟩
  have hAxisInterval : (0:ℝ) ∈ Set.Icc a1 0 := ⟨ha10.le, le_rfl⟩
  have hRadiusAtAxis : C.radius ≤ F.r a1 0 := by
    calc
      C.radius = F.r a1 (C.boundary a1) := hOuterAtA1.2.symm
      _ ≤ F.r a1 0 := by
        exact hRadiusMonotone.monotoneOn hBoundaryInterval hAxisInterval
          hOuterAtA1Coords.2.2
  have hbAxis : b ≤ F.r a1 0 := hbRadius.trans hRadiusAtAxis
  obtain ⟨vb, hValid⟩ :=
    source_radius_cylinder_exists hSource hui ha01 ha10 hb hbAxis
  let C' : Internal.RadiusCylinder := ⟨a0, a1, b, vb⟩
  have hC' : Internal.IsRadiusCylinder (originalTriangle ui) F C' := by
    simpa only [C'] using hValid
  have hStart' : C.a0 ≤ C'.a0 := by simpa only [C'] using hStart
  have hEnd' : C'.a1 ≤ C.a1 := by simpa only [C'] using hEnd
  have hRadius' : C'.radius ≤ C.radius := by
    simpa only [C'] using hbRadius
  have hGeometry' : Internal.CylinderGeometry (originalTriangle ui) F C' κ K := by
    constructor
    · intro p hp
      change p ∈ Internal.cylinderPoints (originalTriangle ui) F C' at hp
      have hpOuter : p ∈ Internal.cylinderPoints (originalTriangle ui) F C :=
        ⟨hp.1,
        ⟨hStart'.trans hp.2.1.1, hp.2.1.2.trans hEnd'⟩,
        hp.2.2.trans hRadius'⟩
      exact hGeometry.1 p hpOuter
    · intro C'' hC'' hStart'' hEnd'' hRadius''
      exact hGeometry.2 C'' hC''
        (hStart'.trans hStart'') (hEnd''.trans hEnd')
        (hRadius''.trans hRadius')
  refine ⟨C', ?_, ?_, ?_, hC', hGeometry'⟩
  · rfl
  · rfl
  · rfl

end ExtensionPrinciple.Proofs
