import ExtensionPrinciple.Proofs.CharacteristicDerivativeUniqueness

/-! Off-axis joint derivatives recovered from the explicit characteristic
laws for C1 fields, sourceTeX58–117,801–818. Source corner traces are retained. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The two-component scalar gradient from prescribed characteristic slopes. -/
def characteristicScalarGradient (a b : ℝ) : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ a).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ b)

/-- C1 joint regularity and the actual characteristic laws determine the
joint derivative at every off-axis point, including initial/future faces. -/
theorem C1On_hasFDerivWithinAt_of_characteristicLaws {D : TriangleDomain}
    {f fu fv : ScalarField} (hf : C1On D f)
    (hU : HasULaw D f fu D.offAxis) (hV : HasVLaw D f fv D.offAxis)
    {p : Point} (hp : p ∈ D.offAxis) :
    HasFDerivWithinAt (fun q : Point => f q.1 q.2)
      (characteristicScalarGradient (fu p.1 p.2) (fv p.1 p.2)) D.points p := by
  let j := fderivWithin ℝ (fun q : Point => f q.1 q.2) D.points p
  have hFD : HasFDerivWithinAt (fun q : Point => f q.1 q.2) j D.points p :=
    (hf.differentiableOn_one p hp.1).hasFDerivWithinAt
  have hEmbedU : HasDerivWithinAt (fun u : ℝ => (u,p.2)) ((1,0) : Point)
      (D.uSlice p.2) p.1 :=
    (hasDerivWithinAt_id (x := p.1) (s := D.uSlice p.2)).prodMk
      (hasDerivWithinAt_const (x := p.1) (s := D.uSlice p.2) (c := p.2))
  have hEmbedV : HasDerivWithinAt (fun v : ℝ => (p.1,v)) ((0,1) : Point)
      (D.vSlice p.1) p.2 :=
    (hasDerivWithinAt_const (x := p.2) (s := D.vSlice p.1) (c := p.1)).prodMk
      (hasDerivWithinAt_id (x := p.2) (s := D.vSlice p.1))
  have hCompU := hFD.comp_hasDerivWithinAt p.1 hEmbedU (fun u hu => hu)
  have hCompV := hFD.comp_hasDerivWithinAt p.2 hEmbedV (fun v hv => hv)
  change HasDerivWithinAt (fun u => f u p.2) (j (1,0)) (D.uSlice p.2) p.1 at hCompU
  change HasDerivWithinAt (fun v => f p.1 v) (j (0,1)) (D.vSlice p.1) p.2 at hCompV
  have hA : j (1,0) = fu p.1 p.2 :=
    (offAxis_uSlice_uniqueDiffWithinAt hp).eq_deriv (D.uSlice p.2) hCompU (hU p hp)
  have hB : j (0,1) = fv p.1 p.2 :=
    ((offAxis_vSlice_uniqueDiffOn hp).uniqueDiffWithinAt hp.1).eq_deriv
      (D.vSlice p.1) hCompV (hV p hp)
  have hJ : j = characteristicScalarGradient (fu p.1 p.2) (fv p.1 p.2) := by
    apply ContinuousLinearMap.ext
    intro q
    rcases q with ⟨x,y⟩
    have hRep : ((x,y) : Point) = x • ((1,0) : Point) + y • ((0,1) : Point) := by simp
    calc
      j (x,y) = x*j (1,0) + y*j (0,1) := by rw [hRep]; simp only [map_add,map_smul,smul_eq_mul]
      _ = x*(fu p.1 p.2) + y*(fv p.1 p.2) := by rw [hA,hB]
      _ = characteristicScalarGradient (fu p.1 p.2) (fv p.1 p.2) (x,y) := by
        simp [characteristicScalarGradient,ContinuousLinearMap.coprod_apply,
          ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  exact hFD.congr_fderiv hJ

end ExtensionPrinciple.Proofs
