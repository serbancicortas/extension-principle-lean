import ExtensionPrinciple.Internal.TerminalCone

/-! P21 statement only. Source TeX 1823–1915; dependencies S,P01,P02,P03,P07,P18.
The envelope is the literal supremum of bad radii, crossings the literal first
threshold infima. Their existence, boundedness, continuity and selection properties
are conclusions. One joint witness supplies the duration budget and late mass point. -/
noncomputable section
namespace ExtensionPrinciple.Internal

/-- Actual radii of later original-domain points with strictly excessive mass ratio. -/
def badRadii (ui : ℝ) (F : NullFields) (ε u : ℝ) : Set ℝ :=
  {ρ | ∃ t v : ℝ, (t, v) ∈ (originalTriangle ui).points ∧
    u ≤ t ∧ ε < mu F t v ∧ ρ = F.r t v}

/-- Source's real supremum, only consumed on its certified nonempty bounded locus. -/
def radiusEnvelope (ui : ℝ) (F : NullFields) (ε u : ℝ) : ℝ :=
  sSup (badRadii ui F ε u)

/-- A fixed epsilon is exceeded at arbitrarily late outgoing times. -/
def ArbitrarilyLateBadPoints (ui : ℝ) (F : NullFields) (ε : ℝ) : Prop :=
  ∀ a : ℝ, ui ≤ a → a < 0 → ∃ t v : ℝ,
    (t, v) ∈ (originalTriangle ui).points ∧ a < t ∧ ε < mu F t v

/-- Source envelope conclusions, including the equality-radius exterior bound. -/
def EnvelopeConclusion (ui : ℝ) (F : NullFields) (ε late : ℝ) : Prop :=
  (∀ u ∈ Set.Ico late 0, (badRadii ui F ε u).Nonempty ∧
    BddAbove (badRadii ui F ε u) ∧ 0 < radiusEnvelope ui F ε u ∧
    radiusEnvelope ui F ε u ≤ 2 * F.m u 0 / ε) ∧
  AntitoneOn (radiusEnvelope ui F ε) (Set.Ico late 0) ∧
  (∀ u ∈ Set.Ico late 0, ContinuousWithinAt (radiusEnvelope ui F ε)
    (Set.Ici u ∩ Set.Ico late 0) u) ∧
  Filter.Tendsto (fun u => radiusEnvelope ui F ε u / (-u))
    (endpointFilter late) (nhds 0) ∧
  (∀ u ∈ Set.Ico late 0, ∀ t v : ℝ, (t, v) ∈ (originalTriangle ui).points →
    u ≤ t → radiusEnvelope ui F ε u ≤ F.r t v → mu F t v ≤ ε)

/-- Literal dyadic radii. -/
def dyadicRadius (b0 : ℝ) (n : ℕ) : ℝ := b0 / (2 : ℝ)^n

/-- The first threshold set and its real infimum; attainment is a conclusion below. -/
def crossingSet (ui : ℝ) (F : NullFields) (ε late b : ℝ) : Set ℝ :=
  {u | u ∈ Set.Ico late 0 ∧ radiusEnvelope ui F ε u ≤ b}

def firstCrossing (ui : ℝ) (F : NullFields) (ε late b : ℝ) : ℝ :=
  sInf (crossingSet ui F ε late b)

/-- Dyadic source assertions, without requiring crossing times to be distinct. -/
def DyadicCrossingConclusion (ui : ℝ) (F : NullFields) (ε late b0 : ℝ) : Prop :=
  let un := fun n => firstCrossing ui F ε late (dyadicRadius b0 n)
  (∀ n : ℕ, (crossingSet ui F ε late (dyadicRadius b0 n)).Nonempty ∧
    BddBelow (crossingSet ui F ε late (dyadicRadius b0 n)) ∧
    un n ∈ Set.Ioo late 0 ∧ radiusEnvelope ui F ε (un n) ≤ dyadicRadius b0 n ∧
    (∀ u ∈ Set.Ico late 0, u < un n → dyadicRadius b0 n < radiusEnvelope ui F ε u) ∧
    (∀ u ∈ Set.Ico (un n) (un (n+1)), dyadicRadius b0 n / 2 < radiusEnvelope ui F ε u)) ∧
  Monotone un ∧ Filter.Tendsto un Filter.atTop (nhds 0) ∧
  Filter.Tendsto (fun n => dyadicRadius b0 n / (-un n)) Filter.atTop (nhds 0) ∧
  (∀ T : ℝ, 0 < T → ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
    T * dyadicRadius b0 n < un (n+1) - un n)

/-- Actual partition after the waiting time; all N intervals have measure H*b. -/
def FitsDurationBudget (F : NullFields) (C : RadiusCylinder)
    (ℓ waiting H : ℝ) (N : ℕ) (times : ℕ → ℝ) : Prop :=
  waiting * C.radius + (N : ℝ) * H * C.radius / ℓ < C.a1 - C.a0 ∧
  times 0 = C.a0 + waiting * C.radius ∧
  (∀ k : ℕ, k ≤ N → times k ∈ Set.Icc C.a0 C.a1) ∧
  (∀ k : ℕ, k < N → times k < times (k+1) ∧
    boundaryDuration F C (times k) (times (k+1)) = H * C.radius) ∧
  times N ≤ C.a0 + waiting * C.radius + (N : ℝ) * H * C.radius / ℓ ∧ times N < C.a1

/-- A bad point from this same cylinder, not merely a supremum or an energy bound. -/
def LateHighMassWitness (ui : ℝ) (F : NullFields) (C : RadiusCylinder)
    (ε uStar : ℝ) : Prop :=
  ∃ t v : ℝ, (t, v) ∈ (originalTriangle ui).points ∧
    uStar ≤ t ∧ t < C.a1 ∧ C.radius / 2 < F.r t v ∧ F.r t v ≤ C.radius ∧
    ε < mu F t v ∧ ε * C.radius / 4 < boundaryTrace C F.m t

/-- Joint selected-cylinder consequence for every budget and every index lower bound. -/
def LongCylinderConclusion (ui : ℝ) (F : NullFields) (ε late b0 ℓ : ℝ) : Prop :=
  ∀ (waiting H : ℝ) (N n0 : ℕ), 0 ≤ waiting → 0 < H →
    ∃ (n : ℕ) (vb : ℝ → ℝ) (times : ℕ → ℝ), n0 ≤ n ∧
      let C : RadiusCylinder :=
        ⟨firstCrossing ui F ε late (dyadicRadius b0 n),
         firstCrossing ui F ε late (dyadicRadius b0 (n+1)), dyadicRadius b0 n, vb⟩
      IsRadiusCylinder (originalTriangle ui) F C ∧
      (∀ t v : ℝ, (t, v) ∈ (originalTriangle ui).points →
        t ∈ Set.Icc C.a0 C.a1 → C.radius ≤ F.r t v → mu F t v ≤ ε) ∧
      FitsDurationBudget F C ℓ waiting H N times ∧
      (∀ uStar ∈ Set.Ico (times N) C.a1, LateHighMassWitness ui F C ε uStar)

/-- P21: for every prescribed small upper bound eta, failure of decay supplies epsilon,
a late subtriangle, shared geometric witnesses, the envelope/crossings and one joint
selection interface. Budget parameters are universally given before the cylinder.
No stabilization, waiting estimate, cone decay or cylinder is assumed without a producer. -/
def longCylinderSelection (ui : ℝ) (F : NullFields) : Prop :=
  ∀ (_hSource : OriginalData ui F) (B : ℝ) (_hB : 0 ≤ B)
    (_hBlueshift : CompleteBlueshiftBound ui F B)
    (_hP03 : GeometryConclusion ui F B) (_hP18 : TerminalMassConclusion ui F)
    (_hFailure : ¬ MuDecay ui F) (eta : ℝ) (_hEta : 0 < eta),
    ∃ (ε late ℓ Λ κ b0 : ℝ), 0 < ε ∧ ε < eta ∧ ui ≤ late ∧ late < 0 ∧
      ArbitrarilyLateBadPoints ui F ε ∧
      (∀ u ∈ Set.Ico late 0, mu F u 0 ≤ ε) ∧ GeometryWitness ui F B ℓ Λ κ ∧
      EnvelopeConclusion ui F ε late ∧ 0 < b0 ∧ b0 < radiusEnvelope ui F ε late ∧
      DyadicCrossingConclusion ui F ε late b0 ∧ LongCylinderConclusion ui F ε late b0 ℓ

end ExtensionPrinciple.Internal
