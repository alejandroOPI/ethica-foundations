import Ethica.Proofs.LocalKnowledge

namespace Ethica.Proofs.II.EncounterOrder

open I PartII Profiles

variable {W J K X C D V R A U : Type} {answer : W → K → X}

/-- A run of encounters with one observer. The environment can
change the next test in response to earlier encounters. We compare
worlds with the same choice rule, so the choice cannot disclose a
hidden answer independently. The index set need not be finite. -/
structure Round (answer : W → K → X) (J : Type) where
  before : J → J → Prop
  founded : WellFounded before
  query : W → J → K
  step : ∀ s t j, (∀ k, before k j →
    query s k = query t k ∧ answer s (query s k) = answer t (query t k)) →
    query s j = query t j

variable (q : Round answer J)

def Round.record (w : W) (j : J) := (q.query w j, answer w (q.query w j))

def Round.asked (w : W) (k : K) := ∃ j, q.query w j = k

/-- Even with branching, the record is fixed exactly by answers
on the branch actually taken. No answers on other branches enter. -/
theorem sameIff (w v : W) :
    q.record w = q.record v ↔
      ∀ k, q.asked w k → answer w k = answer v k := by
  constructor
  · rintro same _ ⟨j,rfl⟩
    have pair := congrFun same j
    have test : q.query w j = q.query v j := congrArg Prod.fst pair
    exact (congrArg Prod.snd pair).trans (congrArg (answer v) test.symm)
  · intro answers
    funext j
    induction j using q.founded.induction with
    | h j ih =>
      have test := q.step w v j (fun k lt =>
        ⟨congrArg Prod.fst (ih k lt),congrArg Prod.snd (ih k lt)⟩)
      exact Prod.ext test ((answers _ ⟨j,rfl⟩).trans (congrArg (answer v) test))

def profile (answer : W → K → X) (probe : C → K) (w : W) (c : C) :=
  answer w (probe c)

/-- Local variation in a disposition, holding all other possible
answers fixed, including answers to tests never made. -/
def editable (answer : W → K → X) (w : W) (k : K) :=
  ∃ v, answer w k ≠ answer v k ∧ ∀ l, l ≠ k → answer w l = answer v l

/-- Only one omitted probe need be independently variable. Keep
the witness, since the same pair must work for reflection. -/
theorem hidden {w : W} {k : K} (miss : ¬ q.asked w k)
    (edit : editable answer w k) :
    ∃ v, q.record w = q.record v ∧ answer w k ≠ answer v k := by
  obtain ⟨v,diff,rest⟩ := edit
  refine ⟨v,(sameIff q w v).mpr ?_,diff⟩
  intro l asked
  exact rest l (fun same => miss (same ▸ asked))

/-- A sharp coverage test when omitted answers admit independent
variation. Without this premise correlations can settle a profile. -/
theorem coverage (probe : C → K) (w : W)
    (vary : ∀ c, ¬ q.asked w (probe c) → editable answer w (probe c)) :
    Settled q.record (profile answer probe) w ↔ ∀ c, q.asked w (probe c) := by
  constructor
  · intro known c
    apply Classical.byContradiction
    intro miss
    obtain ⟨v,same,diff⟩ := hidden q miss (vary c miss)
    exact diff (congrFun (known v same) c)
  · intro asked v same
    exact funext fun c => (sameIff q w v).mp same _ (asked c)

/-- II.29 corollary, for information carried by this whole sequence
of chance contacts. Two counterfactual edits suffice. The self and
the body use the same edit. The external body can require a different
one. All three claims concern full responses, not mere existence. -/
theorem corollary {f : Frame X A U} (i : Ideas f) (own : C → K) (other : D → K)
    (view : W → V) (reflected : W → R) (w : W)
    (ordinary : ∀ v, q.record w = q.record v → view w = view v)
    (noGain : ∀ v, view w = view v → reflected w = reflected v)
    (inside : ∃ c, ¬ q.asked w (own c) ∧ editable answer w (own c))
    (outside : ∃ d, ¬ q.asked w (other d) ∧ editable answer w (other d)) :
    (¬ Settled reflected (fun v c => i.idea (profile answer own v c)) w) ∧
    (¬ Settled view (profile answer own) w) ∧
    (¬ Settled view (profile answer other) w) := by
  obtain ⟨c,miss,edit⟩ := inside
  obtain ⟨d,skip,vary⟩ := outside
  obtain ⟨v,same,diff⟩ := hidden q miss edit
  obtain ⟨u,equal,change⟩ := hidden q skip vary
  refine ⟨?_,fun known => diff (congrFun (known v (ordinary v same)) c),
    fun known => change (congrFun (known u (ordinary u equal)) d)⟩
  intro known
  have eq := congrFun (known v (noGain v (ordinary v same))) c
  exact diff (by simpa only [i.faithful,profile] using congrArg i.object eq)

/-- II.40 restricted to the possibilities left open at one
encounter. None of the premises has to be clear elsewhere. -/
theorem combine (view : W → V) (feature : J → W → X) (compute : (J → X) → R)
    (w : W) (clear : ∀ j, Settled view (feature j) w) :
    Settled view (fun v => compute (fun j => feature j v)) w := by
  let Possible := {v : W // view w = view v}
  have each (j) : Determines (fun v : Possible => view v.val)
      (fun v => feature j v.val) :=
    fun s t _ => (clear j _ s.property).symm.trans (clear j _ t.property)
  intro v same
  exact II.functionalReport (fun s : Possible => view s.val) (fun j s => feature j s.val)
    compute each ⟨w,rfl⟩ ⟨v,same⟩ same

/-- The comparisons mentioned in II.29S concern features jointly
available to the mind. Opposition has its own test, since unequal
things need not be opposed. No knowledge of an entire individual
or of the origin of this disposition to compare is inferred. -/
def relations (opposes : X → X → Prop) (values : J → X) (j k : J) :=
  (values j = values k, values j ≠ values k, opposes (values j) (values k))

theorem comparison (view : W → V) (feature : J → W → X)
    (opposes : X → X → Prop) (w : W) (clear : ∀ j, Settled view (feature j) w) :
    Settled view (fun v => relations opposes (fun j => feature j v)) w :=
  combine view feature (relations opposes) w clear

/-- Does a change of labels preserve distinctness and opposition on
the displayed values? The labels need not be recoverable elsewhere. -/
def relabel (opposes : X → X → Prop) (x y : J → X) :=
  ∃ change : X → X, (∀ j, change (x j) = y j) ∧
    (∀ j k, change (x j) = change (x k) → x j = x k) ∧
    ∀ j k, opposes (x j) (x k) ↔ opposes (change (x j)) (change (x k))

/-- II.29S can require less than separate knowledge of each value.
The exact condition for the whole comparison table is freedom
to change labels only in ways that preserve its structure. -/
theorem comparisonIff (view : W → V) (feature : J → W → X)
    (opposes : X → X → Prop) (w : W) :
    Settled view (fun v => relations opposes (fun j => feature j v)) w ↔
      ∀ v, view w = view v →
        relabel opposes (fun j => feature j w) (fun j => feature j v) := by
  constructor
  · intro fixed v same
    have table (j k) := congrFun (congrFun (fixed v same) j) k
    have equal (j k) : feature j w = feature k w ↔ feature j v = feature k v :=
      (congrArg Prod.fst (table j k)).to_iff
    have choose (x : X) : ∃ y, ∀ j, feature j w = x → feature j v = y := by
      by_cases hit : ∃ k, feature k w = x
      · obtain ⟨k,rfl⟩ := hit
        exact ⟨feature k v,fun j => (equal j k).mp⟩
      · exact ⟨x,fun j eq => (hit ⟨j,eq⟩).elim⟩
    let change (x) := Classical.choose (choose x)
    have send (j) : change (feature j w) = feature j v :=
      (Classical.choose_spec (choose _) j rfl).symm
    refine ⟨change,send,?_,?_⟩
    · intro j k
      rw [send,send]
      exact (equal j k).mpr
    · intro j k
      rw [send,send]
      exact (congrArg (fun p => p.2.2) (table j k)).to_iff
  · intro change v same
    obtain ⟨g,send,inj,preserves⟩ := change v same
    dsimp only at send preserves
    funext j k
    have eq : feature j w = feature k w ↔ feature j v = feature k v := by
      rw [← send j,← send k]
      exact ⟨congrArg g,inj j k⟩
    have opp := preserves j k
    rw [send,send] at opp
    exact Prod.ext (propext eq) (Prod.ext (propext (not_congr eq)) (propext opp))

end Ethica.Proofs.II.EncounterOrder
