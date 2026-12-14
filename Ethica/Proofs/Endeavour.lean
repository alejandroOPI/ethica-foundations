import Ethica.Proofs.Affirmation

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y W F : Type} {c : Scene X} {k : Nat}

/-- Each option can have several means. The index is a bodily
operation, not an outcome. Nothing requires an operation to succeed. -/
structure Means (c : Scene X) where
  serves : Bool → c.a.Entity → Prop

namespace Means

variable (r : Means c)

def imagined (b : Bool) :=
  ∃ u, r.serves b u ∧ PartII.Path (II.IdeaOrder c.a.frame c.a.ideas) c.viewer.mind
    (c.a.ideas.idea u)

def begins (b : Bool) (u : c.a.Entity) :=
  r.serves b u ∧ PartII.Path c.a.frame.cause c.viewer.body u

def tries (b : Bool) := c.a.effort (c.option b) ∧ ∃ u, r.begins b u

/-- Only the conceptual ancestry of the proposed means matters. -/
def analyzed := II.FiniteAnalysis c.a.frame (fun u => ∃ b, r.serves b u)

theorem routeIff (back : r.analyzed) (b : Bool) :
    r.imagined b ↔ ∃ u, r.begins b u := by
  have eq : c.viewer.mind = c.a.ideas.idea c.viewer.body := by
    rw [← (II.bodyReport c.viewer c.a.ground).1, II.Mind.mind, c.a.ideas.faithful]
  unfold imagined begins
  rw [eq]
  exact exists_congr fun u => and_congr_right fun serves =>
    (II.byAnalysis c.a.ground.cognition c.a.ideas back _ _ ⟨b,serves⟩).symm

/-- Given effort, the extra condition is exactly the availability of
a represented means, even with parallelism for the means. -/
theorem effortIff (back : r.analyzed) {b : Bool}
    (effort : c.a.effort (c.option b)) : r.tries b ↔ r.imagined b :=
  ⟨fun h => (r.routeIff back b).mpr h.2, fun h => ⟨effort, (r.routeIff back b).mp h⟩⟩

/-- The anticipated outcomes of the operation are kept distinct from
the actual outcome. No empty forecast can witness an intention. -/
def aims (b : Bool) (expects : c.a.Entity → W → Prop) (goal : W → Prop) :=
  c.a.effort (c.option b) ∧ ∃ u, r.begins b u ∧
    (∃ w, expects u w) ∧ ∀ w, expects u w → goal w

theorem aimsAt {b : Bool} (action : r.tries b) (expects : c.a.Entity → W → Prop)
    (goal : W → Prop) (openTo : ∀ u, r.serves b u → ∃ w, expects u w)
    (result : ∀ u, r.serves b u → ∀ w, expects u w → goal w) :
    r.aims b expects goal := by
  obtain ⟨effort, u, start⟩ := action
  exact ⟨effort, u, start, openTo u start.1, result u start.1⟩

end Means

def Scene.motive (s : Scene X) (b : Bool) :=
  if b then s.gain else s.loss ∧ s.restores

theorem representedMeans (r : Means c) (back : r.analyzed) (b : Bool)
    (motive : c.motive b) (route : r.imagined b) :
    (if b then c.affirms else c.denies) ∧ r.tries b := by
  cases b with
  | true =>
    have effort := gainOption c motive
    exact ⟨effort, (r.effortIff back effort.1).mpr route⟩
  | false =>
    have effort := (reliefOption c motive.1 motive.2).1
    exact ⟨effort, (r.effortIff back effort.1).mpr route⟩

def approves (b : Bool) (a : Affect) := if b then seeks a else avoids a

def echo (k : Nat) (a : Affect) := scale k (imitate true ⟨0,0⟩ a)

theorem rehearsedApproval (d : Rehearsal) (care : 0 < k) (r : Means c) (back : r.analyzed)
    (b : Bool) (other : approves b d.observed)
    (register : approves b (scale k d.response) → c.motive b) (route : r.imagined b) :
    r.tries b := by
  have shared : approves b (scale k d.response) := by
    have reflected := imitationDisplay d.toDisplay d.alike d.accurate d.openMarks
    cases b
    · exact (signs care _).2.mpr (reflected.2.1.mpr other)
    · exact (signs care _).1.mpr (reflected.1.mpr other)
  exact (representedMeans r back b (register shared) route).2

/-- Exclusive possession is a constraint on the anticipated worlds.
It does not grant control over the rival or guarantee possession. -/
theorem forecastScarcity (d : Rehearsal) (care : 0 < k) (enjoys : seeks d.observed)
    (r : Means c) (back : r.analyzed)
    (register : seeks (scale k d.response) → c.gain) (route : r.imagined true)
    (me rival : Y) (different : me ≠ rival)
    (expects : c.a.Entity → W → Prop) (has : W → Y → Prop)
    (possible : ∀ u, r.serves true u → ∃ w, expects u w)
    (obtainable : ∀ u, r.serves true u → ∀ w, expects u w → has w me)
    (exclusive : ∀ w x y, has w x → has w y → x = y) :
    r.aims true expects (fun w => has w me ∧ ¬ has w rival) := by
  have act := rehearsedApproval d care r back true enjoys register route
  refine r.aimsAt act expects _ possible ?_
  intro u serves w forecast
  have mine := obtainable u serves w forecast
  exact ⟨mine, fun theirs => different (exclusive w _ _ mine theirs)⟩

/-- The loved person is seen as similar enough for imitation. In
anticipated encounters, joy has some credited cause, and the agent
is the sole candidate the loved person could credit. -/
theorem forecastReciprocity (d : Rehearsal) (pleasure : seeks d.observed)
    (r : Means c) (back : r.analyzed)
    (route : r.imagined true) (me beloved : Y)
    (mine : Encounter Y F) (now : Nat) (love : mine.love now beloved)
    (register : ∀ b, mine.response now beloved b → mine.credits now beloved b →
      seeks (scale b.joy d.response) → c.gain)
    (expects : c.a.Entity → W → Prop) (response : Y → W → Encounter Y F)
    (possible : ∀ u, r.serves true u → ∃ w, expects u w)
    (brings : ∀ u, r.serves true u → ∀ w, expects u w →
      (response beloved w).seen now me ∧ (response beloved w).felt now d.observed)
    (assigns : ∀ u w, expects u w → (response beloved w).felt now d.observed →
      ∃ y, (response beloved w).credits now y d.observed)
    (sole : ∀ u w y, expects u w → (response beloved w).credits now y d.observed → y = me) :
    r.aims true expects (fun w => (response beloved w).love now me) := by
  obtain ⟨b, feltByMe, credited, joy⟩ := love
  have act := rehearsedApproval d joy r back true pleasure (register b feltByMe credited) route
  refine r.aimsAt act expects _ possible ?_
  intro u serves w forecast
  obtain ⟨seen, felt⟩ := brings u serves w forecast
  obtain ⟨y, source⟩ := assigns u w forecast felt
  rw [sole u w _ forecast source] at source
  exact ⟨d.observed, Or.inl ⟨seen, felt⟩, source, Nat.lt_of_le_of_lt (Nat.zero_le _) pleasure⟩

end Ethica.Proofs.III
