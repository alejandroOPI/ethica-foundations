import Ethica.Proofs.Images

namespace Ethica.Proofs.III

open I II PartII Imagery BodilyDispositions

variable {X A W K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {body x e z : X} {t n : Nat}
  {marks : X → K → Prop} {excludes : X → X → Prop}

namespace ImaginedAffection

/-- An affection of *this* body on the occasion of imagining.
The body's contribution is exercised, even if the external body
which left the impression no longer exists. -/
structure Actual (r : CausalAccount f) (body : X) (n : Nat) (z : X) : Prop where
  event : d.event n body z
  seen : (d.during n).sees (i.idea z)
  live : f.holds (d.date n) z
  input : IdeaEvents.input r (d.date n) body z
  nature : IncludesNature f z body

theorem actual (h : Ground f) (reg : d.Registered r body) (ev : d.event n body z) :
    Actual d r body n z := by
  obtain ⟨s,y,thenHit,seen⟩ := reg.felt
  have member := feltBody (event := d.event s) (d.during s)
    ⟨y,thenHit,seen⟩ (fun absent => reg.vary absent s)
  have use := (reg.laws n).active body z member ev
  obtain ⟨req,rule,own,acts⟩ := use
  exact ⟨ev,d.represented h reg n z ev,r.sufficient _ _ rule _ acts,⟨req,rule,own,acts⟩,
    natureOfCause h.cognition (r.produces _ _ rule _ own)⟩

/-- II.17S. A current carrier of a mark of the original affection
is guaranteed on the reading of II.17, including during recall.
So far, only the *original* affection need involve the object. -/
theorem carrier (h : Ground f) (reg : d.Registered r body)
    (image : presents d body marks excludes t e n x) :
    ∃ z k, marks e k ∧ marks z k ∧ Actual d r body n z := by
  obtain ⟨_,_,_,_,_,_,⟨k,key⟩,all,_⟩ := image
  obtain ⟨z,ev,_,now⟩ := all k key
  exact ⟨z,k,key,now,actual d h reg ev⟩

/-- Test the requirements of the idea of an affection. Each mark
asks whether *some one* of those ideas passes a given test of I.4.
Different tests can be answered by different requirements. -/
def signature (i : Ideas f) (z : X) (test : Test A X) :=
  ∃ u, IdeaOrder f i (i.idea u) (i.idea z) ∧ evaluate f (i.idea u) test

/-- Only the present stock of requirements must fit in a finite
list. The history and the space of possible ideas may be infinite. -/
def bounded (body : X) (n : Nat) :=
  ∃ stock : List X, ∀ z, d.event n body z →
    ∀ u, IdeaOrder f i (i.idea u) (i.idea z) → u ∈ stock

/-- The only ideas to compare at this date are those that a present event
requires. A missing candidate must pass some test that none of them pass. -/
def current (body : X) (n : Nat) (u : X) :=
  ∃ z, d.event n body z ∧ IdeaOrder f i (i.idea u) (i.idea z)

def Detects (i : Ideas f) (stock : X → Prop) :=
  ∀ x, ¬ stock x → ∃ test, evaluate f (i.idea x) test ∧
    ∀ u, stock u → ¬ evaluate f (i.idea u) test

def DetectsOmissions (body : X) (n : Nat) := Detects i (current d body n)

/-- A single candidate is enough to test the cost of the separation law.
Every positive test can have a different witness. -/
theorem detectionIff (i : Ideas f) (stock : X → Prop) :
    Detects i stock ↔ ∀ x, (∀ test, evaluate f (i.idea x) test →
      ∃ u, stock u ∧ evaluate f (i.idea u) test) → stock x := by
  constructor
  · intro detect x all
    apply Classical.byContradiction
    intro missing
    obtain ⟨test,yes,no⟩ := detect x missing
    obtain ⟨u,inStock,passes⟩ := all test yes
    exact no u inStock passes
  · intro recover x missing
    apply Classical.byContradiction
    intro none
    apply missing
    apply recover
    intro test yes
    exact Classical.byContradiction fun no =>
      none ⟨test,yes,fun u mem ok => no ⟨u,mem,ok⟩⟩

theorem hasTest (i : Ideas f) (x : X) : ∃ test, evaluate f (i.idea x) test :=
  ⟨.negate (.both (.feature i.thought) (.negate (.feature i.thought))),
    fun both => both.2 both.1⟩

theorem isolate (h : Discernible f) (i : Ideas f) (x : X) (stock : List X) :
    ∃ test, evaluate f (i.idea x) test ∧
      ∀ u ∈ stock, evaluate f (i.idea u) test → u = x := by
  induction stock with
  | nil =>
    obtain ⟨test,yes⟩ := hasTest i x
    exact ⟨test,yes,by simp⟩
  | cons y rest ih =>
    obtain ⟨test,yes,only⟩ := ih
    by_cases eq : y = x
    · refine ⟨test,yes,fun u mem ok => ?_⟩
      rcases List.mem_cons.mp mem with rfl|member
      · exact eq
      · exact only u member ok
    have ne : i.idea x ≠ i.idea y := by
      intro same
      exact eq (by simpa only [i.faithful] using congrArg i.object same.symm)
    obtain ⟨other,left,right⟩ := h _ _ ne
    refine ⟨.both test other,⟨yes,left⟩,fun u mem ok => ?_⟩
    rcases List.mem_cons.mp mem with rfl|member
    · exact (right ok.2).elim
    · exact only u member ok.1

/-- The earlier global I.4 assumption and finite stock suffice, but
neither belongs to the shared foundation or to the local criterion. -/
theorem detectsOfBounded (h : Discernible f) (small : bounded d body n) :
    DetectsOmissions d body n := by
  obtain ⟨stock,all⟩ := small
  intro x missing
  obtain ⟨test,yes,only⟩ := isolate h i x stock
  refine ⟨test,yes,?_⟩
  rintro u ⟨z,now,need⟩ passes
  exact missing ⟨z,now,only u (all z now u need) passes ▸ need⟩

/-- The exact content of retaining every such mark. Each original
requirement recurs in at least one current idea. Requiring them
all in a single present event would go further. -/
theorem coverageIff (detect : DetectsOmissions d body n) :
    covered d body (signature i) e n ↔
    ∀ u, IdeaOrder f i (i.idea u) (i.idea e) →
      ∃ z, d.event n body z ∧ IdeaOrder f i (i.idea u) (i.idea z) := by
  constructor
  · rintro cover u before
    apply (detectionIff i (current d body n)).mp detect u
    intro test yes
    obtain ⟨z,now,b,need,passes⟩ := cover test ⟨u,before,yes⟩
    exact ⟨b,⟨z,now,need⟩,passes⟩
  · rintro recover test ⟨u,before,yes⟩
    obtain ⟨z,now,need⟩ := recover u before
    exact ⟨z,now,u,need,yes⟩

/-- Specialize II.17 to the tests of conceptual requirements. Seeing
the image requires coverage. Tracing an omitted source is a further step. -/
theorem marksIff (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body x e) (later : t ≤ n)
    (clear : ¬ veto d body excludes n x) :
    presents d body (signature i) excludes t e n x ↔ covered d body (signature i) e n := by
  have origin := ((II.p16 h.cognition (physical d.event r d.date t) hit).2.2 i).2
  obtain ⟨test,yes⟩ := hasTest i x
  exact II.p17 d h reg hit (.inr rfl) ⟨test,x,origin,yes⟩ later clear

/-- The old contact fixes the represented source. II.17 now gives
both directions of the comparison at any later unopposed date. -/
theorem presentationIff (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body x e) (later : t ≤ n)
    (clear : ¬ veto d body excludes n x) (detect : DetectsOmissions d body n) :
    presents d body (signature i) excludes t e n x ↔
    ∀ u, IdeaOrder f i (i.idea u) (i.idea e) →
      ∃ z, d.event n body z ∧ IdeaOrder f i (i.idea u) (i.idea z) := by
  exact (marksIff d h reg hit later clear).trans (coverageIff d detect)

/-- Distinguish a lost requirement of an earlier bodily event
from the requirements of present events. Never encountered
objects impose no tests on the observer. -/
def DetectsEarlier (body : X) (n : Nat) :=
  ∀ j, j < n → ∀ u, current d body j u → ¬ current d body n u →
    ∃ test, evaluate f (i.idea u) test ∧
      ∀ y, current d body n y → ¬ evaluate f (i.idea y) test

theorem earlier (detect : DetectsOmissions d body n) : DetectsEarlier d body n :=
  fun _ _ u _ => detect u

/-- The exact inference licensed by this separation condition.
Each positive test may have its own witness. -/
theorem earlierIff :
    DetectsEarlier d body n ↔ ∀ j, j ≤ n → ∀ u, current d body j u →
      (∀ test, evaluate f (i.idea u) test →
        ∃ y, current d body n y ∧ evaluate f (i.idea y) test) → current d body n u := by
  constructor
  · intro detect j le u old all
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact old
    apply Classical.byContradiction
    intro missing
    obtain ⟨test,yes,no⟩ := detect j lt u old missing
    obtain ⟨y,now,pass⟩ := all test yes
    exact no y now pass
  · intro recover j lt u old missing
    apply Classical.byContradiction
    intro none
    apply missing
    apply recover j (Nat.le_of_lt lt) u old
    intro test yes
    apply Classical.byContradiction
    intro bad
    exact none ⟨test,yes,fun y now pass => bad ⟨y,now,pass⟩⟩

/-- The tests of an image identify a current affection involving
the old object in conception. At contact use the original event.
Only recall needs discrimination of earlier requirements. -/
theorem involving (h : Ground f) (reg : d.Registered r body)
    (image : presents d body (signature i) excludes t e n x)
    (detect : t < n → DetectsEarlier d body n) :
    ∃ z, Actual d r body n z ∧ IncludesNature f z x := by
  rcases Nat.eq_or_lt_of_le image.1 with eq | lt
  · subst n
    exact ⟨e,actual d h reg image.2.1,image.2.2.2.2.1⟩
  obtain ⟨le,ev,_,_,_,before,_,all,_⟩ := image
  have now : current d body n x := by
    apply (earlierIff d).mp (detect lt) t le x ⟨e,ev,before⟩
    intro test yes
    obtain ⟨z,hit,_,y,order,pass⟩ := all test ⟨x,before,yes⟩
    exact ⟨y,⟨z,hit,order⟩,pass⟩
  obtain ⟨z,hit,order⟩ := now
  exact ⟨z,actual d h reg hit,natureOfNeed (by simpa only [IdeaOrder,i.faithful] using order)⟩

/-- A conceptual requirement gives the direct inclusion of II.16.
The reverse use of II.7 requires finite analysis and yields causal
ancestry. Neither inference asserts a present exercise by x. -/
theorem recover (h : Ground f) (i : Ideas f)
    (analysis : FiniteAnalysis f (· = z))
    (order : IdeaOrder f i (i.idea x) (i.idea z)) :
    IncludesNature f z x ∧ Path f.cause x z := by
  have need : f.needs z x := by simpa only [IdeaOrder,i.faithful] using order
  exact ⟨natureOfNeed need,(II.byAnalysis h.cognition i analysis x z rfl).mpr (.edge order)⟩

end ImaginedAffection
open ImaginedAffection

/-- III.12, first inference. On this reading the marks represent
tests of conceptual requirements. Only the idea of a present
carrier need have a finite analysis. There is no assumption of
continued contact with the object or survival of the old event. -/
theorem imaginedAffection (h : Ground f) (reg : d.Registered r body)
    (image : presents d body (signature i) excludes t e n x)
    (detect : DetectsOmissions d body n) (analysis : FiniteAnalysis f (d.event n body)) :
    ∃ z k, signature i e k ∧ signature i z k ∧ Actual d r body n z ∧
      IncludesNature f z x ∧ Path f.cause x z := by
  obtain ⟨z,act,origin⟩ := involving d h reg image (fun _ => earlier d detect)
  have order : IdeaOrder f i (i.idea x) (i.idea z) := by
    simpa only [IdeaOrder,i.faithful] using origin.1
  obtain ⟨test,yes⟩ := hasTest i x
  exact ⟨z,test,⟨x,image.2.2.2.2.2.1,yes⟩,⟨x,order,yes⟩,act,
    recover h i (narrowAnalysis analysis (by rintro _ rfl; exact act.event)) order⟩

end Ethica.Proofs.III
