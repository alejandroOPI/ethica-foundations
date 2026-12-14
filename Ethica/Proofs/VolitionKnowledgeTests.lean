import Ethica.Proofs.VolitionKnowledge
import Ethica.Proofs.JudgmentTests
import Ethica.Proofs.CertaintyTests
import Ethica.Proofs.LocalKindsTests
import Ethica.Proofs.TemporalRecallTests

namespace Ethica.Proofs.II.VolitionKnowledgeTests

open I VolitionKnowledge EncounterJudgment

section Silent

open VerdictTests Tests

/-- A single optional extra way of conceiving the idea of topic
zero. All occurrences in the world, all volitions, their meanings
and polarities are unchanged. -/
def study (extra : Bool) : Acts ideas Nat Case := { choices 1 with
  conceived c v := paired c v ∨ (extra = true ∧ c = 1 ∧ v = 3) }

theorem possibleAt (extra : Bool) (v) (_ : (study extra).will v) :
    ∃ t, (study extra).conceived t v := ⟨_,.inl rfl⟩

theorem requires (extra : Bool) : (study extra).RequiresIdea := by
  intro v will d here
  cases d with
  | inl w => exact a3 (Nat.le_refl 1) v will (.inl w) here
  | inr c =>
    have old : (choices 1).conceived c v := by
      rcases here with old | ⟨_,_,rfl⟩
      · exact old
      · obtain ⟨x,eq⟩ := will
        omega
    exact Or.inl (a3 (Nat.le_refl 1) _ will (.inr c) old)

def reading (extra : Bool) : Reading (study extra) book Bool where
  core _ := core
  sample _ := sample
  fits _ _ _ := rfl
  same := (deliberation (Nat.le_refl 1)).common
  issued := by
    intro d v will _
    refine ⟨anyStock,domains,.reason,False,
      FullAccount.coded _ _ _ full (fun _ => rfl),trivial,(by intro eq; cases eq),
      .prior _ reason,?_⟩
    exact (EvidenceBook.settledVerdict (soundWorld _) (sample (topic v)) parallel reason
      (by intro eq; cases eq) (show anyStock core from trivial) (fun no : False => no.elim) _).mpr rfl

theorem judgment (extra : Bool) :
    (∀ v, (study extra).will v → ¬ FreeCause order.history v ∧
      ∀ s, (study extra).meaning (topic v) s → s.1 = (study extra).affirms v) ∧
    ((∀ v, (study extra).will v → (study extra).Constitutive v (ideas.idea (topic v))) ↔
      (reading extra).replay) ∧
    ((reading extra).replay → ∀ d x, answers (study extra) d x ↔
      (∃ v, (study extra).represents v x) ∧ (study extra).present d (ideas.idea x)) := by
  have placed : Situated thinker (study extra) dates :=
    ⟨(situated 1).tracks,(situated 1).mental,(situated 1).dated⟩
  exact reciprocalIff (soundWorld _) thinker placed.subject
    (reading extra) (requires extra) (unique (Nat.le_refl 1)) (possibleAt extra)

/-- A trigger need only recognize a familiar reading. Both signs
occur. The same law also works at every existence test with the
extra conception allowed. -/
def familiar (x : Nat) (row : {k // core k} → Nat) :=
  row ⟨false,rfl⟩ = if verdict x then 2 else 1

theorem occurs (extra : Bool) (d : Bool ⊕ Nat) (x : Nat)
    (normal : ∀ c, d = .inr c → extra = false)
    (here : (study extra).present d (ideas.idea x)) :
    answers (study extra) d x := by
  refine ⟨3*x+3+1,⟨x,rfl⟩,decodes (Nat.le_refl 1) x,?_⟩
  cases d with
  | inl w => exact (pairedAt (Nat.le_refl 1) x).2 (.inl w) here
  | inr c =>
    have off := normal c rfl
    exact Or.inl ((pairedAt (Nat.le_refl 1) x).2 (.inr c)
      (here.resolve_right fun alt => Bool.false_ne_true (off.symm.trans alt.1)))

theorem responsive :
    (reading false).replay ∧
    (∀ v, (study false).will v → (study false).Constitutive v (ideas.idea (topic v))) ∧
    (∀ d x, answers (study false) d x ↔ (study false).present d (ideas.idea x)) := by
  have stable := (reading false).byTrigger familiar (fun d x here =>
    ⟨fun _ => rfl,fun _ => occurs false d x (fun _ _ => rfl) here⟩)
  refine ⟨stable,(judgment false).2.1.mpr stable,fun d x => ?_⟩
  rw [(judgment false).2.2 stable]
  exact ⟨And.right,fun here => ⟨⟨_,⟨x,rfl⟩,decodes (Nat.le_refl 1) x⟩,here⟩⟩

/-- The answer at 4 is fully determined and unfree, and the idea
always carries a matching answer in the world. Neither addresses
the extra way of conceiving that very idea. -/
theorem silent :
    ¬ FreeCause order.history 4 ∧ (study true).Coherent ∧
    (∀ w x, answers (study true) (.inl w) x ↔ f.holds w (ideas.idea x)) ∧
    (study true).conceived 1 (ideas.idea 0) ∧ ¬ answers (study true) (.inr 1) 0 ∧
    ¬ (study true).Constitutive 4 (ideas.idea 0) ∧ ¬ (reading true).replay := by
  have issued : (study true).will 4 := ⟨0,rfl⟩
  have idea : (study true).conceived 1 (ideas.idea 0) := Or.inr ⟨rfl,rfl,rfl⟩
  have none : ¬ answers (study true) (.inr 1) 0 := by
    rintro ⟨v,⟨x,rfl⟩,eq,(old|⟨_,_,bad⟩)⟩
    · exact Nat.zero_ne_one (eq.symm.trans (show 1 = topic _ from old).symm)
    · omega
  have different : ¬ (study true).Constitutive 4 (ideas.idea 0) :=
    fun together => none ⟨4,issued,rfl,together.2 (.inr 1) idea⟩
  refine ⟨((judgment true).1 _ issued).1,
    (reading true).coherent (soundWorld _) (requires true) (possibleAt true),
    fun w x => ⟨?_,occurs true (.inl w) x (by intro c eq; cases eq)⟩,
    idea,none,different,fun stable => different ((judgment true).2.1.mpr stable 4 issued)⟩
  rintro ⟨u,will,rfl,live⟩
  exact requires true _ will (.inl w) live

end Silent
section Observer

open DurationKnowledgeTests ConstitutiveAnswerTests Certainty
open CertaintyTests (answer display)
open ConsequentIdeasTests (query)
open LocalKinds

def first (key : Bool) := key = false
def group (_ : Unit) (_ : World) := True

theorem reasonHere :
    LocalKinds.Origin book first group observer.now .reason (fun w => w.1) := by
  classical
  have path := LocalKindsTests.timely.1
  have route := path.transform (by intro eq; cases eq)
    (fun p => if p then true else false)
  have same : (fun w => if query 0 w then true else false) = (fun w => w.1) := by
    funext w
    simp [query,clock]
  exact same ▸ route

/-- The observer of II.40 and II.43 can issue a verdict on this
test of the seen idea, although neither its value nor the time-zero
answer can be determined from these entries globally. -/
theorem certified :
    (¬ Provenance book first group .reason (fun w => w.1)) ∧
    book.verdict (alone false) Prod.fst observer.now False true ∧
    (∀ sign, book.verdict (alone false) Prod.fst observer.now False sign → sign = true) ∧
    (∀ n, display.knowsAgain (grasps observer 3 answer target) n observer.now) ∧
    Form.aware display observer.now 39 := by
  have verdict := certainVerdict ground fit CertaintyTests.integrated.1
    (q := Prod.fst) (fun _ => Iff.rfl) (fun no : False => no.elim) true
  refine ⟨?_,verdict.mpr rfl,fun _ yes => (correctSign ground fit reasonHere
    (fun _ eq => eq) (by intro eq; cases eq) yes).symm,
    CertaintyTests.integrated.1.again display,CertaintyTests.integrated.2 display⟩
  intro full
  have same : book.agrees (true,2) (false,2) first := by rintro _ rfl; rfl
  exact Bool.false_ne_true (full.clear (by intro eq; cases eq) _ _
    ((book.viewIff _ _ _).mpr same)).symm

/-- A prompt to affirm one further date. An entry recording 3
is shared by a short and a longer history. -/
def later (w : World) := decide (0 < w.2)

theorem imagined :
    LocalKinds.Origin book first group observer.now .imagination later := by
  refine .prior _ (.experience _ false rfl
    (fun n x => n = 0 ∧ (x = 3 ∨ x = 8)) (fun _ _ => False) 0 ?_)
  intro w
  apply Trace.contact
  change 0 = 0 ∧ ((if w.1 = true ∧ w.2 ≠ 2 then 3 else 8) = 3 ∨
    (if w.1 = true ∧ w.2 ≠ 2 then 3 else 8) = 8)
  split <;> simp

/-- The very observer with the reflected idea can assent without
felt opposition on this false proposal. Noticing the alternative
instead suspends judgment. Neither option changes the evidence. -/
theorem withoutDoubt :
    Certain observer 3 book (alone false) answer target ∧
    book.verdict (alone false) later observer.now False true ∧
    later observer.now = false ∧
    book.missing (alone false) (fun w => later w = true) observer.now ∧
    (∀ z (read : World → Prop), ¬ Certain observer z book (alone false) read
      (fun w => later w = true)) ∧
    (∀ n, ¬ display.knowsAgain (right observer (fun _ => True)
      (fun w => later w = true)) n observer.now) ∧
    (¬ ∃ sign, book.verdict (alone false) later observer.now
      (book.conflict later observer.now first) sign) := by
  have same : ∀ ks, alone false ks → book.agrees observer.now (true,1) ks := by
    intro ks use k take
    rw [use _ take]
    rfl
  have openQ : ¬ book.excluded (alone false) (fun w => later w = true) observer.now := by
    intro blocked
    obtain ⟨ks,use,no⟩ :=
      (exclusionAt _ _ _ (FullAccount.consulted _ _ _ ground fit) _).mp blocked
    exact no _ (same ks use) rfl
  have yes : book.verdict (alone false) later observer.now False true := ⟨openQ,id⟩
  have use : alone false first := fun _ eq => eq
  obtain ⟨_,_,gap,uncertain,unreflected⟩ := falseAssent ground fit imagined use
    (image := false) ⟨_,use,rfl⟩ rfl (fun sub => (by decide : (12 : Nat) ≠ 0)
      (Witness.only sub)) yes rfl
  exact ⟨CertaintyTests.integrated.1,yes,rfl,gap,uncertain,unreflected display,
    (book.suspends _ _ _ _).mpr
      ⟨⟨observer.now,(true,1),fun _ _ => rfl,same first use,Bool.false_ne_true⟩,openQ⟩⟩

/-- A stock that recovers the view can be strictly more informative.
It might resolve a question even when reflection on the first act
cannot settle either sign. -/
def exceptional (w : World) := decide (w.2 = 2)

theorem finerStock :
    (∀ v, book.agrees observer.now v first →
      observer.view 15 observer.now = observer.view 15 v) ∧
    ¬ book.conflict exceptional observer.now first ∧
    (∀ n, ¬ ∃ sign, display.knowsAgain (right observer (fun _ => sign) exceptional)
      n observer.now) := by
  have key (v) (same : book.agrees observer.now v first) : exceptional v = false := by
    have code := same false rfl
    change 3 = (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8) at code
    split at code
    · rename_i pair
      simp [exceptional,pair.2]
    · contradiction
  refine ⟨CertaintyTests.access,?_,?_⟩
  · rintro ⟨u,v,left,right,no⟩
    exact no ((key _ left).trans (key _ right).symm)
  · rintro n ⟨sign,again⟩
    have clear := ((Certainty.reflectionIff _ _ _ _ _).mp again).2
    exact Bool.false_ne_true (clear (true,2) rfl)

end Observer

section Child

open TemporalRecall TemporalRecallTests

/-- Two possible evenings in the very archive of II.44. The
consultable item is just the evening cue. The child's present
question is whether James came on the first of these evenings. -/
def light : EvidenceBook ideas Nat Unit :=
  ⟨fun _ _ => ideas.idea (sun .evening),fun _ _ => sun .evening⟩

def came (t : Nat) := decide (t = 5)

theorem cameIff (t : Nat) : came t = true ↔ met t james := by
  simp [came,met,peter,paul,simeon,james]

def fluctuates (pick : Nat → Nat) :=
  (∃ a, single (pick a) simeon) ∧ (∃ b, single (pick b) james)

/-- Read awareness of the opposition as the experience of both
partners at different turns of attention. Repeatedly picturing James
alone gives a firm false assent, although both traces are available.
The evidence, truth and two traces are identical in the two cases. -/
theorem evening :
    TemporalRecallTests.archive.responds 6 (sun .evening) 2 ∧ TemporalRecallTests.archive.responds 6 (sun .evening) 5 ∧
    ¬ met 2 james ∧ met 5 james ∧ single 5 james ∧
    light.conflict came 2 (fun _ => True) ∧
    light.verdict (fun _ => True) came 2 (fluctuates (fun _ => 5)) true ∧
    (¬ ∃ sign, light.verdict (fun _ => True) came 2 (fluctuates chosen) sign) := by
  have openQ : ¬ light.excluded (fun _ => True) (fun t => came t = true) 2 := by
    rintro ⟨_,_,no⟩
    exact no 5 (fun _ _ => rfl) rfl
  obtain ⟨_,_,one,two,_⟩ := alternation 0
  have saw : met 5 james := (singleIff (.inr rfl)).mp two
  have steady : ¬ fluctuates (fun _ => 5) := by
    rintro ⟨⟨_,falseView⟩,_⟩
    exact neverTogether 5 ⟨(singleIff (.inr rfl)).mp falseView,saw⟩
  exact ⟨available (.inl rfl),available (.inr rfl),
    fun bad => neverTogether 2 ⟨(singleIff (.inl rfl)).mp one,bad⟩,saw,two,
    ⟨2,5,fun _ _ => rfl,fun _ _ => rfl,Bool.false_ne_true⟩,⟨openQ,steady⟩,
    (light.suspends _ _ _ _).mpr ⟨⟨⟨0,one⟩,⟨1,two⟩⟩,openQ⟩⟩

end Child
end Ethica.Proofs.II.VolitionKnowledgeTests
