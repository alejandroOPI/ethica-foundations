import Ethica.Proofs.ConsequentIdeas
import Ethica.Proofs.ExternalDurationTests
import Ethica.Proofs.ConstitutiveAnswerTests

namespace Ethica.Proofs.II.ConsequentIdeasTests

open I ConsequentIdeas CommonFeatures ConstitutiveAnswer ExternalPresence BodilyDispositions
open DurationKnowledgeTests ExternalDurationTests
open ConstitutiveAnswerTests (observer book)
open SecondOrderTests (event inputs)

/-- Add 2 as an external participant in the production of 3 by
the human body 4. The same edge already exists in the frame. -/
def needs (e y : Nat) := inputs e y ∨ (e = 3 ∧ y = 2)

def joint : CausalAccount frame where
  rule e req := req = needs e
  exerts v _ _ := v.1 = true
  produces := by
    rintro _ _ rfl _ (old|⟨rfl,rfl⟩)
    · exact account.produces _ _ rfl _ old
    · exact Or.inr ⟨by decide,Or.inr (Or.inl rfl)⟩
  external := by
    rintro _ _ rfl _ (old|⟨rfl,rfl⟩)
    · exact account.external _ _ rfl _ old
    · decide
  present _ _ _ yes := Or.inr yes
  covers := by
    intro w x live
    refine ⟨_,rfl,?_⟩
    rintro _ (old|⟨rfl,rfl⟩)
    · exact live.resolve_left old.1
    · exact live.resolve_left (by decide)
  sufficient := by
    rintro x _ rfl v acts
    exact account.sufficient _ _ rfl v (fun y mem => acts y (.inl mem))

theorem reg : Registration observer joint event where
  dated := (evidence (fun _ => 0) 0).reg.dated
  active := by
    rintro _ _ _ ⟨rfl,rfl⟩
    exact ⟨_,rfl,Or.inl ⟨by decide,Or.inl rfl⟩,fun _ _ => rfl⟩
  stable := (evidence (fun _ => 0) 0).reg.stable

def ev : BodyEvidence observer powers joint 4 Unit :=
  { evidence (fun _ => 0) 0 with reg := reg }

def d : Trials observer Nat where
  date _ := observer.now
  actual _ := observer.actual
  fidelity _ := observer.fidelity
  event _ := event

theorem registered : d.Registered joint 4 where
  laws _ := reg
  felt := ⟨0,ev.felt⟩
  vary no := (no rfl).elim

theorem hit : contact d.event joint d.date 0 4 2 3 :=
  ⟨⟨rfl,rfl⟩,by decide,_,rfl,.inl ⟨by decide,.inl rfl⟩,.inr ⟨rfl,rfl⟩,fun _ _ => rfl⟩

def remove : Test d joint 4 0 2 where
  gate := (· = 3)
  received := by rintro _ rfl _; exact ⟨rfl,rfl⟩
  localView := by
    intro v same
    obtain ⟨_,_,key,active⟩ := (same 3 rfl).mp (reg.active 4 3 rfl ⟨rfl,rfl⟩)
    exact Prod.ext (active _ key).symm rfl
  remove := by
    refine ⟨(false,0),fun h => Bool.false_ne_true (h.resolve_left (by decide)),?_,?_⟩
    · rintro _ rfl _
      exact reg.active 4 3 rfl ⟨rfl,rfl⟩
    · rintro _ rfl _ rfl _ no
      exact (no (.inr ⟨rfl,rfl⟩)).elim

def shared (w : W) (_ : Nat) := w.1

def region (_ : W) (x : Nat) := x = 2 ∨ x = 4

def special (w : W) (x : Nat) := if x = 2 ∨ x = 4 then w.1 else false

def symbol (feature : W → Nat → Bool) (on : ∀ w, feature w 4 = w.1) :
    Response joint 4 2 3 Eq feature Bool where
  left := 4
  right := 2
  first := .inl rfl
  second := .inl rfl
  mix a _ := a
  mark _ := true
  law := by
    rintro v ⟨_,_,b,_,acts⟩
    exact ((acts _ b).symm.trans (on v).symm)

theorem premises :
    Perceived d joint 4 0 2 3 shared ∧ Perceived d joint 4 0 2 3 special ∧
    ¬ Common frame Eq (fun _ x => ideas.aspect x = ideas.extension) special := by
  have all : Common frame Eq (fun _ x => ideas.aspect x = ideas.extension) shared :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have localRule : Common frame Eq region special := by
    constructor
    · rintro w _ _ _ (rfl|rfl) _ (rfl|rfl) <;> rfl
    · rintro _ _ _ _ _ rfl; rfl
  obtain ⟨⟨z,seen⟩,_⟩ := p38 (T := Bool) d ground powers ev registered (by decide)
    remove (byContact d registered rfl hit) rfl all (by
      rintro z take
      have eq : z = 3 := take.1.2
      subst z
      exact ⟨symbol shared (fun _ => rfl),fun {_ _} eq => eq⟩)
  have eq : z = 3 := seen.encounter.hit.1.2
  subst z
  have relative := (p39 d ground powers ev registered hit localRule
    (fun _ _ => ⟨Or.inr rfl,Or.inl rfl⟩) (symbol special (fun _ => rfl))
    (fun _ _ a b => a.trans b.symm)).1
  exact ⟨seen,relative,fun all =>
    Bool.false_ne_true (all.across observer.now 1 2 (.inr rfl) rfl (.inr rfl) rfl)⟩

def facts (k : Bool) (w : W) := if k then shared w 4 else special w 2

theorem rational : Reason observer (fun w => clock.present 15 w 0) := by
  have each (k) : Reason observer (facts k) := by
    cases k
    · exact .external d rfl premises.2.1
    · exact .internal d rfl premises.1
  have reason := Reason.infer facts (fun answers => answers true = true ∧ answers false = true) each
  have eq : (fun w => facts true w = true ∧ facts false w = true) =
      (fun w => clock.present 15 w 0) := by
    funext w
    simp [facts,clock,special,shared]
  exact eq ▸ reason

def shown (k : Nat) := k = 0

theorem access : readable observer history mechanism shown := by
  apply Reason.access ground operation
  rintro _ rfl
  exact ⟨_,rational,fun w a act => congrFun ((actIff w 15 a).mp act) 0⟩

def premise (x k : Nat) := x = 3 ∧ k = 0

theorem advance {k z : Nat} (path : Nat → Nat × Nat) (start : path 0 = (z,k))
    (steps : ∀ n, mechanism.uses (path (n+1)) (path n)) (n : Nat) :
    path n = (z+n,k) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have link := (steps n).2
    rw [ih] at link
    exact Prod.ext link.1 link.2

theorem adequate : ∀ x k, premise x k → covered observer mechanism shown (ideas.idea x) k := by
  rintro _ _ ⟨rfl,rfl⟩ path start steps
  exact ⟨2,by rw [advance path start steps]; rfl,by rw [advance path start steps]; rfl⟩

theorem fromPremise : follows ideas mechanism premise 2 0 := by
  intro path start steps
  exact ⟨2,3,0,advance path start steps 3,rfl,rfl⟩

def query (k : Nat) (w : W) := clock.present 9 w k

theorem expressed (k : Nat) : expresses history mechanism (ideas.idea 2) k (query k) :=
  ⟨id,fun w a act => congrFun ((actIff w 9 a).mp act).symm k⟩

open EncounterJudgment in
/-- At tests 9, 12 and 15 the question at time zero has a single
answer. At 15 the observer reads the answer through common properties.
The book still does not settle the second entry. -/
theorem integrated :
    covered observer mechanism shown 9 0 ∧ First observer.toActivity 15 ∧
    Profiles.Settled (observer.view 15) (query 0) observer.now ∧
    decisive book (alone false) observer.now (query 0) ∧
    ¬ book.isolates (alone false) observer.now ∧
    ∀ p : Prop, ¬ book.excluded (alone false) (fun w => query 0 w = p) observer.now → p = True := by
  obtain ⟨cover,first,clear,yes⟩ :=
    answerFromPremises observer ground operation (expressed 0) access adequate fromPremise
  have fit : FullAccount.Fit book (alone false) observer.now :=
    FullAccount.coded book _ _ (fullAnalysis.mpr III.EndeavourTests.back) (fun _ => rfl)
  have readView (v : W) (agree : book.agrees observer.now v (· = false)) :
      observer.view 15 observer.now = observer.view 15 v := by
    have matchEntry := agree false rfl
    change 3 = (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8) at matchEntry
    split at matchEntry
    · rename_i mem
      exact Prod.ext mem.1.symm rfl
    · contradiction
  have verdict := yes book _ fit (· = false) (fun _ eq => eq) readView
  have trueHere : query 0 observer.now = True := eq_true (.inr ⟨rfl,Nat.zero_le _⟩)
  have openAnswer : ¬ book.excluded (alone false) (fun w => query 0 w = True) observer.now := by
    rintro ⟨stock,use,deny⟩
    exact deny observer.now (FullAccount.consulted book _ _ ground fit stock use) trueHere
  exact ⟨cover,first,clear,(verdict True openAnswer).1,ConstitutiveAnswerTests.incomplete.1,
    fun p ok => (verdict p ok).2.trans trueHere⟩

/-- An earlier idea may occur on every path, and one of its tests
be completely adequate, while the test actually used is hidden.
The same account governs both dates. -/
theorem hiddenTest :
    (∃ path : Nat → Nat × Nat, path 0 = ((9,1) : Nat × Nat) ∧ ∀ n, mechanism.uses (path (n+1)) (path n)) ∧
    follows ideas mechanism (fun x _ => x = 3) 2 1 ∧
    covered observer mechanism shown 12 0 ∧ ¬ follows ideas mechanism premise 2 1 ∧
    ¬ Profiles.Settled (observer.view 15) (query 1) observer.now ∧
    ¬ Reason observer (query 1) := by
  have gap : ¬ Profiles.Settled (observer.view 15) (query 1) observer.now := by
    intro clear
    have falseHere : query 1 observer.now := Eq.mpr (clear (true,1) rfl)
      (.inr ⟨rfl,Nat.le_refl _⟩)
    exact Nat.not_succ_le_zero 0 (falseHere.resolve_left (by decide)).2
  refine ⟨⟨fun n => (9+n,1),rfl,fun _ => ⟨by dsimp; omega,rfl,rfl⟩⟩,
    fun path start steps => ⟨2,3,1,advance path start steps 3,rfl⟩,
    adequate 3 0 ⟨rfl,rfl⟩,?_,gap,fun route => gap route.settled⟩
  intro all
  exact gap (answerFromPremises observer ground operation (expressed 1) access adequate all).2.2.1

/-- Two local habits for classifying the same individuals. The
first treats the first two alike, the second the last two.
The labels are the same, their extensions differ. -/
def image (habit : Bool) (j : Nat) : Fin 2 :=
  if j < (if habit then 1 else 2) then 0 else 1

theorem habits :
    (∀ (habit : Bool) (name : Fin 2 → Nat), ∃ a b : Fin 3, a ≠ b ∧
      name (image habit a) = name (image habit b)) ∧
    (∀ habit, image habit 0 ≠ image habit 2) ∧
    image false 0 = image false 1 ∧ image true 0 ≠ image true 1 ∧
    image true 1 = image true 2 ∧ image false 1 ≠ image false 2 := by
  refine ⟨?_,by decide,rfl,by decide,rfl,by decide⟩
  intro habit name
  obtain ⟨a,b,diff,_,same⟩ := overload (n := 2) (fun j => image habit j) name
  exact ⟨a,b,diff,same⟩

/-- Mere overload, however great, does not force total confusion.
All the exercises below have just two image slots. -/
theorem partialConfusion (extra : Nat) (habit : Bool) :
    ∃ a b c : Fin (3 + extra), a ≠ b ∧
      image habit a = image habit b ∧ image habit b ≠ image habit c := by
  cases habit
  · exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,by simp,rfl,by simp [image]⟩
  · exact ⟨⟨1,by omega⟩,⟨2,by omega⟩,⟨0,by omega⟩,by simp,rfl,by simp [image]⟩

/-- The name retained by this mind records just the visible bit.
Every possible count has the same image as the present count.
An unbounded family can share a name without supplying knowledge
of its count or of a date depending on that count. -/
theorem countLost :
    (∀ n : Nat, observer.view 15 (true,n) = observer.view 15 observer.now) ∧
    Reason observer (fun w => shared w 4) ∧
    ¬ Profiles.Settled (observer.view 15) Prod.snd observer.now := by
  have same (v : W) :
      observer.view 15 observer.now = observer.view 15 v ↔
        id (shared observer.now 4) = id (shared v 4) :=
    ⟨congrArg Prod.fst,fun eq => Prod.ext eq rfl⟩
  exact ⟨fun _ => rfl,.internal d rfl premises.1,fun clear =>
    Nat.zero_ne_one ((survives (o := observer) (fun v => shared v 4) id Prod.snd same).mp
      clear (true,1) rfl)⟩

end Ethica.Proofs.II.ConsequentIdeasTests
