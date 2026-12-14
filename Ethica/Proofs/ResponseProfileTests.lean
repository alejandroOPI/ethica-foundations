import Ethica.Proofs.ResponseProfiles
import Ethica.Proofs.PartKnowledgeTests

namespace Ethica.Proofs.II.ResponseProfileTests

open I Profiles BodilyDispositions IdeaEvents PartKnowledgeTests
open OtherObjectTests (occurs candidates)

def d : Trials (observer false) Nat where
  date _ := (true,true)
  actual _ _ _ := Or.inr rfl
  fidelity _ _ _ := Or.inr rfl
  event _ := occurs true

theorem now : d.date 0 = (observer false).now := rfl

theorem reg : d.Registered account 2 where
  laws _ := registered false
  felt := ⟨0,3,Or.inl ⟨Or.inl rfl,rfl⟩,
    p12 _ ground (registered false) 2 rfl 3 (Or.inl ⟨Or.inl rfl,rfl⟩)⟩
  vary no := (no rfl).elim

def rule (e z : Nat) := frame.cause z e ∧ z ≠ e

theorem hit : contact d.event account d.date 0 2 4 3 := by
  have joint (x) (member : candidates x) : rule 3 x :=
    ⟨Or.inl (Or.inl (Or.inr (Or.inl ⟨member,rfl⟩))),by rcases member with rfl|rfl <;> decide⟩
  exact ⟨Or.inl ⟨Or.inl rfl,rfl⟩,by decide,rule 3,fun _ => Iff.rfl,
    joint 2 (Or.inl rfl),joint 4 (Or.inr rfl),fun _ _ => rfl⟩

def signal (w : W) := w.1

/-- The actual test reads the first motion. A second setting
would expose the movement associated with the replacement at 8. -/
def motion (w : W) (c : Bool) := if c then w.2 else w.1

def output (_ : Bool) (m : Bool) := if m then 3 else 20

theorem faithful (c) : Function.Injective (output c) := by
  intro u v eq
  cases u <;> cases v <;> simp [output] at *

theorem required (x : Nat) (member : candidates x) (c m : Bool) :
    rule (output c m) x := by
  cases m
  · exact ⟨Or.inr (Or.inr ⟨member,rfl⟩),by rcases member with rfl|rfl <;> simp [output]⟩
  · exact ⟨Or.inl (Or.inl (Or.inr (Or.inl ⟨member,rfl⟩))),by rcases member with rfl|rfl <;> simp [output]⟩

/-- Both responses have exercised rules with the same two
participants. Only 3 occurs in the registered trial for body 2. -/
def panel (x y z : Nat) (left : candidates x) (right : candidates y) :
    Panel account x y Bool Bool where
  source := z
  motion := motion
  output := output
  test v _ := v
  faithful := faithful
  possible := by
    intro v here _ c
    have on : v.1 = true := here.resolve_left (by rcases left with rfl|rfl <;> decide)
    exact ⟨rule _,fun _ => Iff.rfl,required x left _ _,required y right _ _,fun _ _ => on⟩

def external := panel 4 2 9 (Or.inr rfl) (Or.inl rfl)
def own := panel 2 4 6 (Or.inl rfl) (Or.inr rfl)

theorem testedExternal : external.profile (d.date 0) false = 3 := rfl
theorem testedOwn : own.profile (d.date 0) false = 3 := rfl

theorem priorExternal : ¬ Involves frame 9 4 := by
  intro back
  cases back with
  | via need earlier =>
    rename_i y
    have zero : y = 0 := by
      simp [frame,causes,IdeaPartTests.world,IdeaPartTests.extra,occurs] at need
      exact need
    subst_vars
    exact (by decide : 4 ≠ 0) (involvesSelf _ source earlier)

theorem priorOwn : ¬ Involves frame 6 2 :=
  (IdeaParts.strictIff ground.cognition ideas
    (.edge (assembly.cause false))).mp (assembly.strict ground.cognition ideas false)

theorem varyPanel (x y z : Nat) (left : candidates x) (right : candidates y)
    (earlier : rule x z) (nonzero : z ≠ 0) (ordered : ¬ Involves frame z x) :
    Variation (panel x y z left right) context (d.date 0) false := by
  have acts (b : Bool) : input account (true,b) z x :=
    ⟨rule x,fun _ => Iff.rfl,earlier,fun _ _ => rfl⟩
  refine ⟨acts true,fun s => nonzero (onlyRoot s),ordered,
    true,by decide,⟨false,Bool.false_ne_true⟩,?_⟩
  intro m
  refine ⟨(true,m),Or.inr rfl,Or.inr rfl,rfl,acts m,rfl,?_⟩
  rintro (_|_) ne
  · rfl
  · exact (ne rfl).elim

theorem varyExternal : Variation external context (d.date 0) false :=
  varyPanel 4 2 9 _ _ ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),by decide⟩ (by decide) priorExternal

theorem varyOwn : Variation own context (d.date 0) false :=
  varyPanel 2 4 6 _ _ ⟨assembly.cause false,by decide⟩ (by decide) priorOwn

theorem localExternal : external.localizes context signal (d.date 0) false :=
  fun _ _ _ _ same => faithful false same

theorem localOwn : own.localizes context signal (d.date 0) false :=
  fun _ _ _ _ same => faithful false same

theorem externalResult :
    (d.during 0).sees (ideas.idea 3) ∧ Partial external ideas signal (d.date 0) false 3 :=
  p25 d ground reg hit external testedExternal varyExternal localExternal

theorem ownResult :
    (d.during 0).sees (ideas.idea 3) ∧ Partial own ideas signal (d.date 0) false 3 :=
  p27 d ground reg hit own testedOwn varyOwn localOwn

/-- The same substitution used in II.24 witnesses the two failures
together. The alternate response is supported by a joint rule but
is absent from the selected event record. -/
theorem both :
    let v : W := (true,false)
    signal (d.date 0) = signal v ∧
    external.profile v false = 3 ∧ own.profile v false = 3 ∧
    external.profile (d.date 0) true = 3 ∧ own.profile (d.date 0) true = 3 ∧
    external.profile v true = 20 ∧ own.profile v true = 20 ∧
    ¬ d.event 0 2 20 ∧
    (∃ req, account.rule 20 req ∧ req 2 ∧ req 4 ∧ ∀ z, req z → account.exerts v z 20) ∧
    ¬ Settled signal external.profile (d.date 0) ∧ ¬ Settled signal own.profile (d.date 0) := by
  intro v
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,externalResult.2.incomplete,ownResult.2.incomplete⟩
  · simp [d,occurs]
  · exact own.possible v (Or.inr rfl) (Or.inr rfl) true

end Ethica.Proofs.II.ResponseProfileTests
