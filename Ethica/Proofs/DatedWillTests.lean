import Ethica.Proofs.DatedWill
import Ethica.Proofs.DatedNecessityTests

namespace Ethica.Proofs.I.DatedWillTests

open ActingTests DatedNecessityTests Witness PositiveDeterminationTests EssenceProductionTests
open Volition ThoughtForm

/-- Keep I.25's production and I.28's calendar. The two volitions 1
and 2 express attribute 0 alone. An act expressing all attributes
can be conceived through any of them, including when it is a mode. -/
def concepts : Formation Nat Nat Nat where
  key := id
  conceive a stock := stock a
  form x stock := ∃ a, spread.express x a ∧ stock a

theorem exchange : Exchangeable frame concepts.key concepts.conceive := by
  intro _ a _ _ _ perm _ fixed u yes
  change u (perm (concepts.key a))
  rw [fixed]
  exact yes

theorem omitAid : Omission frame concepts.key concepts.conceive :=
  fun _ a _ _ => ⟨fun c => c = a,rfl,a+1,Nat.succ_ne_self _,Nat.succ_ne_self _⟩

theorem access : Bearer frame concepts :=
  fromPresentations fun _ sub a _ _ yes => ⟨a,.inl (by rw [only sub]),yes⟩

theorem modal : Modal frame spread.express concepts :=
  fun _ a _ via _ need _ yes => need _ ⟨a,via,yes⟩

def willing (x : Nat) := x = 1 ∨ x = 2

def operations : Operations Nat Nat Prop Prop :=
  ⟨willing,fun x j => j = 0 ∧ willing x⟩

theorem discerns {x} (will : willing x) : Discerns (concepts.form x) operations x := by
  rintro u ⟨a,via,ha⟩ y same
  have eq : a = 0 := by
    rcases will with rfl | rfl <;> simp [spread] at via <;> exact via
  subst a
  simpa [operations] using same 0 ha

theorem contrast {x} (will : willing x) : Contrast operations x 0 := by
  refine ⟨3,fun eq => (by decide : ¬ (3 = 1 ∨ 3 = 2)) (Eq.mp eq will),?_⟩
  intro j outside
  simp [operations,outside]

theorem different : ∃ b, concepts.key b ≠ 0 := ⟨1,by decide⟩

/-- Change the direct rule alone. Actor 1 always acts and actor 2
has a gap. Neither the dated record nor the law of action depends
on what we register as a direct consequence. -/
def scope (a : Nat) : Scope frame Bool :=
  {dates false with direct := fun b x => b = a ∧ x = 1}

theorem calendar (a) : DatedLaws (scope a) where
  absolute _ _ _ _ direct _ _ _ _ := .inl (Nat.le_of_eq direct.2)
  transmits := transmission.transmits

theorem classifies (a) : Acting.Classified (scope a) rule := by
  rintro y x ne ⟨j,k,e⟩
  exact .inr ⟨fun sub => Nat.succ_ne_zero x (e.1.2.symm.trans (only sub)),e.1⟩

theorem fit : Expression spread (scope 0) where
  seed := by rintro _ _ ⟨rfl,rfl⟩; exact .inr rfl
  pass := by
    intro a y x edge all _
    have absent := all true false
    obtain ⟨big,eq⟩ := edge.2.2.1
    simp [scope,dates] at absent
    omega

def acts : History frame (Bool × Bool) Prop :=
  {history false with event := fun x _ => x}

theorem work (a) : DatedExercise (scope a) acts rule :=
  ⟨law false,supplied false,aligned false,separates,feasible (law false),stops⟩

theorem transient :
    ¬ FreeCause acts 2 ∧ AtExercise acts (true,true) 2 0 ∧
    ¬ AtExercise acts (true,false) 2 0 ∧ ¬ ConstrainedBy acts 2 0 ∧
    ∀ n : Nat, AtExercise acts (true,true) (n+2) (n+3) ∧
      ∃ j k z, rule.uses (n+3,j) (n+2,k) ∧
        Determination.From acts rule account.makes (true,true) 0 (n+3) j z := by
  have will : willing 2 := Or.inr rfl
  have here : (scope 0).present 2 true true := .inr (.inl rfl)
  obtain ⟨g,r,_,_,forced,now,each,_,path,_⟩ := p32 ground spread account (work 0)
    concepts exchange omitAid access modal operations (discerns will)
    (contrast will) different here
  rw [only r.1.1.1] at now each path
  have missing : ¬ (scope 0).present 2 true false := by simp [scope,dates]
  refine ⟨forced,now,fun hit => missing ((each true false).mpr hit),
    fun total => missing (total.2.2 (true,false)).1,?_⟩
  obtain ⟨s,start,steps⟩ := (path (calendar 0) (classifies 0) (gap false).2).constrained
    (fun _ _ => .inl fun _ _ _ => rfl)
  have eq (n) : s n = n+2 := by
    induction n with
    | zero => exact start
    | succ n ih => exact (steps n).2.1.2.2.1.2.trans (congrArg Nat.succ ih)
  intro n
  have step := (steps n).2.2
  rw [eq n,eq (n+1)] at step
  exact step

theorem perpetual :
    ¬ FreeCause acts 1 ∧ ∀ w u, AtExercise acts (w,u) 1 0 ∧
      ∃ b, acts.acts (w,u) 1 b ∧ Determines acts (w,u) 0 1 b ∧
        Consequence (scope 0) 0 (acts.event 1 b) ∧ spread.express (acts.event 1 b) 0 := by
  have will : willing 1 := Or.inl rfl
  have here : Unbounded (scope 0) 1 := fun _ _ => .inl (by decide)
  obtain ⟨g,r,_,_,forced,_,each,_,_,forever⟩ := p32 ground spread account (work 0)
    concepts exchange omitAid access modal operations (discerns will)
    (contrast will) different (here true true)
  rw [only r.1.1.1] at each forever
  obtain ⟨a,eq,_,_,_,_,events⟩ := forever (calendar 0) fit
    (fun _ _ seed => seed 0 1 (.inl rfl) ⟨rfl,rfl⟩)
  change a = 0 at eq
  subst a
  refine ⟨forced,fun w u => ⟨(each w u).mp (here w u),?_⟩⟩
  obtain ⟨b,does⟩ := ((work 0).dates 1 w u).mp (here w u)
  obtain ⟨why,via,det⟩ := events _ _ does (.inl rfl)
  exact ⟨b,does,det,why,via⟩

def moved : History frame (Bool × Bool) Prop :=
  {history false with event := fun x _ => x+1}

theorem exercise : DatedExercise (dates false) (history false) rule :=
  ⟨law false,supplied false,aligned false,separates,feasible (law false),stops⟩

theorem replay :
    DatedExercise (dates false) moved rule ∧
    AtExercise (history false) (true,true) 2 3 ∧
    ¬ AtExercise (history false) (true,false) 2 0 ∧
    AtExercise moved (true,true) 2 0 ∧ ¬ AtExercise moved (true,true) 2 3 := by
  have movedLaw : DatedExercise (dates false) moved rule :=
    ⟨exercise.law,exercise.supply,exercise.dates,separates,exercise.ready,stops⟩
  obtain ⟨g,r⟩ := root ground
  rw [only r.1.1.1] at r
  have check := active ground spread account exercise r (x := 2) (by decide) true
  have check' := active ground spread account movedLaw r (x := 2) (by decide) true
  have here : (dates false).present 2 true true := .inr (.inl rfl)
  have cause : frame.cause 3 2 := .inr ⟨by decide,.inl rfl⟩
  refine ⟨movedLaw,(eventIff ((check true).1.mp here) (by decide) cause).mpr ?_,
    fun hit => (gap false).2 ?_,(check' true).1.mp here,?_⟩
  · exact fun _ _ => .inr ⟨(by decide : 4 ≠ 0),.inr (.inl rfl)⟩
  · have bad := (check false).1.mpr hit
    simp [dates] at bad
  rintro ⟨_,_,a,det,_⟩
  have impossible : frame.cause 3 3 := det.2
  simp [frame] at impossible

/-- Without the direct rule, the same actor is determined throughout
but neither the gap nor the D8 premise holds. Under the wrong rule
D8 holds, yet consequence under thought fails. -/
theorem wrongName :
    DatedExercise (dates false) acts rule ∧ DatedLaws (dates false) ∧
    (∀ w u, AtExercise acts (w,u) 1 0) ∧ Unbounded (dates false) 1 ∧
    ¬ FromNature (dates false) 0 1 ∧
    DatedExercise (scope 1) acts rule ∧ DatedLaws (scope 1) ∧
    FromNature (scope 1) 0 1 ∧ ¬ Expression spread (scope 1) ∧
    ¬ FromAttribute (scope 1) 0 1 := by
  refine ⟨⟨exercise.law,exercise.supply,exercise.dates,separates,exercise.ready,stops⟩,
    transmission,fun w u => (perpetual.2 w u).1,fun _ _ => .inl (by decide),?_,
    work 1,calendar 1,fun _ _ seed => seed 1 1 (.inl rfl) ⟨rfl,rfl⟩,?_,?_⟩
  · exact fun why => why (fun _ => False) (fun _ _ _ => id) (fun _ _ _ => id)
  · intro ok
    have bad := ok.seed 1 1 ⟨rfl,rfl⟩
    simp [spread] at bad
  exact fun why => why (fun _ => False) ⟨fun _ hit => Nat.zero_ne_one hit.1,fun _ _ _ => id⟩

/-- Repeat the active date. An act and its distinct event can now
both be perpetual. Keep expression and the causes of both fixed,
changing only the bridge from act to event. -/
def repeatDay := DatedNecessity.reindex moved (fun _ => (true,true))

def linked (on : Bool) : Scope frame Bool where
  present _ _ _ := True
  direct a x := a = 0 ∧ x = 1
  via y x := on = true ∧ y = 1 ∧ x = 2

theorem repeated (on) : DatedExercise (linked on) repeatDay rule where
  law _ := law false (true,true)
  supply _ := supplied false (true,true)
  dates _ _ _ := ⟨fun _ => ⟨_,.inr (.inl rfl),rfl⟩,fun _ => trivial⟩
  separate := separates
  ready _ := feasible (law false) (true,true)
  stop := stops

theorem always (on) : DatedLaws (linked on) :=
  ⟨fun _ _ _ _ _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩

theorem follows (on) : Expression spread (linked on) where
  seed := by rintro _ _ ⟨rfl,rfl⟩; exact .inr rfl
  pass := by
    rintro a y x ⟨_,_,⟨_,rfl,rfl⟩,_⟩ _ via
    simp [spread] at via ⊢
    exact via

theorem separateEvent :
    DatedExercise (linked false) repeatDay rule ∧ DatedLaws (linked false) ∧
    Expression spread (linked false) ∧ Consequence (linked false) 0 1 ∧
    ¬ FromAttribute (linked false) 0 2 ∧
    ∃ b, repeatDay.event 1 b = 2 ∧ Determines repeatDay (true,true) 0 1 b ∧
      Consequence (linked true) 0 (repeatDay.event 1 b) ∧
      spread.express (repeatDay.event 1 b) 0 := by
  refine ⟨repeated false,always false,follows false,p21 ground _ ⟨rfl,rfl⟩,?_,?_⟩
  · intro why
    exact (by decide : 2 ≠ 1) (why (fun i => i = 1)
      ⟨fun _ h => h.2,fun _ _ edge => (Bool.false_ne_true edge.2.2.1.1).elim⟩)
  have will : willing 1 := Or.inl rfl
  have here : (linked true).present 1 true true := trivial
  obtain ⟨g,r,_,_,_,_,_,_,_,forever⟩ := p32 ground spread account (repeated true)
    concepts exchange omitAid access modal operations (discerns will)
    (contrast will) different here
  rw [only r.1.1.1] at forever
  obtain ⟨a,eq,_,_,_,_,events⟩ := forever (always true) (follows true)
    (fun _ _ seed => seed 0 1 (.inl rfl) ⟨rfl,rfl⟩)
  change a = 0 at eq
  subst a
  obtain ⟨b,does⟩ := ((repeated true).dates 1 true true).mp here
  have step : Link (linked true) 1 2 :=
    ⟨by decide,fun s => Nat.one_ne_zero (only s),⟨rfl,rfl,rfl⟩,
      .inr ⟨by decide,.inr (.inl rfl)⟩⟩
  obtain ⟨why,via,det⟩ := events _ _ does (.inr step)
  exact ⟨b,rfl,det,why,via⟩

end Ethica.Proofs.I.DatedWillTests
