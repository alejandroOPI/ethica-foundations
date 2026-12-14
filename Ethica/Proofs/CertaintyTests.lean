import Ethica.Proofs.Certainty
import Ethica.Proofs.ConstitutiveAnswerTests

namespace Ethica.Proofs.II.CertaintyTests

open I PartII Form Certainty DurationKnowledgeTests ConstitutiveAnswerTests
open EncounterJudgment ConstitutiveAnswer

/-- Keep the duration model's dates, letting a thought depend on
the next thought in its sequence as in the II.34 test mechanism. -/
def schedule : Scope frame Nat := { clock with
  via := fun y x => x ≠ 0 ∧ y = if x % 3 = 0 then x+3 else x+1 }

theorem calendar : DatedLaws schedule where
  absolute := laws.absolute
  transmits := by
    rintro y x ⟨_,eq⟩ v n here
    exact Or.inr (here.resolve_left (by split at eq <;> omega))

theorem running : LiveAt schedule observer.now 0 := by
  intro x mode _
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  let y := if x % 3 = 0 then x+3 else x+1
  have higher : x < y := by unfold y; split <;> omega
  refine .inr ⟨y,⟨by omega,fun sub => ?_,⟨ne,rfl⟩,.inr ⟨ne,?_⟩⟩,.inr ⟨rfl,Nat.zero_le _⟩⟩
  · have := Witness.only sub
    omega
  · unfold y
    split
    · exact .inr (.inr ⟨by assumption,rfl⟩)
    · exact .inl rfl

def dating : Dating ideas schedule where
  dated := dates.dated
  sound := dates.sound
  complete := dates.complete
  realized := dates.realized

theorem limitedMode (x : Nat) (ne : x ≠ 0) : ModeWithGap schedule x :=
  ⟨fun s => ne (Witness.only s),fun all =>
    Bool.false_ne_true ((all (false,0) 0).resolve_left ne).1⟩

theorem closure : ThoughtSources ideas schedule := by
  rintro y x _ ⟨_,eq⟩
  have next : y = ideas.idea (x+1) := by
    change y = (if (3*x+3) % 3 = 0 then 3*x+3+3 else 3*x+3+1) at eq
    change y = 3*(x+1)+3
    split at eq <;> omega
  rw [next,ideas.faithful]
  exact ⟨limitedMode _ (Nat.succ_ne_zero _),rfl⟩

def basis : Concepts frame powers.express Nat where
  name := id
  conceive a u := u (.inl a)
  form x u := u (.inl (ideas.aspect x))

theorem passage : Passage basis := by
  refine formerPassage basis ?_ (fun _ _ _ _ _ => rfl) (fun _ _ eq => eq)
  rintro x a _ (rfl : ideas.aspect x = a) _ formed
  exact formed

def explanation : ExplanationBy basis where
  via role x := role = .inl (ideas.aspect x)
  coverage _ _ _ _ _ := ⟨_,rfl⟩
  a4 := by rintro _ _ rfl _ formed; exact formed

def display : Display observer where
  write v z := v.1 = true ∧ z = 12
  read := by
    intro s t eq
    have same : (s.1 = true ∧ (12 : Nat) = 12) = (t.1 = true ∧ (12 : Nat) = 12) :=
      congrFun eq 12
    exact Prod.ext (show s.1 = t.1 by simpa using same) rfl

def answer (view : World) := view.1 = true

theorem sees : observer.sees (ideas.idea 3) :=
  p12 observer ground (evidence _ _).reg 4 rfl 3 ⟨rfl,rfl⟩

theorem access (v : World) (agree : book.agrees observer.now v (· = false)) :
    observer.view 15 observer.now = observer.view 15 v := by
  have matchEntry := agree false rfl
  change 3 = (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8) at matchEntry
  split at matchEntry
  · rename_i yes
    exact Prod.ext yes.1.symm rfl
  · contradiction

theorem meaning (k : Bool) :
    expresses history mechanism (ideas.idea 3) k (fun w => question w k) := by
  refine ⟨id,fun w a act => ?_⟩
  change a = value w 12 at act
  subst a
  exact propext ⟨fun yes => ⟨by unfold active; decide,yes⟩,And.right⟩

theorem openAnswer (k : Bool) :
    ¬ book.excluded (alone false)
      (fun v => question v k = answer (observer.view 15 observer.now)) observer.now := by
  rintro ⟨stock,use,deny⟩
  apply deny observer.now (FullAccount.consulted _ _ _ ground fit stock use)
  cases k <;> exact propext (iff_of_true rfl rfl)

/-- The constitutive act 15 contributes to the idea 12. Its idea
39 is present and perceived on the same date. Only one of the two
tests of 12 has its answer fixed at the constitutive act. -/
theorem integrated :
    Certain observer 3 book (alone false) answer target ∧
    ∀ a : Display observer, aware a observer.now 39 := by
  have gap : ModeWithGap clock 12 := limitedMode 12 (by decide)
  have change : ∃ v, target observer.now ≠ target v :=
    ⟨(false,0),fun eq => Bool.false_ne_true (Eq.mp eq rfl)⟩
  exact p43 observer ground operation (evidence _ _) sees book _ fit
    (stock := (· = false)) (fun _ eq => eq) access (meaning false) reads selected.1
    answer (openAnswer false) change dates gap (fun _ => 0)
    (aligned 12 (by decide)) (aligned 39 (by decide))

/-- Reuse the original clock of duration. Every mediated occurrence
has a live source. The unique source of 12 is 13, outside the image
of the idea map, so no II.9 regress can begin here. -/
theorem withoutRegress :
    LiveAt clock observer.now 0 ∧
    (¬ ∃ g s, SecondOrder.Chain dates explanation g observer.now 0 12 s) ∧
    Certain observer 3 book (alone false) answer target ∧
    ∀ a : Display observer, aware a observer.now 39 := by
  refine ⟨live _ _,?_,integrated⟩
  rintro ⟨_,s,start,steps⟩
  have edge := (steps 0).2.2.1
  rw [start] at edge
  have next : s 1 = 13 := edge.2
  have canon := (steps 1).1.2.2.1
  rw [next] at canon
  exact (by decide : ideas.idea (ideas.object 13) ≠ 13) canon

theorem excludesFalse :
    book.excluded (alone false) (fun v => target v = False) observer.now ∧
    ¬ doubt observer answer target observer.now ∧
    ∀ n, display.knowsAgain (grasps observer 3 answer target) n observer.now :=
  ⟨integrated.1.rejects False (fun eq => Eq.mpr eq rfl),
    integrated.1.undoubted,integrated.1.again display⟩

def second (w : World) := question w true

/-- Even this same reflected act can give a right and unrefuted
answer to the other question while admitting a contrary answer.
Re-presenting the form never supplies the missing distinction. -/
theorem fortunate :
    aware display observer.now 39 ∧ right observer answer second observer.now ∧
    ¬ book.excluded (alone false) (fun v => second v = answer (observer.view 15 observer.now))
      observer.now ∧
    ¬ book.excluded (alone false) (fun v => second v = False) observer.now ∧
    ¬ decisive book (alone false) observer.now second ∧
    doubt observer answer second observer.now ∧
    ∀ n, ¬ display.knowsAgain (right observer answer second) n observer.now := by
  have same (stock) (use : alone false stock) : book.agrees observer.now (true,1) stock := by
    intro k mem
    rw [use k mem]
    rfl
  have diff : second observer.now ≠ second (true,1) :=
    fun eq => (by decide : (1 : Nat) ≠ 0) (Eq.mp eq rfl)
  refine ⟨integrated.2 display,propext (iff_of_true rfl rfl),openAnswer true,?_,?_,
    ⟨(true,1),rfl,fun eq => (by decide : (1 : Nat) ≠ 0) (Eq.mp eq rfl)⟩,?_⟩
  · intro rejected
    obtain ⟨stock,use,no⟩ :=
      (exclusionAt _ _ _ (FullAccount.consulted _ _ _ ground fit) _).mp rejected
    exact no _ (same stock use) (eq_false (by decide : (1 : Nat) ≠ 0))
  · rintro ⟨stock,use,fix⟩
    exact diff (fix _ (same stock use))
  · exact fun n known => selected.2.2 ((Certainty.reflectionIff display answer second n _).mp known).2

theorem detects :
    ∀ n, display.knowsAgain (fun w => ¬ right observer (fun _ => False) target w) n
      observer.now :=
  fun n => (norm integrated.1 display n (fun _ => False)).2.mpr (fun eq => Eq.mpr eq rfl)

/-- Render just the numeral in the first view, dropping the
indicator of presence. This rendering fails the Display law. -/
def picture (v : World) (z : Nat) := z = v.2

theorem blank :
    Certain observer 3 book (alone false) answer target ∧
    (¬ ∃ a : Display observer, a.write = picture) ∧
    ∀ n, ¬ Knows (fun s t => repeatForm ideas (picture (observer.view 15 s)) n =
      repeatForm ideas (picture (observer.view 15 t)) n) (grasps observer 3 answer target)
        observer.now := by
  refine ⟨integrated.1,?_,fun _ known => ?_⟩
  · rintro ⟨a,eq⟩
    have clash := a.read observer.now (false,0) (by rw [eq]; rfl)
    exact Bool.false_ne_true (congrArg Prod.fst clash).symm
  have present := (known (false,0) rfl).1
  exact Bool.false_ne_true (present.resolve_left (by decide))

end Ethica.Proofs.II.CertaintyTests
