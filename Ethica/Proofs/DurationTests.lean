import Ethica.Proofs.AspectTests

namespace Ethica.Proofs.II.DurationTests

open I I.Witness V

/-- All modes are present at the first date. In the second case
the body also continues in both schedules. The scope records dated
presence separately from frame.holds. -/
def calendar (fixed : Bool) : Scope frame Bool where
  present x w t := x = 0 ∨ (fixed = true ∧ x = 1) ∨ t = false ∨ w = false
  direct _ _ := False
  via y x := x ≠ 0 ∧ y = x+1

theorem laws (b : Bool) : DatedLaws (calendar b) where
  absolute _ _ _ _ impossible := impossible.elim
  transmits := by
    intro y x link w t early
    obtain ⟨ne,eq⟩ := link
    simp only [calendar] at early ⊢
    rcases early with zero | ⟨_,one⟩ | rest
    · omega
    · omega
    · exact Or.inr (Or.inr rest)

theorem live (b : Bool) : LiveAt (calendar b) observer.now false := by
  intro x mode _
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  exact Or.inr ⟨x+1,⟨by omega,fun s => Nat.succ_ne_zero x (only s),
    ⟨ne,rfl⟩,Or.inr ⟨ne,Or.inl rfl⟩⟩,Or.inr (Or.inr (Or.inl rfl))⟩

def nature (_ : Nat) (_ : Bool) := ()

theorem longer (b : Bool) (x : Nat) (_ : ¬ Substance frame x) :
    OpenDuration (calendar b) nature x false true := by
  intro _ _
  exact ⟨false,rfl,by simp [calendar],by simp [calendar]⟩

def snapshot (w : Bool) := fun x => (calendar false).present x w false
def bodyHistory (w : Bool) := (calendar true).present 1 w

theorem own : ¬ KnowsDuration (calendar false) snapshot 1 true := by
  apply bodyDurationReport (calendar false) nature snapshot ground (laws false) observer (live false) (longer false)
  · simp [Loss,observer,calendar]
  · exact fun _ _ => ⟨0,fun v _ => ⟨v,by funext x; simp [snapshot,calendar],fun _ => Iff.rfl⟩⟩

theorem external :
    KnowsDuration (calendar true) bodyHistory 1 true ∧
    ¬ KnowsDuration (calendar true) bodyHistory 2 true := by
  refine ⟨fun _ same t => Iff.of_eq (congrFun same t),?_⟩
  refine (otherDurationReport (calendar true) nature bodyHistory ground (laws true) observer (live true)
    (longer true) (x := 2) (by decide) (fun s => by have := only s; omega)
    (by simp [Loss,observer,calendar]) ?_).2
  exact fun _ _ => ⟨0,fun v _ => ⟨v,by funext t; simp [bodyHistory,calendar],fun _ => Iff.rfl⟩⟩

/-- Reveal the second date of the immediate cause, keeping the
calendar, laws, causal regress and nature unchanged. -/
def forecast (w : Bool) := (calendar false).present 2 w true

theorem informed :
    KnowsDuration (calendar false) forecast 1 true ∧
    ¬ HiddenSource (calendar false) nature forecast true false 1 := by
  have knows : KnowsDuration (calendar false) forecast 1 true := by
    intro v same t
    cases v <;> simp [forecast,calendar] at *
  exact ⟨knows,fun hidden => bodyDurationReport (calendar false) nature forecast ground (laws false)
    observer (live false) (longer false) (by simp [Loss,observer,calendar]) hidden knows⟩

/-- Let the cause of an idea be another idea, using the edges
three places apart in the frame. The schedules stay unchanged. -/
def thoughts : Scope frame Bool := { calendar false with
  via := fun y x => x ≠ 0 ∧ y = if x % 3 = 0 then x+3 else x+1 }

theorem dates : DatedLaws thoughts where
  absolute := (laws false).absolute
  transmits := by
    rintro y x ⟨_,eq⟩ w t yes
    simp [thoughts,calendar] at yes ⊢
    rcases yes with zero | rest
    · split at eq <;> omega
    exact Or.inr rest

def linked : Dating presentation thoughts where
  dated y w t := thoughts.present (presentation.object y) w t
  sound _ _ _ := id
  complete x w t := by rw [presentation.faithful]; exact id
  realized := by
    intro x gap w t
    have ne : x ≠ 0 := fun eq => gap.1 (eq.symm ▸ sub)
    rw [presentation.faithful]
    simp [presentation,thoughts,calendar,ne]

theorem comparison :
    KnowsDuration thoughts (archive thoughts linked) 1 true ∧
    ¬ KnowsDuration thoughts snapshot 1 true := by
  have liveNow : LiveAt thoughts true false := by
    intro x mode _
    have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
    let y := if x % 3 = 0 then x+3 else x+1
    have gt : x < y := by unfold y; split <;> omega
    have edge : frame.cause y x := by
      refine Or.inr ⟨ne,?_⟩
      unfold y
      split
      · exact Or.inr (Or.inr ⟨by assumption,rfl⟩)
      · exact Or.inl rfl
    exact Or.inr ⟨y,⟨Nat.ne_of_gt gt,fun s => (by have := only s; omega),⟨ne,rfl⟩,edge⟩,
      Or.inr (Or.inr (Or.inl rfl))⟩
  have closed : ThoughtSources presentation thoughts := by
    rintro y x _ ⟨_,eq⟩
    change y = if (3*x+3) % 3 = 0 then 3*x+3+3 else 3*x+3+1 at eq
    have next : y = presentation.idea (x+1) := by
      change y = 3*(x+1)+3
      split at eq <;> omega
    rw [next,presentation.faithful]
    exact ⟨⟨fun s => Nat.succ_ne_zero x (only s),fun all => by
      have yes := all true true
      simp [thoughts,calendar] at yes⟩,rfl⟩
  exact mentalDuration (p := Tests.products) thoughts nature snapshot ground dates observer linked Tests.explanation
    Tests.passage (fun x _ => ⟨(Tests.ideaMode (.inl x)).1,presentation.thinking x⟩)
    closed liveNow (longer false) (by simp [Loss,observer,thoughts,calendar])
    (fun _ _ => ⟨0,fun v _ => ⟨v,by funext x; simp [snapshot,calendar],fun _ => Iff.rfl⟩⟩)

end Ethica.Proofs.II.DurationTests
