import Ethica.Proofs.Continuity

namespace Ethica.Proofs.II.Tests

open I I.Witness V

/-- Positive multiples of three carry ideas of things, numbers congruent
to two carry ideas of attributes, and the remaining positive numbers
supply expressions of every other attribute. -/
def products : Production frame where
  express x a := channel x = a
  articulate x _ _ _ := ⟨channel x, rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (only sub)

theorem channelEffects : Distinctive products.express := by
  intro a
  have realize : ∃ x, channel x = a := by
    cases a with
    | zero => exact ⟨3, rfl⟩
    | succ a => exact ⟨3*a+1, by unfold channel; split <;> omega⟩
  obtain ⟨x,eq⟩ := realize
  exact ⟨x,eq,fun _ h => eq.symm.trans h⟩

def basis : Concepts frame products.express (Option Nat) where
  name := some
  conceive a available := available (.inl (some a))
  form x available := available (.inl (some (channel x)))

theorem transfer : Transfer basis := by
  intro x a _ expr available formed
  change channel x = a at expr
  subst a
  exact formed

theorem passage : Passage basis :=
  formerPassage basis transfer (fun _ _ _ _ _ => rfl) (fun _ _ eq => Option.some.inj eq)

def explanation : ExplanationBy basis where
  via role x := role = .inl (channel x)
  coverage _ _ _ _ _ := ⟨_, rfl⟩
  a4 _ _ eq := by subst_vars; exact fun _ h => h

def encode : Referent Nat Nat → Nat
  | .inl x => presentation.idea x
  | .inr a => 3*a+2

theorem injective : Function.Injective encode := by
  intro u v eq
  cases u <;> cases v <;> simp [encode, presentation] at * <;> omega

theorem ideaMode (obj) :
    ¬ Substance frame (encode obj) ∧ Requires basis (encode obj) (.inl (some 0)) := by
  have pos : encode obj ≠ 0 := by cases obj <;> simp [encode, presentation] <;> omega
  have eq : channel (encode obj) = 0 := by
    cases obj <;> simp only [encode, presentation, channel] <;> apply ite_eq_right <;> omega
  refine ⟨fun sub => pos (only sub), fun available formed => ?_⟩
  change available (.inl (some (channel (encode obj)))) at formed
  rw [eq] at formed
  exact formed

theorem sharedModel :
    Ground frame ∧ Transfer basis ∧ Function.Injective encode ∧
    Particulars basis (fun x => ∃ obj, x = encode obj) (some 0) ∧
    Particulars basis (fun x => x = observer.body) (some 1) ∧
    (∀ obj, frame.cause 0 (encode obj) ∧ explanation.via (.inl 0) (encode obj) ∧
      ¬ explanation.via (.inr obj) (encode obj)) ∧
    ¬ III.AspectCause presentation explanation.toRoles observer.body observer.mind ∧
    ¬ III.AspectCause presentation explanation.toRoles observer.mind observer.body := by
  have mental (y obj) (eq : y = encode obj) := eq.symm ▸ ideaMode obj
  obtain ⟨g, a, r, _, label, result⟩ := II.fromRepresentations ground products.articulate products.efficacy basis passage explanation
    (fun y obj => y = encode obj) (some 0) (fun _ => ⟨_, rfl⟩) mental
  have zero := only r.1.1.1
  have thought : a = 0 := Option.some.inj label
  subst a g
  refine ⟨ground, transfer, injective, ⟨⟨_, .inl 0, rfl⟩, ?_⟩, ⟨⟨_, rfl⟩, ?_⟩, ?_,
    III.viaAspect observer ground explanation.toRoles passage (fun x => (ideaMode (.inl x)).1)
      (fun _ _ => rfl)⟩
  · rintro x ⟨obj, eq⟩
    exact mental x obj eq
  · rintro _ rfl
    exact ⟨fun sub => Nat.one_ne_zero (only sub), fun _ h => h⟩
  · intro obj
    obtain ⟨cause, via, no⟩ := result _ obj rfl
    exact ⟨cause, (via _).mpr rfl, no⟩

/-- Keep the same attributes and products but require an extra basic
concept, two attributes and a reference when conceiving each mode. -/
def mixed : Concepts frame products.express (Option Nat) := { basis with
  form := fun x available => basis.form x available ∧ available (.inl none) ∧
    available (.inl (some 0)) ∧ available (.inl (some 1)) ∧ available (.inr (.inl 1)) }

def cross : ExplanationBy mixed where
  via role _ := role = .inl 0 ∨ role = .inl 1 ∨ role = .inr (.inl 1)
  coverage _ _ _ _ _ := ⟨_, Or.inl rfl⟩
  a4 := by
    rintro role x (rfl | rfl | rfl) available ⟨_, _, h, k, v⟩ <;> assumption

theorem withoutTransfer :
    Ground frame ∧ ¬ Transfer mixed ∧ (∀ x, mixed.form x (fun _ => True)) ∧
    Particulars mixed (fun x => x = 1) none ∧ (¬ ∃ a, mixed.name a = none) ∧
    products.express 1 1 ∧ cross.via (.inl 1) 1 ∧ cross.via (.inl 0) 1 ∧
    cross.via (.inr (.inl 1)) 1 := by
  have mode : ¬ Substance frame 1 := fun sub => Nat.one_ne_zero (only sub)
  refine ⟨ground, ?_, fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩,
    ⟨⟨1, rfl⟩, ?_⟩, ?_, rfl, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · intro rule
    have formed := singleResource ground mixed rule (fun _ _ _ _ _ => rfl) (x := 1) (a := 1) mode rfl
    cases formed.2.1
  · rintro _ rfl
    exact ⟨mode, fun _ h => h.2.1⟩
  · rintro ⟨a, eq⟩
    cases eq

theorem objectAsCause :
    Ground frame ∧ Function.Injective encode ∧
    (∀ obj, ¬ Substance frame (encode obj) ∧ Requires mixed (encode obj) (.inl (some 0))) ∧
    ∃ obj, cross.via (.inr obj) (encode obj) ∧ cross.via (.inl 1) (encode obj) := by
  exact ⟨ground, injective, fun obj => ⟨(ideaMode obj).1, fun _ formed => formed.2.2.1⟩,
    .inl 1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩

end Ethica.Proofs.II.Tests
