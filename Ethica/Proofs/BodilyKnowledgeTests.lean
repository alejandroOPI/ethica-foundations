import Ethica.Proofs.BodilyKnowledge
import Ethica.Proofs.CompositeMindTests
import Ethica.Proofs.RegenerationTests

namespace Ethica.Proofs.II.BodilyKnowledgeTests

open I PartII BodilyKnowledge Regeneration RegenerationTests IdeaPartTests
  CompositeMindTests BodilyDispositions

/-- Same observer and world at two trials. The first registers
contact with 4. Subsequent trials have no registered events. -/
def trials : Trials observer Nat where
  date _ := true
  actual _ _ _ := Or.inr rfl
  fidelity _ _ _ := Or.inr rfl
  event n := if n = 0 then OtherObjectTests.occurs true else fun _ _ => False

theorem registration : trials.Registered account 2 where
  laws := by
    intro n
    cases n with
    | zero => exact registered
    | succ k =>
      exact ⟨fun _ _ _ bad => False.elim bad,fun _ _ _ bad => False.elim bad,
        fun _ _ _ bad => False.elim bad⟩
  felt := ⟨0,3,Or.inl ⟨Or.inl rfl,rfl⟩,(seen _).mpr rfl⟩
  vary no := (no rfl).elim

theorem touch : contact trials.event account trials.date 0 2 4 3 := by
  refine ⟨Or.inl ⟨Or.inl rfl,rfl⟩,by decide,
    fun z => world.cause z 3 ∧ z ≠ 3,fun _ => Iff.rfl,?_,?_,fun _ _ => rfl⟩
  · exact ⟨Or.inl (Or.inr (Or.inl ⟨Or.inl rfl,rfl⟩)),by decide⟩
  · exact ⟨Or.inl (Or.inr (Or.inl ⟨Or.inr rfl,rfl⟩)),by decide⟩

/-- Use actual exercise of the rule for 3 as the signal. -/
def access : Access trials account 2 (fun _ => ()) 0 where
  signal w z := z = 3 ∧ IdeaEvents.input account w 2 z
  physical _ _ hit := hit.2
  joint := by
    rintro _ ⟨rfl,_⟩
    exact ⟨4,touch⟩
  localView := by
    intro v _ same
    obtain ⟨_,_,need,active⟩ := ((same 3).mp
      ⟨rfl,registered.active 2 3 rfl touch.1⟩).2
    exact Eq.symm (active 2 need)

/-- The observer has no perception of either supplier's idea.
A different effect suffices to know the body's existence. -/
theorem integrated :
    ManyIdeas account ideas true 2 outside ∧
    (¬ IdeaParts.explains account ideas 12 (· = 12)) ∧
    (∀ x, outside x → ¬ observer.sees (ideas.idea x)) ∧
    (¬ Knows (fun _ _ => () = ()) (fun v => world.holds v 2) true) ∧
    knowsBody trials 2 0 ∧ through trials 2 0 := by
  obtain ⟨_,many,lone,gap,iff⟩ :=
    II.byBodilySignals trials foundation production evidence registration post (fun _ => ()) loss access
  have known := byEvent trials registration (body := 2) rfl touch.1
  refine ⟨many,lone,?_,gap,known,iff.mp known⟩
  intro x out hit
  have eq := (seen _).mp hit
  unfold outside at out
  omega

/-- At the silent trial no actual event can mediate existence,
yet the observer retains information that distinguishes absence.
Registration only constrains events that occur. The local access
condition fails even though the supply loss and II.13 still hold. -/
theorem silent :
    Interrupt account 2 outside (fun _ => ()) (trials.date 1) ∧
    knowsBody trials 2 1 ∧ ¬ through trials 2 1 ∧
    ¬ Nonempty (Access trials account 2 (fun _ => ()) 1) := by
  have known : knowsBody trials 2 1 := fun _ eq => Or.inr (Eq.symm eq)
  have no : ¬ through trials 2 1 := fun ⟨_,hit,_⟩ => hit
  refine ⟨loss,known,no,?_⟩
  rintro ⟨a⟩
  exact no ((II.byBodilySignals trials foundation production evidence registration post
    (fun _ => ()) loss a).2.2.2.2.mp known)

end Ethica.Proofs.II.BodilyKnowledgeTests
