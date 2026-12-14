import Ethica.Proofs.NecessityOfReason
import Ethica.Proofs.ConsequentIdeasTests

namespace Ethica.Proofs.II.NecessityOfReasonTests

open I PartII NecessityOfReason ConstitutiveAnswerTests DurationKnowledgeTests

def domains (_ : Unit) (_ : World) := True

/-- Read the property shared by the two bodies in II.38. -/
theorem route : LocalKinds.Origin book visible domains observer.now .reason target := by
  have shared : ConsequentIdeas.Reason observer (fun w => w.1) :=
    .internal ConsequentIdeasTests.d rfl ConsequentIdeasTests.premises.1
  have read := ConsequentIdeas.Reason.infer (fun _ : Unit => fun w : World => w.1)
    (fun row => row () = true) (fun _ => shared)
  refine .observed read (fun v same => ?_)
  have matchEntry := same false rfl
  change 3 = (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8) at matchEntry
  split at matchEntry
  · rename_i yes
    exact Prod.ext yes.1.symm rfl
  · contradiction

theorem expressed : ConstitutiveAnswer.expresses history mechanism 12 false target := by
  refine ⟨id,fun w a act => ?_⟩
  change a = value w 12 at act
  subst a
  exact propext ⟨fun yes => ⟨by unfold active; decide,yes⟩,And.right⟩

/-- The answers read by reason and required under the same causes
coincide. The second test and its inputs can change even then. -/
theorem varying :
    LocalKinds.Origin book visible domains observer.now .reason
      (required history mechanism 12 false target) ∧
    required history mechanism 12 false target observer.now True ∧
    inputs history mechanism 12 false observer.now (true,1) ∧
    ¬ SameInputs history mechanism observer.now (true,1) 12 ∧
    ¬ (∀ v, target v = True) := by
  obtain ⟨r,law,_⟩ := p44 ground operation expressed fit route (fun _ eq => eq)
  refine ⟨r,(law True).mp ?_,?_,?_,?_⟩
  · rintro ⟨ks,use,no⟩
    exact no _ (FullAccount.consulted book _ _ ground fit ks use) (eq_true rfl)
  · rintro _ _ ⟨_,eq⟩ z
    cases eq
    change (∃ a : Act, a = value observer.now 15 ∧ a false = z) ↔
      (∃ a : Act, a = value (true,1) 15 ∧ a false = z)
    simp only [exists_eq_left]
    exact Iff.rfl
  · intro same
    obtain ⟨a,act,yes⟩ := (same true 15 true ⟨by unfold active; decide,rfl⟩ True).mp
      ⟨_,rfl,eq_true ⟨by unfold active; decide,rfl⟩⟩
    change a = value (true,1) 15 at act
    subst a
    exact (by decide : (1 : Nat) ≠ 0) (of_eq_true yes).2
  · intro all
    exact Bool.false_ne_true (of_eq_true (all (false,0)))

end Ethica.Proofs.II.NecessityOfReasonTests
