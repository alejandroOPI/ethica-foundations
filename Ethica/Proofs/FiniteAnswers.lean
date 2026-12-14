import Ethica.Proofs.Power

namespace Ethica.Proofs.I

variable {X A W H Act K V : Type} {f : Frame X A W}

/-- Can we substitute just one answer from a second action? -/
def Recombine (test : Act → K → V) :=
  ∀ a b k, ∃ c, test c k = test b k ∧ ∀ j, j ≠ k → test c j = test a j

def FiniteFit (test : Act → K → V) (answers : K → V) :=
  ∀ ks : List K, ∃ a, ∀ k ∈ ks, test a k = answers k

/-- Every impossible description has a finite refutation. -/
def ClosedAnswers (test : Act → K → V) :=
  ∀ answers, FiniteFit test answers → ∃ a, test a = answers

theorem fitList {test : Act → K → V} (start : Act) (edit : Recombine test)
    {answers : K → V} (each : ∀ k, ∃ a, test a k = answers k) : FiniteFit test answers := by
  intro ks
  induction ks with
  | nil => exact ⟨start,by simp⟩
  | cons k ks ih =>
    obtain ⟨a,old⟩ := ih
    obtain ⟨b,atK⟩ := each k
    obtain ⟨c,yes,same⟩ := edit a b k
    refine ⟨c,fun j mem => ?_⟩
    by_cases eq : j = k
    · exact eq.symm ▸ yes.trans atK
    · exact (same j eq).trans (old j ((List.mem_cons.mp mem).resolve_left eq))

/-- Characterize the stronger claim of joint realization for all
tables, not just those produced by a particular mechanism. -/
theorem jointIff (test : Act → K → V) (start : Act) :
    (∀ answers : K → V, (∀ k, ∃ a, test a k = answers k) → ∃ a, test a = answers) ↔
    Recombine test ∧ ClosedAnswers test := by
  classical
  constructor
  · intro all
    refine ⟨?_,fun answers fit => all answers (fun k => ?_)⟩
    · intro a b k
      obtain ⟨c,eq⟩ := all (fun j => if j = k then test b j else test a j)
        (fun j => by split <;> exact ⟨_,rfl⟩)
      exact ⟨c,by simp [eq],fun j diff => by simp [eq,diff]⟩
    · obtain ⟨a,ok⟩ := fit [k]
      exact ⟨a,ok k (by simp)⟩
  · exact fun ⟨edit,closed⟩ answers each => closed answers (fitList start edit each)

theorem closedFinite (test : Act → K → V) (acts : List Act) (all : ∀ a, a ∈ acts) :
    ClosedAnswers test := by
  classical
  intro answers fit
  apply Classical.byContradiction
  intro none
  have fails (a : Act) : ∃ k, test a k ≠ answers k := by
    apply Classical.byContradiction
    intro no
    exact none ⟨a,funext fun k => Classical.byContradiction fun ne => no ⟨k,ne⟩⟩
  let witness := fun a => Classical.choose (fails a)
  obtain ⟨a,ok⟩ := fit (acts.map witness)
  exact Classical.choose_spec (fails a) (ok (witness a) (List.mem_map.mpr ⟨a,all a,rfl⟩))

theorem finiteExercise {t : History f H Act} {m : Mechanism f Act K V}
    (rule : Governed t m) (present : ∀ w x, (∃ a, t.acts w x a) → t.present w x)
    (acts : List Act) (all : ∀ a, a ∈ acts) (start : Act) (edit : Recombine m.test) :
    ExerciseLaw t m := by
  refine ⟨rule,?_,present⟩
  intro w x _ each
  obtain ⟨a,eq⟩ := (jointIff m.test start).mpr ⟨edit,closedFinite _ acts all⟩
    (fun k => m.answer (t.source w) x k (Readout t m w)) each
  exact ⟨a,fun k => congrFun eq k⟩

end Ethica.Proofs.I
