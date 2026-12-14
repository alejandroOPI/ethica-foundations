import Ethica.Proofs.SourceClosure
import Ethica.Proofs.ConsequentIdeas
import Ethica.Proofs.ConstitutiveAnswerTests

namespace Ethica.Proofs.II.SourceClosureTests

open I SourceClosure DurationKnowledgeTests ConstitutiveAnswerTests

/-- The observer knows the day is zero or has passed, without
necessarily knowing how many days have passed. -/
def clock (n : Nat) := if n = 0 then 0 else 1
def reader := viewer clock 0

theorem access : ConstitutiveAnswer.readable reader history mechanism (fun _ => True) := by
  intro z _ v same k _ answer
  have first : true = v.1 := congrArg Prod.fst same
  have zero : clock 0 = clock v.2 := congrArg Prod.snd same
  have day : v.2 = 0 := by
    apply Classical.byContradiction
    intro off
    simp [clock,off] at zero
  have now : reader.now = v := Prod.ext first day.symm
  rw [now]

theorem link {base : Nat × Bool → Prop} {n : Nat} {k : Bool}
    (live : active n) (prior : Derivation mechanism.uses base (n+3,k)) :
    Derivation mechanism.uses base (n,k) := by
  refine .infer ⟨_,live,rfl⟩ ?_
  rintro _ ⟨_,rfl⟩
  exact prior

theorem fromTwelve : consequence mechanism.uses (· = 12) 9 :=
  fun _ => link (by unfold active; decide) (.given rfl)

theorem fromMind : adequate mechanism.uses 15 (fun _ => True) 12 :=
  fun _ => sound (link (by unfold active; decide) (.given ⟨rfl,trivial⟩))

/-- One premise and two distinct tests of a varying act. The
observer exercises the same first idea as in II.34. -/
theorem both :
    adequate mechanism.uses 15 (fun _ => True) 9 ∧
    First reader.toActivity 15 ∧
    (∃ actual : World → Act, (∀ w, history.acts w 9 (actual w)) ∧
      Profiles.Settled (reader.view 15) actual reader.now) ∧
    value (true,0) 9 false ≠ value (false,0) 9 false ∧
    value (true,0) 9 true ≠ value (true,1) 9 true := by
  have given : ∀ x, x = 12 → adequate mechanism.uses 15 (fun _ => True) x := by
    rintro _ rfl
    exact fromMind
  have full := whole (e := 2) reader ground operation access given fromTwelve
  exact ⟨(p40 given fromTwelve).1,full.1,full.2,by simp [value,question,active],
    by simp [value,question,active]⟩

/-- In the other observer's view only the first test reaches
a visible entry. The same input graph and premises are present. -/
theorem hidden :
    consequence mechanism.uses (· = 12) 9 ∧
    ¬ adequate mechanism.uses 15 visible 12 ∧
    ¬ adequate mechanism.uses 15 visible 9 := by
  have fail : ¬ adequate mechanism.uses 15 visible 9 := by
    intro all
    let branch (n : Nat) : Nat × Bool := (9+3*n,true)
    have steps (n) : step mechanism.uses (branch (n+1)) (branch n) := by
      left
      change active (9+3*n) ∧ (9+3*(n+1),true) = (9+3*n+3,true)
      unfold active
      exact ⟨⟨by omega,by omega⟩,Prod.ext (by dsimp; omega) rfl⟩
    obtain ⟨_,hit⟩ := exactTest.mp (all true) branch rfl steps
    exact Bool.false_ne_true hit.2.symm
  refine ⟨fromTwelve,fun premise => fail (p40 ?_ fromTwelve).1,fail⟩
  rintro _ rfl
  exact premise

/-- A comparison with the old infinite-path condition at an
actual node with no incoming edge. -/
theorem dead :
    ConstitutiveAnswer.covered observer mechanism visible 0 false ∧
    ¬ adequate mechanism.uses 15 visible 0 ∧
    ¬ consequence mechanism.uses (fun _ => False) 0 := by
  have stop (y) : ¬ mechanism.uses y (0,false) :=
    fun h => (Nat.lt_irrefl 0) h.1.1
  refine ⟨?_,?_,?_⟩
  · intro path start chain
    have bad := chain 0
    rw [start] at bad
    exact (stop _ bad).elim
  · intro h
    obtain ⟨_,hit⟩ := (exactTest.mp (h false)) (fun _ => (0,false)) rfl
      (fun _ => .inr ⟨rfl,fun ⟨y,edge⟩ => stop y edge⟩)
    exact (by decide : (0 : Nat) ≠ 15) hit.1
  · intro h
    obtain ⟨_,bad⟩ := (h true).nonempty
    exact bad

/-- The conclusion has an observed input and another input.
The latter either stops or feeds itself indefinitely. -/
def side (loop : Bool) (u v : Nat × Unit) :=
  (v.1 = 2 ∧ (u.1 = 0 ∨ u.1 = 1)) ∨ (loop = true ∧ v.1 = 1 ∧ u.1 = 1)

theorem failedBranch (loop : Bool) :
    side loop (0,()) (2,()) ∧ ¬ consequence (side loop) (· = 0) 2 ∧
    ¬ adequate (side loop) 0 (fun _ => True) 2 := by
  let path (n : Nat) : Nat × Unit := (if n = 0 then 2 else 1,())
  have steps (n) : step (side loop) (path (n+1)) (path n) := by
    cases n with
    | zero => exact .inl (.inl ⟨rfl,.inr rfl⟩)
    | succ n =>
      cases loop
      · exact .inr ⟨rfl,by simp [side,path]⟩
      exact .inl (.inr ⟨rfl,rfl,rfl⟩)
  have misses (n) : (path n).1 ≠ 0 := by cases n <;> simp [path]
  refine ⟨.inl ⟨rfl,.inl rfl⟩,fun fromOnly => ?_,fun enough => ?_⟩
  · obtain ⟨n,hit⟩ := (fromOnly ()).meets path rfl steps
    exact misses n hit
  obtain ⟨n,hit⟩ := (exactTest.mp (enough ())) path rfl steps
  exact misses n hit.1

/-- Stability for one chosen law does not guarantee adequacy on the
declared graph. Here the second input is listed but never consulted. -/
theorem redundant :
    (∃ law, localLaw (side false) law ∧
      ∀ u v, obeys (side false) law u → obeys (side false) law v →
        u (0,()) = v (0,()) → u (2,()) = v (2,())) ∧
    ¬ determined (side false) (fun i => i.1 = 0) (2,()) := by
  refine ⟨⟨fun z u => z.1 = 2 ∧ u (0,()),?_,?_⟩,?_⟩
  · intro z u v eq
    exact propext (and_congr_right fun h => (eq _ (.inl ⟨h,.inl rfl⟩)).to_iff)
  · intro u v hu hv agree
    have live : ∃ y, side false y (2,()) := ⟨(0,()),(failedBranch false).1⟩
    rw [hu _ live,hv _ live]
    exact congrArg (fun p => (2 : Nat) = 2 ∧ p) agree
  intro fixed
  apply (failedBranch false).2.1
  rintro ⟨⟩
  exact branches.mp (exactTest.mp fixed)

end Ethica.Proofs.II.SourceClosureTests
