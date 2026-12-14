import Ethica.Proofs.SourceRoles
import Ethica.Proofs.UniqueContentTests
import Ethica.Proofs.ProductiveNamesTests

namespace Ethica.Proofs.II.SourceRolesTests
open I EssenceProduction ProductiveNames SourceRoles FormationTests

/-- Distinguish the source operation from the production of a mode.
A report asks for a derivation of a modal expression at this attribute. -/
def operations : ThoughtForm.Operations Nat (Nat ⊕ Referent Nat Nat) Prop Prop where
  kind x := x ≠ 0
  report x
    | .inl a => x ≠ 0 ∧ Generated system rules x a
    | .inr _ => False

theorem contrast : NeedsSome concepts := by
  apply fromContrast operations
  · intro x mode u formed y same
    have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
    have hit : operations.report x (.inl (V.channel x)) := ⟨pos,direct x⟩
    have other := (same _ formed).mp hit
    exact propext (iff_of_true pos other.1)
  intro x mode
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  refine ⟨.inl (V.channel x),0,fun eq => (eq.mp pos) rfl,?_⟩
  rintro (a|obj) ne
  · refine propext ⟨fun hit => ?_,fun hit => (hit.1 rfl).elim⟩
    have eq : V.channel x = a := (contained book.actual hit.2).resolve_left pos
    exact (ne (congrArg Sum.inl eq.symm)).elim
  rfl

theorem copies (c) : Coherent concepts rules c := by
  intro a b ha hb
  have eq : a = b := ha.trans hb.symm
  subst b
  exact ⟨fun _ _ => id,fun _ _ _ rule => ⟨_,rule,fun _ => id⟩⟩

theorem allModes :
    Nonempty (ExplanationBy concepts) ∧
    ∀ x, x ≠ 0 → Alone book concepts x (V.channel x) ∧
      Forced book (· = V.channel x) x ∧ ¬ Forced book (· ≠ V.channel x) x := by
  obtain ⟨_,_,some,each⟩ := II.p6 ground system book concepts access.presentations
    access.inherits contrast copies (separates growth)
  refine ⟨some,fun x pos => ?_⟩
  have law := (each x _ (fun s => pos (Witness.only s)) (.inr rfl)).2.2.2
  exact ⟨law,(law.2.1 _).mpr rfl,fun forced => (law.2.1 _).mp forced rfl⟩

/-- Making a thing the object of a thought does not erase the actual
causal link. In particular the very idea of God has God as cause. -/
theorem sourceIdea :
    ∃ y, mental y ∧ object y = 0 ∧ frame.cause (object y) y ∧
      (∀ e : Roles concepts, ¬ e.via (.inr (.inl (object y))) y) ∧
      (∃ e : Roles concepts, e.via (.inl 0) y) ∧ Necessary frame y := by
  obtain ⟨g,a,i,r,attr,each,actual⟩ := II.p5 ground system book concepts access.presentations
    access.inherits thoughts coherent (separates growth) object canForm calendar enacts closed
  have zero := Witness.only r.1.1.1
  have thought : a = 0 := attr.2.1
  subst g a
  obtain ⟨member,eq,nec,_,_,cause,excluded⟩ := actual 0
  refine ⟨i 0,member,eq,eq.symm ▸ cause,?_,((each _ member).2.2.1.2.2.1 _).mpr rfl,nec⟩
  rw [eq]
  exact excluded

/-- Reserve separate thoughts for attributes and particular things.
The richer interpretation uses the same mechanism as II.3. -/
def encode : Referent Nat Nat → Nat
  | .inl x => idea (2*x)
  | .inr a => idea (2*a+1)

theorem bothSorts : Function.Injective encode ∧
    (∀ x, UniquenessTests.pair (encode (.inl x)) = x) ∧
    ∀ obj, frame.cause 0 (encode obj) ∧ Alone book concepts (encode obj) 0 ∧
      (∀ w, Acting live w (encode obj)) ∧ ∀ e : Roles concepts, ¬ e.via (.inr obj) (encode obj) := by
  obtain ⟨g,a,_,r,attr,each,_⟩ := II.p5 ground system book concepts access.presentations
    access.inherits thoughts coherent (separates growth) UniquenessTests.pair
    UniquenessTests.paired calendar enacts closed
  have zero := Witness.only r.1.1.1
  have thought : a = 0 := attr.2.1
  subst g a
  refine ⟨?_,?_,?_⟩
  · intro x y eq
    have inj : Function.Injective idea := fun x y e =>
      (represents x).2.symm.trans ((congrArg object e).trans (represents y).2)
    cases x <;> cases y <;> simp only [encode] at eq <;> have := inj eq <;> simp <;> omega
  · intro x
    unfold UniquenessTests.pair
    rw [show encode (.inl x) = idea (2*x) from rfl,(represents _).2]
    omega
  intro obj
  have member : mental (encode obj) := by cases obj <;> exact (represents _).1
  obtain ⟨cause,_,alone,no⟩ := each _ member
  exact ⟨cause,alone,fun _ => ⟨.inr (.inl member),False,member,rfl⟩,fun e => no e _⟩

open Classical in
/-- Keep all conceptions of thoughts. For any other mode accept
either of two aids. Every successful inventory is still nonempty. -/
noncomputable def alternatives : Concepts frame system.express Nat :=
  { concepts with form := fun x u =>
      if (mental x) then concepts.form x u else u (.inl 0) ∨ u (.inl 1) }

theorem openChoice :
    Presentations alternatives ∧ Inherits alternatives ∧ Particulars alternatives mental 0 ∧
    (∀ x u, alternatives.form x u → ∃ c, u c) ∧
    ¬ NeedsSome alternatives ∧ ¬ Nonempty (ExplanationBy alternatives) := by
  have present : Presentations alternatives := access.presentations
  have none (x) (outside : ¬ mental x) (c) (req : Requires alternatives x c) : False := by
    have left := req (· = .inl 0) (by simp [alternatives,outside])
    have right := req (· = .inl 1) (by simp [alternatives,outside])
    cases left.symm.trans right
  have inherits : Inherits alternatives := by
    intro x a mode hit c need
    by_cases mem : mental x
    · exact access.inherits x a mode hit c fun u yes => need u (by simpa [alternatives,mem])
    exact (none x mem c need).elim
  have missing : ¬ NeedsSome alternatives := by
    intro need
    obtain ⟨c,used⟩ := need 1 (fun s => Nat.one_ne_zero (Witness.only s))
    exact none 1 (by simp [mental]) _ used
  refine ⟨present,inherits,⟨thoughts.1,?_⟩,?_,missing,
    fun e => missing ((coverageCost ground system alternatives present inherits).mp e)⟩
  · intro y mem
    exact ⟨(thoughts.2 _ mem).1,fun u yes =>
      (thoughts.2 _ mem).2 u (by simpa [alternatives,mem] using yes)⟩
  intro x u yes
  simp only [alternatives] at yes
  split at yes
  · exact ⟨.inl (V.channel x),yes⟩
  exact yes.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

/-- The full II.5 proof still goes through in this model. Even the
positive existence of an assignment for all modes does not follow. -/
theorem localOnly :
    ¬ Nonempty (ExplanationBy alternatives) ∧
    ∃ a, ∃ i : Nat → Nat, ∀ x, object (i x) = x ∧
      Necessary frame (i x) ∧ Alone book alternatives (i x) a := by
  obtain ⟨pr,inh,thought,_,_,none⟩ := openChoice
  obtain ⟨_,a,i,_,_,each,actual⟩ := II.p5 ground system book alternatives pr inh
    thought coherent (separates growth) object canForm calendar enacts closed
  refine ⟨none,a,i,fun x => ?_⟩
  obtain ⟨member,eq,nec,_⟩ := actual x
  exact ⟨eq,nec,(each _ member).2.2.1⟩

namespace Loop
open I.ContributionTests.Paired ProductiveNamesTests.Distinct

/-- The only derivations of 1 start under attribute 0. Nevertheless
1 and 2 together admit a solution even after *all* source expressions
are removed, including a contribution under attribute 1. -/
theorem independent :
    (∀ keep, Forced otherBook keep 1 ↔ keep 0) ∧
    (∃ e, Revision otherBook (fun _ => False) e ∧ e 1 0 ∧ e 1 1) ∧
    ∃ e, Revision otherBook (fun _ => False) e ∧ ¬ ∃ a, e 1 a := by
  have only (b) (hit : I.ContributionTests.Paired.system.express 1 b) : b = 0 := by
    have yes : pair 1 b := hit.resolve_left Nat.one_ne_zero
    unfold pair at yes
    omega
  have survives (a : Nat) : Survives otherBook 1 a := by
    refine ⟨fun x => x = 1 ∨ x = 2,?_,.inl rfl⟩
    rintro x (rfl|rfl)
    · refine ⟨fun s => Nat.one_ne_zero (Witness.only s), (· = 2),
        .inr ⟨0,2,.inl rfl,.inr rfl,by decide,rfl⟩,?_⟩
      rintro _ rfl
      exact .inr rfl
    refine ⟨fun s => (by decide : (2:Nat) ≠ 0) (Witness.only s), (· = 1),
      .inr ⟨0,1,.inr rfl,.inl rfl,by decide,rfl⟩,?_⟩
    rintro _ rfl
    exact .inl rfl
  refine ⟨(channel Witness.ground otherBook only).2,
    ⟨_,greatestWithoutSource otherBook,survives 0,survives 1⟩,
    ⟨_,restricted otherBook _,?_⟩⟩
  rintro ⟨_,_,no⟩
  exact no

end Loop

end Ethica.Proofs.II.SourceRolesTests
