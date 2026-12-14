import Ethica.Proofs.ObjectPerception
import Ethica.Proofs.IdeaEventTests

namespace Ethica.Proofs.II.PerceptionGapTests

open IdeaEvents IdeaEventTests OtherObjects

/-- An affection of 1 involving 3. Its two inputs and the rule
for producing it are those of IdeaEventTests.joint. -/
def event (x e : Nat) := x = 1 ∧ e = 2

/-- Act 5 is the idea of 1. Act 6 is a further act requiring
a preceding idea. In both versions the further act distinguishes
all four trials. Only the first act can lose the second signal.
The actual reading stays (true,true) even then. -/
def listener (full : Bool) : Observer ideas Trial where
  act y := y = 5 ∨ y = 6
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨6,Or.inr rfl⟩
  now := both
  actual := by
    rintro _ (rfl|rfl) <;> simp [frame,on,both]
  fidelity x := (exactDates x both).mp
  subject := 1
  a3 := by
    rintro _ (rfl|rfl) ne
    · exact (ne rfl).elim
    · exact ⟨1,Or.inl rfl,by change 5 < 6; decide⟩
  focus := by
    intro z h
    change 5*z = 5 ∨ 5*z = 6 at h
    omega
  absent := ⟨(false,false),by simp [frame,on]⟩
  object x := x = 1
  includes := rfl
  view z w := (w.1, if z = 5 ∧ full = false then true else w.2)

theorem registered :
    Registration (listener true) reasons event ∧
    Perceives ideas (listener true).object event (listener true).sees ∧
    (listener true).sees (ideas.idea 2) := by
  have reg : Registration (listener true) reasons event := by
    constructor
    · exact fun _ e _ _ => exactDates e
    · rintro _ _ _ ⟨rfl,rfl⟩
      exact joint.1
    · intro x e _ _ u active v same
      have eq : both = v := same
      exact eq ▸ active
  have all := II.p12 _ ground reg
  exact ⟨reg,all,all 1 rfl 2 ⟨rfl,rfl⟩⟩

/-- The second input no longer acts in the indistinguishable
trial. All registration conditions apart from stability still hold.
The later, fully informative act does not supply the first act's
missing distinction. -/
theorem missing :
    let o := listener false
    (∀ x e, o.object x → event x e → agrees ideas e) ∧
    (∀ x e, o.object x → event x e → input reasons o.now x e) ∧
    contributes ideas o.now 1 2 ∧ frame.holds o.now (ideas.idea 2) ∧
    o.view 5 o.now = o.view 5 (true,false) ∧
    reasons.exerts o.now 3 2 ∧ ¬ reasons.exerts (true,false) 3 2 ∧
    ¬ Registration o reasons event ∧
    (o.toActivity.act 6 ∧ settles ideas (o.view 6) o.now 2) ∧
    ¬ o.sees (ideas.idea 2) ∧ ¬ Perceives ideas o.object event o.sees := by
  intro o
  have same : o.view 5 o.now = o.view 5 (true,false) := rfl
  have acts : reasons.exerts o.now 3 2 := joint.2.2.2.1.1
  have silent : ¬ reasons.exerts (true,false) 3 2 := by simp [reasons,on]
  have no : ¬ o.sees (ideas.idea 2) := by
    rintro ⟨_,z,first,determines⟩
    have eq := (firstIdea o.toActivity o.a3 o.focus z).mp first
    subst z
    have live := (exactDates 2 (true,false)).mp (determines (true,false) same)
    simp [frame,on] at live
  refine ⟨fun _ e _ _ => exactDates e,?_,joint.2.2.1,actual.2.2.2.1,same,acts,silent,
    fun reg => silent (reg.stable 1 2 rfl ⟨rfl,rfl⟩ 3 acts _ same),
    ⟨Or.inr rfl,?_⟩,no,fun all => no (all 1 rfl 2 ⟨rfl,rfl⟩)⟩
  · rintro _ _ _ ⟨rfl,rfl⟩
    exact joint.1
  · intro v eq
    have yes : both = v := eq
    exact yes ▸ actual.2.2.2.1

/-- Neither the constitutive acts nor any actual observation
changes. For these two signals the lost bit is decisive. -/
theorem oneBit (full : Bool) :
    let o := listener full
    o.toActivity = (listener true).toActivity ∧ o.object = (listener true).object ∧
    (∀ z, o.view z o.now = (listener true).view z o.now) ∧
    (∀ z, z ≠ 5 → o.view z = (listener true).view z) ∧
    (Registration o reasons event ↔ full = true) ∧
    (Perceives ideas o.object event o.sees ↔ full = true) := by
  intro o
  refine ⟨rfl,rfl,fun z => ?_,fun z ne => ?_,?_⟩
  · simp [o,listener,both]
  · funext v
    simp [o,listener,ne]
  · obtain ⟨_,_,_,_,_,_,_,noReg,_,_,noPerception⟩ := missing
    unfold o
    cases full
    · simp [noReg,noPerception]
    · simp [registered.1,registered.2.1]

end Ethica.Proofs.II.PerceptionGapTests
