import Ethica.Proofs.CommonBearers
import Ethica.Proofs.ConstitutiveActsTests
import Ethica.Proofs.SharedEssenceTests

namespace Ethica.Proofs.II.CommonBearersTests
open I HumanEssence ConstitutiveActs CommonBearers SharedEssence

/-- Use II.11's own constitutive idea and calendar. The feature 10
is present whenever any mode is, including on the absent date. -/
theorem firstObject :
    Essential (ConstitutiveActsTests.model true) (ConstitutiveActsTests.clock true).occurs
      2 ConstitutiveActsTests.acts 13 ∧
    ¬ Reciprocal (ConstitutiveActsTests.model true) 10 3 := by
  open ConstitutiveActsTests in
    have base : Essential (model true) (clock true).occurs 2 acts ((ideas true).idea 3) :=
      ⟨.inl rfl,by intro w; simp [Clock.occurs,clock,schedule,ideas,model,occurs]⟩
    have own : Kind (products true) 3 0 :=
      ⟨fun sub => (by decide : (3 : Nat) ≠ 0) (Witness.only sub),.inr rfl⟩
    have showAll : Manifest (schedule true) (products true) 0 (fun _ _ => False)
        (fun x => Kind (products true) x 0) :=
      fun x member _ _ on => ⟨x,.inl rfl,member,on⟩
    have main := II.p37 (a := 10) (foundation true) (laws true) (seeds true) own showAll ()
      (fun _ _ _ _ => .inl (by decide))
    exact ⟨base,(main.2 _ (objectGap (clock true) (absence true) base)).2.2⟩

open SharedEssenceTests SecondOrderTests in
/-- In the existing cyclic family every extended body can lapse
at the same state. No dating compatible with I.21–22 and the II.11
seeds can supply bodily manifestations throughout. -/
theorem lapse {T : Type} (q : Scope Witness.frame T) (time : T)
    (laws : DatedLaws q) (seeds : Seeds products q) :
    ¬ Manifest q products ideas.extension part bodies := by
  intro showing
  have own : Kind products 1 ideas.extension :=
    ⟨fun sub => (by decide : (1 : Nat) ≠ 0) (Witness.only sub),rfl⟩
  obtain ⟨y,mem,live⟩ := occupied Witness.ground laws seeds own showing time false
  exact Bool.false_ne_true (live.resolve_left (positive mem))

end Ethica.Proofs.II.CommonBearersTests
