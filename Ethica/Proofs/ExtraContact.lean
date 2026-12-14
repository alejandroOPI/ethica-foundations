import Ethica.Proofs.EntryReview

namespace Ethica.Proofs.II.EntryReview
open I Acting Determination EssenceProduction Contribution ConstitutiveActs ConstituentBody
  OtherObjects III.EssentialInputs AnswerOrder InTheObject AnswerParts PerceptualRangeTests
  JointContact
open AnswerPartsTests (family)
open ConstituentBodyTests (partner)

namespace ExtraContact

/-- Keep the II.28 frame, place, clock, history and all the old inputs.
Give event 9 the additional inputs 3 and 17. Repeat every twenty
places so that reflection still works at all orders. -/
def feeds (z y : Nat) :=
  AnswerPartsTests.link z y ∨ (y % 20 = 9 ∧ (z = y-6 ∨ z = y+8))

def expanded : Mechanism frame Unit Unit Prop :=
  { AnswerPartsTests.mech false with
    uses := fun z y => feeds z.1 y.1
    causal := by
      rintro z y (hit|⟨rem,_⟩)
      · exact .inr hit.1
      exact .inr (by omega)
    answer := fun _ y _ u => ∀ z, feeds z y → u z () True
    localAnswer := by
      intro g x k u v same
      exact propext ⟨fun h z use => (same _ () use True).mp (h z use),
        fun h z use => (same _ () use True).mpr (h z use)⟩ }

theorem input {z y} (hit : feeds z y) : sensitive expanded (z,()) (y,()) := by
  obtain ⟨g,r⟩ := I.root ground
  refine ⟨g,r,fun _ _ _ => True,fun x _ _ => x ≠ z,?_,?_⟩
  · intro x j ne
    funext d
    exact propext ⟨fun _ eq => ne (Prod.ext eq rfl),fun _ => trivial⟩
  exact fun eq => eq.mp (fun _ _ => trivial) z hit rfl

theorem readable : Reads book expanded := by
  intro a y mode u v left right same
  apply AnswerPartsTests.reads false a y mode u v left right
  rintro z (s|⟨j,k,h⟩)
  · exact same _ (.inl s)
  have edge := necessary h
  exact same _ (.inr ⟨(),(),input (.inl (edge.resolve_right (fun bad =>
    Bool.false_ne_true bad.1.1)))⟩)

theorem shift {x} (ne : x ≠ 0) (z) : feeds z (x+20) ↔ ∃ y, feeds y x ∧ z = y+20 := by
  unfold feeds
  rw [AnswerPartsTests.shift ne]
  constructor
  · rintro (⟨y,h,rfl⟩|added)
    · exact ⟨y,.inl h,rfl⟩
    exact ⟨z-20,.inr (by omega),by omega⟩
  rintro ⟨y,h|added,rfl⟩
  · exact .inl ⟨y,h,rfl⟩
  exact .inr (by omega)

theorem reflects : IdeaInputs.Reflects ideas expanded := by
  intro g r x k u v diff
  have ne : x ≠ 0 := by
    rintro rfl
    simp [expanded,feeds,AnswerPartsTests.link] at diff
  have zero := Witness.only r.1.1.1
  subst g
  have same (s : Table Nat Unit Prop) :
      expanded.answer 0 (x+20) k (setSource 0 (fun _ _ => False)
        (push ideas.idea ideas.object s)) = expanded.answer 0 x k s := by
    apply propext
    constructor
    · intro all z hit
      simpa [setSource,push,ideas] using all (z+20) ((shift ne _).mpr ⟨z,hit,rfl⟩)
    intro all z hit
    obtain ⟨y,edge,rfl⟩ := (shift ne z).mp hit
    simpa [setSource,push,ideas] using all y edge
  exact ⟨fun _ _ => False,fun eq => diff ((same u).symm.trans (eq.trans (same v)))⟩

theorem supplied {x z w} (yes : present w x) (hit : feeds z x) : present w z := by
  rcases hit with old|added
  · exact AnswerPartsTests.supplied yes old
  exact .inr ⟨(yes.resolve_left (by omega)).1,by omega,by omega⟩

theorem exercises : Exercises ideas q history expanded where
  law := by
    intro w x a
    simp [history,I.Fits,Readout,expanded,AnswerPartsTests.mech]
    constructor
    · exact fun h _ used => supplied h used
    intro h
    by_cases zero : x = 0
    · exact .inl zero
    exact (pairedDate zero _).mp (h _ (.inl ⟨zero,.inl rfl⟩))
  dates := PerceptualRangeTests.exercises.dates
  positive := fun _ _ _ yes _ _ _ edge => ⟨(),supplied yes edge⟩
  reflects := reflects
  somewhere := PerceptualRangeTests.exercises.somewhere

theorem unchanged {x} (off : x % 20 ≠ 9) (stock : Nat → Prop) :
    Suffices expanded x stock ↔ Suffices (AnswerPartsTests.mech false) x stock := by
  simp [Suffices,expanded,feeds,off,AnswerPartsTests.mech,AnswerPartsTests.extra]

theorem preserve {x} (off : x % 20 ≠ 9) {pieces : Bool → Nat} {bg : Nat → Prop}
    (old : Physical ideas (AnswerPartsTests.mech false) x pieces bg) :
    Physical ideas expanded x pieces bg where
  many := old.many
  distinct := old.distinct
  separate := old.separate
  extended := old.extended
  proper := old.proper
  joint := (unchanged off _).mpr old.joint
  needed := fun s h => old.needed s ((unchanged off _).mp h)


theorem feeling : Sensation clock expanded 17 3 := by
  intro w live
  have yes : w ≠ none := by simpa [frame] using live
  exact ⟨7,23,rfl,⟨.inr ⟨yes,by simp [ideas],by simp [ideas]⟩,(),(),
    input (.inl ⟨by decide,.inr (.inl ⟨rfl,.inl rfl⟩)⟩)⟩,(),(),
    input (.inl ⟨by decide,.inr (.inl ⟨rfl,.inl rfl⟩)⟩)⟩

theorem kinds : TwoKinds clock 17 expanded := by
  intro x _ e _ _ _ _
  simp [Allowed,ideas]
  omega

theorem collision : Contact clock expanded place nextState 3 17 9 := by
  have yes : q.present 9 nextState () := by simp [q,present,nextState]
  exact ⟨⟨rfl,.inr rfl⟩,rfl,⟨yes,(),(),input (.inr ⟨rfl,.inl rfl⟩)⟩,
    by decide,rfl,yes,(),(),input (.inr ⟨rfl,.inr rfl⟩)⟩

theorem noPart (j : Bool) : ¬ Happens q expanded nextState () (family 5 13 j) 9 := by
  rintro ⟨_,_,_,used⟩
  have edge := necessary used
  change feeds (family 5 13 j) 9 at edge
  cases j <;> simp [family,feeds,AnswerPartsTests.link,partner] at edge

/-- Every premise of II.28 preceding the physical disjunction holds
in one system. At the new contact neither disjunct holds. Participant
17 is the person, distinct from the body as the formal contact
requires. The negative stock verdict survives by a different route. -/
theorem boundary :
    Ground frame ∧ Irredundant system book.rules ∧ Reads book expanded ∧
    Exercises ideas q history expanded ∧ Life system clock now 17 ∧
    Typed book ideas domain ∧ (∀ y, Object clock 17 y → domain y) ∧
    ideas.aspect 3 = ideas.extension ∧ Sensation clock expanded 17 3 ∧
    TwoKinds clock 17 expanded ∧ Independent clock domain 3 ∧
    Physical ideas expanded 3 (family 5 13) (· = 4) ∧
    (∀ j, Physical ideas expanded (family 5 13 j) (family 15 18)
      (· = partner (family 5 13 j))) ∧
    Contact clock expanded place nextState 3 17 9 ∧
    ¬ ((∃ j, Happens q expanded nextState (clock.time nextState) (family 5 13 j) 9) ∨
      (∃ w, frame.holds w 17 ∧ ¬ clock.occurs w 3)) ∧
    ¬ Relative expanded (ideas.idea 9) (· = 23) := by
  refine ⟨ground,minimal,readable,exercises,life,typed,eligible,rfl,feeling,kinds,free,
    preserve (by decide) (AnswerPartsTests.top false),?_,collision,?_,?_⟩
  · intro j
    exact preserve (by cases j <;> decide) (AnswerPartsTests.children false j)
  · rintro (⟨j,use⟩|⟨w,here,absent⟩)
    · exact noPart j use
    apply absent
    simpa [frame,Clock.occurs,clock,q,present] using here
  exact restrictedStock exercises life feeling free collision (by
    change 17+20 = 0 ∨ I.ContributionTests.Paired.pair (17+20) 11 → _
    unfold I.ContributionTests.Paired.pair
    omega)

end ExtraContact
end Ethica.Proofs.II.EntryReview
