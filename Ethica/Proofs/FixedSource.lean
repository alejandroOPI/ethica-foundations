import Ethica.Proofs.IdentitySynthesis

namespace Ethica.Proofs.II.FixedSource
open I I.Cancellation I.Determination I.DatedOrder JointFoundation
open BodilyJudgment AnswerOrder IdentitySynthesis

/-- The source's name is always present. Substitute the live row
for zero. Only the name is read. The source’s own report about
a measurement is irrelevant to every consultation. -/
def fill (u : Inputs) : Inputs :=
  fun y j => if y = 0 then live 0 j else u y j

noncomputable def fixed : Mechanism F Act Key Value where
  test := test
  enabled := mechanism.enabled
  uses a b := mechanism.uses a b ∧ a.1 ≠ 0
  causal _ _ hit := hit.1.1
  answer g x k u := mechanism.answer g x k (fill u)
  localAnswer := by
    intro g x k u v same
    apply mechanism.localAnswer
    intro y j hit
    by_cases zero : y = 0
    · simp [fill,zero]
    simpa [fill,zero] using same y j ⟨hit,zero⟩

/-- Only the name can be consulted at zero. Hence even if the
rest of the substituted row is wrong it cannot alter an answer. -/
theorem agreement (u : Inputs) (name : u 0 .name = live 0 .name) (g x : Nat) (k : Key) :
    fixed.answer g x k u = mechanism.answer g x k u := by
  apply mechanism.localAnswer
  intro y j hit v
  by_cases zero : y = 0
  · subst y
    have eq : j = .name := by
      have h := hit.2
      cases k with
      | name => contradiction
      | check => exact h
      | report q => exact congrArg Prod.snd h
      | reply =>
        rcases h with h|h
        · exact congrArg Prod.snd h.2
        exact False.elim ((by decide : 0 ≠ PrivationTests.viewer.mind) (congrArg Prod.fst h))
    subst j
    simp [fill,name]
  simp [fill,zero]

theorem realized (i : Bool × Bool) (x : Nat) (k : Key) :
    fixed.answer 0 x k (Readout series fixed i) =
      mechanism.answer 0 x k (Readout series mechanism i) := by
  apply agreement
  change Readout series mechanism i 0 .name = Readout series mechanism (true,true) 0 .name
  funext v
  apply propext
  rw [actual,actual]
  exact and_congr (iff_of_true (.inl rfl) (.inl rfl)) Iff.rfl

theorem classified : Acting.Classified dates fixed := by
  rintro y x _ ⟨j,k,edge,ne⟩
  have other := edge.1.resolve_left ne
  exact .inr ⟨fun sub => ne (Tests.sole _ sub),Nat.pos_of_ne_zero other.1,other.2⟩

theorem exercise : DatedExercise dates series fixed := by
  have governed : Governed series fixed := by
    intro i x a
    rw [law i x a]
    exact and_congr Iff.rfl (forall_congr' fun k =>
      iff_of_eq (congrArg (fun z => test a k = z) (realized i x k).symm))
  refine ⟨governed,fun i x a hit k y j edge => work.supply i x a hit k y j edge.1,
    work.dates,separate,?_,fun x ⟨c,chain⟩ => work.stop x ⟨c,fun n => (chain n).1⟩⟩
  intro i x a hit
  refine ⟨a,fun k => ((governed i x a).mp hit).2 k |>.trans ?_⟩
  apply fixed.localAnswer
  intro y j edge v
  exact (and_iff_right (show y ≠ x from fun eq =>
    Nat.lt_irrefl _ (eq ▸ (edge.1.1.resolve_left edge.2).2 : x < x))).symm

/-- The original I.28 theorem now applies, with actual suppliers
readable in the original mechanism too. -/
theorem regress (w : Bool) (x : Nat) (pos : x ≠ 0) :
    ∃ s : Nat → Nat, s 0 = x ∧ RegressLaws dates s ∧
      ∀ i, ModeWithGap dates (s i) ∧ Link dates (s (i+1)) (s i) ∧
        ¬ Intrinsic F (s i) ∧
        ∃ j k z, mechanism.uses (s (i+1),j) (s i,k) ∧
          From series mechanism book.makes (w,true) 0 (s (i+1)) j z := by
  obtain ⟨g,rt,s,start,chain,all⟩ := I.p28 (w := w) (u := true) foundation shared book
    exercise.law exercise.supply exercise.dates BodilyJudgment.laws classified
    (exercise.ready (w,true)) (gap x pos) (.inr rfl)
  rw [rooted.1.2 _ rt.1.1.1] at all
  refine ⟨s,start,chain,fun i => ?_⟩
  obtain ⟨missing,_,link,external,_,_,j,k,z,hit,fromAct⟩ := all i
  exact ⟨missing,link,external,j,k,z,hit.1,fromAct⟩

/-- Precisely the non-source edges remain detectable. An intervention
on the source is outside the class of realized name assignments. -/
theorem boundary (y x : Nat) :
    (∃ j k, III.EssentialInputs.sensitive fixed (y,j) (x,k)) ↔
      F.cause y x ∧ y ≠ 0 := by
  constructor
  · rintro ⟨j,k,hit⟩
    have edge := III.EssentialInputs.necessary hit
    exact ⟨edge.1.1,edge.2⟩
  rintro ⟨edge,ne⟩
  obtain ⟨k,diff⟩ := deletion y x edge
  have same : remove y 0 .name = live 0 .name := by
    funext v
    exact propext (and_iff_right (fun eq => ne (congrArg Prod.fst eq).symm))
  refine ⟨.name,k,0,rooted,live,remove y,fun z j other =>
    funext fun a => propext (and_iff_right other).symm,?_⟩
  change fixed.answer 0 x k live ≠ fixed.answer 0 x k (remove y)
  rw [agreement live rfl,agreement _ same]
  exact diff

theorem limit :
    SharedSource.Paired literal fixed ∧ ¬ Effective fixed ∧
      ¬ ∃ m : Mechanism F Act Key Value, Effective m ∧ Acting.Classified dates m :=
  ⟨SharedSource.literalLaw _,fun eff => (boundary 0 1).mp (eff 0 1 (.inl rfl)) |>.2 rfl,
    fun ⟨_,eff,c⟩ => sourceGap foundation shared BodilyJudgment.laws (BodilyJudgment.gap 1 (by decide)) eff c⟩

end Ethica.Proofs.II.FixedSource
