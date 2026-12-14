import Ethica.Proofs.CueDependence
import Ethica.Proofs.LastingImageTests

namespace Ethica.Proofs.II.CueDependenceTests
open I PartII AnswerOrder AnswerParts ConstituentBody ConstitutiveActs III.EssentialInputs
  PerceptualRange JointContact LastingImage PerceptualRangeTests LastingImageTests CueDependence

/-- In this mechanism a silent row makes the whole conjunction false. -/
theorem joint (e) : Joint mech e := by
  intro y l d hit
  refine ⟨(),fun _ _ _ u v left right => propext ⟨?_,?_⟩⟩
  · exact fun h => (left _ (h y hit)).elim
  exact fun h => (right _ (h y hit)).elim

theorem five : Contact clock mech locus nextState 3 5 9 :=
  ⟨original.1,original.2.1,original.2.2.1,by decide,rfl,original.2.2.1.1,(),(),
    active ⟨by decide,.inr ⟨.inr (.inl rfl),.inr rfl⟩⟩⟩

theorem cue : Restores mech 9 11 5 exchange := cueOnly repeated 5

theorem bothWays : Gates mech 9 5 10 ∧ Gates mech 9 10 5 ∧
    Gates mech 11 5 12 ∧ Gates mech 11 12 5 := by
  have one := atContact (joint _) five original
  have two := atContact (joint _) original five
  exact ⟨one,two,(exactRoles involution cue).mp one,
    (exactRoles involution (cueOnly repeated 10)).mp two⟩

theorem twoEvents :
    Contact clock mech place nextState 3 8 7 ∧ Contact clock mech place nextState 3 10 9 ∧
    M nextState 27 ∧ M nextState 29 ∧ Restores mech 7 7 8 id ∧
    M now 27 ∧ ¬ M now 29 ∧
    (∀ z, B now z → Relative mech (ideas.idea z) (· ≠ 30)) ∧ ¬ Gates mech 7 8 10 := by
  have first := (incoming nextState 7).mpr ⟨.inl rfl,by simp [present,nextState]⟩
  have again := (incoming now 7).mpr ⟨.inl rfl,by simp [present,now]⟩
  have idLaw : Restores mech 7 7 8 id := fun _ _ _ _ _ _ _ => Iff.rfl
  have enough : Relative mech 27 (· ≠ 30) := by
    intro g r k u v _ agree
    apply mech.localAnswer
    intro z j used d
    have ne : z ≠ 30 := by
      rintro rfl
      have edge : link 30 27 := used
      simp [link,ConstituentBodyTests.partner] at edge
    rw [agree z ne]
  have track := comparison.1 7 ⟨nextState,first⟩
  refine ⟨⟨first.1,first.2.1,first.2.2.1,by decide,rfl,first.2.2.1.1,(),(),
    active ⟨by decide,.inl rfl⟩⟩,JointContactTests.ten,(track _).mp first,
    replacement.2.2.1,idLaw,(track _).mp again,replacement.2.2.2.1,?_,?_⟩
  · intro z event
    have only : z = 7 := by
      obtain ⟨rfl|rfl,h⟩ := (incoming now z).mp event
      · rfl
      simp [present,now] at h
    subst z
    exact enough
  intro gate
  have need := (paired ground.cognition exercises comparison.1 again
    (fun _ => rfl) idLaw gate).2.2.2.2.2 _ enough
  exact need.2 rfl

theorem historical :
    M nextState 29 ∧ M now 31 ∧ Path (IdeaOrder frame ideas) 25 31 ∧
    Path (IdeaOrder frame ideas) 30 31 ∧ (∀ c, Content frame 10 c → Content frame 11 c) ∧
    ¬ clock.occurs now 10 ∧ clock.occurs now 12 ∧
    (∀ stock, Relative mech 31 stock → stock 25 ∧ stock 32) ∧ Relative mech 31 (· ≠ 30) := by
  have here : clock.occurs now 11 := by simp [Clock.occurs,q,present,now]
  have newHit := (recurrence ground.cognition exercises tracking original
    replacement.2.1 here ⟨rfl,.inr rfl⟩ rfl (σ := exchange) rfl involution rfl repeated).2.2.1
  obtain ⟨old,see,route,all⟩ := immediate ground.cognition exercises tracking five
    (received.mpr ⟨_,newHit⟩) (.edge (.inr (by decide))) (joint 9)
    (copies (by decide)) (copies (by decide)) involution
    ((criterion reflects (copies (by decide)) (copies (by decide))).mpr cue)
  have identify := all 10 (by decide) (by decide) rfl
  obtain ⟨path,contents,live,_,need⟩ := identify.2 (identify.1.mp original)
  exact ⟨old,see,route,path,contents,replacement.2.1,live,need,replacement.2.2.2.2.2.2.2.2.1⟩

/-- The new event can use only 3, 5 and 12. Fix the body and cue.
Any exchange restoring the cue test must put 12 in the remaining
role, even though the test never varies 10 by itself. -/
theorem uniqueRole {σ : Nat → Nat} (swap : ∀ n, σ (σ n) = n)
    (body : σ 3 = 3) (fixed : σ 5 = 5) (matchCue : CueTest ideas mech 9 11 5 σ) :
    σ 10 = 12 := by
  have restore := (criterion reflects (copies (by decide)) (copies (by decide))).mp matchCue
  obtain ⟨_,_,_,_,input⟩ := sensitivePair ((exactRoles swap restore).mp bothWays.1)
  have use : link (σ 10) 11 := necessary input
  have opts : σ 10 = 12 ∨ σ 10 = 3 ∨ σ 10 = 5 := by
    simpa [link,ConstituentBodyTests.partner] using use
  have back := swap 10
  rcases opts with yes|three|five
  · exact yes
  · rw [three,body] at back
    contradiction
  rw [five,fixed] at back
  contradiction

theorem determined : CueTest ideas mech 9 11 5 exchange ∧ ¬ CueTest ideas mech 9 11 5 id := by
  exact ⟨(criterion reflects (copies (by decide)) (copies (by decide))).mpr cue,
    fun matchCue => (by decide : (10 : Nat) ≠ 12)
      (uniqueRole (σ := id) (fun _ => rfl) rfl rfl matchCue)⟩

/-- 10 contributed to 9. The equally extended visitor 8 was
received at the same state at 7, but is absent from this reading. -/
theorem selection :
    DetectedRole ideas mech 11 5 12 ∧ ¬ DetectedRole ideas mech 11 5 8 ∧
    Contact clock mech place nextState 3 8 7 := by
  have iffRole (y) (ne : y ≠ 3) (ext : ideas.aspect y = ideas.extension) :=
    companions reflects (copies (by decide)) (copies (by decide)) five (joint 9)
      involution determined.1 ne ext
  refine ⟨(iffRole 10 (by decide) rfl).mp original,fun hit => ?_,twoEvents.1⟩
  obtain ⟨_,_,_,_,_,_,_,_,src⟩ := (iffRole 8 (by decide) rfl).mpr hit
  have edge : link 8 9 := necessary src
  simp [link,ConstituentBodyTests.partner] at edge

end Ethica.Proofs.II.CueDependenceTests
