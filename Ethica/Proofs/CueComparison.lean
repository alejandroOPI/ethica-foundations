import Ethica.Proofs.CueDependenceTests

namespace Ethica.Proofs.II.CueComparison
open I PartII AnswerOrder AnswerParts ConstituentBody ConstitutiveActs InTheObject
  III.EssentialInputs PerceptualRange JointContact LastingImage PerceptualRangeTests
  LastingImageTests CueDependence

/-- Keep the history and every link. At events 9 and 11 and their
ideas, require the body and agreement of the two external inputs.
On the actual record 5 is supplied whenever the body is active. -/
abbrev row (x : Nat) := x/20*20

def answer (x : Nat) (u : Table Nat Unit Prop) :=
  if x%20 = 9 ∨ x%20 = 11 then
    u (row x+3) () True ∧ (u (row x+5) () True ↔ u (x+1) () True)
  else ∀ a, link a x → u a () True

theorem inputs {a x} (special : x%20 = 9 ∨ x%20 = 11) :
    link a x ↔ a = row x+3 ∨ a = row x+5 ∨ a = x+1 := by
  have odd : x%2 = 1 := by omega
  simp [link,ConstituentBodyTests.partner,odd,row]
  omega

def revised : Mechanism frame Unit Unit Prop := { mech with
  answer := fun _ x _ u => answer x u
  localAnswer := by
    intro g x k u v agree
    apply propext
    unfold answer
    split
    · rename_i h
      have one (a) (edge : link a x) := agree a () edge True
      rw [one _ ((inputs h).mpr (.inl rfl)),one _ ((inputs h).mpr (.inr (.inl rfl))),
        one _ ((inputs h).mpr (.inr (.inr rfl)))]
    exact forall_congr' fun a => forall_congr' fun edge => agree a () edge True }

theorem stillSensitive {z x} (hit : link z x) : sensitive revised (z,()) (x,()) := by
  obtain ⟨g,r⟩ := I.root ground
  refine ⟨g,r,fun _ _ _ => True,fun y _ _ => y ≠ z,?_,?_⟩
  · intro y j ne
    funext d
    exact propext ⟨fun _ eq => ne (Prod.ext eq rfl),fun _ => trivial⟩
  simp only [revised]
  unfold answer
  split
  · rename_i special
    intro eq
    have bad := eq.mp ⟨trivial,Iff.rfl⟩
    have keys := (inputs special).mp hit
    unfold row at *
    rcases keys with rfl|rfl|rfl
    · exact bad.1 rfl
    · exact bad.2.mpr (by omega) rfl
    exact bad.2.mp (by omega) rfl
  exact fun eq => eq.mp (fun _ _ => trivial) z hit rfl

theorem translated {x} (ne : x ≠ 0) (u v : Table Nat Unit Prop)
    (back : ∀ z, u (z+20) = v z) : answer (x+20) u = answer x v := by
  unfold answer
  rw [show (x+20)%20 = x%20 by omega]
  split
  · have a (j) : row (x+20)+j = row x+j+20 := by unfold row; omega
    rw [a 3,a 5,show x+20+1 = x+1+20 by omega,back,back,back]
  apply propext
  constructor
  · intro all z hit
    simpa only [back] using all (z+20) ((shift ne _).mpr ⟨_,hit,rfl⟩)
  intro all z hit
  obtain ⟨y,edge,rfl⟩ := (shift ne z).mp hit
  rw [back]
  exact all _ edge

theorem reflectionLaw : IdeaInputs.Reflects ideas revised := by
  intro g r x k u v diff
  have ne : x ≠ 0 := by rintro rfl; simp [revised,answer,link] at diff
  have zero := Witness.only r.1.1.1
  subst g
  have same (s : Table Nat Unit Prop) :
      revised.answer 0 (x+20) k (setSource 0 (fun _ _ => False)
        (push ideas.idea ideas.object s)) = revised.answer 0 x k s :=
    translated ne _ _ (by intro; simp [setSource,push,ideas])
  exact ⟨fun _ _ => False,fun eq => diff ((same u).symm.trans (eq.trans (same v)))⟩

theorem copiedHere {x} (ne : x ≠ 0) : Copies ideas revised x := by
  intro g r k v w eq src
  have zero := Witness.only r.1.1.1
  subst g
  have same (s : Table Nat Unit Prop) :
      revised.answer 0 (x+20) k (setSource 0 src s) =
      revised.answer 0 x k (pull ideas.idea s) :=
    translated ne _ _ (by intro; simp [setSource,pull,ideas])
  exact (same v).trans (eq.trans (same w).symm)

theorem recorded (x) (w : State × Unit) :
    answer x (Readout history revised w) = mech.answer 0 x () (Readout history mech w) := by
  unfold answer
  split
  · rename_i special
    have enabled : present w.1 (row x+3) → present w.1 (row x+5) := by
      simp [present,row]
    simp only [Readout,history,revised,mech,exists_const, and_true]
    apply propext
    constructor
    · rintro ⟨yes,test⟩ z hit
      rcases (inputs special).mp hit with rfl|rfl|rfl
      · exact yes
      · exact enabled yes
      exact test.mp (enabled yes)
    intro all
    exact ⟨all _ ((inputs special).mpr (.inl rfl)),iff_of_true
      (all _ ((inputs special).mpr (.inr (.inl rfl))))
      (all _ ((inputs special).mpr (.inr (.inr rfl))))⟩
  rfl

theorem live : Exercises ideas q history revised where
  law := by
    intro w x a
    rw [exercises.law]
    change (_ ∧ ∀ k, _ = mech.answer 0 x k _) ↔ (_ ∧ ∀ k, _ = answer x _)
    simp only [recorded]
    rfl
  dates := exercises.dates
  positive := exercises.positive
  reflects := reflectionLaw
  somewhere := exercises.somewhere

theorem unchanged (x y) : sensitive revised (x,()) (y,()) ↔ sensitive mech (x,()) (y,()) :=
  ⟨fun h => active (necessary h),fun h => stillSensitive (necessary h)⟩

theorem reading : Reads book revised := by
  intro a y mode u v left right agree
  apply reads a y mode u v left right
  rintro z (sub|⟨_,_,src⟩)
  · exact agree _ (.inl sub)
  exact agree z (.inr ⟨(),(),(unchanged _ _).mpr src⟩)

theorem feels : Sensation clock revised 17 3 := by
  intro w awake
  obtain ⟨e,y,part,⟨here,_,_,s⟩,_,_,b⟩ := sensation w awake
  exact ⟨e,y,part,⟨here,(),(),(unchanged _ _).mpr s⟩,(),(),(unchanged _ _).mpr b⟩

theorem allowed : TwoKinds clock 17 revised := by
  rintro x obj e mode w u ⟨yes,_,_,hit⟩
  exact kinds x obj e mode w u ⟨yes,(),(),(unchanged _ _).mp hit⟩

theorem contacts {x e w} (hit : Contact clock mech locus w 3 x e) :
    Contact clock revised locus w 3 x e := by
  obtain ⟨loc,ext,⟨here,_,_,own⟩,ne,kind,_,_,_,src⟩ := hit
  exact ⟨loc,ext,⟨here,(),(),(unchanged _ _).mpr own⟩,ne,kind,here,(),(),
    (unchanged _ _).mpr src⟩

/-- Holding the body and the other visitor fixed, a change at 5
changes the answer precisely when the body is on and 5 switches.
The other visitor determines which polarity the answer has. -/
theorem cueContrast (b c u v : Prop) :
    ((b ∧ (u ↔ c)) = (b ∧ (v ↔ c))) ↔ (b → (u ↔ v)) := by
  by_cases hb : b <;> by_cases hc : c <;> simp [hb,hc,eq_iff_iff]
  exact ⟨fun h => ⟨fun a => Classical.byContradiction (fun n => h.mpr n a),
    fun a => Classical.byContradiction (fun n => h.mp n a)⟩,fun h => not_congr h⟩

theorem restore : Restores revised 9 11 5 id := by
  intro g h k j u v alone
  have same (a) (ne : a ≠ 5) := alone a () (fun eq => ne (congrArg Prod.fst eq))
  change ((u 3 () True ∧ (u 5 () True ↔ u 10 () True)) =
    (v 3 () True ∧ (v 5 () True ↔ v 10 () True))) ↔
    ((u 3 () True ∧ (u 5 () True ↔ u 12 () True)) =
    (v 3 () True ∧ (v 5 () True ↔ v 12 () True)))
  rw [same 3 (by decide),same 10 (by decide),same 12 (by decide),cueContrast,cueContrast]

theorem test : CueTest ideas revised 9 11 5 id :=
  (criterion reflectionLaw (copiedHere (by decide)) (copiedHere (by decide))).mpr restore

theorem nowHit : Contact clock revised locus now 3 12 11 := by
  have here : clock.occurs now 11 := by simp [Clock.occurs,q,present,now]
  exact contacts (recurrence ground.cognition exercises tracking original
    replacement.2.1 here ⟨rfl,.inr rfl⟩ rfl (σ := exchange) rfl involution rfl repeated).2.2.1

theorem silent : Relative revised 31 (· ≠ 30) := by
  intro g r k u v _ agree
  apply revised.localAnswer
  intro z j used d
  have ne : z ≠ 30 := by
    rintro rfl
    have edge : link 30 31 := used
    simp [link,ConstituentBodyTests.partner] at edge
  rw [agree z ne]

abbrev observes := Perceived clock revised now

/-- Two actual contributors to one event, the same dates and
exercised inputs as before, even a causal link to the new event.
The mental cue test returns without an exchange, although the
old companion is dispensable in the new idea. -/
theorem obstruction :
    Contact clock revised locus nextState 3 5 9 ∧ Contact clock revised locus nextState 3 10 9 ∧
    observes nextState 29 ∧ observes now 31 ∧ frame.cause 9 11 ∧
    (∀ stock, Relative revised 29 stock → stock 25 ∧ stock 30) ∧
    CueTest ideas revised 9 11 5 id ∧ ¬ clock.occurs now 10 ∧ Relative revised 31 (· ≠ 30) ∧
    ¬ Gates revised 9 5 10 ∧ ¬ Joint revised 9 ∧ ¬ Matches revised 9 11 id := by
  have first := contacts CueDependenceTests.five
  have other := contacts original
  obtain ⟨_,old,_,_,_,_,_,_,_,_,need⟩ :=
    encounter ground book minimal reading live life typed eligible rfl feels allowed free first
  have later := (encounter ground book minimal reading live life typed eligible rfl
    feels allowed free nowHit).2.1
  have away := replacement.2.1
  have here := nowHit.2.2.1.1
  have absent : ¬ Gates revised 9 5 10 := by
    intro gate
    obtain ⟨_,_,_,_,hit⟩ := sensitivePair ((exactRoles (fun _ => rfl) restore).mp gate)
    exact away (requires live.dates live.positive hit now _ here)
  exact ⟨first,other,old,later,.inr (by decide),fun stock ok =>
    ⟨(need stock ok).2.1,(bothNeeded live.reflects other ok).2.1⟩,
    test,away,silent,absent,fun law => absent (atContact law first other),
    fun same => displaced live other away (z := 11) here (fun _ => rfl) same rfl⟩

/-- Agreement with the partner at 9 and at 11 is the same full
test after exchange. Even without exchange the cue test agrees. -/
theorem exchanged : Matches revised 9 11 exchange := by
  intro g h k u v
  rfl

theorem ambiguous :
    CueTest ideas revised 9 11 5 id ∧ CueTest ideas revised 9 11 5 exchange ∧
    id 3 = exchange 3 ∧ id 5 = exchange 5 ∧ id 10 ≠ exchange 10 ∧
    (∀ σ : Nat → Nat, (∀ a, σ (σ a) = a) → CueTest ideas revised 9 11 5 σ →
      ¬ Gates revised 11 (σ 5) (σ 10)) := by
  have iffTest (σ : Nat → Nat) : CueTest ideas revised 9 11 5 σ ↔ Restores revised 9 11 5 σ :=
    criterion reflectionLaw (copiedHere (by decide)) (copiedHere (by decide))
  refine ⟨test,(iffTest exchange).mpr (cueOnly exchanged 5),rfl,rfl,by decide,?_⟩
  intro σ swap matched gate
  have before := (exactRoles swap ((iffTest σ).mp matched)).mpr gate
  obtain ⟨_,_,_,_,_,_,_,_,_,none,_⟩ := obstruction
  exact none before

theorem missed :
    Contact clock revised locus nextState 3 10 9 ∧
    CueTest ideas revised 9 11 5 exchange ∧
    ¬ DetectedRole ideas revised 11 5 12 := by
  obtain ⟨_,matched,_,_,_,reject⟩ := ambiguous
  exact ⟨contacts original,matched,fun hit => reject exchange involution matched
    ((detected reflectionLaw (copiedHere (by decide))).mp hit)⟩

end Ethica.Proofs.II.CueComparison
