import Ethica.Proofs.HumanEssence
import Ethica.Proofs.Witness
import Ethica.Proofs.Independence

namespace Ethica.Proofs.II.HumanEssenceTests

open I HumanEssence

/-- Two substances: 0 occurs always, 1 never. The remaining
individuals are modes of 0 present only at the second state. -/
def sample : Frame Nat Nat Bool where
  inside x y := x = y ∨ (2 ≤ x ∧ y = 0)
  needs x y := x = y ∨ (2 ≤ x ∧ y = 0)
  cause y x := 2 ≤ x ∧ y = 0
  common _ _ := True
  holds w x := x = 0 ∨ (2 ≤ x ∧ w = true)
  has := Eq
  limitedBy _ _ := False

private theorem sub {s : Nat} (low : s ≤ 1) : Substance sample s := by
  refine ⟨Or.inl rfl,?_⟩
  rintro y (eq|⟨bad,_⟩) <;> omega

private theorem classified : I.A1 sample := by
  intro x
  by_cases low : x ≤ 1
  · exact Or.inl (sub low)
  · exact Or.inr ⟨0,sub (by decide),by omega,Or.inr ⟨by omega,rfl⟩,Or.inr ⟨by omega,rfl⟩⟩

private theorem cognition : I.A4 sample := fun _ _ cause => Or.inr cause

private def reason : Reasons sample where
  inner x := x = 0
  explain := by
    rintro w x (rfl|⟨large,_⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨0,⟨large,rfl⟩,by omega⟩
  absence := by
    rintro x ⟨w,no⟩ rfl
    exact no (Or.inl rfl)

private theorem present : sample.holds true 2 := Or.inr ⟨by decide,rfl⟩
private theorem absent : ¬ sample.holds false 2 := by simp [sample]

/-- II.10 works without I.15 or the actuality of every substance.
Each half of II.D2 alone admits a substantial candidate for the
very same individual. Both together exclude every such candidate. -/
theorem directions :
    I.A1 sample ∧ I.A4 sample ∧ Nonempty (Reasons sample) ∧
    sample.holds true 2 ∧ ¬ sample.holds false 2 ∧
    Substance sample 0 ∧ Substance sample 1 ∧
    (∀ w, sample.holds w 2 → sample.holds w 0) ∧
    (∀ w, sample.holds w 1 → sample.holds w 2) ∧
    (∀ x, Substance sample x → ¬ Constitutes sample x 2) ∧
    (∃ s, ModeOf sample 2 s) ∧ ¬ ∃ g, Root sample g := by
  have zero : Substance sample 0 := sub (by decide)
  have one : Substance sample 1 := sub (by decide)
  refine ⟨classified,cognition,⟨reason⟩,present,absent,zero,one,fun _ _ => Or.inl rfl,
    ?_,p10 cognition reason.substances ⟨true,present⟩ ⟨false,absent⟩,
    modeOf classified cognition reason.substances ⟨true,present⟩ ⟨false,absent⟩ (fun _ => Iff.rfl),?_⟩
  · simp [sample]
  · rintro ⟨g,root⟩
    exact Nat.zero_ne_one ((root.1.2 0 zero).trans (root.1.2 1 one).symm)

/-- Drop either occurrence or possible absence from II.A1.
Both constant histories are realized by substances here. -/
theorem constants :
    (∀ w, ¬ sample.holds w 1) ∧ Necessary sample 0 ∧
    (∃ x, Substance sample x ∧ Reciprocal sample x 1) ∧
    (∃ x, Substance sample x ∧ Reciprocal sample x 0) := by
  have zero : Substance sample 0 := sub (by decide)
  have one : Substance sample 1 := sub (by decide)
  exact ⟨by simp [sample],fun _ => Or.inl rfl,⟨1,one,(identityIff one).mpr rfl⟩,
    ⟨0,zero,(identityIff zero).mpr rfl⟩⟩

/-- Keep the history and its external cause while dropping A4.
The cause no longer enters the individual's conception. -/
def disconnected := { sample with needs := Eq }

theorem withoutA4 :
    I.A1 disconnected ∧ Nonempty (Reasons disconnected) ∧ ¬ I.A4 disconnected ∧
    disconnected.holds true 2 ∧ ¬ disconnected.holds false 2 ∧
    Substance disconnected 2 ∧ Reciprocal disconnected 2 2 := by
  have each (x) : Substance disconnected x := ⟨Or.inl rfl,fun _ eq => Eq.symm eq⟩
  exact ⟨fun x => Or.inl (each x),⟨⟨reason.inner,reason.explain,reason.absence⟩⟩,
    fun a4 => (by decide : 2 ≠ 0) (a4 0 2 ⟨by decide,rfl⟩),present,absent,
    each _,(identityIff (each _)).mpr rfl⟩

/-- The same individual varies even under A4 if the explanation
of existence is dropped. -/
theorem withoutReasons :
    let f := Models.changing
    I.A1 f ∧ I.A4 f ∧ ¬ Nonempty (SubstanceReasons f) ∧
    f.holds true () ∧ ¬ f.holds false () ∧ Substance f () ∧ Reciprocal f () () := by
  intro f
  have law := Models.withoutExplanation.1
  have single : Substance f () := Models.sub _ _ _
  have gap : ¬ f.holds false () := Bool.false_ne_true
  refine ⟨law.1,law.2.1,?_,rfl,gap,single,(identityIff single).mpr rfl⟩
  rintro ⟨r⟩
  exact gap ((I.p7 f law.2.1 r single ⟨true,rfl⟩).2 false)

/-- II.10 persists if we remove inherence. Without classification
the inference to a mode then fails. -/
def unplaced := { sample with inside := fun _ _ => False }

theorem withoutClassification :
    I.A4 unplaced ∧ Nonempty (Reasons unplaced) ∧
    (∀ x, Substance unplaced x → ¬ Constitutes unplaced x 2) ∧
    ¬ I.A1 unplaced ∧ ¬ ∃ s, ModeOf unplaced 2 s := by
  let r : Reasons unplaced := ⟨reason.inner,reason.explain,reason.absence⟩
  have no : ¬ ∃ s, ModeOf unplaced 2 s := fun ⟨_,mode⟩ => mode.2.2.1
  exact ⟨cognition,⟨r⟩,p10 (f := unplaced) cognition r.substances ⟨true,present⟩ ⟨false,absent⟩,
    fun all => (all 2).elim (fun sub => sub.1) no,no⟩

/-- Two human candidates can have a common attribute and even
the very same history while differing numerically. The existence
clause alone permits a single substantial candidate for both. -/
theorem sharedHistory :
    let f := Models.inhabited
    Discernible f ∧ AttributeUnity f ∧ FixedModes f ∧
    UnderAttribute f false 0 ∧ UnderAttribute f true 0 ∧
    Substance f true ∧ Constitutes f true false ∧ Constitutes f true true ∧
    ¬ Reciprocal f true false := by
  intro f
  obtain ⟨_,disc,unity,fixed,_,_,_,mode,_⟩ := Models.model
  exact ⟨disc,unity,fixed,⟨true,.via mode.2.2.2 (.self _),mode.1,rfl⟩,
    ⟨true,.self _,mode.1,rfl⟩,mode.1,fun _ => Iff.rfl,fun _ => Iff.rfl,
    fun form => (Ne.symm Bool.false_ne_true) ((identityIff mode.1).mp form)⟩

/-- The distinction between one and both matters. I.5 and reciprocal
conception allow a pair with one substance and one mode. -/
theorem mixedPair :
    let f := Witness.frame
    f.holds true 0 ∧ f.holds true 1 ∧
    (∃ a, UnderAttribute f 0 a ∧ UnderAttribute f 1 a) ∧
    Reciprocal f 0 0 ∧ Reciprocal f 1 1 ∧
    Substance f 0 ∧ ¬ Substance f 1 := by
  intro f
  have common : ∃ a, UnderAttribute f 0 a ∧ UnderAttribute f 1 a :=
    ⟨0,⟨0,.self _,Witness.sub,Or.inl rfl⟩,⟨0,.via (Or.inl rfl) (.self _),Witness.sub,Or.inl rfl⟩⟩
  have both (x) : Reciprocal f x x := ⟨fun _ => Iff.rfl,.self _,.self _⟩
  have h := Witness.ground
  exact ⟨Or.inr rfl,Or.inr rfl,common,both _,both _,Witness.sub,fun sx =>
    plurality h.distinction h.unity h.fixed Nat.zero_ne_one common (both _) (both _) ⟨Witness.sub,sx⟩⟩

/-- Two distinct coexisting modes, and a concrete expression of
the form of the first. Their divine bearer is needed by both. -/
theorem twoModes :
    let f := Witness.frame
    f.holds true 1 ∧ f.holds true 2 ∧
    ModeOf f 1 0 ∧ ModeOf f 2 0 ∧ Witness.production.express 1 0 ∧
    Involves f 1 0 ∧ (∀ w, f.holds w 1 → f.holds w 0) ∧ ¬ Constitutes f 0 1 := by
  intro f
  have actual (x) : f.holds true x := Or.inr rfl
  have gap : ¬ f.holds false 1 := by simp [f,Witness.frame]
  obtain ⟨g,r,all⟩ := modifications Witness.ground Witness.production ⟨true,actual 1⟩ ⟨false,gap⟩
  rw [Witness.only r.1.1.1] at all
  obtain ⟨one,_,_,via,needed,apart⟩ := all 1 (fun _ => Iff.rfl)
  exact ⟨actual _,actual _,one,⟨Witness.sub,by decide,Or.inr rfl,Or.inl rfl⟩,
    Or.inr rfl,via,needed,apart⟩

/-- Keep the two substances and the human modes from sample. Let substance 1
occur exactly when the human modes are absent. It violates I.7 without ever
matching the history of a human. -/
def opposite := { sample with
  holds := fun w x => sample.holds w x ∨ (x = 1 ∧ w = false) }

theorem restrictedOnly :
    I.A1 opposite ∧ I.A4 opposite ∧ ¬ Nonempty (SubstanceReasons opposite) ∧
    (∀ h, 2 ≤ h → opposite.holds true h ∧ ¬ opposite.holds false h ∧
      ∀ x, Substance opposite x → ¬ Constitutes opposite x h) := by
  have one : Substance opposite 1 := sub (by decide)
  refine ⟨classified,cognition,?_,?_⟩
  · rintro ⟨r⟩
    have always := (I.p7 opposite cognition r one ⟨false,.inr ⟨rfl,rfl⟩⟩).2
    have impossible := always true
    simp [opposite,sample] at impossible
  intro h human
  have here : opposite.holds true h := .inl (.inr ⟨human,rfl⟩)
  have away : ¬ opposite.holds false h := by simp [opposite,sample]; omega
  refine ⟨here,away,?_⟩
  intro x sx form
  have live := (form true).mpr here
  rcases live with (zero | ⟨large,_⟩) | ⟨_,bad⟩
  · exact away ((form false).mp (.inl (.inl zero)))
  · have eq := sx.2 0 (.inr ⟨large,rfl⟩)
    omega
  · exact Bool.false_ne_true bad.symm

end Ethica.Proofs.II.HumanEssenceTests
