import Ethica.Proofs.Eternity
import Ethica.Proofs.StrivingTests

namespace Ethica.Proofs.V

open I.Witness III.StrivingTests

def channel (x : Nat) := if x % 3 = 1 then x / 3 + 1 else 0

def presentation : II.Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := 3*x+3
  object y := y/3-1
  faithful x := by omega
  aspect := channel
  thinking x := by unfold channel; split <;> omega

/-- Test a rival assignment of essence on the very same realized
order. In this model every distinct candidate fails the exercise test. -/
theorem checkedPrescription (x y : Nat) :
    (∀ c, III.Exercise play (presentation.object (presentation.idea x)) c
      (play.response y c)) ↔ y = x := by
  obtain ⟨_,_,all⟩ := p22 play ground laws.real presentation
  rw [(all x).2.2.2.2.2 (play.response y)]
  exact ⟨identified x y,fun eq => congrArg play.response eq⟩

/-- Keep the event of each thing and all causal edges as in Witness.
The rule for the thought channel now gives the same act to the
ideas of bodies 1 and 4. Their own acts remain distinct. -/
def sharedAct : I.Order frame Bool Nat := { order with
  law := fun _ x => if channel x = 0 then 0 else x+1
  acts := fun _ x a => a = if channel x = 0 then 0 else x+1
  rule := fun _ _ _ => ⟨fun eq => ⟨trivial,eq⟩,And.right⟩
  event := fun x _ => x+1 }

def paired : II.Ideas frame := { presentation with
  aspect := fun x => if channel x = 0 then 0 else 1
  thinking := fun x => ite_eq_left (presentation.thinking x) }

theorem sameIdeaAct :
    I.Ground frame ∧ I.Realizes production sharedAct ∧
    (∀ w x a, sharedAct.acts w x a → frame.cause x (sharedAct.event x a)) ∧
    paired.aspect 1 = paired.extension ∧
    paired.aspect 4 = paired.extension ∧
    (∀ w, sharedAct.acts w (paired.idea 1) 0 ∧
      sharedAct.acts w (paired.idea 4) 0 ∧
      sharedAct.acts w (paired.object (paired.idea 1)) 2 ∧
      sharedAct.acts w (paired.object (paired.idea 4)) 5) ∧
    ¬ ∃ read : Nat → Nat, ∀ w x a, sharedAct.acts w (paired.idea x) a →
      sharedAct.acts w x (read a) := by
  have real : I.Realizes production sharedAct := fun _ _ _ => trivial
  obtain ⟨g,r,_⟩ := ideaPrescription ground real paired
  refine ⟨ground,real,fun w x _ _ => consistent.2.2.2.2.1 w x (x+1) rfl,
    rfl,rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun read => ?_⟩
  have impossible := (decoderIff ground real paired r).mp read 1 4 rfl
  exact absurd (show (2 : Nat) = 5 from impossible) (by decide)

def observer : II.Mind presentation where
  subject := 1
  body := 1
  now := true
  event x e := e = x+1
  sees y := y = 9
  act y := y = 6 ∨ y = 8
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨8, Or.inr rfl⟩
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  a3 := by
    rintro y (rfl | rfl) ne
    · exact (ne rfl).elim
    · exact ⟨1, Or.inl rfl, by change 6 < 8; decide⟩
  focus := by
    intro z member
    change 3*z + 3 = 6 ∨ 3*z + 3 = 8 at member
    omega
  transient := ⟨false, by change ¬ (1 = 0 ∨ false = true); decide⟩
  localize e eq _ := by change e = 2 at eq; subst e; rfl
  occurrence _ _ _ := Or.inr rfl
  discriminate x other := ⟨x+1, rfl, fun same => other (by
    change 3*(x+1) + 3 = 9 at same
    omega)⟩
  extended := rfl

/-- Here each positive mode has finite duration. Having a standing
law in the causal order carries no implication of perpetual presence. -/
def spanOf (duration : Nat) : I.Scope frame Nat where
  present x _ t := x = 0 ∨ t < duration
  direct _ x := x = 0
  via y x := x ≠ 0 ∧ y = x+1

theorem spanCalendar (duration : Nat) : I.DatedLaws (spanOf duration) where
  absolute _ _ _ _ zero _ _ _ _ := Or.inl zero
  transmits y x via _ _ h := Or.inr (h.resolve_left (by
    have eq : y = x+1 := via.2
    omega))

def datesOf {i : II.Ideas frame} (duration : Nat)
    (positive : ∀ x, i.idea x ≠ 0) : II.Dating i (spanOf duration) where
  dated y w t := (spanOf duration).present (i.object y) w t
  sound _ _ _ := id
  complete x w t := by rw [i.faithful]; exact id
  realized x finite w t := by
    have ne : x ≠ 0 := fun eq => finite.1 (eq.symm ▸ sub)
    rw [i.faithful]
    simp only [spanOf,or_iff_right ne,or_iff_right (positive x)]

/-- Each positive effect uses its immediate predecessor. Zero
alone has an empty rule. No rule mentions a lifetime. -/
def succession : I.CausalAccount frame where
  rule e req := req = fun z => e = z+1
  exerts w z e := e = z+1 ∧ w = true
  produces := by
    rintro _ _ rfl z rfl
    exact .inr ⟨Nat.succ_ne_zero _,.inr (.inl rfl)⟩
  external := by
    rintro _ _ rfl z rfl
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  present _ _ _ hit := .inr hit.2
  covers := by
    intro w e live
    refine ⟨_,rfl,?_⟩
    rintro z rfl
    exact ⟨rfl,live.resolve_left (Nat.succ_ne_zero _)⟩
  sufficient := by
    rintro (_|e) _ rfl w acts
    · exact .inl rfl
    · exact .inr (acts e rfl).2

def account {i : II.Ideas frame} (m : II.Mind i) (positive : ∀ x, i.idea x ≠ 0)
    (duration : Nat) (long : 0 < duration) : Biography m where
  scope := spanOf duration
  dating := datesOf duration positive
  causes := succession
  calendar t := decide (t < duration)
  mode e := e = m.body+1
  content n _ x := x = 2 ∨ (n = 0 ∧ x = 1)
  possible _ _ := ⟨_,rfl⟩
  requires := by rintro _ rfl _ rfl; rfl
  during t := by simp [frame,spanOf]
  align := by
    intro e _ n
    simp [frame,spanOf]
  anchor := by
    have ne : m.body ≠ 0 := fun eq => (II.bodyReport m ground).2.2.2 (eq.symm ▸ sub)
    have live : m.now = true := (II.bodyReport m ground).2.2.1.resolve_left ne
    exact ⟨0,(decide_eq_true long).trans live.symm⟩
  ends := by
    have ne : m.body ≠ 0 := fun eq => (II.bodyReport m ground).2.2.2 (eq.symm ▸ sub)
    exact ⟨duration,fun live => Nat.lt_irrefl _ (of_decide_eq_true (live.resolve_left ne))⟩

def storyOf (duration : Nat) (long : 0 < duration) :=
  account observer (fun _ => Nat.succ_ne_zero _) duration long

theorem bodyDates (duration n : Nat) (long : 0 < duration) :
    (storyOf duration long).embodied n ↔ n < duration := by
  simp [Biography.embodied,storyOf,account,frame,observer]

/-- Only the cue 2 is presented after date zero. Whether the
presentation occurs at all is decided by the idea of event 2. -/
theorem reading (duration n x : Nat) (long : 0 < duration) :
    (storyOf duration long).image n x ↔ n < duration ∧ (x = 2 ∨ (n = 0 ∧ x = 1)) := by
  constructor
  · rintro ⟨e,⟨_,here⟩,yes⟩
    exact ⟨of_decide_eq_true (here.resolve_left (Nat.succ_ne_zero _)),yes⟩
  · rintro ⟨before,yes⟩
    exact ⟨2,⟨rfl,.inr (decide_eq_true before)⟩,yes⟩

theorem recognized (duration n : Nat) (long : 0 < duration) (live : n < duration) (past : 0 < n) :
    (storyOf duration long).remembers n 1 ∧ ¬ (storyOf duration long).image n 1 := by
  have first := (reading duration 0 2 long).mpr ⟨long,.inl rfl⟩
  have other := (reading duration 0 1 long).mpr ⟨long,.inr ⟨rfl,rfl⟩⟩
  have present := (reading duration n 2 long).mpr ⟨live,.inl rfl⟩
  refine ⟨Register.fromHistory (II.memoryReport past ⟨first,other⟩ (.contact present)),?_⟩
  exact fun hit => (Nat.ne_of_gt past) (((reading duration n 1 long).mp hit).2.resolve_left (by decide)).1

/-- Keep the same person, causal rules, lifetime, and all current
presentations. Deleting just the companion at the first encounter
removes its recollection at every later living date. -/
theorem sameCue (duration n : Nat) (long : 0 < duration)
    (live : n < duration) (past : 0 < n) :
    let original := storyOf duration long
    let single := { original with content := fun _ _ x => x = 2 }
    original.embodied n ∧ original.image n 2 ∧
    (∀ x, original.image n x ↔ single.image n x) ∧
    original.remembers n 1 ∧ ¬ single.remembers n 1 := by
  intro original single
  refine ⟨(bodyDates _ _ _).mpr live,(reading _ _ _ _).mpr ⟨live,.inl rfl⟩,
    fun x => ?_,(recognized _ _ _ live past).1,?_⟩
  · constructor
    · rintro ⟨e,here,yes | ⟨zero,_⟩⟩
      · exact ⟨e,here,yes⟩
      · exact (Nat.ne_of_gt past zero).elim
    · rintro ⟨e,here,yes⟩
      exact ⟨e,here,.inl yes⟩
  · rintro ⟨_,_,stored⟩
    obtain ⟨_,_,_,_,_,bad⟩ := III.storedBefore stored
    exact (by decide : (1 : Nat) ≠ 2) bad

theorem finiteMemory (duration : Nat) (long : 1 < duration) :
    let story := storyOf duration (by omega)
    I.Ground frame ∧ I.Realizes production order ∧
    (∃ e, observer.event observer.body e ∧ observer.sees (presentation.idea e)) ∧
    story.remembers 1 1 ∧ ¬ story.image 1 1 ∧
    Timeless order observer.mind ∧
    ∀ t, duration ≤ t → ¬ story.embodied t ∧ ∀ x, ¬ story.remembers t x := by
  intro story
  have no (t : Nat) (late : duration ≤ t) : ¬ story.embodied t :=
    mt (bodyDates duration t (by omega)).mp (Nat.not_lt_of_ge late)
  obtain ⟨⟨_,_,_,fixed,_⟩,_,_,endTime⟩ := p23 play laws observer story
  have recalled := recognized duration 1 (by omega) long (by decide)
  exact ⟨ground,consistent.2.1,⟨2,rfl,rfl⟩,recalled.1,recalled.2,
    fixed, fun t late => ⟨no t late, (endTime t (no t late)).2.2.2⟩⟩

theorem noPerpetuity (duration : Nat) (long : 1 < duration) :
    let story := storyOf duration (by omega)
    Timeless order observer.mind ∧
    story.scope.present observer.mind observer.now 1 ∧
    ¬ I.Unbounded story.scope observer.mind ∧
    ¬ story.dating.dated observer.mind observer.now duration ∧
    constituent play observer 1 ∧ ¬ constituent play observer 2 := by
  intro story
  obtain ⟨⟨_,_,_,fixed,_⟩,part,sync,stop⟩ := p23 play laws observer story
  obtain ⟨absent,gone,remains,_⟩ := stop duration
    (mt (bodyDates duration duration (by omega)).mp (Nat.lt_irrefl _))
  exact ⟨fixed,(sync 1).mp ((bodyDates duration 1 (by omega)).mpr long),
    fun always => gone (always _ _),absent,remains,
    fun other => (by decide : 2 ≠ 1) (congrArg Prod.fst (congrFun ((part _).mp other) none))⟩

theorem doubleLabel :
    constituent tagged observer (1,true) ∧ constituent tagged observer (1,false) ∧
    (1,true) ≠ tagged.essence observer.body := by
  have first := (II.firstIdea observer.toActivity observer.a3 observer.focus observer.mind).mpr rfl
  have both := indistinguishable.2.2 1
  exact ⟨⟨_,first,both.2.1⟩,⟨_,first,both.1⟩,both.2.2⟩

end Ethica.Proofs.V
