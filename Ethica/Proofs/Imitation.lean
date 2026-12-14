import Ethica.Proofs.Conatus

namespace Ethica.Proofs.III

open PartIII Affect

/-- Code each available bodily modification by a distinct one
available to the other body. This concerns possible events only. -/
def EmbedsEvents {X Y : Type} (p : X → Prop) (q : Y → Prop) :=
  ∃ code : X → Y, (∀ x, p x → q (code x)) ∧
    ∀ x y, p x → p y → code x = code y → x = y

theorem compareEvents {X Y : Type} {p : X → Prop} {q : Y → Prop} {n m : Nat}
    (hp : Capacity p n) (hq : Capacity q m) (copy : EmbedsEvents p q) : n ≤ m := by
  obtain ⟨test,has,distinct⟩ := hp.1
  obtain ⟨code,send,inj⟩ := copy
  exact hq.2 n ⟨fun j => code (test j),fun j => send _ (has j),
    fun {i j} eq => distinct (inj _ _ (has i) (has j) eq)⟩

/-- A response to a pattern of cues, including the empty pattern.
The two scales of III.11 may differ between subjects. -/
structure Disposition (F : Type) where
  State : Type
  a : Measures State
  state : (F → Prop) → State
  fixed : ∀ x y, (a.observer x).body = (a.observer y).body

namespace Disposition

variable {F : Type} (d e : Disposition F)

def available (input : F → Prop) :=
  let m := d.a.observer (d.state input)
  m.event m.body

def similar := ∀ input,
  EmbedsEvents (d.available input) (e.available input) ∧
  EmbedsEvents (e.available input) (d.available input)

def number (input : F → Prop) := d.a.events (d.state input)

theorem sameNumber (alike : d.similar e) (input : F → Prop) :
    d.number input = e.number input := by
  have left := d.a.countBody (d.state input)
  have right := e.a.countBody (e.state input)
  exact Nat.le_antisymm (compareEvents left right (alike input).1)
    (compareEvents right left (alike input).2)

def change (input : F → Prop) : Affect :=
  let old := d.a.mind (d.state (fun _ => False))
  let now := d.a.mind (d.state input)
  ⟨now - old,old - now⟩

theorem direction (input : F → Prop) :
    (seeks (d.change input) ↔ d.number (fun _ => False) < d.number input) ∧
    (avoids (d.change input) ↔ d.number input < d.number (fun _ => False)) ∧
    (0 < (d.change input).joy ↔ seeks (d.change input)) ∧
    (0 < (d.change input).pain ↔ avoids (d.change input)) := by
  have comparison := parallelScales d.a (d.state (fun _ => False)) (d.state input)
  have up := (scaleComparison d.a.bodyScale _ _).symm.trans comparison.1
  have down := (scaleComparison d.a.bodyScale _ _).symm.trans comparison.2.1
  unfold number
  rw [up,down]
  simp only [change,seeks,avoids]
  omega

end Disposition

/-- The other person's represented disposition is distinguished
from the viewer's own. No access to the other's actual mind is assumed.
A mark tests conceptual content of the represented body. -/
structure Display where
  Cue : Type
  own : Disposition Cue
  depicted : Disposition Cue
  viewer : II.Mind own.a.ideas
  sameBody : ∀ s, (own.a.observer s).body = viewer.body
  other : own.a.Entity
  external : other ≠ viewer.body
  event : own.a.Entity
  occurs : viewer.event viewer.body event
  affects : own.a.Entity → own.a.Entity → own.a.Entity → Prop
  physical : II.PhysicalAxiom own.a.frame affects
  contact : affects viewer.body other event
  record : Nat → own.a.Entity → Prop
  excluded : Nat → own.a.Entity → Prop
  time : Nat
  entry : record time event
  clear : ¬ excluded time other
  mark : Cue → own.a.Entity ⊕ own.a.Attribute
  /-- A prior attitude may inhibit the bodily response to a mark. -/
  inhibited : Cue → Prop

namespace Display

variable (d : Display)

def shown (c : d.Cue) := I.Content d.own.a.frame d.other (d.mark c)

def received (c : d.Cue) :=
  II.Appears d.viewer d.record d.excluded d.time d.other ∧
  I.Content d.own.a.frame d.event (d.mark c) ∧ ¬ d.inhibited c

def observed := d.depicted.change d.shown
def response := d.own.change d.received

/-- II.16 gives inclusion. The event may also involve features
of the perceiver. A test confined to the external cues needs this
converse only at the selected marks. -/
def specific := ∀ c, I.Content d.own.a.frame d.event (d.mark c) → d.shown c

def neutral := ∀ c, ¬ d.inhibited c

theorem presentation :
    II.Appears d.viewer d.record d.excluded d.time d.other ∧
    (∀ c, d.shown c → I.Content d.own.a.frame d.event (d.mark c)) := by
  have joint := d.physical _ _ _ d.contact
  have present := II.appearanceReport d.viewer d.own.a.ground d.entry d.occurs
    ⟨joint _ (.inl rfl),joint _ (.inr rfl)⟩ 0
    (by intro j le; have := Nat.eq_zero_of_le_zero le; subst j; exact d.clear)
  have included := II.p16 d.own.a.ground.cognition d.physical d.contact
  exact ⟨present.1 0 (Nat.le_refl _),fun c => included.2.1.2 (d.mark c)⟩

theorem intact (accurate : d.specific) :
    d.received = d.shown ↔ ∀ c, d.shown c → ¬ d.inhibited c := by
  obtain ⟨present,includeMark⟩ := d.presentation
  constructor
  · intro eq c yes
    have hit : d.received c := eq.symm ▸ yes
    exact hit.2.2
  · intro openMarks
    funext c
    exact propext ⟨fun h => accurate c h.2.1,
      fun h => ⟨present,includeMark c h,openMarks c h⟩⟩

end Display

/-- III.27 for transitions in power. The embodied image and a
counterpart for each available movement suffice for the direction
of the change. Neither equal intensities nor addition is assumed. -/
theorem imitationDisplay (d : Display) (alike : d.own.similar d.depicted)
    (accurate : d.specific) (free : ∀ c, d.shown c → ¬ d.inhibited c) :
    (seeks d.response ↔ seeks d.observed) ∧ (avoids d.response ↔ avoids d.observed) ∧
    (0 < d.response.joy ↔ 0 < d.observed.joy) ∧
    (0 < d.response.pain ↔ 0 < d.observed.pain) := by
  have copy := (d.intact accurate).mpr free
  unfold Display.response Display.observed
  rw [copy]
  obtain ⟨up,down,joy,pain⟩ := d.own.direction d.shown
  obtain ⟨up',down',joy',pain'⟩ := d.depicted.direction d.shown
  rw [d.own.sameNumber _ alike,d.own.sameNumber _ alike] at up down
  exact ⟨up.trans up'.symm,down.trans down'.symm,
    joy.trans ((up.trans up'.symm).trans joy'.symm),
    pain.trans ((down.trans down'.symm).trans pain'.symm)⟩

/-- Neutrality is sufficient. A prior attitude may block other
marks as long as it leaves the displayed ones intact. -/
theorem neutralImitation (d : Display) (alike : d.own.similar d.depicted)
    (accurate : d.specific) (neutral : d.neutral) :
    (seeks d.response ↔ seeks d.observed) ∧ (avoids d.response ↔ avoids d.observed) :=
  let same := imitationDisplay d alike accurate (fun c _ => neutral c)
  ⟨same.1,same.2.1⟩

/-- Package the hypotheses needed when a later demonstration
invokes imitation, including for a person already loved or hated. -/
structure Rehearsal extends Display where
  alike : own.similar depicted
  accurate : toDisplay.specific
  openMarks : ∀ c, toDisplay.shown c → ¬ inhibited c

end Ethica.Proofs.III
