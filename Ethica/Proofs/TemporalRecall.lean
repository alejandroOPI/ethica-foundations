import Ethica.Proofs.AssociatedImages

namespace Ethica.Proofs.II.TemporalRecall

open I Imagery BodilyDispositions Coactivation

/-- II.44 scholium. The place in the pictured day is distinct
from the date of the impression and the date of its replay. -/
inductive Phase where
  | morning | noon | evening
  deriving DecidableEq

open Phase

def nextPhase : Phase → Phase
  | morning => noon
  | noon => evening
  | evening => morning

def rank : Phase → Nat
  | morning => 0
  | noon => 1
  | evening => 2

def tense (anchor slot : Phase) := compare (rank slot) (rank anchor)

variable {X A W K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  {d : Trials o Nat} {r : CausalAccount f} {body x : X}
  {marks : X → X → K → Prop} {excludes : X → X → Prop} {t now : Nat}
  {a : Archive X K} {sun : Phase → X} {anchor slot : Phase}

/-- A solar cue has left all its marks in the current disposition. -/
def lit (d : Trials o Nat) (body : X) (a : Archive X K)
    (marks : X → X → K → Prop) (now : Nat) (cue : X) :=
  ∀ k, a.code cue k → carries d body (marks cue) now k

/-- A separate hypothesis on imagining the motion of the sun.
II.18 by itself only connects things met simultaneously. -/
structure Day (d : Trials o Nat) (body : X) (a : Archive X K)
    (marks : X → X → K → Prop) (now : Nat) (sun : Phase → X) (anchor : Phase) : Prop where
  light : lit d body a marks now (sun anchor)
  cycle : ∀ p, lit d body a marks now (sun p) → lit d body a marks now (sun (nextPhase p))

theorem Day.all (day : Day d body a marks now sun anchor) (p : Phase) :
    lit d body a marks now (sun p) := by
  have one := day.light
  have two := day.cycle _ one
  have three := day.cycle _ two
  cases anchor <;> cases p <;> first | exact one | exact two | exact three

/-- A retained association between the solar cue and one person.
There need not be a unique episode matching the same cue. -/
structure Visit (d : Trials o Nat) (r : CausalAccount f) (body : X) (a : Archive X K)
    (marks : X → X → K → Prop) (now : Nat) (sun : Phase → X)
    (t : Nat) (slot : Phase) (x : X) : Prop where
  past : t < now
  light : a.met t (sun slot)
  visitor : a.met t x
  input : recorded d r body a marks t
  intact : ∀ k, a.pattern t k → a.intact t now k

/-- The child now pictures the visitor together with this part of
the day. Neither the visitor's current nor future presence is asserted. -/
def scene (d : Trials o Nat) (body : X) (marks : X → X → K → Prop)
    (excludes : X → X → Prop) (now : Nat) (sun : Phase → X)
    (t : Nat) (slot : Phase) (x : X) :=
  (∃ e, presents d body (marks (sun slot)) excludes t e now (sun slot)) ∧
  (∃ z, presents d body (marks x) excludes t z now x)

theorem sceneIff (h : Ground f) (reg : d.Registered r body)
    (day : Day d body a marks now sun anchor)
    (visit : Visit d r body a marks now sun t slot x)
    (link : coupled d body a marks now (sun slot))
    (openSky : ¬ veto d body excludes now (sun slot)) :
    scene d body marks excludes now sun t slot x ↔ ¬ veto d body excludes now x := by
  constructor
  · rintro ⟨_,z,seen⟩ stop
    exact defeated d h reg stop seen
  intro clear
  obtain ⟨e,hit,code⟩ := visit.input _ visit.light
  obtain ⟨k,key⟩ := a.nonempty (sun slot)
  have trigger := (p17 d h reg hit (.inr rfl)
    ⟨k,(code k).mpr key⟩ (Nat.le_of_lt visit.past) openSky).mpr
    (fun j hj => day.all slot j ((code j).mp hj))
  obtain ⟨z,_,seen⟩ := p18 d h reg a visit.past visit.light visit.input code
    (fun _ pat => (visit.intact _ pat).1) (fun _ pat => (visit.intact _ pat).2)
    link trigger x visit.visitor clear
  exact ⟨⟨e,trigger⟩,z,seen⟩

/-- With parallel recall the absence of a joint encounter does no
work. At least one defeating cause is necessary and sufficient for
the two intact associations not to be pictured together. -/
theorem notTogetherIff {s : Nat} {y : X} (h : Ground f) (reg : d.Registered r body)
    (day : Day d body a marks now sun anchor)
    (left : Visit d r body a marks now sun t slot x)
    (right : Visit d r body a marks now sun s slot y)
    (link : coupled d body a marks now (sun slot))
    (openSky : ¬ veto d body excludes now (sun slot)) :
    (¬ (scene d body marks excludes now sun t slot x ∧
      scene d body marks excludes now sun s slot y)) ↔
      veto d body excludes now x ∨ veto d body excludes now y := by
  rw [sceneIff h reg day left link openSky,sceneIff h reg day right link openSky]
  exact ⟨fun no => Classical.byContradiction fun neither =>
    no ⟨fun l => neither (.inl l),fun r => neither (.inr r)⟩,
    fun either both => either.elim both.1 both.2⟩

/-- An alternative to vetoes is reading just one responding trace.
In the distinct-mark archive this selects exactly the companions
from that occasion. It gives no rule for alternating the choice. -/
theorem selectedIff (met : Nat → X → Prop) {cue : X}
    (responds : (imprint met 2).responds now cue t) :
    (∀ k, (imprint met 2).code x k → (imprint met 2).retained t k now) ↔ met t x := by
  constructor
  · intro all
    obtain ⟨_,⟨z,thenMet,eq⟩,_⟩ := ((imprint met 2).retainedIff t x now).mp (all x rfl)
    exact (show z = x from eq) ▸ thenMet
  · intro thenMet k mark
    exact ((imprint met 2).retainedIff t k now).mpr
      ⟨(imprint met 2).respondsEarlier responds,⟨x,thenMet,mark⟩,Nat.le_refl _,
        fun _ _ _ => id⟩

end Ethica.Proofs.II.TemporalRecall
