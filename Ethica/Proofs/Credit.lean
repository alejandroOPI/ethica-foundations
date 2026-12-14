import Ethica.Proofs.Attribution
import Ethica.Proofs.Endeavour
import Ethica.Proofs.Reciprocity

namespace Ethica.Proofs.III

open PartIII Affect

variable {X : Type}

/-- The source of a feeling is assigned only when the available
explanations pick it out uniquely. -/
def soleSource (suspects : X → Prop) (x : X) :=
  suspects x ∧ ∀ y, suspects y → y = x

noncomputable def directed (suspects : X → Prop) (x : X) (a : Affect) : Affect := by
  classical
  exact if soleSource suspects x then a else ⟨0,0⟩

theorem directedIff (suspects : X → Prop) (x : X) (a : Affect) :
    avoids (directed suspects x a) ↔ soleSource suspects x ∧ avoids a := by
  classical
  by_cases source : soleSource suspects x
  · simp [directed, source]
  · simp [directed, source, avoids]

/-- The imagined cause of the other person's feeling and the
cause I imagine for my own response are different judgments.
A thought of each named cause can accompany this one transition. -/
def withCauses (a : Affect) (names : X → Prop) : V.Context Unit X X where
  joy _ := 0 < a.joy
  sadness _ := 0 < a.pain
  withIdea _ := names
  presents := Eq

theorem withCausesIff (a : Affect) (names : X → Prop) (x : X) (love : Bool) :
    (withCauses a names).attachment x love () ↔
      (if love then 0 < a.joy else 0 < a.pain) ∧ names x := by
  cases love <;> simp [V.Context.attachment,V.Context.hate,V.Context.love,
    V.Context.cause,withCauses]

/-- The common route of III.40 and III.41. The imitated transition
is independent of who gets credit for it. Under innocence the only
remaining obstruction is a list of causes omitting the other person. -/
theorem reciprocal (d : Rehearsal) (self other : X) (love : Bool)
    (ascribed : X → Prop)
    (towardMe : (withCauses d.observed ascribed).attachment self love ())
    (suspects : X → Prop) (cause : ∃ x, suspects x) (innocent : ¬ suspects self) :
    let reply := withCauses d.response suspects
    (if love then 0 < d.response.joy else 0 < d.response.pain) ∧
    (∀ x, reply.attachment x love () ↔ suspects x) ∧
    (¬ reply.attachment other love () →
      ∃ third, third ≠ self ∧ third ≠ other ∧ reply.attachment third love ()) ∧
    ((∀ x, suspects x → x = self ∨ x = other) →
      soleSource suspects other ∧ reply.attachment other love ()) := by
  intro reply
  have felt := ((withCausesIff _ _ _ _).mp towardMe).1
  have copy := imitationDisplay d.toDisplay d.alike d.accurate d.openMarks
  have echoed : if love then 0 < d.response.joy else 0 < d.response.pain := by
    cases love
    · exact copy.2.2.2.mpr felt
    · exact copy.2.2.1.mpr felt
  have all (x) : reply.attachment x love () ↔ suspects x :=
    (withCausesIff _ _ _ _).trans (and_iff_right echoed)
  obtain ⟨x,yes⟩ := cause
  have diff (y) (h : suspects y) : y ≠ self := fun eq => innocent (eq ▸ h)
  refine ⟨echoed,all,fun absent => ⟨x,diff x yes,fun eq => absent (eq ▸ (all x).mpr yes),
    (all x).mpr yes⟩,?_⟩
  intro either
  have unique (y) (h : suspects y) := (either y h).resolve_left (diff y h)
  have named : suspects other := unique x yes ▸ yes
  exact ⟨⟨named,unique⟩,(all other).mpr named⟩

/-- In each explanation the subject entertains, distinguish the
cause credited for the subject's *own* response from whether the
subject did something to occasion the *other's* attitude. -/
structure Account (X : Type) where
  Case : Type
  compatible : Case → Prop
  possible : ∃ w, compatible w
  source : Case → X
  gaveReason : Case → Prop

namespace Account

variable (r : Account X) (self other : X)

def names (x : X) := ∃ w, r.compatible w ∧ r.source w = x
def unearned := ∀ w, r.compatible w → ¬ r.gaveReason w
def traced := ∀ w, r.compatible w → r.source w = self → r.gaveReason w
def between := ∀ w, r.compatible w → r.source w = self ∨ r.source w = other

theorem named : ∃ x, r.names x :=
  let ⟨w,ok⟩ := r.possible
  ⟨_,w,ok,rfl⟩

theorem excludesSelf (noDeed : r.unearned) : ¬ r.names self ↔ r.traced self := by
  constructor
  · intro no w ok eq
    exact (no ⟨w,ok,eq⟩).elim
  · rintro link ⟨w,ok,eq⟩
    exact noDeed w ok (link w ok eq)

theorem candidates (two : r.between self other) :
    ∀ x, r.names x → x = self ∨ x = other := by
  rintro x ⟨w,ok,rfl⟩
  exact two w ok

end Account

theorem accountHatred (d : Rehearsal) (self other : X) (ascribed : X → Prop)
    (hated : (withCauses d.observed ascribed).hate self ())
    (r : Account X) (noDeed : r.unearned) (link : r.traced self) (two : r.between self other) :
    (withCauses d.response r.names).hate other () ∧
    avoids (directed r.names other d.response) := by
  obtain ⟨pain,_,_,only⟩ := reciprocal d self other false ascribed hated r.names r.named
    ((r.excludesSelf self noDeed).mpr link)
  obtain ⟨unique,returned⟩ := only (r.candidates self other two)
  exact ⟨returned,(directedIff _ _ _).mpr
    ⟨unique,(d.own.direction d.received).2.2.2.mp pain⟩⟩

theorem accountLove (d : Rehearsal) (self other : X) (ascribed : X → Prop)
    (loved : (withCauses d.observed ascribed).love self ())
    (r : Account X) (noDeed : r.unearned) (link : r.traced self) (two : r.between self other) :
    (withCauses d.response r.names).love other () ∧
    seeks (directed r.names other d.response) := by
  obtain ⟨joy,_,_,only⟩ := reciprocal d self other true ascribed loved r.names r.named
    ((r.excludesSelf self noDeed).mpr link)
  obtain ⟨unique,returned⟩ := only (r.candidates self other two)
  rw [directed,ite_eq_left unique]
  exact ⟨returned,(d.own.direction d.received).2.2.1.mp joy⟩

end Ethica.Proofs.III
