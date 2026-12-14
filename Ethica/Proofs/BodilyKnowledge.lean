import Ethica.Proofs.Regeneration
import Ethica.Proofs.CompositeMind
import Ethica.Proofs.Possibilities
import Ethica.Proofs.Images

namespace Ethica.Proofs.II

open I PartII BodilyDispositions Regeneration Imagery

variable {X A W K V B : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {body e : X} {n : Nat}
  {outside : X → Prop}

namespace BodilyKnowledge

/-- Knowledge at the constitutive idea's full information. Alternatives
are worlds, including those where this individual is absent. Restricting
them to trials of this observer would trivialize the existence claim. -/
def knowsBody (body : X) (n : Nat) :=
  Knows (fun s t => o.view (i.idea o.subject) s = o.view (i.idea o.subject) t)
    (fun s => f.holds s body) (d.date n)

/-- A synchronous reading of the presentation of one's own body.
The mark is the very affection perceived now. No opposing mark
is posited in this immediate case. -/
def through (body : X) (n : Nat) :=
  ∃ e, d.event n body e ∧ (d.during n).sees (i.idea e) ∧
    presents d body Eq (fun _ _ => False) n e n body

/-- The information at the first idea supervenes on an unaided
report and physical signals. The signals need not be readable
individually. They involve an exercised contribution of the body
in every world and arise in joint affections at the selected date. -/
structure Access (r : CausalAccount f) (body : X) (base : W → B) (n : Nat) where
  signal : W → X → Prop
  physical : ∀ v z, signal v z → IdeaEvents.input r v body z
  joint : ∀ z, signal (d.date n) z → ∃ y, contact d.event r d.date n body y z
  localView : ∀ v, base (d.date n) = base v →
    (∀ z, signal (d.date n) z ↔ signal v z) →
    o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v

/-- The registration of a single current event suffices. The
body's own contribution persists even when another rule could
have produced the same effect. No calendar of trials is needed. -/
theorem current {event : X → X → Prop} (reg : Registration o r event)
    (member : o.object body) (hit : event body e) :
    Knows (fun s t => o.view (i.idea o.subject) s = o.view (i.idea o.subject) t)
      (fun v => f.holds v body) o.now := by
  intro v same
  obtain ⟨_,_,need,active⟩ := reg.active body e member hit
  exact r.present _ _ _ (reg.stable body e member hit body (active body need) v same)

theorem byEvent (reg : d.Registered r body) (member : o.object body)
    (hit : d.event n body e) : knowsBody d body n :=
  current (o := d.during n) (reg.laws n) member hit

/-- If full information settles existence and the base does not,
some *current* contact must account for the difference. In a world
without the body all physical signals are silent. -/
theorem byContact {base : W → B} (access : Access d r body base n)
    (gap : ¬ Knows (fun s t => base s = base t) (fun s => f.holds s body) (d.date n))
    (known : knowsBody d body n) :
    ∃ e y, access.signal (d.date n) e ∧ contact d.event r d.date n body y e := by
  apply Classical.byContradiction
  intro none
  apply gap
  intro v eq
  apply Classical.byContradiction
  intro absent
  apply absent
  apply known v
  apply access.localView v eq
  intro z
  constructor
  · intro hit
    obtain ⟨y,joint⟩ := access.joint z hit
    exact (none ⟨z,y,hit,joint⟩).elim
  · intro hit
    obtain ⟨_,_,need,active⟩ := access.physical v z hit
    exact (absent (r.present _ _ _ (active body need))).elim

theorem ownImage (h : Ground f) (reg : d.Registered r body)
    {y : X} (hit : contact d.event r d.date n body y e) :
    through d body n := by
  refine ⟨e,hit.1,d.represented h reg _ _ hit.1,?_⟩
  apply (p17 d h reg hit (.inl rfl) ⟨e,rfl⟩ (Nat.le_refl n) ?_).mpr
  · exact fun _ key => ⟨e,hit.1,key⟩
  · exact fun ⟨_,_,bad⟩ => bad

end BodilyKnowledge

open BodilyKnowledge

/-- II.19. Distinguish a complete causal account of the idea from
knowledge that its object exists. II.13 identifies that object.
Postulate IV and a possible loss of supplies defeat unaided knowledge.
The transition to positive knowledge uses registration, while the
necessity of a bodily channel additionally uses local supervenience. -/
theorem byBodilySignals (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (post : Postulate r i body outside)
    (base : W → B) (loss : Interrupt r body outside base (d.date n))
    (access : Access d r body base n) :
    o.subject = body ∧ ManyIdeas r i (d.date n) body outside ∧
    (¬ IdeaParts.explains r i (i.idea o.subject) (· = i.idea o.subject)) ∧
    (¬ Knows (fun s t => base s = base t) (fun s => f.holds s body) (d.date n)) ∧
    (knowsBody d body n ↔ through d body n) := by
  obtain ⟨only,eq,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  obtain ⟨_,_,_,_,here,_⟩ := focused h (d.during n).toActivity o.a3 o.focus o.absent
  have live : f.holds (d.date n) body := eq ▸ here
  obtain ⟨many,gap⟩ := negative h post live base loss
  refine ⟨eq,many,by rw [eq]; exact notAlone post,gap,?_,?_⟩
  · intro known
    obtain ⟨_,_,_,hit⟩ := byContact d access gap known
    exact ownImage d h reg hit
  · rintro ⟨_,hit,_⟩
    exact byEvent d reg ((only body).mpr rfl) hit

end Ethica.Proofs.II
