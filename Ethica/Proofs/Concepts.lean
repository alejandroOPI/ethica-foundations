import Ethica.Proofs.Clarity
import Ethica.Proofs.Detachment
import Ethica.Proofs.Freedom
import Ethica.PartV.Eternity

namespace Ethica.Proofs.V

open PartIII Affect
variable {X A W S O V H Act : Type} {f : I.Frame X A W}

/-- Sources may lie outside the pictured family. Only the destinations
must be among the images whose conceptual ancestry is being analyzed. -/
theorem p1 (a4 : I.A4 f) (i : II.Ideas f) (images : List X)
    (ok : II.FiniteAnalysis f (· ∈ images)) :
    ∀ x y, y ∈ images →
      (PartII.Path (II.IdeaOrder f i) (i.idea x) (i.idea y) ↔ PartII.Path f.cause x y) :=
  fun x y mem => (II.byAnalysis a4 i ok x y mem).symm

theorem moveExclusive [DecidableEq X] (prior other : X) (different : other ≠ prior) (a : Affect) :
    ¬ seeks (attributed other prior a) ∧ ¬ avoids (attributed other prior a) ∧
      ¬ mixed (attributed other prior a) ∧ attributed other other a = a := by
  simp [attributed, different, seeks, avoids, mixed]

variable {i : II.Ideas f} {m : II.Mind i}

/-- Across the class of bodies presented by minds, judging the
attribute needs no information identifying which body this is. -/
def commonBody (h : I.Ground f) (i : II.Ideas f) : II.Judgment (II.Mind i) Unit A where
  signal _ := ()
  reality u := i.aspect u.body
  interpret _ := i.extension
  supported u := ⟨u,rfl,(II.bodyReport u h).2.1.symm⟩

variable (e : II.Experience m S)

/-- One concept of an affection. The report concerns this event,
as a change involving the currently living body under extension. -/
def bodily (a : X) (s : S) :=
  e.occurs s a ∧ e.live s m.body ∧ f.cause m.body a ∧ i.aspect m.body = i.extension

theorem p4 (h : I.Ground f) (a : X) (event : m.event m.body a) :
    m.sees (i.idea a) ∧
    (∀ s, bodily e a s ↔ e.occurs s a) ∧
    III.judged e.signal e.here (bodily e a) ∧
    IV.exercises e.signal (bodily e a) ∧
    (II.Removable e m.body → III.learned III.blank e.signal e.here (bodily e a)) := by
  have shared := II.commonReport (commonBody h i) (fun x y =>
    (II.bodyReport x h).2.1.trans (II.bodyReport y h).2.1.symm)
  have extended : i.aspect m.body = i.extension := (shared.2 m).symm
  have seen := (II.perceptionReport m h a (by rwa [(II.bodyReport m h).1])).1
  have exactReport (s) : bodily e a s ↔ e.occurs s a :=
    ⟨And.left,fun occurs => ⟨occurs,e.source s a _ occurs (e.own a event),e.own a event,extended⟩⟩
  have clear : PartII.Determines e.signal (bodily e a) := by
    intro s t same
    apply propext
    rw [exactReport,exactReport,← e.report,← e.report,same]
  have present := (exactReport e.here).mpr ((e.actual a).mpr event)
  obtain ⟨judged,j,signal,reality,active,rest⟩ :=
    (III.judgedIff _ _ _).mpr ⟨present,clear⟩
  refine ⟨seen,exactReport,⟨judged,j,signal,reality,active,rest⟩,
    ⟨j,signal,reality,active⟩,?_⟩
  intro remove
  obtain ⟨t,absent,_⟩ := remove e.here
  exact ⟨fun s eq => Eq.mp (clear e.here s eq) present,fun knows => absent (knows t rfl).2.1⟩

end Ethica.Proofs.V
