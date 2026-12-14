import Ethica.Proofs.Exchange
import Ethica.Proofs.AffectKinds
import Ethica.Proofs.Conflict

namespace Ethica.Proofs.IV

open PartIII Affect

variable {X S T O V A W Act H Rule N Y : Type} {world : World X}
  {f : I.Frame X A W} {o : I.Order f H Rule} {p : I.Production f}
  (l : III.Life world S Act)

/-- Measure power by the exercise of constituent capacities. The
source of a move may itself be an aspect of a larger individual. -/
def working (x : X) (s : S) (k : X) := world.internalTo k x ∧ l.alive k s

def diminishes (y x : X) :=
  ∃ s a k, l.source y a ∧ working l x s k ∧ ¬ working l x (l.step s a) k

/-- Life.destruction supplies a witness for an admitted threat.
This converse requires that the list of threats be exhaustive. -/
def exhaustive :=
  ∀ y k s a, l.source y a → l.alive k s → ¬ l.alive k (l.step s a) → world.canDestroy y k

theorem workingPart (all : exhaustive l) (lift : DestructionLifts world) (y x : X) :
    (world.internalTo y x → ¬ diminishes l y x) ∧
    (diminishes l y x → world.canDestroy y x ∧ ¬ Compatible world y x) := by
  have threat : diminishes l y x → world.canDestroy y x := by
    rintro ⟨s,a,k,source,⟨part,live⟩,lost⟩
    exact lift y k x part (all y k s a source live (fun later => lost ⟨part,later⟩))
  exact ⟨fun shared loss => III.fromPreservation l y x (threat loss) shared,
    fun loss => ⟨threat loss,III.fromLifting l lift y x (threat loss)⟩⟩

/-- When an appraisal reports the actual counts of working
capacities, a conscious negative verdict witnesses a lost power. -/
theorem adverseChange {c : III.Scene Y} (e : II.Experience c.viewer T) (image : T → Y)
    (here : image e.here = c.option true)
    (represented : PartII.Determines e.signal image) (bad : evaluates (c := c) e image false)
    (all : exhaustive l) (lift : DestructionLifts world) {x y : X} {s : S} {a : Act}
    (source : l.source y a)
    (prior : III.Capacity (working l x s) (c.a.events c.a.neutral))
    (later : III.Capacity (working l x (l.step s a)) (c.a.events (c.option true))) :
    diminishes l y x ∧ ¬ world.internalTo y x ∧ ¬ Compatible world y x := by
  have sad := ((consciousJudgment (c := c) e image here represented false).mp bad).2
  have decrease : c.loss := (III.parallelScales c.a.toMeasures _ _).2.1.mpr sad
  have less := (III.scaleComparison c.a.bodyScale _ _).mp decrease
  have lost : diminishes l y x := by
    apply Classical.byContradiction
    intro none
    obtain ⟨family,has,unique⟩ := prior.1
    exact Nat.not_le_of_gt less (later.2 _ ⟨family,fun i =>
      Classical.byContradiction fun no => none ⟨s,a,_,source,has i,no⟩,unique⟩)
  have result := workingPart l all lift y x
  exact ⟨lost,fun shared => result.1 shared lost,(result.2 lost).2⟩

/-- A common power confers an actual means of preservation on both
subjects. There is no claim of a strict increase in a numerical score. -/
theorem sharedSafeguard (d : III.Dynamics l o N) (b : III.Embodiment l o p) (all : exhaustive l)
    {y x z : X} (first : world.internalTo y x) (second : world.internalTo y z)
    (attribution : ∀ a, l.internal y a → l.source y a) :
    ¬ diminishes l y x ∧ ¬ diminishes l y z ∧
    ∃ a, l.source y a ∧ III.Safeguard l x a ∧ III.Safeguard l z a := by
  obtain ⟨a,safe⟩ := ((III.activeMoves d b).2 y).2
  have acts := attribution a safe.1
  refine ⟨(workingPart l all b.lift _ _).1 first,(workingPart l all b.lift _ _).1 second,a,acts,?_⟩
  rw [III.internalPreservation,III.internalPreservation]
  exact ⟨l.inclusion _ _ _ first acts,l.inclusion _ _ _ second acts⟩

variable {l}

def Concord (j : II.Judgment S O V) (k : II.Judgment S T V) :=
  ∀ s, j.interpret (j.signal s) = k.interpret (k.signal s)

/-- Test whether agreement survives all answers independently
supported by each subject's own evidence. -/
def NecessaryConcord (j : II.Judgment S O V) (k : II.Judgment S T V) :=
  ∀ s v w, II.Candidates j (j.signal s) v → II.Candidates k (k.signal s) w → v = w

theorem passiveJudgments (j : II.Judgment S O V) (k : II.Judgment S T V) (passive : III.Passive j) :
    ¬ NecessaryConcord j k ∧
    (j.reality = k.reality → III.Active k → ¬ Concord j k) := by
  obtain ⟨s,wrong⟩ := (II.reportError j).mpr ((III.reportIff j).2.mp passive)
  obtain ⟨t,same,fits⟩ := j.supported s
  constructor
  · intro agree
    have first := agree s _ _ ⟨s,rfl,rfl⟩ ⟨s,rfl,rfl⟩
    have second := agree s _ _ ⟨t,same.symm,rfl⟩ ⟨s,rfl,rfl⟩
    exact wrong (fits.trans (second.trans first.symm))
  · intro common active agree
    exact wrong ((agree s).trans ((II.supportedTruth k ((III.reportIff k).1.mp active) s).trans
      (congrFun common.symm s)))

section Variation

variable {B P Person Time : Type} {channel : II.Channel B P O}

/-- The subject's own state is known, the partner's state is
omitted. The same affect is attributed to the subject alone. -/
def internalReport (e : III.Expression channel T) (form : III.Form) :
    II.Judgment (B × B) B (T → Affect) where
  signal := Prod.fst
  reality pair := e.feeling form pair.1 pair.2
  interpret b := e.feeling form b channel.left
  supported s := ⟨(s.1,channel.left),rfl,rfl⟩

theorem numericalVariation (e : III.Expression channel T) (form : III.Form) (r : III.Repertoire B Person Time)
    (different : ∃ b d, e.nature b ≠ e.nature d)
    (j : II.Judgment (II.Encounter B P) O B)
    (signal : j.signal = II.observe channel) (issue : j.reality = II.Encounter.other) :
    let feel := fun o t => form.realize (e.intensity o t)
    III.Passive (internalReport e form) ∧ III.Passive j ∧
    (∀ x, III.variation channel feel r x) ∧
    (∃ x, III.variation channel feel r x) ∧
    ¬ PartII.Determines (fun entry => feel (II.observe channel entry)) II.Encounter.other := by
  intro feel
  obtain ⟨b,d,ne⟩ := different
  obtain ⟨passive,_,kinds,_⟩ := III.numericalKinds (D := Unit) e form b j signal issue
  have diff : feel (channel.mix b b) ≠ feel (channel.mix b d) :=
    fun eq => ne ((kinds b d).mp eq)
  exact ⟨⟨(b,b),(b,d),rfl,diff⟩,passive,III.everyObject e form r ⟨b,d,ne⟩,
    III.variedDispositions channel feel r ⟨b,b,b,d,diff⟩⟩

end Variation

theorem commonTask (j : II.Judgment S O V) (k : II.Judgment S T V) (same : j.reality = k.reality) :
    (NecessaryConcord j k ↔ III.Active j ∧ III.Active k) ∧
    (III.Active k → (Concord j k ↔ III.Active j)) := by
  have answer {D : Type} (a : II.Judgment S D V) (act : III.Active a)
      (s : S) (v) (possible : II.Candidates a (a.signal s) v) : v = a.reality s := by
    obtain ⟨t,eq,rfl⟩ := possible
    exact (III.reportIff a).1.mp act t s eq
  have both (first : III.Active j) (second : III.Active k) : NecessaryConcord j k :=
    fun s v w left right => (answer _ first s v left).trans
      ((congrFun same s).trans (answer _ second s w right).symm)
  refine ⟨⟨fun agree => ⟨?_,?_⟩,fun pair => both pair.1 pair.2⟩,
    fun second => ⟨fun agree => ?_,fun first s => ?_⟩⟩
  · exact Classical.byContradiction fun no =>
      (passiveJudgments j k ((III.reportIff j).2.mpr (fun yes => no ((III.fromReport j).1 yes)))).1 agree
  · have reverse : NecessaryConcord k j := fun s v w left right => (agree s w v right left).symm
    exact Classical.byContradiction fun no =>
      (passiveJudgments k j ((III.reportIff k).2.mpr (fun yes => no ((III.fromReport k).1 yes)))).1 reverse
  · exact Classical.byContradiction fun no =>
      (passiveJudgments j k ((III.reportIff j).2.mpr (fun yes => no ((III.fromReport j).1 yes)))).2 same second agree
  · exact (II.supportedTruth j ((III.reportIff j).1.mp first) s).trans
      ((congrFun same s).trans (II.supportedTruth k ((III.reportIff k).1.mp second) s).symm)

end Ethica.Proofs.IV
