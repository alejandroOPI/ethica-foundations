import Ethica.Proofs.Perception

namespace Ethica.Proofs.II

open I

variable {X A W T N O : Type} {f : Frame X A W} {i : Ideas f}
  (q : Scope f T) (nature : X → W → N) (report : W → O)

/-- At the two dates in question, the subject is present and then
absent. They can be consecutive dates, or the ends of an interval. -/
def Loss (x : X) (w : W) (now later : T) :=
  q.present x w now ∧ ¬ q.present x w later

/-- II.D5, tested relative to a specified interval. Holding a
thing's nature fixed permits continuation through the later date.
The new case may differ in any other respect. -/
def OpenDuration (x : X) (now later : T) :=
  ∀ w, q.present x w now → ∃ v, nature x w = nature x v ∧
    q.present x v now ∧ q.present x v later

def KnowsDuration (x : X) (w : W) :=
  ∀ v, report w = report v → ∀ t, q.present x w t ↔ q.present x v t

/-- A possible independent variation of a source. Any schedule of
the same nature can be combined with the observer's current report. -/
def IndependentSchedule (x : X) (w : W) :=
  ∀ v, nature x w = nature x v → ∃ u, report w = report u ∧
    ∀ t, q.present x v t ↔ q.present x u t

def Upstream (w : W) (now : T) (x : X) (a : Nat → X) :=
  a 0 = x ∧ ∀ n, q.present (a n) w now ∧ Link q (a (n+1)) (a n)

/-- Every live regress has a proper predecessor whose schedule is
independent of the report. This is a restriction on the observer. -/
def HiddenSource (w : W) (now : T) (x : X) :=
  ∀ a, Upstream q w now x a → ∃ n, IndependentSchedule q nature report (a (n+1)) w

theorem transmitsAlong (laws : DatedLaws q) {w now x a} (chain : Upstream q w now x a)
    (v : W) (t : T) (n : Nat) : q.present (a n) v t → q.present x v t := by
  induction n with
  | zero => rw [chain.1]; exact id
  | succ n ih => exact fun live => ih (laws.transmits _ _ (chain.2 n).2.2.2.1 v t live)

/-- Transport a possible continuation along the chain. No converse
of transmission, and no fixed choice of parent across worlds, is used. -/
theorem unseenContinuation (h : Ground f) (laws : DatedLaws q)
    {w : W} {now later : T} (origin : LiveAt q w now)
    (openEnd : ∀ y, ¬ Substance f y → OpenDuration q nature y now later)
    {x : X} (mode : ¬ Substance f x) (loss : Loss q x w now later)
    (hidden : HiddenSource q nature report w now x) :
    ∃ a, Upstream q w now x a ∧ ∃ n v, report w = report v ∧
      Loss q (a (n+1)) w now later ∧ q.present (a (n+1)) v later ∧
      q.present x v now ∧ q.present x v later := by
  have gap : ModeWithGap q x := ⟨mode,fun all => loss.2 (all _ _)⟩
  obtain ⟨a,start,live,step,_⟩ := regressFromOrigin h q laws origin gap loss.1
  have up : Upstream q w now x a := ⟨start,fun n => ⟨live n,(step n).2⟩⟩
  obtain ⟨n,free⟩ := hidden a up
  obtain ⟨u,same,early,late⟩ := openEnd _ (step (n+1)).1.1 w (live (n+1))
  obtain ⟨v,eq,schedule⟩ := free u same
  have laterOn := (schedule later).mp late
  exact ⟨a,up,n,v,eq,⟨live _,fun hit => loss.2 (transmitsAlong q laws up w _ _ hit)⟩,
    laterOn,transmitsAlong q laws up v _ _ ((schedule now).mp early),
    transmitsAlong q laws up v _ _ laterOn⟩

theorem durationGap (h : Ground f) (laws : DatedLaws q)
    {w : W} {now later : T} (origin : LiveAt q w now)
    (openEnd : ∀ y, ¬ Substance f y → OpenDuration q nature y now later)
    {x : X} (mode : ¬ Substance f x) (loss : Loss q x w now later)
    (hidden : HiddenSource q nature report w now x) :
    ¬ KnowsDuration q report x w := by
  obtain ⟨_,_,_,v,eq,_,_,_,yes⟩ := unseenContinuation q nature report h laws origin openEnd mode loss hidden
  exact fun knows => loss.2 ((knows v eq later).mpr yes)

/-- II.30. Identify the body from II.13 before applying the
duration argument to the object of the mind. -/
theorem bodyDurationReport (h : Ground f) (laws : DatedLaws q) (m : Mind i)
    {now later : T} (origin : LiveAt q m.now now)
    (openEnd : ∀ y, ¬ Substance f y → OpenDuration q nature y now later)
    (loss : Loss q m.body m.now now later)
    (hidden : HiddenSource q nature report m.now now m.body) :
    ¬ KnowsDuration q report (i.object m.mind) m.now := by
  obtain ⟨eq,_,_,mode⟩ := bodyReport m h
  rw [eq]
  exact durationGap q nature report h laws origin openEnd mode loss hidden

/-- II.31. The same argument works for any external mode, even
if we grant the observer a complete schedule for its own body. -/
theorem otherDurationReport (h : Ground f) (laws : DatedLaws q) (m : Mind i)
    {now later : T} (origin : LiveAt q m.now now)
    (openEnd : ∀ y, ¬ Substance f y → OpenDuration q nature y now later)
    {x : X} (outside : x ≠ m.body) (mode : ¬ Substance f x)
    (loss : Loss q x m.now now later)
    (hidden : HiddenSource q nature report m.now now x) :
    x ≠ i.object m.mind ∧ ¬ KnowsDuration q report x m.now := by
  rw [(bodyReport m h).1]
  exact ⟨outside,durationGap q nature report h laws origin openEnd mode loss hidden⟩

/-- The record of every dated idea determines every duration by
the two directions of the relation to its object. -/
def archive (d : Dating i q) (w : W) := fun y => d.dated y w

theorem completeRecord (d : Dating i q) (x : X) (w : W) :
    KnowsDuration q (archive q d) x w := by
  intro v eq date
  have same := Iff.of_eq (congrFun (congrFun eq (i.idea x)) date)
  have exactDate (u) : q.present x u date ↔ d.dated (i.idea x) u date :=
    ⟨d.complete _ _ _,fun yes => i.faithful x ▸ d.sound _ _ _ yes⟩
  exact (exactDate w).trans (same.trans (exactDate v).symm)

/-- Keep the report fixed and reproduce only a positive answer
at the disputed date, without copying a whole schedule. -/
def Reproducible (x : X) (w : W) (later : T) :=
  ∀ v, nature x w = nature x v → q.present x v later →
    ∃ u, report w = report u ∧ q.present x u later

/-- Under II.D5's continuation test, reproducibility already costs
a compatible later occurrence of this source. A claim about one
observed loss therefore still needs an independent information law. -/
theorem reproducibleIff {x : X} {w : W} {now later : T}
    (extend : OpenDuration q nature x now later) (here : q.present x w now) :
    Reproducible q nature report x w later ↔
      ∃ u, report w = report u ∧ q.present x u later := by
  obtain ⟨v,same,_,active⟩ := extend w here
  exact ⟨fun copy => copy v same active,fun yes _ _ _ => yes⟩

/-- Date-specific uncertainty needs only one varying earlier object.
Holding a report fixed need only reproduce a later occurrence, with no
requirement to reproduce the rest of the alternative schedule. -/
theorem mentalContinuation {C : Type} {p : Production f} {concepts : Concepts f p.express C}
    (h : Ground f) (laws : DatedLaws q) (m : Mind i) (d : Dating i q)
    (e : ExplanationBy concepts) (pass : Passage concepts)
    {now later : T} (origin : LiveAt q m.now now)
    (mental : ∀ x, ModeWithGap q x → Loss q x m.now now later →
      ¬ Substance f (i.idea x) ∧ p.express (i.idea x) i.thought)
    (select : SourceChoice i q m.now now m.now later)
    (openEnd : ∀ y, ¬ Substance f y → OpenDuration q nature y now later)
    (loss : Loss q m.body m.now now later)
    (hidden : ∀ a, Upstream q m.now now (i.idea m.body) a →
      (∀ n, Loss q (i.object (a n)) m.now now later) →
      ∃ n, Reproducible q nature report (i.object (a (n+1))) m.now later) :
    KnowsDuration q (archive q d) m.body m.now ∧
    ∃ v, report m.now = report v ∧ q.present m.body v later ∧
      ¬ KnowsDuration q report m.body m.now := by
  have gap : ModeWithGap q m.body := ⟨(bodyReport m h).2.2.2,fun all => loss.2 (all _ _)⟩
  obtain ⟨g,a,_,start,steps⟩ := byChoice (p := p) h q laws i d e pass
    (fun z finite here gone => (mental z finite ⟨here,gone⟩).2)
    select origin gap.1 (mental _ gap loss).1 loss.2 loss.1
  have up : Upstream q m.now now (i.idea m.body) a := by
    refine ⟨start,fun n => ?_⟩
    obtain ⟨⟨_,mode,canon,here,_⟩,ne,via,cause,_⟩ := steps n
    have active := (d.agreement mode m.now now).mp here
    rw [canon] at active
    exact ⟨active,ne,(steps (n+1)).1.1.1,via,cause⟩
  have lost (n) : Loss q (i.object (a n)) m.now now later :=
    ⟨(steps n).1.2.2.2.1,((steps n).2.2.2.2.2.2 _ _ loss.2).2⟩
  obtain ⟨n,free⟩ := hidden a up lost
  obtain ⟨_,mode,canon,here,_⟩ := (steps (n+1)).1
  obtain ⟨u,same,_,late⟩ := openEnd _ mode.1 _ here
  obtain ⟨v,eq,existsLater⟩ := free u same late
  have act := (d.agreement mode v later).mp existsLater
  rw [canon] at act
  have alive := (d.agreement gap v later).mpr (transmitsAlong q laws up v later _ act)
  exact ⟨completeRecord q d _ _,v,eq,alive,fun knows => loss.2 ((knows v eq later).mpr alive)⟩

/-- The earlier assumptions on all sources and whole schedules
are sufficient for the one-date argument. -/
theorem mentalDuration {C : Type} {p : Production f} {concepts : Concepts f p.express C}
    (h : Ground f) (laws : DatedLaws q) (m : Mind i) (d : Dating i q)
    (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ x, ModeWithGap q x → ¬ Substance f (i.idea x) ∧ p.express (i.idea x) i.thought)
    (closed : ThoughtSources i q)
    {now later : T} (origin : LiveAt q m.now now)
    (openEnd : ∀ y, ¬ Substance f y → OpenDuration q nature y now later)
    (loss : Loss q m.body m.now now later)
    (hidden : ∀ a, Upstream q m.now now (i.idea m.body) a →
      ∃ n, IndependentSchedule q nature report (i.object (a (n+1))) m.now) :
    KnowsDuration q (archive q d) m.body m.now ∧ ¬ KnowsDuration q report m.body m.now := by
  have copy (a) (up : Upstream q m.now now (i.idea m.body) a)
      (_ : ∀ n, Loss q (i.object (a n)) m.now now later) :
      ∃ n, Reproducible q nature report (i.object (a (n+1))) m.now later := by
    obtain ⟨n,free⟩ := hidden a up
    refine ⟨n,fun v same yes => ?_⟩
    obtain ⟨u,eq,schedule⟩ := free v same
    exact ⟨u,eq,(schedule later).mp yes⟩
  obtain ⟨all,_,_,_,bad⟩ := mentalContinuation (p := p) q nature report h laws m d e pass
    origin (fun z gap _ => mental z gap) (closed.choose _ _ _ _) openEnd loss copy
  exact ⟨all,bad⟩

end Ethica.Proofs.II
