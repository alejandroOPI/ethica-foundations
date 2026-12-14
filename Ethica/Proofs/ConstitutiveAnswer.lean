import Ethica.Proofs.FullAccount

namespace Ethica.Proofs.II

open I EncounterJudgment

variable {X A W K O Act L D V : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
  {e : X} {key : L}

namespace ConstitutiveAnswer

/-- A single question about the idea has a fixed reading of one
of its tests. The rest of the act need not be accessible. -/
def expresses (t : History f W Act) (l : Mechanism f Act L D) (z : X)
    (key : L) (target : W → V) :=
  ∃ read : D → V, ∀ v a, t.acts v z a → target v = read (l.test a key)

/-- On each chain feeding this test, a strictly earlier test takes
place at the first idea and is available to the observer. The
observer need not see every test at the first idea. -/
def covered (o : Observer i O) (l : Mechanism f Act L D)
    (visible : L → Prop) (z : X) (key : L) :=
  ∀ path : Nat → X × L, path 0 = (z,key) →
    (∀ n, l.uses (path (n+1)) (path n)) →
    ∃ n, (path (n+1)).1 = i.idea o.subject ∧ visible (path (n+1)).2

/-- What the observer can read at a constitutive act. Only compare
alternatives to the current situation. -/
def readable (o : Observer i O) (t : History f W Act) (l : Mechanism f Act L D)
    (visible : L → Prop) :=
  ∀ z, First o.toActivity z → ∀ v, o.view z o.now = o.view z v →
    ∀ k, visible k → ∀ d, Readout t l o.now z k d ↔ Readout t l v z k d

/-- II.11 corollary on one question. If the answer changed, I.29 (total)
and the local action law would give a regress of differences from
the specified test. One of them would be visible to this mind.
There is no judgment and no correctness premise about an answer. -/
theorem throughFirst (o : Observer i O) (h : Ground f) (op : Operation p t l)
    {visible : L → Prop} {target : W → V}
    (meaning : expresses t l (i.idea e) key target)
    (access : readable o t l visible)
    (cover : covered o l visible (i.idea e) key) :
    First o.toActivity (i.idea o.subject) ∧
    Profiles.Settled (o.view (i.idea o.subject)) target o.now := by
  obtain ⟨_,first,_,eq,_⟩ := focused h o.toActivity o.a3 o.focus o.absent
  subst_vars
  refine ⟨first,fun v same => ?_⟩
  obtain ⟨read,works⟩ := meaning
  obtain ⟨g,rooted,all⟩ := I.totalOperation h p op
  obtain ⟨a,left,_⟩ := (all o.now (i.idea e)).2
  obtain ⟨b,right,only⟩ := (all v (i.idea e)).2
  rw [works _ _ left.1,works _ _ right.1]
  apply congrArg read
  apply Classical.byContradiction
  intro diff
  have changed : Varies t l o.now v (i.idea e,key) := by
    intro stable
    obtain ⟨c,act,val⟩ := (stable (l.test a key)).mp ⟨a,left.1,rfl⟩
    rw [(only _ act).trans (only _ right.1).symm] at val
    exact diff val.symm
  have source := (rooted.1.2 _ (t.divine o.now).1).trans
    (rooted.1.2 _ (t.divine v).1).symm
  obtain ⟨path,start,steps⟩ := traceFrom op.law source all changed
  obtain ⟨n,atMind,observed⟩ := cover path start (fun k => (steps k).1)
  apply (steps (n+1)).2
  rw [atMind]
  exact access _ first v same _ observed

end ConstitutiveAnswer
open ConstitutiveAnswer

/-- II.34. The stock recovers the observer's present information,
the observable tests of the first idea suffice for this question,
and II.32 gives correctness of the entries used to challenge the
proposed answer. Neither support for that answer in some other
case nor access to the whole book is assumed. -/
theorem byConsultedAnswers (o : Observer i O) (h : Ground f) (op : Operation p t l)
    (b : EvidenceBook i W K) (can : (K → Prop) → Prop)
    (ok : EncounterJudgment.sound b can o.now)
    {stock : K → Prop} (use : can stock)
    (readView : ∀ v, b.agrees o.now v stock →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    {visible : L → Prop} {target : W → V}
    (meaning : expresses t l (i.idea e) key target)
    (access : readable o t l visible)
    (cover : covered o l visible (i.idea e) key)
    {answer : V} (accepted : ¬ b.excluded can (fun v => target v = answer) o.now) :
    First o.toActivity (i.idea o.subject) ∧
    Profiles.Settled (o.view (i.idea o.subject)) target o.now ∧
    decisive b can o.now target ∧ answer = target o.now := by
  obtain ⟨first,known⟩ := throughFirst o h op meaning access cover
  have enough : decisive b can o.now target :=
    ⟨stock,use,fun v eq => known v (readView v eq)⟩
  exact ⟨first,known,enough,answerAt b can o.now ok
    enough accepted⟩

/-- Specialize to evidence identified by causal analysis. -/
theorem byAvailableAnswers (o : Observer i O) (h : Ground f) (op : Operation p t l)
    (b : EvidenceBook i W K) (can : (K → Prop) → Prop)
    (fit : FullAccount.Fit b can o.now)
    {stock : K → Prop} (use : can stock)
    (readView : ∀ v, b.agrees o.now v stock →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    {visible : L → Prop} {target : W → V}
    (meaning : expresses t l (i.idea e) key target)
    (access : readable o t l visible)
    (cover : covered o l visible (i.idea e) key)
    {answer : V} (accepted : ¬ b.excluded can (fun v => target v = answer) o.now) :
    First o.toActivity (i.idea o.subject) ∧
    Profiles.Settled (o.view (i.idea o.subject)) target o.now ∧
    decisive b can o.now target ∧ answer = target o.now :=
  byConsultedAnswers o h op b can (FullAccount.consulted b can o.now h fit) use readView meaning access cover accepted

end Ethica.Proofs.II
