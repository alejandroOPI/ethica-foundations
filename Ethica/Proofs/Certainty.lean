import Ethica.Proofs.ModeIdentity
import Ethica.Proofs.ConstitutiveAnswer
import Ethica.Proofs.CalendarReflection

namespace Ethica.Proofs.II

open I PartII Form EncounterJudgment ConstitutiveAnswer ReflectiveOrder

variable {X A W K B O Act L D V T : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
  {e body : X} {key : L} {visible : L → Prop} {r : CausalAccount f}
  {target : W → V} {o : Observer i O}

namespace Certainty

/-- The answer belongs to this observer's first view. A fixed
interpretation may be right on one occasion and wrong on another. -/
def right (o : Observer i O) (report : O → V) (target : W → V) (w : W) :=
  report (o.view (i.idea o.subject) w) = target w

def doubt (o : Observer i O) (report : O → V) (target : W → V) (w : W) :=
  ∃ v, o.view (i.idea o.subject) w = o.view (i.idea o.subject) v ∧
    report (o.view (i.idea o.subject) w) ≠ target v

/-- To know that one has this true idea, the idea must occur, its
answer must be correct, and the question must be settled here. -/
def grasps (o : Observer i O) (e : X) (report : O → V) (target : W → V) (w : W) :=
  f.holds w (i.idea e) ∧ right o report target w ∧
  Profiles.Settled (o.view (i.idea o.subject)) target w

/-- Knowing that a report is right requires the answer to be
settled throughout the current view. The reflective view need
only have the same alternatives at this occasion. -/
theorem atView (first second : W → O) (report : O → V) (target : W → V) (w : W)
    (same : ∀ v, second w = second v ↔ first w = first v) :
    (∀ v, second w = second v → report (first v) = target v) ↔
      report (first w) = target w ∧ Profiles.Settled first target w := by
  constructor
  · intro all
    have yes := all w rfl
    exact ⟨yes,fun v eq => yes.symm.trans ((congrArg report eq).trans (all v ((same v).mpr eq)))⟩
  · rintro ⟨yes,clear⟩ v eq
    exact (congrArg report ((same v).mp eq)).symm.trans (yes.trans (clear v ((same v).mp eq)))

/-- Under literal identity, no extra preservation premise is needed
at any depth. A correct guess alone still fails the right-hand test. -/
theorem fixedReflection (r : ModeIdentity.Reading f) {x : X} (fixed : r.idea x = x)
    (view : X → W → O) (report : O → V) (target : W → V) (n : Nat) (w : W) :
    let y := Nat.rec x (fun _ y => r.idea y) n
    (∀ v, view y w = view y v → report (view x v) = target v) ↔
      report (view x w) = target w ∧ Profiles.Settled (view x) target w := by
  have eq : Nat.rec x (fun _ y => r.idea y) n = x := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg r.idea ih).trans fixed
  exact atView _ _ _ _ _ (by rw [eq]; intro v; exact Iff.rfl)

/-- The scholium's converse. Knowledge of being right already
requires understanding the answer. No evidential premise is needed
for this equivalence, only preservation of the first information. -/
theorem reflectionIff (a : Display o) (report : O → V) (target : W → V)
    (n : Nat) (w : W) :
    a.knowsAgain (right o report target) n w ↔
      right o report target w ∧ Profiles.Settled (o.view (i.idea o.subject)) target w := by
  rw [a.iterated]
  exact atView (o.view (i.idea o.subject)) (o.view (i.idea o.subject)) report target w
    (fun _ => Iff.rfl)

/-- A variation in the answer supplies a real regress. The coverage
of II.34 must then place the mind on a path to the idea. Coverage
alone could be vacuous if the test had no predecessors. -/
theorem path (o : Observer i O) (h : Ground f) (op : Operation p t l)
    (meaning : expresses t l (i.idea e) key target)
    (cover : covered o l visible (i.idea e) key)
    (change : ∃ v, target o.now ≠ target v) :
    Path f.cause (i.idea o.subject) (i.idea e) := by
  obtain ⟨v,diff⟩ := change
  obtain ⟨read,works⟩ := meaning
  obtain ⟨_,rooted,all⟩ := I.totalOperation h p op
  obtain ⟨a,here,_⟩ := (all o.now (i.idea e)).2
  have changed : Varies t l o.now v (i.idea e,key) := by
    intro stable
    obtain ⟨b,there,eq⟩ := (stable (l.test a key)).mp ⟨a,here.1,rfl⟩
    exact diff ((works _ _ here.1).trans ((congrArg read eq.symm).trans (works _ _ there).symm))
  have same := (rooted.1.2 _ (t.divine o.now).1).trans (rooted.1.2 _ (t.divine v).1).symm
  obtain ⟨chain,start,steps⟩ := traceFrom op.law same all changed
  obtain ⟨n,atMind,_⟩ := cover chain start (fun k => (steps k).1)
  have earlier (j) : Path f.cause (chain (j+1)).1 (chain 0).1 := by
    induction j with
    | zero => exact .edge (l.causal _ _ (steps 0).1)
    | succ j ih => exact .step (l.causal _ _ (steps (j+1)).1) ih
  have result := earlier n
  rw [atMind,start] at result
  exact result

structure Certain (o : Observer i O) (e : X) (b : EvidenceBook i W K)
    (can : (K → Prop) → Prop) (report : O → V) (target : W → V) : Prop where
  correct : right o report target o.now
  settled : Profiles.Settled (o.view (i.idea o.subject)) target o.now
  evidence : decisive b can o.now target
  rejects : ∀ z, z ≠ report (o.view (i.idea o.subject) o.now) →
    b.excluded can (fun v => target v = z) o.now
  undoubted : ¬ doubt o report target o.now
  again : ∀ (a : Display o) n, a.knowsAgain (grasps o e report target) n o.now

/-- II.34 gives correctness and settlement at the same act.
Alternatives compatible with that act inherit both. II.21 transports
the knowledge of having this adequate idea to each reflective level.
The exclusion of rival answers concerns the available evidence itself. -/
theorem fromConsulted (o : Observer i O) (h : Ground f) (op : Operation p t l)
    (ev : BodyEvidence o p r body B) (seen : o.sees (i.idea e))
    (b : EvidenceBook i W K) (can : (K → Prop) → Prop)
    (ok : EncounterJudgment.sound b can o.now) {stock : K → Prop} (use : can stock)
    (readView : ∀ v, b.agrees o.now v stock →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    (meaning : expresses t l (i.idea e) key target)
    (access : readable o t l visible) (cover : covered o l visible (i.idea e) key)
    (report : O → V) (accepted : ¬ b.excluded can
      (fun v => target v = report (o.view (i.idea o.subject) o.now)) o.now) :
    Certain o e b can report target := by
  obtain ⟨_,clear,decided,yes⟩ := byConsultedAnswers o h op b can ok use readView meaning access cover accepted
  obtain ⟨_,_,_,_,_,_,_,reflect⟩ := p21 o h p ev
  refine ⟨yes,clear,decided,?_,?_,?_⟩
  · intro z other
    apply (exclusionAt b can o.now ok _).mpr
    exact ⟨stock,use,fun v eq candidate => other
      (yes.trans ((clear v (readView v eq)).trans candidate)).symm⟩
  · rintro ⟨v,same,ne⟩
    exact ne (yes.trans (clear v same))
  · intro a n
    apply (reflect a _ n o.now).mpr
    intro v same
    exact ⟨firstSettlement o seen v same,
      (congrArg report same).symm.trans (yes.trans (clear v same)),
      fun u next => (clear v same).symm.trans (clear u (same.trans next))⟩

/-- Specialize to evidence identified by causal analysis. -/
theorem fromAnswer (o : Observer i O) (h : Ground f) (op : Operation p t l)
    (ev : BodyEvidence o p r body B) (seen : o.sees (i.idea e))
    (b : EvidenceBook i W K) (can : (K → Prop) → Prop)
    (fit : FullAccount.Fit b can o.now) {stock : K → Prop} (use : can stock)
    (readView : ∀ v, b.agrees o.now v stock →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    (meaning : expresses t l (i.idea e) key target)
    (access : readable o t l visible) (cover : covered o l visible (i.idea e) key)
    (report : O → V) (accepted : ¬ b.excluded can
      (fun v => target v = report (o.view (i.idea o.subject) o.now)) o.now) :
    Certain o e b can report target :=
  fromConsulted o h op ev seen b can (FullAccount.consulted b can o.now h fit) use readView meaning access cover report accepted

/-- II.43 scholium. Once this question is settled, the very same
understanding discriminates truth and error in every proposed answer
read from this view. It supplies no test for a different question. -/
theorem norm {b : EvidenceBook i W K} {can : (K → Prop) → Prop} {report : O → V}
    (result : Certain o e b can report target) (a : Display o) (n : Nat) (rival : O → V) :
    (a.knowsAgain (right o rival target) n o.now ↔ right o rival target o.now) ∧
    (a.knowsAgain (fun v => ¬ right o rival target v) n o.now ↔
      ¬ right o rival target o.now) := by
  refine ⟨(reflectionIff _ _ _ _ _).trans ⟨And.left,fun yes => ⟨yes,result.settled⟩⟩,?_⟩
  rw [a.iterated]
  exact ⟨fun known => known _ rfl,fun bad v same good =>
    bad ((congrArg rival same).trans (good.trans (result.settled v same).symm))⟩

end Certainty

open Certainty

/-- II.43. The date clause of II.20 suffices at the singular
thought. Variation of the answer and II.7 give the required
contribution from the mind. Neither regress of II.9 is used. -/
theorem certaintyAt (o : Observer i O) (h : Ground f) (op : Operation p t l)
    (ev : BodyEvidence o p r body B) (seen : o.sees (i.idea e))
    (b : EvidenceBook i W K) (can : (K → Prop) → Prop)
    (ok : EncounterJudgment.sound b can o.now) {stock : K → Prop} (use : can stock)
    (readView : ∀ v, b.agrees o.now v stock →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    (meaning : expresses t l (i.idea e) key target)
    (access : readable o t l visible) (cover : covered o l visible (i.idea e) key)
    (report : O → V) (accepted : ¬ b.excluded can
      (fun v => target v = report (o.view (i.idea o.subject) o.now)) o.now)
    (change : ∃ v, target o.now ≠ target v)
    {q : Scope f T} (d : Dating i q) (finite : ModeWithGap q (i.idea e))
    (clock : W → T)
    (firstDate : ∀ v, q.present (i.idea e) v (clock v) ↔ f.holds v (i.idea e))
    (nextDate : ∀ v, q.present (i.idea (i.idea e)) v (clock v) ↔ f.holds v (i.idea (i.idea e))) :
    Certain o e b can report target ∧
    ∀ a : Display o, aware a o.now (i.idea (i.idea e)) := by
  have result := fromConsulted o h op ev seen b can ok use readView meaning access cover report accepted
  have dates := SecondOrder.thoughtDates d finite clock firstDate nextDate
  have complete : CompleteAt o e := fun v _ => (dates v).mp
  obtain ⟨_,first,_,stands,_,same,_⟩ := p21 o h p ev
  have link := Certainty.path o h op meaning cover change
  obtain ⟨contribution,known⟩ := reflectAlong o h seen (o.actual _ first.1) link complete
  exact ⟨result,fun a => ⟨_,first,stands,same,by rw [i.faithful]; exact contribution,
    fun v eq => known v ((a.same _ _ _).mp eq)⟩⟩

/-- Specialize to evidence identified by causal analysis. -/
theorem p43 (o : Observer i O) (h : Ground f) (op : Operation p t l)
    (ev : BodyEvidence o p r body B) (seen : o.sees (i.idea e))
    (b : EvidenceBook i W K) (can : (K → Prop) → Prop)
    (fit : FullAccount.Fit b can o.now) {stock : K → Prop} (use : can stock)
    (readView : ∀ v, b.agrees o.now v stock →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    (meaning : expresses t l (i.idea e) key target)
    (access : readable o t l visible) (cover : covered o l visible (i.idea e) key)
    (report : O → V) (accepted : ¬ b.excluded can
      (fun v => target v = report (o.view (i.idea o.subject) o.now)) o.now)
    (change : ∃ v, target o.now ≠ target v)
    {q : Scope f T} (d : Dating i q) (finite : ModeWithGap q (i.idea e))
    (clock : W → T)
    (firstDate : ∀ v, q.present (i.idea e) v (clock v) ↔ f.holds v (i.idea e))
    (nextDate : ∀ v, q.present (i.idea (i.idea e)) v (clock v) ↔ f.holds v (i.idea (i.idea e))) :
    Certain o e b can report target ∧
    ∀ a : Display o, aware a o.now (i.idea (i.idea e)) :=
  certaintyAt o h op ev seen b can (FullAccount.consulted b can o.now h fit) use readView meaning access cover report accepted change d finite clock firstDate nextDate

end Ethica.Proofs.II
