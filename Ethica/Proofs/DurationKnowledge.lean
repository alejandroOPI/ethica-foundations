import Ethica.Proofs.LocalKnowledge
import Ethica.Proofs.CompositeMind

namespace Ethica.Proofs.II

open I PartII Profiles

variable {X A W T O K : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f T} {x : X} {w : W} {report : W → O}

namespace DurationKnowledge

/-- The schedules of ideas of direct mediating sources only.
Exclude the very idea whose object we want to date. -/
def prior (d : Dating i q) (x : X) (v : W) (z : X) (t : T) :=
  z ≠ i.idea x ∧ Link q (i.object z) x ∧ d.dated z v t

/-- A1's gap rules out immediate production from an absolute
attribute by I.21. At any date of presence I.28 supplies a live
regress, whose first step supplies a proper prior idea. Conversely
its date suffices for the object's presence. Different sources can
supply different dates. -/
theorem supplied (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v t, LiveAt q v t) (d : Dating i q) (mode : ModeWithGap q x)
    (v : W) (t : T) :
    q.present x v t ↔ ∃ z, prior d x v z t ∧ IdeaOrder f i z (i.idea x) := by
  constructor
  · intro here
    obtain ⟨a,start,present,steps,_⟩ := I.regressFromOrigin h q laws (live v t) mode here
    have edge := (steps 0).2
    rw [start] at edge
    have ne : i.idea (a 1) ≠ i.idea x := fun eq =>
      edge.1 (by simpa only [i.faithful] using congrArg i.object eq)
    exact ⟨_,⟨ne,by rw [i.faithful]; exact edge,d.complete _ _ _ (present 1)⟩,
      p7Edge h.cognition i edge.2.2.2⟩
  · rintro ⟨z,⟨_,edge,date⟩,_⟩
    exact laws.transmits _ _ edge.2.2.1 v t (d.sound z v t date)

/-- Knowing the union of supporting dates suffices. There is no
requirement to identify which source supplied each date. -/
theorem durationIff (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v t, LiveAt q v t) (d : Dating i q) (mode : ModeWithGap q x)
    (report : W → O) (w : W) :
    KnowsDuration q report x w ↔
      Settled report (fun v t => ∃ z, prior d x v z t) w := by
  have dates (v t) : q.present x v t ↔ ∃ z, prior d x v z t := by
    refine ⟨fun here => ?_,?_⟩
    · obtain ⟨z,used,_⟩ := (supplied h laws live d mode v t).mp here
      exact ⟨z,used⟩
    · rintro ⟨z,_,edge,date⟩
      exact laws.transmits _ _ edge.2.2.1 v t (d.sound z v t date)
  exact ⟨fun knows v eq => funext fun t => propext
    ((dates w t).symm.trans ((knows v eq t).trans (dates v t))),
    fun knows v eq t => (dates w t).trans
      ((congrFun (knows v eq) t).to_iff.trans (dates v t).symm)⟩

theorem byOthers (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v t, LiveAt q v t) (d : Dating i q) (mode : ModeWithGap q x)
    (w : W) : KnowsDuration q (prior d x) x w := by
  apply (durationIff h laws live d mode _ _).mpr
  intro v same
  exact congrArg (fun map : X → T → Prop => fun t => ∃ z, map z t) same

/-- Actual ideas on the longer history and their absence on the
shorter one, with a proper prior cause at each step. The comparison
can vary either the world or the calendar while keeping the frame. -/
def separated {other : Scope f T} (d : Dating i q) (e : Dating i other)
    (x : X) (v u : W) (t : T) :=
  ∃ a, Upstream q v t x a ∧ ∀ k,
    prior d (a k) v (i.idea (a (k+1))) t ∧
    ¬ e.dated (i.idea (a (k+1))) u t ∧
    IdeaOrder f i (i.idea (a (k+1))) (i.idea (a k)) ∧
    q.present (i.idea (a k)) v t ∧ ¬ other.present (i.idea (a k)) u t

/-- Follow a disagreement back along I.28. In the second calendar
each of the same causes would transmit presence, contradicting the
loss. This gives the gap needed for realization of each thought. -/
theorem across {other : Scope f T} (h : Ground f)
    (laws : DatedLaws q) (right : DatedLaws other) (same : q.via = other.via)
    (d : Dating i q) (e : Dating i other) {v u : W} {t : T}
    (live : LiveAt q v t) (finite : ModeWithGap q x)
    (yes : q.present x v t) (no : ¬ other.present x u t) :
    separated d e x v u t := by
  obtain ⟨a,start,here,steps,_⟩ := I.regressFromOrigin h q laws live finite yes
  have missing (k) : ¬ other.present (a k) u t := by
    induction k with
    | zero => rwa [start]
    | succ k ih =>
      have edge := (steps k).2.2.2.1
      rw [same] at edge
      exact mt (right.transmits _ _ edge u t) ih
  refine ⟨a,⟨start,fun k => ⟨here k,(steps k).2⟩⟩,fun k => ?_⟩
  have edge := (steps k).2
  have gap : ModeWithGap other (a k) :=
    ⟨(steps k).1.1,fun all => missing k (all _ _)⟩
  refine ⟨⟨fun eq => edge.1 (by simpa only [i.faithful] using congrArg i.object eq),
      by rw [i.faithful]; exact edge,d.complete _ _ _ (here _)⟩,
    fun entry => missing (k+1) ?_,p7Edge h.cognition i edge.2.2.2,
    (d.agreement (steps k).1 _ _).mp (here k),mt (e.agreement gap _ _).mpr (missing k)⟩
  simpa only [i.faithful] using e.sound _ _ _ entry

/-- In a single calendar the order is conceptual. No claim of
immediate mental causation or of pairwise distinct causes enters. -/
theorem trace (h : Ground f) (laws : DatedLaws q) (d : Dating i q)
    {u v : W} {t : T} (live : LiveAt q u t) (mode : ModeWithGap q x)
    (yes : q.present x u t) (no : ¬ q.present x v t) :
    separated d d x u v t :=
  across h laws laws rfl d d live mode yes no

section Clock

variable {q : Scope f Nat} {now : Nat}

/-- Even a simultaneous inventory of all present things need
not fix a later date. The report may retain less than this. -/
def snapshot (q : Scope f Nat) (now : Nat) (w : W) (z : X) := q.present z w now

/-- A one-step continuation test on sources present at the instant
of observation. It is additional to II.D5 since the whole current
inventory, rather than one thing's nature, is kept fixed. -/
def renewal (q : Scope f Nat) (x : X) (w : W) (now : Nat) :=
  ∀ y, Link q y x → q.present y w now → ∀ u t,
    snapshot q now w = snapshot q now u → q.present y u t →
      ∃ v, snapshot q now w = snapshot q now v ∧ q.present y v (t+1)

def exhaustion (q : Scope f Nat) (x : X) (w : W) :=
  ∃ bound, ∀ n, bound ≤ n → ∀ y, Link q y x → ¬ q.present y w n

/-- Finite local support and eventual loss of each candidate suffice.
The times of disappearance need not coincide. -/
theorem finiteEnds (xs : List X) (cover : ∀ y, Link q y x → y ∈ xs)
    (ends : ∀ y, Link q y x → ∃ k, ∀ n, k ≤ n → ¬ q.present y w n) :
    exhaustion q x w := by
  have bounded (l : List X) :
      ∃ k, ∀ n, k ≤ n → ∀ y, y ∈ l → Link q y x → ¬ q.present y w n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons z rest ih =>
      obtain ⟨k,all⟩ := ih
      by_cases edge : Link q z x
      · obtain ⟨j,stop⟩ := ends z edge
        refine ⟨max k j,fun n le y mem use => ?_⟩
        rcases List.mem_cons.mp mem with rfl|tail
        · exact stop n (by omega)
        · exact all n (by omega) _ tail use
      · refine ⟨k,fun n le y mem use => all n le y ?_ use⟩
        exact (List.mem_cons.mp mem).resolve_left (fun eq => edge (eq ▸ use))
  obtain ⟨k,all⟩ := bounded xs
  exact ⟨k,fun n le y edge => all n le y (cover y edge) edge⟩

/-- Arbitrarily long continuation under the same present inventory.
This does not assert a single immortal history. -/
theorem extend (h : Ground f) (laws : DatedLaws q)
    (live : LiveAt q w now) (mode : ModeWithGap q x) (here : q.present x w now)
    (renew : renewal q x w now) (n : Nat) (later : now ≤ n) :
    ∃ v, snapshot q now w = snapshot q now v ∧ q.present x v n := by
  obtain ⟨a,start,present,steps,_⟩ := I.regressFromOrigin h q laws live mode here
  have edge := (steps 0).2
  rw [start] at edge
  have longer : ∃ v, snapshot q now w = snapshot q now v ∧ q.present (a 1) v n := by
    induction later with
    | refl => exact ⟨w,rfl,present 1⟩
    | step _ ih =>
      obtain ⟨u,same,yes⟩ := ih
      exact renew _ edge (present 1) u _ same yes
  obtain ⟨v,same,yes⟩ := longer
  exact ⟨v,same,laws.transmits _ _ edge.2.2.1 v n yes⟩

/-- An explicit reading of *admodum*: each sufficiently late
date, not just the whole lifetime, escapes the present report. -/
theorem uncertain (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v n, LiveAt q v n) (d : Dating i q) (mode : ModeWithGap q x)
    (here : q.present x w now) (renew : renewal q x w now) (stop : exhaustion q x w)
    (limited : ∀ v, snapshot q now w = snapshot q now v → report w = report v) :
    KnowsDuration q (prior d x) x w ∧ ¬ KnowsDuration q report x w ∧
      ∃ bound, ∀ n, bound ≤ n → ¬ Settled report (fun v => q.present x v n) w := by
  obtain ⟨k,endAt⟩ := stop
  have gap (n : Nat) (late : max now k ≤ n) :
      ¬ Settled report (fun v => q.present x v n) w := by
    obtain ⟨v,same,yes⟩ := extend h laws (live w now) mode here renew n (by omega)
    intro known
    have here' : q.present x w n := Eq.mpr (known v (limited v same)) yes
    obtain ⟨z,⟨_,link,date⟩,_⟩ := (supplied h laws live d mode w n).mp here'
    exact endAt n (by omega) _ link (d.sound _ _ _ date)
  exact ⟨byOthers h laws live d mode w,fun known =>
    gap _ (Nat.le_refl _) (fun v same => propext (known v same _)),_,gap⟩

end Clock
end DurationKnowledge

open DurationKnowledge

/-- II.30. II.13 identifies the body. The observer's possible absence
(II.A1) supplies a gap at the chosen instant, independently of any
later loss. The comparison is with the information at the first idea. -/
theorem durationOfBody {q : Scope f Nat} (o : Observer i O) (h : Ground f) (p : Production f)
    {r : CausalAccount f} {body : X} (ev : BodyEvidence o p r body K)
    (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n) (d : Dating i q) (now : Nat)
    (dated : ∀ v, q.present body v now ↔ f.holds v body)
    (renew : renewal q body o.now now) (stop : exhaustion q body o.now)
    (limited : ∀ v, snapshot q now o.now = snapshot q now v →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v) :
    let mind := i.idea o.subject
    i.object mind = body ∧ First o.toActivity mind ∧
    KnowsDuration q (prior d body) body o.now ∧ ¬ KnowsDuration q (o.view mind) body o.now ∧
      ∃ bound, ∀ n, bound ≤ n → ¬ Settled (o.view mind) (fun v => q.present body v n) o.now := by
  obtain ⟨_,eq,_,present,mode,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have finite : ModeWithGap q body := by
    obtain ⟨v,no⟩ := o.absent
    rw [eq] at no
    exact ⟨mode,fun always => no ((dated v).mp (always _ _))⟩
  exact ⟨(i.faithful _).trans eq,(firstIdea _ o.a3 o.focus _).mpr rfl,
    uncertain h laws live d finite ((dated _).mpr present) renew stop limited⟩

end Ethica.Proofs.II
