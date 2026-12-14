import Ethica.Proofs.DurationKnowledge
import Ethica.Proofs.ObservedChains

namespace Ethica.Proofs.II

open I DurationKnowledge

variable {X A W O K V Act : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f Nat} {x : X} {w : W} {now : Nat} {report : W → O}

namespace DurationKnowledge

/-- One exhaustion compatible with the current inventory suffices.
There is no assumption here that the actual series of supports ends. -/
def canExpire (q : Scope f Nat) (x : X) (w : W) (now : Nat) :=
  ∃ u, snapshot q now w = snapshot q now u ∧ exhaustion q x u

/-- II.31 corollary, read with I.33 scholium 1. Neither continued
existence nor loss can be ruled out from this information. Both
witnesses must have the thing present at the starting date. -/
def openAt (q : Scope f Nat) (report : W → O) (x : X) (w : W) (now n : Nat) :=
  (∃ u, report w = report u ∧ Loss q x u now n) ∧
  (∃ v, report w = report v ∧ q.present x v now ∧ q.present x v n)

theorem openAt.unsettled {n : Nat} (both : openAt q report x w now n) :
    ¬ Profiles.Settled report (fun v => q.present x v n) w := by
  obtain ⟨⟨u,left,_,no⟩,⟨v,right,_,yes⟩⟩ := both
  exact fun knows => no (Eq.mp ((knows u left).symm.trans (knows v right)).symm yes)

/-- Apply the duration argument of II.30 to an indistinguishable
inventory with exhaustion. Its inability to settle each late date
transfers to every report determined by that inventory. -/
theorem fromOneEnd (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (d : Dating i q) (mode : ModeWithGap q x) (here : q.present x w now)
    (renew : renewal q x w now) (ending : canExpire q x w now)
    (limited : ∀ v, snapshot q now w = snapshot q now v → report w = report v) :
    KnowsDuration q (prior d x) x w ∧ ¬ KnowsDuration q report x w ∧
      ∃ b, now < b ∧ ∀ n, b ≤ n → openAt q report x w now n := by
  obtain ⟨u,same,stop⟩ := ending
  have present (v) (eq : snapshot q now w = snapshot q now v) : q.present x v now :=
    Eq.mp (congrFun eq x) here
  have again : renewal q x u now := by
    intro y edge on v n eq old
    obtain ⟨z,snap,yes⟩ := renew y edge (Eq.mpr (congrFun same y) on) v n (same.trans eq) old
    exact ⟨z,same.symm.trans snap,yes⟩
  obtain ⟨_,_,b,unknown⟩ := uncertain h laws live d mode (present u same) again stop
    (report := snapshot q now) (fun _ eq => eq)
  have choice (n) (late : b ≤ n) : openAt q report x w now n := by
    obtain ⟨v,eq,diff⟩ := Profiles.unsettled.mp (unknown n late)
    have both := same.trans eq
    by_cases yes : q.present x u n
    · exact ⟨⟨v,limited v both,present v both,fun there => diff (propext (iff_of_true yes there))⟩,
        u,limited u same,present u same,yes⟩
    · exact ⟨⟨u,limited u same,present u same,yes⟩,v,limited v both,present v both,
        Classical.byContradiction fun no => diff (propext (iff_of_false yes no))⟩
  exact ⟨byOthers h laws live d mode w,
    fun knows => (choice b (Nat.le_refl _)).unsettled (fun v eq => propext (knows v eq b)),
    max (now+1) b,by omega,fun n late => choice n (by omega)⟩

/-- The same comparison for a body and an external thing.
In the longer life each proper supplier has a dated idea.
Both the entry and the thought itself disappear at the disputed
date of the shorter life. The order here is conceptual. -/
def diverge (d : Dating i q) (report : W → O) (x : X) (w : W) (now n : Nat) :=
  ∃ u v, report w = report u ∧ report w = report v ∧ Loss q x u now n ∧
    q.present x v now ∧ q.present x v n ∧
    separated d d x v u n

/-- The difference along a whole regress adds no independent
restriction on the admissible pair of lives. I.28 supplies the
chain, and II.8 applies at every level because each has a gap. -/
theorem divergeIff (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (d : Dating i q) (mode : ModeWithGap q x) {n : Nat} :
    diverge d report x w now n ↔ openAt q report x w now n := by
  constructor
  · rintro ⟨u,v,left,right,loss,here,yes,_⟩
    exact ⟨⟨u,left,loss⟩,v,right,here,yes⟩
  rintro ⟨⟨u,left,loss⟩,⟨v,right,here,yes⟩⟩
  exact ⟨u,v,left,right,loss,here,yes,trace h laws d (live _ _) mode yes loss.2⟩

theorem durationContrast (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (d : Dating i q) (mode : ModeWithGap q x) (here : q.present x w now)
    (renew : renewal q x w now) (ending : canExpire q x w now)
    (limited : ∀ v, snapshot q now w = snapshot q now v → report w = report v) :
    KnowsDuration q (prior d x) x w ∧ ¬ KnowsDuration q report x w ∧
      ∃ b, now < b ∧ ∀ n, b ≤ n → diverge d report x w now n := by
  obtain ⟨full,gap,b,late,both⟩ := fromOneEnd h laws live d mode here renew ending limited
  exact ⟨full,gap,b,late,fun n le => (divergeIff h laws live d mode).mpr (both n le)⟩

end DurationKnowledge

/-- II.31. The external thing is outside all the proposed objects
of the first act. Its temporal uncertainty uses the same causal
property as the body's, with no assumption of a shared lifetime. -/
theorem p31 (o : Observer i O) (h : Ground f)
    (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n) (d : Dating i q)
    (outside : ¬ o.object x) (mode : ModeWithGap q x) (here : q.present x o.now now)
    (renew : renewal q x o.now now) (ending : canExpire q x o.now now)
    (limited : ∀ v, snapshot q now o.now = snapshot q now v →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v) :
    let mind := i.idea o.subject
    x ≠ i.object mind ∧ First o.toActivity mind ∧
    KnowsDuration q (prior d x) x o.now ∧ ¬ KnowsDuration q (o.view mind) x o.now ∧
      ∃ b, now < b ∧ ∀ n, b ≤ n → diverge d (o.view mind) x o.now now n := by
  refine ⟨?_,(firstIdea _ o.a3 o.focus _).mpr rfl,
    durationContrast h laws live d mode here renew ending limited⟩
  rw [i.faithful]
  exact fun eq => outside (eq.symm ▸ o.includes)

namespace DurationKnowledge

variable {t : History f W Act} {m : Mechanism f Act K V} {p : Production f}

/-- A decoding of an act gives its whole schedule. Acting in
a history and still existing at a given date are distinct. -/
def reads (t : History f W Act) (q : Scope f Nat) (x : X) :=
  ∃ read : Act → Nat → Prop, ∀ v a, t.acts v x a → q.present x v = read a

/-- Contingency relative to a report does not permit two outcomes
given the same complete inputs. Any pair of differing schedules
requires differences in the upstream tests all the way back. -/
theorem differingInputs (h : Ground f) (op : Operation p t m) (schedule : reads t q x)
    {u v : W} {n : Nat} (loss : ¬ q.present x u n) (yes : q.present x v n) :
    ¬ SameInputs t m u v x ∧
    ∃ c : Nat → X × K, (c 0).1 = x ∧
      ∀ j, m.uses (c (j+1)) (c j) ∧ Varies t m u v (c j) := by
  obtain ⟨read,records⟩ := schedule
  obtain ⟨g,rt,all⟩ := I.totalOperation h p op
  obtain ⟨a,act,_⟩ := (all u x).2
  have differs (b) (other : t.acts v x b) : a ≠ b := by
    rintro rfl
    have eq := (records u _ act.1).trans (records v _ other).symm
    exact loss (Eq.mpr (congrFun eq n) yes)
  obtain ⟨b,other,_⟩ := (all v x).2
  refine ⟨fun same => ?_,traceActs h p op act.1 other.1 (differs _ other.1)⟩
  have source := (rt.1.2 _ (t.divine u).1).trans (rt.1.2 _ (t.divine v).1).symm
  exact differs _ (I.completeCause op.law act v source same).1 rfl

/-- The stronger invariance condition of I.33 would make every
schedule encoded by this act available even to a constant report. -/
theorem groundedKnows (h : Ground f) (op : Operation p t m) (schedule : reads t q x)
    (base : GroundedAt m x) (report : W → O) (w : W) : KnowsDuration q report x w := by
  obtain ⟨read,records⟩ := schedule
  obtain ⟨_,_,fixed,_⟩ := I.stableHistories h p op
  obtain ⟨a,stable⟩ := fixed x base
  intro v _ n
  exact (congrFun ((records w a (stable w).1.1).trans (records v a (stable v).1.1).symm) n).to_iff

/-- II.31 corollary. Quantify over all current singular things,
including the observer's body. I.29 (total) settles the act within each
history. The observer faces both loss and continuation, which
must involve a difference in the determining inputs. -/
theorem corollary (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (d : Dating i q) (op : Operation p t m)
    (cases : ∀ y, ModeWithGap q y → q.present y w now →
      renewal q y w now ∧ canExpire q y w now ∧ reads t q y)
    (limited : ∀ v, snapshot q now w = snapshot q now v → report w = report v) :
    ∃ g, Root f g ∧ (∀ v y, I.Settled t g v y) ∧
      ∀ y, ModeWithGap q y → q.present y w now →
        ¬ KnowsDuration q report y w ∧ ¬ GroundedAt m y ∧
        ∃ b, now < b ∧ ∀ n, b ≤ n → openAt q report y w now n ∧
          ∃ u v, report w = report u ∧ report w = report v ∧
            Loss q y u now n ∧ q.present y v n ∧ ¬ SameInputs t m u v y := by
  obtain ⟨g,rt,all⟩ := I.totalOperation h p op
  refine ⟨g,rt,all,?_⟩
  intro y finite here
  obtain ⟨renew,stop,read⟩ := cases y finite here
  obtain ⟨_,gap,b,late,both⟩ := fromOneEnd h laws live d finite here renew stop limited
  refine ⟨gap,fun base => gap (groundedKnows h op read base report w),b,late,?_⟩
  intro n later
  obtain ⟨⟨u,left,loss⟩,⟨v,right,_,yes⟩⟩ := both n later
  exact ⟨both n later,u,v,left,right,loss,yes,(differingInputs h op read loss.2 yes).1⟩

end DurationKnowledge
end Ethica.Proofs.II
