import Ethica.Proofs.CombinedHistories
import Ethica.Proofs.DurationCalendarsTests
import Ethica.Proofs.ExternalDurationTests

namespace Ethica.Proofs.II.DeterminedDuration
open DurationCalendarsTests
open I DurationKnowledge DurationKnowledgeTests ExternalDurationTests
open CertaintyTests (schedule calendar dating)
open ConstitutiveAnswerTests (observer World)

/-- Govern the tests by exactly the sources permitted by the calendar. -/
def parent (x : Nat) := if x % 3 = 0 then x+3 else x+1

/-- A positive mode requires the supplier now and at the specified lag. -/
def withLag (lag : Nat) : Mechanism frame Schedule Nat Prop where
  test a k := a k
  enabled _ _ := True
  uses u v := schedule.via u.1 v.1 ∧ (u.2 = v.2 ∨ u.2 = v.2-lag)
  causal := by
    rintro ⟨y,j⟩ ⟨x,k⟩ ⟨⟨nz,eq⟩,_⟩
    change y = if x % 3 = 0 then x+3 else x+1 at eq
    refine .inr ⟨nz,?_⟩
    split at eq
    · exact .inr (.inr ⟨by assumption,eq⟩)
    · exact .inl eq
  answer _ x k u := x = 0 ∨ u (parent x) k True ∧ u (parent x) (k-lag) True
  localAnswer := by
    intro _ x k u v agree
    apply propext
    by_cases zero : x = 0
    · simp [zero]
    · exact or_congr Iff.rfl (and_congr (agree _ _ ⟨⟨zero,rfl⟩,.inl rfl⟩ True)
        (agree _ _ ⟨⟨zero,rfl⟩,.inr rfl⟩ True))

abbrev rule := withLag 1

def alive (v : World) (k : Nat) := v.1 = true ∧ k ≤ v.2

theorem input (lag : Nat) (v : World) (x k : Nat) :
    Readout history (withLag lag) v (parent x) k True ↔ alive v k := by
  have ne : parent x ≠ 0 := by unfold parent; split <;> omega
  unfold Readout
  simp [actIff,withLag,clock,ne,alive]

theorem answerAt (lag : Nat) (v : World) (x k : Nat) :
    (withLag lag).answer (history.source v) x k (Readout history (withLag lag) v) = clock.present x v k := by
  apply propext
  change x = 0 ∨ Readout history (withLag lag) v (parent x) k True ∧
    Readout history (withLag lag) v (parent x) (k-lag) True ↔ x = 0 ∨ alive v k
  rw [input,input]
  exact or_congr Iff.rfl ⟨And.left,fun yes => ⟨yes,yes.1,Nat.le_trans (Nat.sub_le _ _) yes.2⟩⟩

theorem governed (lag : Nat) : Operation powers history (withLag lag) where
  law := by
    intro v x a
    rw [actIff]
    constructor
    · rintro rfl
      exact ⟨trivial,fun k => (answerAt lag v x k).symm⟩
    · rintro ⟨_,fit⟩
      exact funext fun k => (fit k).trans (answerAt lag v x k)
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => (withLag lag).answer g x k u,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

/-- The restriction applies to selections from this clock, whose
positive modes all share a schedule. No time order is imposed on
the indices of the worlds supplying the answers. -/
def ContinuousSelection (pick : World → Nat → World) :=
  ∀ w k, alive (pick w k) k → alive (pick w (k-1)) (k-1)

theorem compatibleIff (pick : World → Nat → World) :
    Compatible history rule pick ↔ ContinuousSelection pick := by
  have value (w x k) : rule.answer (history.source w) x k (mixed history rule pick w) =
      (x = 0 ∨ alive (pick w k) k ∧ alive (pick w (k-1)) (k-1)) :=
    propext (or_congr Iff.rfl (and_congr (input 1 _ x k) (input 1 _ x (k-1))))
  unfold Compatible
  simp only [rule,answerAt,value]
  constructor
  · intro ok w k yes
    exact ((Eq.mp (ok w 1 k) (Or.inr yes)).resolve_left (by decide)).2
  · intro ok w x k
    exact propext (or_congr Iff.rfl ⟨fun yes => ⟨yes,ok w k yes⟩,And.left⟩)

theorem feasibleIff (pick : World → Nat → World) :
    (∃ u : History frame World Schedule, Operation powers u rule ∧
      ∀ w x k z, Readout u rule w x k z ↔ mixed history rule pick w x k z) ↔
      ContinuousSelection pick :=
  (realizationIff ground (governed 1) pick).trans (compatibleIff pick)

/-- Retain date zero, drop date one, then resume at two. The
same-date mechanism permits the gap. No history under the two-date
rule can exhibit those selected answers. -/
def gap (v : World) (n : Nat) : World :=
  if n = 0 then v else (true,if n = 1 then 0 else 2)

theorem gapTest :
    (∃ u : History frame World Schedule, Operation powers u (withLag 0) ∧
      ∀ w x k z, Readout u (withLag 0) w x k z ↔ mixed history (withLag 0) gap w x k z) ∧
    ¬ (∃ u : History frame World Schedule, Operation powers u rule ∧
      ∀ w x k z, Readout u rule w x k z ↔ mixed history rule gap w x k z) := by
  refine ⟨(realizationIff ground (governed 0) gap).mpr
    (syncCompatible ground (governed 0) (fun _ _ edge => edge.2.elim id id) gap),fun yes => ?_⟩
  have one := (feasibleIff gap).mp yes observer.now 2 ⟨rfl,Nat.le_refl _⟩
  exact (by decide : ¬ (1 ≤ (0 : Nat))) one.2

/-- The action is the entire schedule. Completion includes all the
original dated laws, proper sources and idea entries at date zero. -/
structure Realization (last : World → Nat) where
  c : Completion dating 0
  run : History frame World Schedule
  op : Operation powers run rule
  encodes : ∀ v x a, run.acts v x a ↔ a = c.scope.present x v
  entries : ∀ z v k, c.dates.dated z v k ↔ c.scope.present (ideas.object z) v k
  lifetime : ∀ x v k, c.scope.present x v k ↔ x = 0 ∨ v.1 = true ∧ k ≤ last v

/-- Assign arbitrary finite endpoints to the initially live worlds.
The endpoint selects columns. It is never an argument of the rule. -/
theorem realize (last : World → Nat) : Nonempty (Realization last) := by
  let pick := fun v : World => fun n : Nat => if n = 0 then v else (v.1,last v)
  have limit (v n) : alive (pick v n) n ↔ v.1 = true ∧ n ≤ last v := by
    by_cases zero : n = 0 <;> simp [pick,alive,zero]
  have ok : ContinuousSelection pick := by
    intro v n here
    obtain ⟨yes,le⟩ := (limit v n).mp here
    exact (limit _ _).mpr ⟨yes,Nat.le_trans (Nat.sub_le _ _) le⟩
  let c : Completion dating 0 := resample ground calendar liveAll dating
    (fun v n => (pick v n,n)) (fun v n le => by
      have : n = 0 := by omega
      simp [this,pick])
  have op := (assemble ground (governed 1) ((compatibleIff pick).mpr ok)).1
  refine ⟨⟨c,columns history rule pick,op,?_,fun _ _ _ => Iff.rfl,fun x v n => or_congr Iff.rfl (limit v n)⟩⟩
  intro v x a
  constructor
  · intro act
    apply funext
    intro n
    obtain ⟨b,used,eq⟩ := act n
    have ident := (actIff _ _ _).mp used
    subst b
    exact eq.symm
  · rintro rfl n
    exact ⟨_,(actIff _ _ _).mpr rfl,rfl⟩

variable {last : World → Nat}

theorem Realization.record (r : Realization last) (x : Nat) : reads r.run r.c.scope x :=
  ⟨id,fun v a act => ((r.encodes v x a).mp act).symm⟩

/-- The first idea's current answer and the report define exactly
the same class of alternatives to the actual world. -/
theorem Realization.report (r : Realization last) (v : World) :
    observer.view 15 observer.now = observer.view 15 v ↔ Readout r.run rule v 15 0 True := by
  unfold Readout
  simp [r.encodes,rule,withLag,r.lifetime]
  exact ⟨fun eq => (congrArg Prod.fst eq).symm,fun eq => congrArg (fun b => (b,0)) eq.symm⟩

/-- The two final dates themselves suffice as tests of equality. -/
theorem Realization.knowsIff (r : Realization last) (x : Nat) (ne : x ≠ 0) :
    KnowsDuration r.c.scope (observer.view 15) x observer.now ↔
      ∀ v, v.1 = true → last v = last observer.now := by
  have same (v : World) : observer.view 15 observer.now = observer.view 15 v ↔ v.1 = true := by
    rw [r.report]
    unfold Readout
    simp [r.encodes,rule,withLag,r.lifetime]
  have limit (v : World) (yes : v.1 = true) (k) : r.c.scope.present x v k ↔ k ≤ last v := by
    simp [r.lifetime,ne,yes]
  constructor
  · intro knows v yes
    have cmp (k) := (limit observer.now rfl k).symm.trans
      ((knows v ((same v).mpr yes) k).trans (limit v yes k))
    exact Nat.le_antisymm ((cmp _).mpr (Nat.le_refl _)) ((cmp _).mp (Nat.le_refl _))
  intro common v eq k
  have yes := (same v).mp eq
  rw [limit _ rfl,limit v yes,common v yes]

/-- Every endpoint occurs among alternatives. Index zero is
reserved for the actual life, whose endpoint is fixed separately. -/
def varying (endAt : Nat) (v : World) := if v.2 = 0 then endAt else v.2-1

theorem changes {endAt : Nat} (b : Realization (varying endAt)) (x : Nat) (ne : x ≠ 0)
    (n : Nat) (late : 0 < n) :
    diverge b.c.dates (observer.view 15) x observer.now 0 n ∧
    ¬ SameInputs b.run rule (true,1) (true,n+1) x := by
  have loss : Loss b.c.scope x (true,1) 0 n := by
    constructor <;> simp [b.lifetime,ne,varying,Nat.ne_of_gt late]
  have yes : b.c.scope.present x (true,n+1) n := by simp [b.lifetime,varying]
  refine ⟨(divergeIff ground b.c.laws b.c.live b.c.dates (finite b.c x ne)).mpr ?_,
    (differingInputs ground b.op (b.record x) loss.2 yes).1⟩
  exact ⟨⟨(true,1),rfl,loss⟩,(true,n+1),rfl,by simp [b.lifetime],yes⟩

/-- Pointwise determination, the observer, the rule, the dates of
the actual life and even the acts of every actual supplier agree.
What differs is the set of schedules admitted at the same report. -/
theorem sameRule (endAt : Nat) :
    First observer.toActivity 15 ∧ observer.subject = 4 ∧ ¬ observer.object 5 ∧
    ∃ a : Realization (fun _ => endAt), ∃ b : Realization (varying endAt),
      (∀ x act, a.run.acts observer.now x act ↔ b.run.acts observer.now x act) ∧
      (∀ z k, a.c.dates.dated z observer.now k ↔ b.c.dates.dated z observer.now k) ∧
      (∃ g, Root frame g ∧ ∀ v x, I.Settled a.run g v x ∧ I.Settled b.run g v x) ∧
      ∀ x : Nat, x ≠ 0 →
        KnowsDuration a.c.scope (observer.view 15) x observer.now ∧
        ¬ KnowsDuration b.c.scope (observer.view 15) x observer.now ∧
        ¬ GroundedAt rule x ∧
        ∀ n, 0 < n → diverge b.c.dates (observer.view 15) x observer.now 0 n ∧
          ¬ SameInputs b.run rule (true,1) (true,n+1) x := by
  obtain ⟨first,idBody,_⟩ := bodyCalendars observer ground powers (evidence _ _)
    calendar liveAll dating (aligned 4 (by decide))
  obtain ⟨a⟩ := realize (fun _ => endAt)
  obtain ⟨b⟩ := realize (varying endAt)
  refine ⟨first,idBody,by change ¬ (5 : Nat) = 4; decide,a,b,?_,?_,?_,?_⟩
  · intro x act
    have eq : a.c.scope.present x observer.now = b.c.scope.present x observer.now := by
      funext k
      rw [a.lifetime,b.lifetime]
      rfl
    rw [a.encodes,b.encodes,eq]
  · intro z k
    rw [a.entries,b.entries,a.lifetime,b.lifetime]
    rfl
  · obtain ⟨g,rt,left⟩ := I.totalOperation ground powers a.op
    obtain ⟨d,rd,right⟩ := I.totalOperation ground powers b.op
    rw [rt.1.2 d rd.1.1.1] at right
    exact ⟨g,rt,fun v x => ⟨left v x,right v x⟩⟩
  intro x ne
  have unknown : ¬ KnowsDuration b.c.scope (observer.view 15) x observer.now := by
    intro known
    have eq := (b.knowsIff x ne).mp known (true,endAt+2) rfl
    change varying endAt (true,endAt+2) = endAt at eq
    simp [varying] at eq
  exact ⟨(a.knowsIff x ne).mpr (fun _ _ => rfl),unknown,
    fun base => unknown (groundedKnows ground b.op (b.record x) base _ _),changes b x ne⟩

end Ethica.Proofs.II.DeterminedDuration
