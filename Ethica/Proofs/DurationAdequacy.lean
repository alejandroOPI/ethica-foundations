import Ethica.Proofs.DeterminedDuration
import Ethica.Proofs.SourceClosure

namespace Ethica.Proofs.II
open I SourceClosure ConstitutiveAnswer

namespace DurationKnowledge

variable {X A W C T O Act V : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {concepts : Concepts f p.express C} {q : Scope f T}
  {g x : X} {w : W} {t : T} {d : Dating i q} {e : ExplanationBy concepts}
  {m : Mechanism f Act T V}

/-- Each immediate cause in thought contributes the corresponding
date test. Other inputs, including different dates, are allowed. -/
def tracks (q : Scope f T) (m : Mechanism f Act T V) :=
  ∀ y z, q.via y z → ∀ k, m.uses (y,k) (z,k)

/-- A single actual chain suffices. The tests are questions about
dates. They are available even when their answers are negative. -/
theorem alongThought {s : Nat → X} (chain : SecondOrder.Chain d e g w t (i.idea x) s)
    (align : tracks q m) (mind : X) (visible : T → Prop) (k : T)
    (explains : determined m.uses (fun u => u.1 = mind ∧ visible u.2) (i.idea x,k)) :
    visible k ∧ ∃ n, s n = mind := by
  obtain ⟨n,eq,seen⟩ := exactTest.mp explains (fun n => (s n,k))
    (congrArg (fun y => (y,k)) chain.1)
    (fun n => .inl (align _ _ (chain.2 n).2.2.1 k))
  exact ⟨seen,n,eq⟩

theorem bodyIff {s : Nat → X} (chain : SecondOrder.Chain d e g w t (i.idea x) s)
    (align : tracks q m) (visible : T → Prop) :
    adequate m.uses (i.idea x) visible (i.idea x) ↔ ∀ k, visible k := by
  constructor
  · exact fun all k => (alongThought chain align _ _ k (all k)).1
  · exact fun all k => sound (.given ⟨rfl,all k⟩)

/-- II.40 supplies the entire act of the derived idea. If that act
records when the idea occurs, dating transfers its agreement to
the object. No assumption about reading the object’s act is used. -/
theorem fromIdeas {K : Type} {run : History f W Act} {tests : Mechanism f Act K V}
    [Nonempty K] (o : Observer i O) (h : Ground f) (op : Operation p run tests)
    {visible : K → Prop} {premises : X → Prop}
    (access : readable o run tests visible)
    (given : ∀ y, premises y → adequate tests.uses (i.idea o.subject) visible y)
    (proof : consequence tests.uses premises (i.idea x))
    (dates : Dating i q) (finite : ModeWithGap q x)
    (record : ∃ decode : Act → T → Prop, ∀ v a, run.acts v (i.idea x) a →
      q.present (i.idea x) v = decode a) :
    KnowsDuration q (o.view (i.idea o.subject)) x o.now := by
  obtain ⟨_,act,does,agree⟩ := whole o h op access given proof
  obtain ⟨read,decodes⟩ := record
  have whenPresent (v k) : q.present x v k ↔ read (act v) k := by
    rw [← decodes _ _ (does v),dates.realized x finite]
    exact ⟨dates.complete x v k,fun yes => by
      simpa only [i.faithful] using dates.sound _ _ _ yes⟩
  intro v same k
  rw [whenPresent,whenPresent,agree v same]

end DurationKnowledge

namespace DeterminedDuration
open DurationKnowledge DurationKnowledgeTests DurationCalendarsTests
open CertaintyTests (dating)
open ConstitutiveAnswerTests (observer World)

theorem alignedTests (c : Completion dating 0) : tracks c.scope rule := by
  intro y z via k
  rw [c.via] at via
  exact ⟨via,.inl rfl⟩

theorem bodyTests (c : Completion dating 0) (visible : Nat → Prop) :
    adequate rule.uses 15 visible 15 ↔ ∀ k, visible k := by
  obtain ⟨_,_,_,_,chain⟩ := stillThought c 4 (by decide)
  exact bodyIff chain (alignedTests c) visible

/-- Every actual supplier of the idea of a mode above 4
lies above the first idea 15 in this frame. -/
theorem outside (c : Completion dating 0) {x : Nat} (above : 4 < x)
    (visible : Nat → Prop) (k : Nat) :
    ¬ determined rule.uses (fun u => u.1 = 15 ∧ visible u.2) (ideas.idea x,k) := by
  obtain ⟨_,_,s,_,chain⟩ := stillThought c x (by omega)
  intro all
  obtain ⟨_,n,hit⟩ := alongThought chain (alignedTests c) 15 visible k all
  have later (j) : 15 < s j := by
    induction j with
    | zero => rw [chain.1]; change 15 < 3*x+3; omega
    | succ j ih =>
      have edge := (chain.2 j).2.2.1
      rw [c.via] at edge
      have link := edge.2
      change s (j+1) = (if s j % 3 = 0 then s j+3 else s j+1) at link
      split at link <;> omega
  exact Nat.ne_of_gt (later n) hit

variable {last : World → Nat}

theorem accessIff (r : Realization last) (visible : Nat → Prop) :
    readable observer r.run rule visible ↔
    ∀ v, observer.view 15 observer.now = observer.view 15 v →
      ∀ k, visible k → (r.c.scope.present 4 observer.now k ↔ r.c.scope.present 4 v k) := by
  have read (v : World) (k : Nat) (d : Prop) :
      Readout r.run rule v 15 k d ↔ r.c.scope.present 4 v k = d := by
    simp [Readout,r.encodes,rule,withLag,r.lifetime]
  constructor
  · intro access v same k see
    have first : First observer.toActivity 15 := (firstIdea _ observer.a3 observer.focus _).mpr rfl
    exact ((read _ _ _).mp ((access 15 first v same k see _).mp
      ((read _ _ _).mpr rfl))).symm.to_iff
  intro access z first v same k see d
  have : z = 15 := (firstIdea _ observer.a3 observer.focus _).mp first
  subst z
  rw [read,read,propext (access v same k see)]

theorem bodyAccess (r : Realization last) :
    (∃ visible, readable observer r.run rule visible ∧ adequate rule.uses 15 visible 15) ↔
    KnowsDuration r.c.scope (observer.view 15) 4 observer.now := by
  constructor
  · rintro ⟨visible,access,all⟩ v same k
    exact (accessIff r visible).mp access v same k ((bodyTests r.c visible).mp all k)
  intro knows
  exact ⟨fun _ => True,(accessIff r _).mpr (fun v same k _ => knows v same k),
    (bodyTests r.c _).mpr (fun _ => trivial)⟩

/-- Readability alone does not specify which questions are carried
by this mind. Allow any readable selection and ask for adequacy. -/
theorem bodyEndpoints (r : Realization last) :
    (∃ visible, readable observer r.run rule visible ∧ adequate rule.uses 15 visible 15) ↔
    ∀ v, v.1 = true → last v = last observer.now :=
  (bodyAccess r).trans (r.knowsIff 4 (by decide))

/-- The idea of mode 3 has both its inputs at the first idea 15.
The two dates may differ. Both are required in the derivation. -/
theorem towardMind : consequence rule.uses (· = 15) (ideas.idea 3) := by
  intro k
  have via : CertaintyTests.schedule.via 15 (ideas.idea 3) :=
    ⟨by change (12 : Nat) ≠ 0; decide,by change 15 = parent 12; decide⟩
  refine .infer ⟨(15,k),via,.inl rfl⟩ ?_
  intro y edge
  have hit : y.1 = 15 := edge.1.2.trans via.2.symm
  exact .given hit

/-- The idea of a mode above 4 cannot be reached even by substituting
further premises that have already been explained in the mind. -/
theorem noProof (c : Completion dating 0) {x : Nat} (above : 4 < x)
    {visible : Nat → Prop} {premises : Nat → Prop}
    (given : ∀ y, premises y → adequate rule.uses 15 visible y) :
    ¬ consequence rule.uses premises (ideas.idea x) :=
  fun proof => outside c above visible 0 ((p40 given proof).1 0)

/-- The same observer predicts two external schedules perfectly.
One is recoverable by tracing inputs to this mind. For the other
even access to every test of this mind fails the source criterion. -/
theorem contrast (endAt : Nat) :
    ∃ r : Realization (fun _ => endAt),
      ¬ observer.object 3 ∧ ¬ observer.object 5 ∧
      readable observer r.run rule (fun _ => True) ∧
      adequate rule.uses 15 (fun _ => True) (ideas.idea 3) ∧
      KnowsDuration r.c.scope (observer.view 15) 3 observer.now ∧
      KnowsDuration r.c.scope (observer.view 15) 5 observer.now ∧
      ∀ k, ¬ determined rule.uses (fun u => u.1 = 15) (ideas.idea 5,k) := by
  obtain ⟨r⟩ := realize (fun _ => endAt)
  have knows := (r.knowsIff 4 (by decide)).mpr (fun _ _ => rfl)
  have access : readable observer r.run rule (fun _ => True) :=
    (accessIff r _).mpr (fun v same k _ => knows v same k)
  have base (y : Nat) (eq : y = 15) : adequate rule.uses 15 (fun _ => True) y :=
    eq.symm ▸ (bodyTests r.c _).mpr (fun _ => trivial)
  refine ⟨r,by change ¬ (3 : Nat) = 4; decide,by change ¬ (5 : Nat) = 4; decide,
    access,(p40 base towardMind).1,?_,(r.knowsIff 5 (by decide)).mpr (fun _ _ => rfl),?_⟩
  · exact fromIdeas observer ground r.op access base towardMind r.c.dates
      (finite r.c 3 (by decide)) ⟨id,fun v a act => ((r.encodes v _ a).mp act).symm⟩
  · intro k
    simpa only [and_true] using outside r.c (x := 5) (by decide) (fun _ => True) k

end DeterminedDuration
end Ethica.Proofs.II
