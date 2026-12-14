import Ethica.Proofs.FormTests

namespace Ethica.Proofs.II.CompositeActivity
open I PartII IdeaEvents ReflectiveOrder Form

variable {X A W V K : Type} {f : Frame X A W} {i : Ideas f}
  (o : Observer i V) (r : CausalAccount f)

/-- Keep focus only on the constitutive activity. Generate further acts at
this date from exercised inputs and their causal lifts. At each level the
first view must guarantee occurrence. No event list or perception predicate
is a parameter of the construction. -/
inductive Trace : X → X → Prop
  | input {x e} : o.object x → IdeaEvents.input r o.now x e →
      settles i (o.view (i.idea o.subject)) o.now e → Trace x e
  | reflect {x e} : Trace x e → f.holds o.now (i.idea x) → Path f.cause (i.idea x) (i.idea e) →
      settles i (o.view (i.idea o.subject)) o.now (i.idea e) → Trace (i.idea x) (i.idea e)

variable {o r}

theorem Trace.present {x e} (t : Trace o r x e) : f.holds o.now (i.idea e) := by
  cases t with
  | input _ _ known | reflect _ _ _ known => exact known _ rfl

/-- Each new act has an actual contributor at its own level.
The conceptual path uses only forward A4. -/
theorem Trace.support {x e} (t : Trace o r x e) (h : Ground f) :
    contributes i o.now x e := by
  induction t with
  | input _ hit _ => exact (exercised r i h hit).2.choose_spec.2.2.2
  | reflect _ here path known _ =>
    exact (corollary h i here (o.fidelity _ (known _ rfl)) path).choose_spec.2.2.2

variable (o r)

/-- Priority on old acts is preserved. The first idea precedes every
new act. No comparison between two new acts is required. -/
def mind : Activity i where
  act y := o.act y ∨ ∃ x e, Trace o r x e ∧ y = i.idea e
  before y z := (o.act y ∧ o.act z ∧ o.before y z) ∨
    (y = i.idea o.subject ∧ ¬ o.act z)
  asymmetric := by
    have first := ((firstIdea _ o.a3 o.focus _).mpr rfl).1
    rintro y z (⟨a,b,h⟩|⟨rfl,no⟩) (⟨c,d,k⟩|⟨rfl,bad⟩)
    · exact o.asymmetric _ _ h k
    · exact bad a
    · exact no c
    · exact no first
  thinking := ⟨_,.inl (((firstIdea _ o.a3 o.focus _).mpr rfl).1)⟩
  now := o.now
  actual := by
    rintro _ (old|⟨_,_,trace,rfl⟩)
    · exact o.actual _ old
    · exact trace.present
  fidelity := o.fidelity

theorem preserves :
    A3 (mind o r) ∧ First (mind o r) (i.idea o.subject) ∧
    ∀ y, o.act y → (mind o r).act y := by
  have first := (firstIdea _ o.a3 o.focus _).mpr rfl
  refine ⟨?_,⟨.inl first.1,?_⟩,fun _ old => .inl old⟩
  · rintro y (old|⟨x,e,_,rfl⟩) nonidea
    · obtain ⟨x,base,prior⟩ := o.a3 y old nonidea
      exact ⟨x,.inl base,.inl ⟨base,old,prior⟩⟩
    · exact (nonidea (congrArg i.idea (i.faithful e))).elim
  · intro y _
    by_cases old : o.act y
    · exact (first.2 _ old).imp_right (fun h => Or.inl ⟨first.1,old,h⟩)
    · exact .inr (.inr ⟨rfl,old⟩)

/-- Exact cost of extending the original inventory. -/
theorem least (stock : X → Prop) :
    (∀ y, (mind o r).act y → stock y) ↔
    (∀ y, o.act y → stock y) ∧ ∀ x e, Trace o r x e → stock (i.idea e) := by
  refine ⟨fun h => ⟨fun y a => h y (.inl a),fun x e t => h _ (.inr ⟨x,e,t,rfl⟩)⟩,?_⟩
  rintro ⟨old,new⟩ _ (a|⟨x,e,t,rfl⟩)
  · exact old _ a
  · exact new _ _ t

variable {r} {event : X → X → Prop} {body e : X} {p : Production f}

theorem p12Composite (h : Ground f) (reg : Registration o r event) :
    ∀ x, o.object x → ∀ y, event x y →
      o.sees (i.idea y) ∧ Trace o r x y ∧ (mind o r).act (i.idea y) := by
  intro x member y hit
  have seen := II.p12 o h reg x member y hit
  have t : Trace o r x y :=
    .input member (reg.active x y member hit) (firstSettlement o seen)
  exact ⟨seen,t,.inr ⟨x,y,t,rfl⟩⟩

theorem focusedLimit (h : Ground f) (reg : Registration o r event)
    (hit : event o.subject e) :
    ¬ o.act (i.idea e) ∧ ¬ Focus (mind o r) o.subject := by
  have ne := (exercised r i h (reg.active _ _ o.includes hit)).1
  exact ⟨fun a => ne (o.focus _ a).symm, fun focus =>
    ne (focus _ (p12Composite o h reg _ o.includes _ hit).2.2).symm⟩

variable {o}

theorem p22Composite (d : Trials o Nat) (a : Display o) (h : Ground f)
    (p : Production f) (ev : BodyEvidence o p r body K) (reg : d.Registered r body)
    {n : Nat} (hit : d.event n body e) (path : Path f.cause (i.idea body) (i.idea e))
    (dates : CompleteAt (d.during n) e) :
    let m := mind (d.during n) r
    (d.during n).sees (i.idea e) ∧ aware a (d.date n) (i.idea (i.idea e)) ∧
    m.act (i.idea e) ∧ m.act (i.idea (i.idea e)) ∧ ¬ o.act (i.idea (i.idea e)) := by
  have again := (II.p22 d a h p ev reg hit path dates).2
  have eq := (II.p21 o h p ev).1
  subst body
  obtain ⟨seen,t,member⟩ := p12Composite (d.during n) h (reg.laws n) _ o.includes e hit
  have first := (firstIdea _ o.a3 o.focus _).mpr rfl
  have next := t.reflect (d.actual n _ first.1) path ((settlementIff _ seen).mpr dates)
  refine ⟨seen,again,member,.inr ⟨_,_,next,rfl⟩,fun old => ?_⟩
  have same := congrArg i.aspect (o.focus _ old)
  rw [i.thinking,ev.extended] at same
  exact i.distinct same

open SecondOrderTests FormTests I.Witness

/-- The existing II.22 trial has three distinct acts. The idea of the
source is present there but cannot enter by either generation rule. -/
theorem example22 :
    let m := mind (series.during 0) account
    First m 15 ∧ m.act 12 ∧ m.act 39 ∧ frame.holds true 3 ∧ ¬ m.act 3 := by
  have both := p22Composite series showFirst ground products evidence registeredSeries
    (n := 0) (e := 3) ⟨rfl,rfl⟩ (.edge (.inr ⟨by decide,.inr (.inr ⟨rfl,rfl⟩)⟩))
    (fun _ same _ => Or.inr (Eq.symm same))
  refine ⟨(preserves _ _).2.1,both.2.2.1,both.2.2.2.1,.inr rfl,?_⟩
  rintro (old|⟨x,e,trace,eq⟩)
  · exact (by decide : 3 ≠ 15) old
  change 3 = 3*e+3 at eq
  cases trace with
  | input _ hit _ =>
    obtain ⟨_,rfl,req,_⟩ := hit
    exact req.1 (by omega)
  | @reflect z u _ _ _ _ =>
    change 3 = 3*(3*u+3)+3 at eq
    omega

end Ethica.Proofs.II.CompositeActivity
