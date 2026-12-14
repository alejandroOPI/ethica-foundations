import Ethica.Proofs.DatedNecessity
import Ethica.Proofs.ThoughtForm

namespace Ethica.Proofs.I
open Determination Cancellation
variable {X A W Point Act K V N : Type} {f : Frame X A W}
  {q : Scope f Point} {t : History f (W × Point) Act} {m : Mechanism f Act K V}
  {p : Production f} {x g : X}

namespace Volition

def AtExercise (t : History f (W × Point) Act) (i : W × Point) (x y : X) :=
  y ≠ x ∧ f.cause y x ∧ ∃ a, Determines t i y x a ∧ ∀ b, t.acts i x b → b = a

theorem active (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (work : DatedExercise q t m) (r : Root f g) (ne : x ≠ g) (w : W) (u : Point) :
    (q.present x w u ↔ AtExercise t (w,u) x g) ∧
    ∀ a, t.acts (w,u) x a →
      Directs t m d.makes (w,u) g x a ∧
      ∀ v, Outside t m (w,u) (v,u) x → Determines t (v,u) g x a := by
  obtain ⟨z,rz,_,causes,acts,_⟩ := p29 h p d work.law work.supply work.dates
    work.separate work.ready work.stop
  rw [r.1.2 z rz.1.1.1] at causes acts
  obtain ⟨one,rule⟩ := acts w u x
  refine ⟨⟨fun here => ?_,fun ⟨_,_,a,det,_⟩ => (work.dates x w u).mpr ⟨a,det.1⟩⟩,?_⟩
  · obtain ⟨a,yes,only⟩ := one.mp here
    exact ⟨Ne.symm ne,(causes x).2.2,a,⟨(rule a).1.mpr yes,yes.1.1⟩,
      fun b act => only b ((rule b).1.mp act)⟩
  intro a act
  have yes := (rule a).1.mp act
  exact ⟨yes,(rule a).2.2 yes⟩

/-- A predecessor can supply an answer without causing the resulting
event. Only the event at the date in question is tested. -/
theorem eventIff {i : W × Point} {y : X}
    (live : AtExercise t i x g) (ne : y ≠ x) (cause : f.cause y x) :
    AtExercise t i x y ↔ ∀ a, t.acts i x a → f.cause y (t.event x a) := by
  constructor
  · rintro ⟨_,_,a,det,only⟩ b does
    rw [only b does]
    exact det.2
  obtain ⟨_,_,a,det,only⟩ := live
  exact fun events => ⟨ne,cause,a,⟨det.1,events a det.1⟩,only⟩

/-- A single series of exercised suppliers. Distinguish causing a
volition, contributing to its exercise and causing its result. -/
def Chain (q : Scope f Point) (t : History f (W × Point) Act)
    (m : Mechanism f Act K V) (makes : X → X → Prop) (i : W × Point) (g x : X) :=
    ∃ s : Nat → X, s 0 = x ∧ ∀ n,
      ModeWithGap q (s n) ∧ AtExercise t i (s n) g ∧
      Link q (s (n+1)) (s n) ∧
      (∃ j k z, m.uses (s (n+1),j) (s n,k) ∧ From t m makes i g (s (n+1)) j z) ∧
      (ActingAt t (s n) → AtExercise t i (s n) (s (n+1))) ∧
      (AtExercise t i (s n) (s (n+1)) ↔
        ∀ a, t.acts i (s n) a → f.cause (s (n+1)) (t.event (s n) a))

theorem finite (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (work : DatedExercise q t m) (laws : DatedLaws q) (classify : Acting.Classified q m)
    {w : W} {u : Point} (r : Root f g) (gap : ModeWithGap q x)
    (here : q.present x w u) :
    Chain q t m d.makes (w,u) g x := by
  obtain ⟨z,rz,s,start,_,next⟩ := p28 h p d work.law work.supply work.dates laws classify
    (work.ready _) gap here
  rw [r.1.2 z rz.1.1.1] at next
  refine ⟨s,start,fun n => ?_⟩
  obtain ⟨lost,live,edge,_,_,_,input⟩ := next n
  have ne : s n ≠ g := fun eq => lost.1 (eq.symm ▸ r.1.1.1)
  have yes := (active h p d work r ne w u).1.mp live
  have criterion := eventIff yes edge.1 edge.2.2.2
  exact ⟨lost,yes,edge,input,fun agency => criterion.mpr
    (fun _ act => (agency.determines edge.2.2.2 act).2),criterion⟩

/-- One sufficient interpretation of agency for the full finite
conclusion. No event of a perpetually active thing is tested. -/
theorem Chain.constrained {makes : X → X → Prop} {i : W × Point}
    (chain : Chain q t m makes i g x)
    (agency : ∀ y, ModeWithGap q y → ActingAt t y) :
    ∃ s : Nat → X, s 0 = x ∧ ∀ n, ModeWithGap q (s n) ∧ Link q (s (n+1)) (s n) ∧
      AtExercise t i (s n) (s (n+1)) ∧
      ∃ j k z, m.uses (s (n+1),j) (s n,k) ∧ From t m makes i g (s (n+1)) j z := by
  obtain ⟨s,start,steps⟩ := chain
  refine ⟨s,start,fun n => ?_⟩
  obtain ⟨lost,_,edge,input,force,_⟩ := steps n
  exact ⟨lost,edge,force (agency _ lost),input⟩

/-- Relate rules of consequence to expression in I.16. A transient
mediator does not have to transmit every attribute it expresses. -/
structure Expression (p : Production f) (q : Scope f Point) : Prop where
  seed : ∀ a y, q.direct a y → p.express y a
  pass : ∀ a y z, Link q y z → Unbounded q y → p.express y a → p.express z a

theorem expressed (h : Ground f) (laws : DatedLaws q) (fit : Expression p q)
    {a : A} (why : FromAttribute q a x) : p.express x a := by
  apply And.right (a := Unbounded q x)
  apply why (fun y => Unbounded q y ∧ p.express y a)
  refine ⟨fun y rule => ⟨(p21 h q rule).2.2 laws,fit.seed _ _ rule⟩,?_⟩
  rintro y z edge ⟨all,via⟩
  exact ⟨(underStep q edge).1 laws all,fit.pass a y z edge all via⟩

/-- Under D8 the demonstration identifies the attribute by its name
in I.31. To extend the explanation to an event, the event must be
the act or follow from the act as a mediating mode. -/
theorem eternal (h : Ground f) (laws : DatedLaws q) (fit : Expression p q)
    (mode : ModeOf f x g) (why : FromNature q g x) :
    ∃ a, EternalAspect f g a ∧ p.express x a ∧ Consequence q a x ∧
      (q.direct a x ∨ ∃ y, Link q y x ∧ p.express y a ∧ Consequence q a y) ∧
      ∀ e, e = x ∨ Link q x e → Consequence q a e ∧ p.express e a ∧ f.cause g e := by
  obtain ⟨_,a,aspect,all,step⟩ := p23 h q mode why
  refine ⟨a,aspect,expressed h laws fit all.1,all,
    step.imp_right (fun ⟨y,_,link,prior⟩ => ⟨y,link,expressed h laws fit prior.1,prior⟩),?_⟩
  intro e after
  have also : Consequence q a e := after.elim (fun eq => eq.symm ▸ all)
    (fun edge => (p22 h q edge).2 a all.1)
  have via := expressed h laws fit also.1
  obtain ⟨w,_⟩ := h.existing
  exact ⟨also,via,p.efficacy g e a mode.1 (aspect w).2 via⟩

end Volition

open ThoughtForm Volition
variable {R Kind Report : Type}

/-- I.32. Begin at an actual exercise. The verdict on D7 applies even
if neither a date gap nor generation in the sense of D8 is given.
Both routes use the same production, act and calendar. -/
theorem p32 (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (work : DatedExercise q t m)
    (c : Formation X A R) (exchange : Exchangeable f c.key c.conceive)
    (omits : Omission f c.key c.conceive) (access : Bearer f c) (inherits : Modal f p.express c)
    (o : Operations X R Kind Report) {thought : R} (discerns : Discerns (c.form x) o x)
    (different : Contrast o x thought) (other : ∃ b, c.key b ≠ thought)
    {w : W} {u : Point} (here : q.present x w u) :
    ∃ g, Root f g ∧ ModeOf f x g ∧ ¬ FromItself f x ∧ ¬ FreeCause t x ∧
      AtExercise t (w,u) x g ∧
      (∀ v l, q.present x v l ↔ AtExercise t (v,l) x g) ∧
      (∀ a, t.acts (w,u) x a → Directs t m d.makes (w,u) g x a ∧
        ∀ v, Outside t m (w,u) (v,u) x → Determines t (v,u) g x a) ∧
      (DatedLaws q → Acting.Classified q m → ¬ Unbounded q x → Chain q t m d.makes (w,u) g x) ∧
      (DatedLaws q → Expression p q → FromNature q g x →
        ∃ a, c.key a = thought ∧ EternalAspect f g a ∧ p.express x a ∧ Consequence q a x ∧
          (q.direct a x ∨ ∃ y, Link q y x ∧ p.express y a ∧ Consequence q a y) ∧
          ∀ v b, t.acts v x b → t.event x b = x ∨ Link q x (t.event x b) →
            Consequence q a (t.event x b) ∧ p.express (t.event x b) a ∧ Determines t v g x b) := by
  obtain ⟨g,r,mode,non,_,_,outside,_,_,_,_,_,names⟩ :=
    p31 h p c exchange omits access inherits o discerns different other
  have each := active h p d work r mode.2.1
  have now := (each w u).1.mp here
  obtain ⟨b,det,_⟩ := now.2.2
  refine ⟨g,r,mode,fun own => outside ((intrinsicIff w).mp own),
    fun free => now.1 (free.2 _ _ b det),now,fun v l => (each v l).1,(each w u).2,
    fun laws classify gap => finite h p d work laws classify r ⟨non,gap⟩ here,?_⟩
  intro laws fit why
  obtain ⟨a,aspect,via,all,step,events⟩ := eternal h laws fit mode why
  refine ⟨a,names a via,aspect,via,all,step,fun v b act after => ?_⟩
  obtain ⟨also,through,cause⟩ := events _ after
  exact ⟨also,through,act,cause⟩

end Ethica.Proofs.I
