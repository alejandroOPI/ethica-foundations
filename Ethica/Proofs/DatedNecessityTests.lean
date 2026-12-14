import Ethica.Proofs.DatedNecessity
import Ethica.Proofs.Chronicle
import Ethica.Proofs.ActingPredecessorTests

namespace Ethica.Proofs.I.DatedNecessityTests

open ActingTests Witness PositiveDeterminationTests EssenceProductionTests
open Determination Cancellation DatedNecessity Chronicle

theorem separates (a b : Prop) (equal : ∀ k, rule.test a k = rule.test b k) : a = b :=
  equal false

theorem stops (x : Nat) : Terminates rule.uses x := by
  rintro ⟨_,edges⟩
  exact Nat.succ_ne_self x (edges 0).1.2.symm

theorem feasible {H : Type} {t : History frame H Prop} (obeys : Governed t rule)
    (i x a) (act : t.acts i x a) : Ready t rule i x := by
  by_cases zero : x = 0
  · subst x
    exact ⟨True,fun _ => propext ⟨fun _ => .inl (by decide),fun _ => trivial⟩⟩
  exact (withoutSelf obeys act (by
    rintro (eq | ⟨_,edge⟩)
    · exact zero eq
    omega)).1

/-- On the line from I.28, agreement above any finite threshold
forces agreement down to the start. There is no last actor. -/
theorem fromTail {t : History frame (Bool × Bool) Prop} {q : Scope frame Bool}
    (obeys : Governed t rule) (supply : ∀ i y a, t.acts i y a → Supplied t rule i y)
    (align : Acting.Dates q t) (u : Bool)
    (tail : ∀ w v, ∃ n : Nat, ∀ y, n < y → ∀ z,
      Readout t rule (w,u) y false z → Readout t rule (v,u) y false z) :
    ∀ w v x, (q.present x w u ↔ q.present x v u) ∧ t.acts (w,u) x = t.acts (v,u) x := by
  obtain ⟨_,_,_,_,_,global⟩ := p29 ground spread account obeys supply align separates
    (feasible obeys) stops
  apply (global u).mp
  intro w v
  obtain ⟨n,fixed⟩ := tail w v
  apply ranked (fun y => y ≤ n) (fun y => n - y)
  · rintro y x small _ _ ⟨j,k,edge⟩
    have eq : y = x+1 := edge.1.2
    omega
  intro y out j z
  exact fixed y (Nat.lt_of_not_ge out) z

theorem line :
    ¬ Operation spread (history false) rule ∧
    (∀ pick, Operation spread (whole (splice (history false) pick)) (rules rule)) ∧
    (∀ w v u x, (dates false).present x w u ↔ (dates false).present x v u) ∧
    Directs (history false) rule account.makes (true,true) 0 2 True ∧
    ¬ ∃ a, Directs (history false) rule account.makes (true,false) 0 2 a := by
  obtain ⟨g,r,_,_,localLaw,_⟩ := p29 ground spread account (law false) (supplied false)
    (aligned false) separates (feasible (law false)) stops
  rw [only r.1.1.1] at localLaw
  refine ⟨fun op => (gap false).2 (clash ground spread op (aligned false) 2),
    (spliceIff ground spread (law false)).mpr (fun x => ⟨true,fun w => ⟨_,.inr (.inl rfl),rfl⟩⟩),
    fun w v u x => (fromTail (law false) (supplied false) (aligned false) u
      (fun _ _ => ⟨1,fun _ _ _ => id⟩) w v x).1,
    ((localLaw true true 2).2 True).1.mp ⟨.inr (.inl rfl),by simp⟩,?_⟩
  rintro ⟨b,yes⟩
  have does := ((localLaw true false 2).2 b).1.mpr yes
  simp [history,acts,dates] at does

/-- In the original line each world agrees on the dates. But the
same pointwise rules also admit comparisons which violate agreement. -/
theorem otherCalendars :
    (∀ pick, DatedLaws (DatedNecessity.calendar (dates false) pick)) ∧
    ¬ ∀ pick u l r, Meets (reindex (history false) pick) rule (l,u) (r,u) := by
  refine ⟨redate ground transmission,fun all => ?_⟩
  have eq := (DatedNecessity.uniformIff ground spread account (law false) (supplied false)
    (aligned false) separates (feasible (law false)) stops (by decide : true ≠ false)).mp all
  exact (gap false).2 fun w u => (eq (true,true) (w,u) 2).1.mp (.inr (.inl rfl))

/-- In each world every actor from 2 onwards acts on just the date
matching the world. The same rule, frame and production work in both. -/
def atDay (i : Bool × Bool) := (i.1, i.1 == i.2)

def shifted : History frame (Bool × Bool) Prop := { history false with
  present := fun i => (history false).present (atDay i)
  acts := fun i => (history false).acts (atDay i)
  precedes := fun i => (history false).precedes (atDay i) }

def calendar : Scope frame Bool := { dates false with
  present := fun x w u => (dates false).present x w (w == u) }

theorem obeys : Governed shifted rule := fun i x a => law false (atDay i) x a

theorem supply (i x a) (act : shifted.acts i x a) : Supplied shifted rule i x :=
  supplied false (atDay i) x a act

theorem align : Acting.Dates calendar shifted := fun x w u => aligned false x w (w == u)

theorem occurs (w x) : ∃ u a, shifted.acts (w,u) x a :=
  ⟨w,_,.inr (.inl (by simp [atDay])),rfl⟩

/-- The actor exists in both lives. Its date, and all the answers
supplied on that date along the regress, can still change together. -/
theorem different :
    Operation spread (whole shifted) (rules rule) ∧
    (∀ w x, ∃ u a, shifted.acts (w,u) x a) ∧
    Directs shifted rule account.makes (true,true) 0 2 True ∧
    ¬ calendar.present 2 false true ∧
    ¬ ∀ w v, Meets shifted rule (w,true) (v,true) := by
  obtain ⟨g,r,_,_,localLaw,global⟩ := p29 ground spread account obeys supply align separates
    (feasible obeys) stops
  rw [only r.1.1.1] at localLaw
  have miss : ¬ calendar.present 2 false true := by simp [calendar,dates]
  exact ⟨(iffOperation ground spread).mpr ⟨obeys,occurs⟩,occurs,
    ((localLaw true true 2).2 True).1.mp ⟨.inr (.inl rfl),by simp [atDay]⟩,miss,
    fun all => miss (((global true).mp all true false 2).1.mp (.inr (.inl rfl)))⟩

def cut (w u : Bool) := if w then u else !u

def combined : Scope frame Bool := { calendar with
  present := fun x w u => calendar.present x (cut w u) u }

/-- Choosing the absent world on each date empties one life.
Combining just the acts retains the original marker of presence.
Recomputing presence from actual exercises rejects that record. -/
theorem omitted :
    Operation spread (columns (whole shifted) (rules rule) cut) (rules rule) ∧
    (columns (whole shifted) (rules rule) cut).acts = (whole (splice shifted cut)).acts ∧
    (columns (whole shifted) (rules rule) cut).present false 2 ∧
    Governed (splice shifted cut) rule ∧
    (∀ u, Directs (splice shifted cut) rule account.makes (true,u) 0 2 True) ∧
    (¬ ∃ u a, (splice shifted cut).acts (false,u) 2 a) ∧
    ¬ Operation spread (whole (splice shifted cut)) (rules rule) := by
  have op := different.1
  have ok := syncCompatible ground op (fun _ _ edge => edge.1) cut
  have missing : ¬ ∃ u a, (splice shifted cut).acts (false,u) 2 a := by
    rintro ⟨u,a,does⟩
    cases u <;> simp [cut,splice,reindex,shifted,history,acts,dates,atDay] at does
  have law' := spliceLaw obeys cut
  have dates' : Acting.Dates combined (splice shifted cut) :=
    fun x w u => align x (cut w u) u
  obtain ⟨g,r,_,_,localLaw,_⟩ := p29 ground spread account law'
    (fun i => supply (cut i.1 i.2,i.2)) dates' separates (feasible law') stops
  rw [only r.1.1.1] at localLaw
  refine ⟨(assemble ground op ok).1,spliceActs _ _ _,occurs false 2,law',fun u =>
    ((localLaw true u 2).2 True).1.mp ?_,missing,
    fun bad => missing (((iffOperation ground spread).mp bad).2 false 2)⟩
  simp [cut,splice,reindex,shifted,history,acts,dates,atDay]

end Ethica.Proofs.I.DatedNecessityTests
