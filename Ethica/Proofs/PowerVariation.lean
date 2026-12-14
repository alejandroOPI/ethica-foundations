import Ethica.Proofs.Possibilities
import Ethica.Proofs.ReflectiveOrder

namespace Ethica.Proofs.III

open I II PartII IdeaEvents BodilyDispositions

variable {X A W V S T : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {d : Trials o S} {d' : Trials o T}
  {panel : X → Prop} {x e : X} {v w : W}

namespace PowerVariation

/-- Fix the same questions in both conditions. Count distinct effects
in whose production the body actually participates, including joint
effects. Neither the number of trials nor an inert causal edge counts. -/
def bodily (d : Trials o S) (r : CausalAccount f) (panel : X → Prop) (e : X) :=
  panel e ∧ ∃ s, input r (d.date s) o.subject e

/-- A thought on this panel must itself be produced with the mind
as a contributor. The outcome is tested by a rule in thought, not
by whether the observer was informed of the bodily change. -/
def thinking (d : Trials o S) (r : CausalAccount f) (panel : X → Prop) (y : X) :=
  (∃ e, panel e ∧ i.idea e = y) ∧ ∃ s, input r (d.date s) (i.idea o.subject) y

/-- These results require the body in each possible sufficient rule.
For example, movements of this body can be tested rather than all
changes in any recipient that the body happens to affect. -/
def requiresBody (r : CausalAccount f) (b : X) (panel : X → Prop) :=
  ∀ e, panel e → ∀ req, r.rule e req → req b

/-- II.14 supplies perception. The additional experiment of II.22
removes the body while keeping the other contributors to a thought
active. The experiment can leave the original trial series. -/
structure TrialsOfPower (d : Trials o S) (r : CausalAccount f) (panel : X → Prop) : Prop where
  reg : d.Registered r o.subject
  observed : ∀ e, bodily d r panel e → repertoire d.event o.subject e
  remove : ∀ s e, panel e → f.holds (d.date s) e →
    ReflectiveOrder.Interrupt r i (d.date s) o.subject e

theorem member (need : requiresBody r o.subject panel) (test : panel e)
    (here : f.holds w e) : input r w o.subject e := by
  obtain ⟨req,law,acts⟩ := r.covers w e here
  exact ⟨req,law,need e test req law,acts⟩

theorem occurs (hit : input r w x e) : f.holds w e := by
  obtain ⟨req,law,_,acts⟩ := hit
  exact r.sufficient e req law _ acts

/-- Reflection of a thought into a bodily effect only needs fidelity.
For production of that thought by the mind, use II.14 at a trial
where the perception is available and test the other inputs there. -/
theorem correspondence (h : Ground f) (need : requiresBody r o.subject panel)
    (test : TrialsOfPower d r panel) (y : X) :
    thinking d r panel y ↔ ∃ e, bodily d r panel e ∧ i.idea e = y := by
  constructor
  · rintro ⟨⟨e,check,rfl⟩,s,hit⟩
    exact ⟨e,⟨check,s,member need check (d.fidelity s e (occurs hit))⟩,rfl⟩
  · rintro ⟨e,hit,rfl⟩
    obtain ⟨s,event⟩ := test.observed e hit
    have seen := d.represented h test.reg s e event
    have actual := ReflectiveOrder.firstSettlement _ seen _ rfl
    have here := d.fidelity s e actual
    have faithful : ∀ v, f.holds v (i.idea e) → f.holds v e :=
      fun v => ((test.reg.laws s).dated _ _ o.includes event v).mp
    exact ⟨⟨e,hit.1,rfl⟩,s,(ReflectiveOrder.indispensable _ seen (need e hit.1) faithful
      (test.remove s e hit.1 here)).1⟩

theorem thresholds (h : Ground f) (need : requiresBody r o.subject panel)
    (test : TrialsOfPower d r panel) (n : Nat) :
    Fits (bodily d r panel) n ↔ Fits (thinking d r panel) n := by
  constructor
  · rintro ⟨a,yes,inj⟩
    refine ⟨fun j => i.idea (a j),fun j => (correspondence h need test _).mpr ⟨_,yes j,rfl⟩,?_⟩
    exact fun _ _ eq => inj (by simpa only [i.faithful] using congrArg i.object eq)
  · rintro ⟨a,yes,inj⟩
    have spec (j) : bodily d r panel (i.object (a j)) ∧ i.idea (i.object (a j)) = a j := by
      obtain ⟨e,hit,eq⟩ := (correspondence h need test _).mp (yes j)
      rw [← eq,i.faithful]
      exact ⟨hit,rfl⟩
    exact ⟨fun j => i.object (a j),fun j => (spec j).1,
      fun j k eq => inj ((spec j).2.symm.trans ((congrArg i.idea eq).trans (spec k).2))⟩

/-- Keep the contributions of all other sources available in
the comparison. Only inputs into the chosen result matter. -/
def apart (r : CausalAccount f) (w v : W) (x e : X) :=
  ∀ z, z ≠ x → r.exerts w z e → r.exerts v z e

/-- One-sided control, sufficient for increases. Reverse the series
for decreases. The same two trials test body and mind. -/
def control (d : Trials o S) (d' : Trials o T) (r : CausalAccount f)
    (panel : X → Prop) (x : X) :=
  ∀ t e, panel e → f.holds (d'.date t) e → ∃ s,
    apart r (d'.date t) (d.date s) x e ∧
    apart r (d'.date t) (d.date s) (i.idea x) (i.idea e)

/-- Every exercised sufficient rule needs this source. Comparing
the two occurrences also forces a change of its actual exercise. -/
def decisive (r : CausalAccount f) (w v : W) (x e : X) :=
  input r w x e ∧ ¬ r.exerts v x e ∧
    ∀ req, r.rule e req → (∀ z, req z → r.exerts w z e) → req x

theorem isolate (on : f.holds w e) (off : ¬ f.holds v e)
    (other : apart r w v x e) : decisive r w v x e := by
  have all (req) (law : r.rule e req) (acts : ∀ z, req z → r.exerts w z e) : req x := by
    apply Classical.byContradiction
    intro no
    exact off (r.sufficient _ _ law v (fun z hz => other z (fun eq => no (eq ▸ hz)) (acts z hz)))
  obtain ⟨req,law,acts⟩ := r.covers w e on
  refine ⟨⟨req,law,all _ law acts,acts⟩,fun yes => off (r.sufficient _ _ law v ?_),all⟩
  intro z hz
  by_cases eq : z = x
  · exact eq.symm ▸ yes
  · exact other z eq (acts z hz)

def new (a b : X → Prop) (e : X) := b e ∧ ¬ a e

/-- Compare the ability to produce a thought. The idea of the cause
need not itself be the thought gained. II.7's forward direction
gives conceptual dependence. The formal contributions are tested
by exercising the two rules. -/
theorem helped (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (same : control d d' r panel x)
    (gain : new (bodily d r panel) (bodily d' r panel) e) :
    new (thinking d r panel) (thinking d' r panel) (i.idea e) ∧
    Path (IdeaOrder f i) (i.idea x) (i.idea e) ∧
    ∃ s t, input r (d'.date t) (i.idea o.subject) (i.idea e) ∧
      decisive r (d'.date t) (d.date s) x e ∧
      decisive r (d'.date t) (d.date s) (i.idea x) (i.idea e) := by
  have got := (correspondence h need after _).mpr ⟨e,gain.1,rfl⟩
  have missing (s) : ¬ f.holds (d.date s) e :=
    fun yes => gain.2 ⟨gain.1.1,s,member need gain.1.1 yes⟩
  obtain ⟨t,act⟩ := got.2
  have here := d'.fidelity t e (occurs act)
  obtain ⟨s,a,b⟩ := same t e gain.1.1 here
  have left := isolate here (missing s) a
  have right := isolate (occurs act) (mt (d.fidelity s e) (missing s)) b
  obtain ⟨_,_,_,_,_,dep⟩ := exercised r i h left.1
  refine ⟨⟨got,fun seen => ?_⟩,dep.2.2,s,t,act,left,right⟩
  obtain ⟨u,hit,eq⟩ := (correspondence h need before _).mp seen
  have sameThing : u = e := by simpa only [i.faithful] using congrArg i.object eq
  exact gain.2 (sameThing ▸ hit)

/-- Every gained exercise has an actual contact with the identified
outside contributor. This uses only the physical half of control. -/
theorem incoming (need : requiresBody r o.subject panel)
    (after : TrialsOfPower d' r panel) (external : o.subject ≠ x)
    (keep : ∀ t e, panel e → f.holds (d'.date t) e →
      ∃ s, apart r (d'.date t) (d.date s) x e)
    (gain : new (bodily d r panel) (bodily d' r panel) e) :
    ∃ t, contact d'.event r d'.date t o.subject x e := by
  obtain ⟨t,event⟩ := after.observed e gain.1
  obtain ⟨req,law,body,active⟩ := (after.reg.laws t).active _ _ o.includes event
  have here := r.sufficient _ _ law _ active
  obtain ⟨s,others⟩ := keep _ _ gain.1.1 here
  have off : ¬ f.holds (d.date s) e :=
    fun yes => gain.2 ⟨gain.1.1,s,member need gain.1.1 yes⟩
  exact ⟨t,event,external,req,law,body,(isolate here off others).2.2 _ law active,active⟩

/-- A strict increase has a witness even with losses elsewhere.
Use its actual joint contact for II.14. The idea of the new result
becomes perceptible as well as producible. The mind and the idea
of the outside contributor occur in the same exercised rule. Swap
the trials to apply the result to a strict decrease. -/
theorem strict (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (external : o.subject ≠ x) (same : control d d' r panel x)
    (gain : moreWays (bodily d r panel) (bodily d' r panel)) :
    moreWays (thinking d r panel) (thinking d' r panel) ∧
    ∃ e, new (bodily d r panel) (bodily d' r panel) e ∧
      new d.able d'.able (i.idea e) ∧
      new (thinking d r panel) (thinking d' r panel) (i.idea e) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea e) ∧
      ∃ s t, decisive r (d'.date t) (d.date s) x e ∧
        decisive r (d'.date t) (d.date s) (i.idea x) (i.idea e) ∧
        ∃ req, r.rule (i.idea e) req ∧ req (i.idea o.subject) ∧ req (i.idea x) ∧
          ∀ z, req z → r.exerts (d'.date t) z (i.idea e) := by
  refine ⟨by simpa only [moreWays,thresholds h need before,thresholds h need after] using gain,?_⟩
  obtain ⟨n,⟨a,yes,inj⟩,missing⟩ := gain
  have one : ∃ j, ¬ bodily d r panel (a j) := by
    apply Classical.byContradiction
    intro none
    exact missing ⟨a,fun j => Classical.byContradiction fun no => none ⟨j,no⟩,inj⟩
  obtain ⟨j,no⟩ := one
  have added : new (bodily d r panel) (bodily d' r panel) (a j) := ⟨yes j,no⟩
  obtain ⟨u,hit⟩ := incoming need after external (fun t e test on =>
    let ⟨s,keep,_⟩ := same t e test on
    ⟨s,keep⟩) added
  have many : d'.receives r o.subject 1 :=
    ⟨fun _ => a j,fun _ => ⟨u,x,hit⟩,fun {_ _} _ => Subsingleton.elim _ _⟩
  have seen := (II.byRegisteredTrials d' h after.reg many).2.1 (a j) ⟨u,hit.1⟩
  obtain ⟨thought,path,s,t,⟨req,rule,own,active⟩,left,right⟩ := helped h need before after same added
  refine ⟨a j,added,⟨seen,?_⟩,thought,path,s,t,left,right,req,rule,own,
    right.2.2 _ rule active,active⟩
  rintro ⟨v,_,_,_,settled⟩
  exact no ⟨(yes j).1,v,member need (yes j).1 (d.fidelity v _ (settled _ rfl))⟩

end PowerVariation

open PowerVariation

/-- III.11. Measure increase or decrease by crossing any finite
threshold. Assistance and restraint are also tested effect by
effect, so both can occur with no change in the number available.
The idea of the *same* contributor must act in the new thought.
The observer, panel and causal account are held fixed. -/
theorem p11 (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (up : control d d' r panel x) (down : control d' d r panel x) :
    (moreWays (bodily d r panel) (bodily d' r panel) ↔
      moreWays (thinking d r panel) (thinking d' r panel)) ∧
    (moreWays (bodily d' r panel) (bodily d r panel) ↔
      moreWays (thinking d' r panel) (thinking d r panel)) ∧
    (∀ e, new (bodily d r panel) (bodily d' r panel) e →
      new (thinking d r panel) (thinking d' r panel) (i.idea e) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea e) ∧
      ∃ s t, input r (d'.date t) (i.idea o.subject) (i.idea e) ∧
        decisive r (d'.date t) (d.date s) x e ∧
        decisive r (d'.date t) (d.date s) (i.idea x) (i.idea e)) ∧
    (∀ e, new (bodily d' r panel) (bodily d r panel) e →
      new (thinking d' r panel) (thinking d r panel) (i.idea e) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea e) ∧
      ∃ t s, input r (d.date s) (i.idea o.subject) (i.idea e) ∧
        decisive r (d.date s) (d'.date t) x e ∧
        decisive r (d.date s) (d'.date t) (i.idea x) (i.idea e)) ∧
    (o.subject ≠ x → moreWays (bodily d r panel) (bodily d' r panel) →
      moreWays (thinking d r panel) (thinking d' r panel) ∧
    ∃ e, new (bodily d r panel) (bodily d' r panel) e ∧
      new d.able d'.able (i.idea e) ∧
      new (thinking d r panel) (thinking d' r panel) (i.idea e) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea e) ∧
      ∃ s t, decisive r (d'.date t) (d.date s) x e ∧
        decisive r (d'.date t) (d.date s) (i.idea x) (i.idea e) ∧
        ∃ req, r.rule (i.idea e) req ∧ req (i.idea o.subject) ∧ req (i.idea x) ∧
          ∀ z, req z → r.exerts (d'.date t) z (i.idea e)) := by
  refine ⟨?_,?_,fun _ => helped h need before after up,fun _ => helped h need after before down,
    fun external => PowerVariation.strict h need before after external up⟩ <;>
    simp only [moreWays,thresholds h need before,thresholds h need after]

end Ethica.Proofs.III
