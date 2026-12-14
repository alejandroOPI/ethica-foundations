import Ethica.Proofs.Ideas

namespace Ethica.Proofs.II.IdeaEvents

open I PartII

variable {X A W T V : Type} {f : Frame X A W}

/-- II.9 corollary. One reading of "in the object" requires the
object to contribute to the event. At this stage actuality concerns
the referents. A path in the order of ideas is conceptual dependence,
and does not itself assert the dated presence of a thought. -/
def contributes (i : Ideas f) (w : W) (x e : X) :=
  f.holds w x ∧ f.holds w e ∧ Path (IdeaOrder f i) (i.idea x) (i.idea e)

theorem corollary (h : Ground f) (i : Ideas f) {w : W} {x e : X}
    (here : f.holds w x) (now : f.holds w e) (cause : Path f.cause x e) :
    ∃ g, Root f g ∧ f.inside (i.idea x) g ∧ f.inside (i.idea e) g ∧
      contributes i w x e := by
  obtain ⟨g,rooted⟩ := root h
  exact ⟨g,rooted,(rooted.2 _).1,(rooted.2 _).1,here,now,p7Forward h.cognition i cause⟩

/-- With II.7's local analysis assumption the causal condition
is also necessary for this reading. -/
theorem contributesIff (h : Ground f) (i : Ideas f) (w : W) (x e : X)
    (analysis : FiniteAnalysis f (· = e)) :
    contributes i w x e ↔ f.holds w x ∧ f.holds w e ∧ Path f.cause x e := by
  rw [contributes,II.byAnalysis h.cognition i analysis x e rfl]

/-- II.8 supplies a common divine bearer and formal inclusion.
Actuality of both designated thoughts uses the dating laws for
singular objects, independently of the direction of causation. -/
theorem dated (h : Ground f) (p : Production f) (i : Ideas f)
    (q : Scope f T) (d : Dating i q) {w : W} {t : T} {x e : X}
    (body : ModeWithGap q x) (event : ModeWithGap q e)
    (here : q.present x w t) (now : q.present e w t) (cause : Path f.cause x e) :
    ∃ g, Root f g ∧ Included p i g x ∧ Included p i g e ∧
      q.present (i.idea x) w t ∧ q.present (i.idea e) w t ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea e) := by
  obtain ⟨g,rooted,_,_,all,_⟩ := II.byExpression h p i q d.dated
  exact ⟨g,rooted,all x,all e,(d.realized x body _ _).mpr (d.complete _ _ _ here),
    (d.realized e event _ _).mpr (d.complete _ _ _ now),(all e).2.2.2 x cause⟩

variable (r : CausalAccount f) (i : Ideas f) {w : W} {x e : X}

/-- An input to an actually exercised sufficient rule. A causal
edge alone need not identify the rule used on this occasion. -/
def input (w : W) (x e : X) :=
  ∃ req, r.rule e req ∧ req x ∧ ∀ z, req z → r.exerts w z e

theorem exercised (h : Ground f) (hit : input r w x e) :
    x ≠ e ∧ ∃ g, Root f g ∧ f.inside (i.idea x) g ∧ f.inside (i.idea e) g ∧
      contributes i w x e := by
  obtain ⟨req,rule,member,acts⟩ := hit
  exact ⟨r.external _ _ rule _ member,
    corollary h i (r.present _ _ _ (acts x member)) (r.sufficient _ _ rule _ acts)
      (.edge (r.produces _ _ rule _ member))⟩

/-- Every actual occurrence of an input-dependent effect involves
at least one such source. Nothing here picks out a particular body. -/
theorem someSource (h : Ground f) (now : f.holds w e) (dependent : ¬ SelfGrounded f r e) :
    ∃ x, input r w x e ∧ x ≠ e ∧ contributes i w x e := by
  obtain ⟨req,rule,acts⟩ := r.covers w e now
  have some : ∃ x, req x := by
    apply Classical.byContradiction
    intro none
    have empty : req = (fun _ => False) :=
      funext fun x => propext ⟨fun member => none ⟨x,member⟩,False.elim⟩
    rw [empty] at rule
    exact dependent rule
  obtain ⟨x,member⟩ := some
  have hit : input r w x e := ⟨req,rule,member,acts⟩
  obtain ⟨ne,_,_,_,_,dep⟩ := exercised r i h hit
  exact ⟨x,hit,ne,dep⟩

/-- A stronger reading of "quatenus tantum". Hold fixed the
information available from the proposed source and ask whether
the occurrence of the event idea follows throughout that class.
The signal can include more than the occurrence of the source. -/
def settles (view : W → V) (w : W) (e : X) :=
  ∀ v, view w = view v → f.holds v (i.idea e)

/-- Event and designated idea agree on actual presence. This is
the sole incidence assumption needed to compare sufficiency. -/
def agrees (e : X) := ∀ v, f.holds v (i.idea e) ↔ f.holds v e

theorem settlesIff (view : W → V) (same : agrees i e) :
    settles i view w e ↔ ∀ v, view w = view v →
      ∃ req, r.rule e req ∧ ∀ z, req z → r.exerts v z e :=
  ⟨fun known v eq => r.covers v e ((same v).mp (known v eq)),
   fun every v eq => by
    obtain ⟨req,rule,active⟩ := every v eq
    exact (same v).mpr (r.sufficient _ _ rule _ active)⟩

/-- When one sufficient rule consists of indispensable inputs,
settling the event costs exactly the activity of all those inputs
throughout the alternatives. Other rules may add requirements. -/
theorem requiredIff (view : W → V) (same : agrees i e) {req : X → Prop}
    (rule : r.rule e req) (required : ∀ u, r.rule e u → ∀ z, req z → u z) :
    settles i view w e ↔ ∀ z, req z → ∀ v, view w = view v → r.exerts v z e := by
  rw [settlesIff r i view same]
  constructor
  · intro all z member v eq
    obtain ⟨u,why,acts⟩ := all v eq
    exact acts z (required u why z member)
  · exact fun all v eq => ⟨req,rule,fun z member => all z member v eq⟩

/-- Compare only worlds with the same occurrence of the source
idea. If the contributions in a joint rule occur whenever their
sources exist, every other required source must also be present. -/
theorem aloneIff (same : agrees i e) (source : agrees i x) (here : f.holds w x)
    {req : X → Prop} (rule : r.rule e req)
    (required : ∀ u, r.rule e u → ∀ z, req z → u z)
    (active : ∀ z, req z → ∀ v, f.holds v z → r.exerts v z e) :
    settles i (fun v => f.holds v (i.idea x)) w e ↔
      ∀ z, req z → z ≠ x → ∀ v, f.holds v x → f.holds v z := by
  rw [requiredIff r i _ same rule required]
  constructor
  · intro all z hz _ v present
    exact r.present v _ _ (all z hz v (propext (iff_of_true
      ((source _).mpr here) ((source _).mpr present))))
  · intro all z hz v eq
    have present := (source v).mp (Eq.mp eq ((source w).mpr here))
    apply active _ hz v
    by_cases sameThing : z = x
    · exact sameThing.symm ▸ present
    · exact all z hz sameThing v present

end Ethica.Proofs.II.IdeaEvents
