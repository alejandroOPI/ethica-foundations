import Ethica.Proofs.Contribution

namespace Ethica.Proofs.I.Contribution
open EssenceProduction

variable {X A W N : Type} {f : Frame X A W} {p : Production f}
  {r : Rules X A} {keep : X → Prop}

/-- Change only the causal arrows leaving omitted modes. The
substance keeps its efficacy even if it is absent from the list. -/
def trim (f : Frame X A W) (keep : X → Prop) : Frame X A W :=
  {f with cause := fun z y => f.cause z y ∧ (Substance f z ∨ keep z)}

theorem trimGround (h : Ground f) (keep : X → Prop) : Ground (trim f keep) := by
  obtain ⟨why⟩ := h.reasons
  obtain ⟨_,rt⟩ := root h
  refine ⟨h.classification,fun x y edge => h.cognition x y edge.1,h.existing,
    ⟨⟨why.inner,?_,why.absence⟩⟩,
    fun x y sx sy ne => (ne ((rt.1.2 x sx).trans (rt.1.2 y sy).symm)).elim,
    h.unity,h.fixed,h.abundant,h.joint,h.endowed⟩
  exact fun x sub w here => .inl (p7 f h.cognition why sub ⟨w,here⟩).1

def retained (p : Production f) (keep : X → Prop) : Production (trim f keep) where
  express := p.express
  articulate := p.articulate
  efficacy s x a sub has hit := ⟨p.efficacy s x a sub has hit,.inl sub⟩

/-- Even I.25's original essential causes and its rules stay fixed.
The transfer condition applies to fewer efficient causes. -/
def account (d : Account p N) (keep : X → Prop) : Account (retained p keep) N where
  constitution := ⟨d.constitution.components,d.constitution.essence,d.constitution.existence,
    d.constitution.d4,d.constitution.d8⟩
  unique := d.unique
  makes := d.makes
  transfer y x eq cause := d.transfer y x eq cause.1
  compose := d.compose
  rules := d.rules
  actual := d.actual
  productive := d.productive
  coverage := d.coverage

theorem original {x a} (der : Generated (retained p keep) r x a) : Generated p r x a := by
  induction der with
  | source sub hit => exact .source sub hit
  | apply mode rule _ ih => exact .apply mode rule ih

theorem stillLocal (loc : Local p r) (enough : Retains p r keep) :
    Local (retained p keep) r := by
  intro a y mode u v left right agree
  have move (s t : X → Prop) (hs : Prior (retained p keep) r a y s)
      (ht : Prior (retained p keep) r a y t)
      (same : ∀ z, (trim f keep).cause z y → (s z ↔ t z)) (yes : step r a y s) :
      step r a y t := by
    have prior : Prior p r a y s := fun z h => ⟨(hs z h).1,original (hs z h).2⟩
    have cut := restrict enough mode prior yes
    have transfer : step r a y (fun z => t z ∧ keep z) := by
      apply (loc a y mode _ _ (fun z h => prior z h.1)
        (fun z h => ⟨(ht z h.1).1,original (ht z h.1).2⟩) _).mp cut
      intro z edge
      exact ⟨fun h => ⟨(same z ⟨edge,.inr h.2⟩).mp h.1,h.2⟩,
        fun h => ⟨(same z ⟨edge,.inr h.2⟩).mpr h.1,h.2⟩⟩
    obtain ⟨req,rule,inputs⟩ := transfer
    exact ⟨req,rule,fun z hz => (inputs z hz).1⟩
  exact ⟨move u v left right agree,move v u right left (fun z edge => (agree z edge).symm)⟩

theorem unchanged {x a} (der : Generated p r x a) (keep : X → Prop) :
    Generated (retained p keep) r x a := by
  induction der with
  | source sub hit => exact .source sub hit
  | apply mode rule _ ih => exact .apply mode rule ih

theorem stillNeeded (minimal : Irredundant p r) (keep : X → Prop) :
    Irredundant (retained p keep) r := by
  intro stock preserves w x here mode
  apply minimal stock _ w x here mode
  intro a y my req rule prior
  exact preserves a y my req rule fun z use => ⟨(prior z use).1,unchanged (prior z use).2 keep⟩

/-- Exact cost for a uniform conclusion over reductions of the
efficient causes preserving locality. No necessity is claimed for a
particular fixed frame, which can have other causal arrows. -/
theorem uniformIff (h : Ground f) (p : Production f) (d : Account p N) (loc : Local p d.rules) :
    Irredundant p d.rules ↔ ∀ keep, Local (retained p keep) d.rules →
      ∀ w x, f.holds w x → ∃ y, (trim f keep).cause x y := by
  constructor
  · intro minimal stock localLaw w x here
    obtain ⟨_,_,_,all⟩ := p36 (trimGround h stock) (retained p stock) (account d stock)
      localLaw (stillNeeded minimal stock)
    obtain ⟨y,_,edge,_⟩ := all w x here
    exact ⟨y,edge⟩
  · intro all stock enough w x here mode
    obtain ⟨_,_,survives⟩ := all stock (stillLocal loc enough) w x here
    exact survives.resolve_left mode

end Ethica.Proofs.I.Contribution
