import Ethica.Proofs.FormalEssences
import Ethica.Proofs.HumanEssence
import Ethica.Proofs.ThoughtForm

namespace Ethica.Proofs.II.NatureOfMan
open I EssenceProduction ProductiveNames SourceRoles FormalEssences
variable {X A W N C : Type} {f : Frame X A W} {p : Production f}
  {b : Account p N} {d : Concepts f p.express C}

/-- Does the II.D2 interpretation used at II.8 extend to a reading
of D4 for the nature of substance? Use the omission test of I.31,
with the formal essence in place of its bearer. -/
def Extends (b : Account p N) (d : Concepts f p.express C) :=
  ∃ read : N → Stock X A C → Prop,
    (∀ x, ¬ Substance f x → ∀ u, d.form x u ↔ read (b.constitution.essence x) u) ∧
    ThoughtForm.Bearer f ⟨key d,d.conceive,fun x => read (b.constitution.essence x)⟩

def Distinct (b : Account p N) :=
  ∀ g, Substance f g → ∀ x, ¬ Substance f x →
    b.constitution.essence g ≠ b.constitution.essence x

theorem extend (recip : Reciprocal b d) (apart : Distinct b) : Extends b d := by
  obtain ⟨old,agree⟩ := recip
  let read : N → Stock X A C → Prop := fun n u =>
    (∃ g, Substance f g ∧ b.constitution.essence g = n ∧ ∃ a, f.has g a ∧ d.conceive a u) ∨ old n u
  refine ⟨read,?_,?_⟩
  · intro x mode u
    rw [agree x mode]
    exact ⟨Or.inr,fun alt => alt.resolve_left fun ⟨g,sub,eq,_⟩ => apart g sub x mode eq⟩
  rintro g sub a has j ⟨u,ok,no⟩
  exact ⟨u,.inl ⟨g,sub,rfl,a,has,ok⟩,no⟩

/-- With the modal reading of II.D2 fixed, the extra omission
clause on substance costs exactly separation of the two kinds
of formal essence. -/
theorem price (h : Ground f) (present : Presentations d) (need : NeedsSome d)
    (coherent : ∀ c, Coherent d b.rules c) (sep : Separated p b.rules) :
    Extends b d ↔ Reciprocal b d ∧ Distinct b := by
  refine ⟨?_,fun ⟨recip,apart⟩ => extend recip apart⟩
  rintro ⟨read,agree,bearer⟩
  refine ⟨⟨read,agree⟩,?_⟩
  intro g sub x mode eq
  obtain ⟨c,required⟩ := need x mode
  have force : Indispensable (read (b.constitution.essence g)) c := by
    rw [eq]
    exact fun u ok => required u ((agree x mode u).mpr ok)
  obtain ⟨s,r⟩ := I.root h
  obtain ⟨family,admit,exchange,omits⟩ := present
  have only (a) : c = key d a := by
    have has : f.has g a := (r.1.2 g sub).symm ▸ r.1.1.2.1 a
    have req := ThoughtForm.bearerIff.mp bearer g sub a has c force
    exact (I.p10 f _ family exchange omits sub has).1 c (fun u ok => req u (admit a u ok))
  obtain ⟨seq,inj⟩ := h.abundant
  have names := Sum.inl.inj ((only (seq 0)).symm.trans (only (seq 1)))
  exact Nat.zero_ne_one (inj 0 1 (identifies (coherent _) sep names rfl))

open HumanEssence

/-- The gap in II.A1 is required only for the human. Every
constituent in the existential sense of II.D2 shares this gap.
Separate the exclusion of a substance as a constituent from the
claim about equality of formal essences. -/
theorem constituent (h : Ground f) (present : Presentations d) (need : NeedsSome d)
    (coherent : ∀ c, Coherent d b.rules c) (sep : Separated p b.rules)
    (extension : Extends b d) {human : X} (actual : ∃ w, f.holds w human)
    (absent : ∃ w, ¬ f.holds w human) :
    ∃ g, Root f g ∧ ∀ x, Constitutes f x human →
      ModeOf f x g ∧ f.cause g x ∧ ¬ Constitutes f g x ∧
      ∀ s, Substance f s → b.constitution.essence s ≠ b.constitution.essence x := by
  obtain ⟨g,r,each⟩ := modifications h p actual absent
  have distinct := ((price h present need coherent sep).mp extension).2
  obtain ⟨law⟩ := h.reasons
  refine ⟨g,r,fun x form => ?_⟩
  obtain ⟨mode,_,edge,_,_,no⟩ := each x form
  exact ⟨mode,edge,no,fun s sub => distinct s sub x (fun bad =>
    II.p10 h.cognition law actual absent x bad form)⟩
end Ethica.Proofs.II.NatureOfMan
