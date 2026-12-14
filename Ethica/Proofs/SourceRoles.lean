import Ethica.Proofs.IdeaFormation
import Ethica.Proofs.ThoughtForm

namespace Ethica.Proofs.II.SourceRoles
open I EssenceProduction ProductiveNames

variable {X A W N C K V : Type} {f : Frame X A W} {p : Production f}
  {book : Account p N} {d : Concepts f p.express C} {x : X} {a : A}

/-- Vary the substantial expressions, holding every modal rule fixed.
This tests the contribution of an attribute to the explanation. It
does not postulate a possible substance lacking that attribute. -/
def Revision (book : Account p N) (keep : A → Prop) (e : X → A → Prop) :=
  (∀ s, Substance f s → ∀ a, e s a ↔ p.express s a ∧ keep a) ∧
  ∀ x, ¬ Substance f x → ∀ a,
    e x a ↔ ∃ req, book.rules a x req ∧ ∀ z, req z → e z a

/-- The least solution is obtained by retaining just those derivations
whose attribute is supplied. I.25 rules out an empty supply. -/
theorem restricted (book : Account p N) (keep : A → Prop) :
    Revision book keep (fun x a => Generated p book.rules x a ∧ keep a) := by
  refine ⟨fun s sub a => and_congr (least.1 s sub a) Iff.rfl,?_⟩
  intro x mode a
  constructor
  · rintro ⟨proof,yes⟩
    obtain ⟨req,rule,inputs⟩ := (least.2 x mode a).mp proof
    exact ⟨req,rule,fun z hz => ⟨inputs z hz,yes⟩⟩
  rintro ⟨req,rule,inputs⟩
  obtain ⟨z,hz,_⟩ := book.productive a x req mode rule
    (fun z hz => contained book.actual (inputs z hz).1)
  exact ⟨.apply mode rule (fun z hz => (inputs z hz).1),(inputs z hz).2⟩

theorem persists {keep : A → Prop} {e : X → A → Prop} (rev : Revision book keep e)
    (yes : keep a) (proof : Generated p book.rules x a) : e x a := by
  induction proof with
  | source sub hit => exact (rev.1 _ sub _).mpr ⟨hit,yes⟩
  | apply mode rule _ ih => exact (rev.2 _ mode _).mpr ⟨_,rule,fun y hy => ih y hy yes⟩

def Forced (book : Account p N) (keep : A → Prop) (x : X) :=
  ∀ e, Revision book keep e → ∃ a, e x a

theorem forcedIff {keep : A → Prop} :
    Forced book keep x ↔ ∃ a, Generated p book.rules x a ∧ keep a := by
  constructor
  · exact fun all => all _ (restricted book keep)
  rintro ⟨a,proof,yes⟩ e rev
  exact ⟨a,persists rev yes proof⟩

/-- An actual expression need not have a derivation. The equivalence
with indispensability requires uniqueness of the channel. -/
theorem channel (h : Ground f) (book : Account p N)
    (only : ∀ b, p.express x b → b = a) :
    Generated p book.rules x a ∧ ∀ keep, Forced book keep x ↔ keep a := by
  obtain ⟨b,proof⟩ := (coverageIff h).mp book.coverage x
  rw [only _ (contained book.actual proof)] at proof
  refine ⟨proof,fun keep => forcedIff.trans ⟨?_,fun yes => ⟨_,proof,yes⟩⟩⟩
  rintro ⟨b,other,yes⟩
  exact only _ (contained book.actual other) ▸ yes

/-- A group that can sustain itself, without any substantial member.
No finiteness or choice of a single predecessor is required. -/
def Sustains (book : Account p N) (a : A) (group : X → Prop) :=
  ∀ x, group x → ¬ Substance f x ∧
    ∃ req, book.rules a x req ∧ ∀ z, req z → group z

def Survives (book : Account p N) (x : X) (a : A) :=
  ∃ group, Sustains book a group ∧ group x

theorem greatestWithoutSource (book : Account p N) :
    Revision book (fun _ => False) (Survives book) := by
  constructor
  · intro s sub a
    exact ⟨fun ⟨_,all,mem⟩ => ((all s mem).1 sub).elim,fun no => no.2.elim⟩
  intro x mode a
  constructor
  · rintro ⟨group,all,mem⟩
    obtain ⟨req,rule,use⟩ := (all _ mem).2
    exact ⟨_,rule,fun z hz => ⟨_,all,use z hz⟩⟩
  rintro ⟨req,rule,use⟩
  refine ⟨fun z => Survives book z a ∨ z = x,?_,.inr rfl⟩
  rintro z (⟨group,all,mem⟩ | rfl)
  · obtain ⟨other,supply,step,earlier⟩ := all z mem
    exact ⟨other,_,step,fun w hw => .inl ⟨_,all,earlier w hw⟩⟩
  exact ⟨mode,_,rule,fun w hw => .inl (use w hw)⟩

/-- Failure to force an expression is weaker than its disappearance
in every solution. The difference is exact. -/
theorem survivalIff :
    (∃ e, Revision book (fun _ => False) e ∧ e x a) ↔ Survives book x a := by
  constructor
  · rintro ⟨e,rev,hit⟩
    refine ⟨fun y => e y a,?_,hit⟩
    intro y hy
    have mode : ¬ Substance f y := fun s => ((rev.1 y s a).mp hy).2
    exact ⟨mode,(rev.2 y mode a).mp hy⟩
  exact fun yes => ⟨_,greatestWithoutSource book,yes⟩

theorem soleDerivation (book : Account p N) :
    (∀ keep, Forced book keep x ↔ keep a) ↔
      ∀ b, Generated p book.rules x b ↔ b = a := by
  constructor
  · intro all b
    exact ⟨fun gen => ((all (· = b)).mp (forcedIff.mpr ⟨_,gen,rfl⟩)).symm,
      fun eq => by
        obtain ⟨_,proof,rfl⟩ := forcedIff.mp ((all (· = b)).mpr eq.symm)
        exact proof⟩
  intro unique keep
  refine forcedIff.trans ⟨?_,fun yes => ⟨a,(unique _).mpr rfl,yes⟩⟩
  rintro ⟨b,other,yes⟩
  exact (unique b).mp other ▸ yes

/-- One can have indispensable resources that name no attribute.
No attribute, object or cause is designated by this premise. -/
def NeedsSome {expr : X → A → Prop} (d : Concepts f expr C) :=
  ∀ x, ¬ Substance f x → ∃ c, Requires d x c

theorem fromContrast {expr : X → A → Prop} {d : Concepts f expr C}
    (o : ThoughtForm.Operations X (C ⊕ Referent X A) K V)
    (reads : ∀ x, ¬ Substance f x → ThoughtForm.Discerns (d.form x) o x)
    (varies : ∀ x, ¬ Substance f x → ∃ c, ThoughtForm.Contrast o x c) : NeedsSome d := by
  intro x mode
  obtain ⟨c,diff⟩ := varies x mode
  exact ⟨c,ThoughtForm.requires (reads x mode) diff⟩

/-- Under I.10 and inheritance the cost of the existence of some
complete role assignment is exactly one indispensable resource per mode. -/
theorem coverageCost (h : Ground f) (p : Production f) (d : Concepts f p.express C)
    (present : Presentations d) (inheritance : Inherits d) :
    Nonempty (ExplanationBy d) ↔ NeedsSome d := by
  obtain ⟨g,r,causes⟩ := I.p18 h p
  constructor
  · rintro ⟨e⟩ x mode
    obtain ⟨role,via⟩ := e.coverage g x r.1.1.1 (causes x).1 mode
    exact ⟨_,e.a4 role x via⟩
  intro need
  refine ⟨⟨⟨fun role x => Requires d x (resource d role),fun _ _ => id⟩,?_⟩⟩
  intro _ x _ _ mode
  obtain ⟨a,hit⟩ := p.articulate x g r.1.1.1 (r.2 x).1
  obtain ⟨c,used⟩ := need x mode
  rw [keyOfNeed h d present inheritance mode hit used] at used
  exact ⟨.inl a,used⟩

/-- Partial explanations may omit the mode altogether. Quantifying
over them tests every role compatible with the role reading of A4.
The maximal assignment realizes each indispensable resource. -/
theorem possible {expr : X → A → Prop} (d : Concepts f expr C) (x) (role) :
    (∃ e : Roles d, e.via role x) ↔ Requires d x (resource d role) :=
  ⟨fun ⟨e,via⟩ => e.a4 role x via,fun need =>
    ⟨⟨fun r y => Requires d y (resource d r),fun _ _ => id⟩,need⟩⟩

def Alone {p : Production f} (book : Account p N) (d : Concepts f p.express C) (x : X) (a : A) :=
  Generated p book.rules x a ∧
  (∀ keep, Forced book keep x ↔ keep a) ∧
  (∀ role, (∃ e : Roles d, e.via role x) ↔ role = .inl a) ∧
  (∀ e : ExplanationBy d, ∀ role, e.via role x ↔ role = .inl a)

theorem isolate (h : Ground f) (book : Account p N)
    (present : Presentations d) (inheritance : Inherits d)
    (mode : ¬ Substance f x) (hit : p.express x a) (need : Requires d x (key d a))
    (identify : ∀ b, d.name b = d.name a → b = a) : Alone book d x a := by
  have only (b) (other : p.express x b) : b = a :=
    identify b (Sum.inl.inj (keyOfNeed h d present inheritance mode other need)).symm
  obtain ⟨gen,forced⟩ := channel h book only
  have unique (role) : (∃ e : Roles d, e.via role x) ↔ role = .inl a := by
    rw [possible]
    refine ⟨fun used => ?_,by rintro rfl; exact need⟩
    have eq := keyOfNeed h d present inheritance mode hit used
    cases role with
    | inl b => exact congrArg Sum.inl (identify b (Sum.inl.inj eq))
    | inr y => cases eq
  refine ⟨gen,forced,unique,?_⟩
  intro e role
  obtain ⟨g,r,causes⟩ := I.p18 h p
  obtain ⟨b,via⟩ := e.coverage g x r.1.1.1 (causes x).1 mode
  refine ⟨fun yes => (unique _).mp ⟨e.toRoles,yes⟩,fun eq => ?_⟩
  rw [eq,← (unique b).mp ⟨e.toRoles,via⟩]
  exact via

end Ethica.Proofs.II.SourceRoles

namespace Ethica.Proofs.II
open I EssenceProduction ProductiveNames SourceRoles

variable {X A W N C : Type} {f : Frame X A W}

/-- II.6. An explanation through an attribute is witnessed by an
I.25 derivation. We also obtain an assignment of explanatory roles
and uniqueness in every such assignment. -/
theorem p6 (h : Ground f) (p : Production f) (book : Account p N)
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    (need : NeedsSome d) (coherent : ∀ c, Coherent d book.rules c)
    (sep : Separated p book.rules) :
    ∃ g, Root f g ∧ Nonempty (ExplanationBy d) ∧
      ∀ x a, ¬ Substance f x → p.express x a →
        f.cause g x ∧ book.makes g x ∧ Requires d x (key d a) ∧ Alone book d x a := by
  obtain ⟨g,r,causes⟩ := I.p25 h p book.constitution book.unique book.makes book.transfer
    book.compose book.rules book.actual book.productive book.coverage
  refine ⟨g,r,(coverageCost h p d present inheritance).mpr need,?_⟩
  intro x a mode hit
  obtain ⟨c,used⟩ := need x mode
  rw [keyOfNeed h d present inheritance mode hit used] at used
  exact ⟨(causes x).1,(causes x).2,used,isolate h book present inheritance mode hit used
    fun b same => identifies (coherent _) sep same rfl⟩

/-- The second demonstration of II.5 needs only the family of
thoughts. In particular, it does not need coverage of all objects or
a role assignment for modes outside the family. -/
theorem throughThought (h : Ground f) (p : Production f) (book : Account p N)
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    {family : X → Prop} {thought : C} (mental : Particulars d family thought)
    (coherent : Coherent d book.rules thought) (sep : Separated p book.rules) :
    ∃ g a, Root f g ∧ AttributeOf d g family thought a ∧
      ∀ y, family y → f.cause g y ∧ book.makes g y ∧ Alone book d y a ∧
        ∀ e : Roles d, ∀ obj, ¬ e.via (.inr obj) y := by
  obtain ⟨g,a,r,common,attr⟩ := II.p1 h p book d present inheritance mental coherent sep
  refine ⟨g,a,r,attr,?_⟩
  intro y mem
  obtain ⟨_,cause,makes,_⟩ := common.2.2.2.2 y mem
  obtain ⟨mode,need⟩ := mental.2 y mem
  have hit := ((attr.2.2.2.2 y mem).2 a).mpr rfl
  have used : Requires d y (key d a) := by rw [key,attr.2.1]; exact need
  have alone := isolate h book present inheritance mode hit used
    (fun b same => identifies coherent sep (same.trans attr.2.1) attr.2.1)
  exact ⟨cause,makes,alone,fun e obj via => by cases (alone.2.2.1 _).mp ⟨e,via⟩⟩

open Conception Formation
variable {H Act K V : Type} {m : Mechanism f Act K V} {t : History f H Act}

/-- II.5. The first demonstration supplies actual thoughts of the
source and of its products. The second covers *every* thought, including
any idea of an attribute. Even the divine referent is excluded in
its capacity as object, while God causes the very same idea. -/
theorem p5 (h : Ground f) (p : Production f) (book : Account p N)
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    {family : X → Prop} {thought : C} (mental : Particulars d family thought)
    (coherent : Coherent d book.rules thought) (sep : Separated p book.rules)
    (object : X → X) (formation : FormationLaw book m family object)
    (calendar : Calendar t) (law : Enacts t m) (closed : ClosedAnswers m.test) :
    ∃ g a, ∃ idea : X → X, Root f g ∧ AttributeOf d g family thought a ∧
      (∀ y, family y → f.cause g y ∧ book.makes g y ∧ Alone book d y a ∧
        ∀ e : Roles d, ∀ obj, ¬ e.via (.inr obj) y) ∧
      (∀ x, family (idea x) ∧ object (idea x) = x ∧ Necessary f (idea x) ∧
        (∀ w, Acting t w (idea x)) ∧
        Unfolds book m (book.constitution.essence g) family object (idea g) x (idea x) ∧
        f.cause g (idea x) ∧ ∀ e : Roles d, ¬ e.via (.inr (.inl x)) (idea x)) := by
  obtain ⟨g,a,r,attr,all⟩ := throughThought h p book d present inheritance mental coherent sep
  obtain ⟨s,_,idea,rs,_,_,each,_⟩ :=
    II.p3 h p book d present inheritance mental coherent sep object formation calendar law closed
  rw [r.1.2 s rs.1.1.1] at each
  refine ⟨g,a,idea,r,attr,all,?_⟩
  intro x
  obtain ⟨mem,rep,_,_,necessary,active,_,line⟩ := each x
  obtain ⟨cause,_,_,exclude⟩ := all _ mem
  exact ⟨mem,rep,necessary,active,line,cause,fun e => exclude e _⟩

end Ethica.Proofs.II
