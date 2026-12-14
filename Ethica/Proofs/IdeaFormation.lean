import Ethica.Proofs.ProductiveNames
import Ethica.Proofs.Conception
import Ethica.Proofs.Ideas

namespace Ethica.Proofs.II.Formation
open I EssenceProduction Conception

variable {X A W H N Act K V : Type} {f : Frame X A W} {p : Production f} {r : Rules X A}
  {m : Mechanism f Act K V} {c : Constitution f N} {n : N}
  {family : X → Prop} {object : X → X} {x : X}

def Available (c : Constitution f N) (m : Mechanism f Act K V) (n : N)
    (family : X → Prop) (object : X → X) (x : X) :=
  ∃ y, family y ∧ object y = x ∧ Proof c m n y

/-- A represented object can be analysed if each usable explanation
of it has at least one input in the same range of representation. -/
def Back (p : Production f) (r : Rules X A) (seen : X → Prop) :=
  ∀ a x req, ¬ Substance f x → r a x req → (∀ z, req z → p.express z a) →
    seen x → ∃ z, req z ∧ seen z

def Forward (p : Production f) (r : Rules X A) (seen : X → Prop) :=
  ∀ a x req, ¬ Substance f x → r a x req → (∀ z, req z → p.express z a) →
    (∀ z, req z → seen z) → seen x

variable {book : Account p N} {seen : X → Prop}

/-- Descend along a derivation supplied by the coverage argument of
I.25. Choosing just any sequence of causes could lead to a regress. -/
theorem analyze (h : Ground f) (book : Account p N) {g} (root : Root f g)
    (seed : ∃ x, seen x) (back : Back p book.rules seen) : seen g := by
  obtain ⟨x,hit⟩ := seed
  obtain ⟨a,der⟩ := (coverageIff h).mp book.coverage x
  induction der with
  | source sub _ => exact root.1.2 _ sub ▸ hit
  | apply mode rule inputs ih =>
    obtain ⟨z,used,yes⟩ := back _ _ _ mode rule
      (fun y hy => contained book.actual (inputs y hy)) hit
    exact ih z used yes

/-- The two directions of closure taken together with nonemptiness
cost the full range. A local account of synthesis is therefore needed. -/
theorem allIff (h : Ground f) (book : Account p N) :
    (∀ x, seen x) ↔ (∃ x, seen x) ∧ Back p book.rules seen ∧ Forward p book.rules seen := by
  obtain ⟨g,root⟩ := I.root h
  constructor
  · intro all
    refine ⟨⟨g,all g⟩,?_,fun _ x _ _ _ _ _ => all x⟩
    intro a x req mode rule use _
    obtain ⟨z,used,_⟩ := book.productive a x req mode rule use
    exact ⟨z,used,all z⟩
  rintro ⟨seed,back,forward⟩ x
  obtain ⟨a,der⟩ := (coverageIff h).mp book.coverage x
  induction der with
  | source sub _ => exact (root.1.2 _ sub).symm ▸ analyze h book root seed back
  | apply mode rule inputs ih =>
    exact forward _ _ _ mode rule (fun y hy => contained book.actual (inputs y hy)) ih

/-- A response at a new representative can count on the selected
ideas of the inputs it actually consults. The finite test ranges over
all offers, including offers never recorded in a history. -/
def Ready (c : Constitution f N) (m : Mechanism f Act K V) (n : N)
    (y : X) (req : X → Prop) (i : X → X) :=
  (∀ g, c.essence g = n → m.enabled g y) ∧
  ∀ g, c.essence g = n → ∀ ks (offers : X → Act → Prop),
    (∀ z, req z → Asked m ks y (i z) → ∃ a, offers (i z) a) →
    ∃ a, ∀ k ∈ ks, m.test a k = m.answer g y k (table m offers)

def Lift (book : Account p N) (m : Mechanism f Act K V) (n : N)
    (family : X → Prop) (object : X → X) :=
  ∀ a x req, ¬ Substance f x → book.rules a x req → (∀ z, req z → p.express z a) →
    ∀ i : X → X, (∀ z, req z → family (i z) ∧ object (i z) = z) →
      ∃ y, family y ∧ object y = x ∧ Ready book.constitution m n y req i

theorem advance {y req i}
    (fit : Ready c m n y req i) (previous : ∀ z, req z → Proof c m n (i z)) :
    Proof c m n y := by
  refine .byInputs fit.1 (fun ks v => Asked m ks y v ∧ ∃ z, req z ∧ i z = v)
    (fun _ _ h => h.1) ?_ ?_
  · rintro _ _ ⟨_,z,h,rfl⟩
    exact previous z h
  exact fun g hg ks offers all => fit.2 g hg ks offers fun z h ask => all _ ⟨ask,z,h,rfl⟩

/-- What the local test costs in terms of the range of contents. -/
theorem Lift.forward (lift : Lift book m n family object) :
    Forward p book.rules (Available book.constitution m n family object) := by
  intro a x req mode rule actual earlier
  have pick (z) : ∃ y, req z →
      family y ∧ object y = z ∧ Proof book.constitution m n y := by
    by_cases yes : req z
    · obtain ⟨y,hit⟩ := earlier z yes
      exact ⟨y,fun _ => hit⟩
    exact ⟨z,fun h => (yes h).elim⟩
  obtain ⟨i,chosen⟩ := Classical.axiomOfChoice pick
  obtain ⟨y,member,rep,fit⟩ := lift a x req mode rule actual i fun z hz =>
    ⟨(chosen z hz).1,(chosen z hz).2.1⟩
  exact ⟨y,member,rep,advance fit fun z hz => (chosen z hz).2.2⟩

/-- Once the product test is fixed, nonemptiness and the backwards
step together are equivalent to the full range of formable contents. -/
theorem cost (h : Ground f) (lift : Lift book m n family object) :
    let seen := Available book.constitution m n family object
    (∀ x, seen x) ↔ (∃ x, seen x) ∧ Back p book.rules seen := by
  intro seen
  rw [allIff h book]
  exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,lift.forward⟩⟩

/-- An objective derivation with one specified initial thought. A
step follows an I.25 rule with a response at the representative. The
relation does not assume the causal parallelism of II.7. -/
inductive Unfolds (book : Account p N) (m : Mechanism f Act K V) (n : N)
    (family : X → Prop) (object : X → X) (base : X) : X → X → Prop
  | start : Unfolds book m n family object base (object base) base
  | step {a x req i y} : ¬ Substance f x → book.rules a x req →
      (∀ z, req z → p.express z a) →
      (∀ z, req z → Unfolds book m n family object base z (i z)) →
      family y → object y = x → Ready book.constitution m n y req i →
      Unfolds book m n family object base x y

theorem Unfolds.atSource {base z} (der : Unfolds book m n family object base x z)
    (sub : Substance f x) : z = base := by
  cases der with
  | start => rfl
  | step mode => exact (mode sub).elim

theorem valid {base y} (initial : family base) (can : Proof book.constitution m n base)
    (der : Unfolds book m n family object base x y) :
    family y ∧ object y = x ∧ Proof book.constitution m n y := by
  induction der with
  | start => exact ⟨initial,rfl,can⟩
  | step _ _ _ _ member rep fit ih =>
    exact ⟨member,rep,advance fit fun z use => (ih z use).2.2⟩

theorem generate {base} (initial : family base) (can : Proof book.constitution m n base)
    (root : Root f (object base))
    (lift : Lift book m n family object)
    {a} (der : Generated p book.rules x a) :
    ∃ y, Unfolds book m n family object base x y := by
  induction der with
  | source sub _ =>
    rw [root.1.2 _ sub]
    exact ⟨_,.start⟩
  | @apply x a req mode rule inputs ih =>
    have pick (z) : ∃ y, req z → Unfolds book m n family object base z y := by
      by_cases yes : req z
      · obtain ⟨y,proof⟩ := ih z yes
        exact ⟨y,fun _ => proof⟩
      exact ⟨z,fun h => (yes h).elim⟩
    obtain ⟨i,chosen⟩ := Classical.axiomOfChoice pick
    have actual := fun z hz => contained book.actual (inputs z hz)
    obtain ⟨y,member,rep,fit⟩ := lift a x req mode rule actual i fun z hz =>
      let prev := valid initial can (chosen z hz)
      ⟨prev.1,prev.2.1⟩
    exact ⟨y,.step mode rule actual chosen member rep fit⟩

theorem failure :
    ¬ Available c m n family object x ↔
      ∃ group, Obstruction c m n group ∧ ∀ y, family y → object y = x → group y := by
  constructor
  · intro none
    refine ⟨fun y => ¬ Proof c m n y,?_,fun y member rep proof => none ⟨y,member,rep,proof⟩⟩
    intro y missing
    obtain ⟨s,blocked,inS⟩ := obstructionIff.mp missing
    obtain ⟨g,name,reason⟩ := blocked y inS
    refine ⟨g,name,reason.imp_right ?_⟩
    rintro ⟨ks,offers,all,fail⟩
    exact ⟨ks,offers,fun z ask yes =>
      all z ask fun inside => yes (fun proof => avoids blocked proof inside),fail⟩
  rintro ⟨_,blocked,all⟩ ⟨y,member,rep,proof⟩
  exact avoids blocked proof (all y member rep)

/-- Distinguish existence in a world from a record of an act.
Only the forward link is required at every history. -/
structure Calendar (t : History f H Act) where
  world : H → W
  cover : Function.Surjective world
  sound : ∀ i y a, t.acts i y a → f.holds (world i) y
  registered : ∀ i y a, t.acts i y a → t.present i y

/-- These are laws of formation under the source's essence. Neither
a total function from objects to ideas nor a presentation of the
source is given. -/
structure FormationLaw (book : Account p N) (m : Mechanism f Act K V)
    (family : X → Prop) (object : X → X) : Prop where
  seed : ∀ s, Substance f s →
    ∃ x, Available book.constitution m (book.constitution.essence s) family object x
  analysis : ∀ s, Substance f s → Back p book.rules
    (Available book.constitution m (book.constitution.essence s) family object)
  product : ∀ s, Substance f s →
    Lift book m (book.constitution.essence s) family object

variable {t : History f H Act}

theorem select (h : Ground f) (formation : FormationLaw book m family object)
    {g} (root : Root f g) :
    ∃ idea : X → X, ∀ x, family (idea x) ∧ object (idea x) = x ∧
      Proof book.constitution m (book.constitution.essence g) (idea x) ∧
      Unfolds book m (book.constitution.essence g) family object (idea g) x (idea x) := by
  obtain ⟨base,member,rep,can⟩ := analyze h book root
    (formation.seed _ root.1.1.1) (formation.analysis _ root.1.1.1)
  have der (x) : ∃ y, Unfolds book m (book.constitution.essence g) family object base x y := by
    obtain ⟨_,proof⟩ := (coverageIff h).mp book.coverage x
    exact generate member can (rep.symm ▸ root) (formation.product _ root.1.1.1) proof
  obtain ⟨idea,each⟩ := Classical.axiomOfChoice der
  have eq := (each g).atSource root.1.1.1
  refine ⟨idea,fun x => ?_⟩
  obtain ⟨mental,yes,proof⟩ := valid member can (each x)
  exact ⟨mental,yes,proof,eq.symm ▸ each x⟩

theorem live (h : Ground f) (p : Production f) (book : Account p N)
    (calendar : Calendar t) (law : Enacts t m) (closed : ClosedAnswers m.test)
    {g y : X} (root : Root f g)
    (can : Proof book.constitution m (book.constitution.essence g) y) :
    Necessary f y ∧ ∀ w, Acting t w y := by
  obtain ⟨s,r,_,_,power⟩ := I.p34 h p
  rw [root.1.2 s r.1.1.1] at power
  obtain ⟨necessary,all⟩ := I.p35 h p book.constitution book.unique
    ((power _ book.unique _).mpr rfl) can law closed calendar.world calendar.cover calendar.sound
  refine ⟨necessary,fun i => ?_⟩
  obtain ⟨a,yes⟩ := all i
  exact ⟨calendar.registered i _ _ yes,a,yes⟩

def Content (p : Production f) (family : X → Prop) (object : X → X) (y z : X) (b : A) :=
  f.needs (object z) (object y) ∧ family z ∧ p.express (object z) b

theorem range (p : Production f) (i : X → X)
    (represented : ∀ x, family (i x) ∧ object (i x) = x)
    {g} (all : ∀ x, f.needs x g) (ways : ManyWays p.express (f.has g)) :
    ManyWays (Content p family object (i g)) (f.has g) := by
  obtain ⟨attrs,xs,diff,distinct,hits,extra⟩ := ways
  refine ⟨attrs,fun n => i (xs n),diff,?_,?_,?_⟩
  · intro u v eq
    exact distinct _ _ ((represented _).2.symm.trans ((congrArg object eq).trans (represented _).2))
  · intro j
    refine ⟨(hits j).1,?_,(represented _).1,?_⟩
    · rw [(represented _).2,(represented _).2]
      exact all _
    rw [(represented _).2]
    exact (hits j).2
  intro u v lt hit
  have yes := hit.2.2
  rw [(represented _).2] at yes
  exact extra u v lt yes

end Ethica.Proofs.II.Formation

namespace Ethica.Proofs.II

open I EssenceProduction Conception Formation ProductiveNames
variable {X A W H N Act K V : Type} {f : Frame X A W} {m : Mechanism f Act K V}
  {t : History f H Act} {family : X → Prop}

/-- II.3. Every selected presentation has a derivation beginning
at one and the same idea of the source. Its necessity concerns the
idea, even for an object that is absent in some world. -/
theorem p3 {C : Type} (h : Ground f) (p : Production f) (book : Account p N)
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    {thought : C} (mental : Particulars d family thought)
    (coherent : Coherent d book.rules thought) (sep : Separated p book.rules)
    (object : X → X) (formation : FormationLaw book m family object)
    (calendar : Calendar t) (law : Enacts t m) (closed : ClosedAnswers m.test) :
    ∃ g a, ∃ idea : X → X, Root f g ∧ AttributeOf d g family thought a ∧
      book.constitution.essence (object (idea g)) = book.constitution.essence g ∧
      (∀ x, family (idea x) ∧ object (idea x) = x ∧ f.inside (idea x) g ∧
        p.express (idea x) a ∧ Necessary f (idea x) ∧ (∀ w, Acting t w (idea x)) ∧
        f.needs (object (idea x)) (object (idea g)) ∧
        Unfolds book m (book.constitution.essence g) family object (idea g) x (idea x)) ∧
      (FiniteGrowth p.express → ManyWays (Content p family object (idea g)) (f.has g)) := by
  obtain ⟨g,a,r,_,attr⟩ := II.p1 h p book d present inheritance mental coherent sep
  obtain ⟨i,all⟩ := select h formation r
  obtain ⟨s,rs,_,_,many⟩ := I.p16 h p.express
  obtain ⟨z,rz,causes⟩ := I.p18 h p
  rw [r.1.2 s rs.1.1.1] at many
  rw [r.1.2 z rz.1.1.1] at causes
  have needs (x) := h.cognition _ _ (causes x).1
  refine ⟨g,a,i,r,attr,congrArg _ (all g).2.1,?_,fun growth =>
    Formation.range p i (fun x => ⟨(all x).1,(all x).2.1⟩) needs (many growth)⟩
  intro x
  obtain ⟨member,rep,proof,line⟩ := all x
  obtain ⟨necessary,active⟩ := live h p book calendar law closed r proof
  refine ⟨member,rep,(r.2 _).1,((attr.2.2.2.2 _ member).2 a).mpr rfl,
    necessary,active,?_,line⟩
  rw [rep,(all g).2.1]
  exact needs _

end Ethica.Proofs.II
