import Ethica.Proofs.Aspects

namespace Ethica.Proofs.II.ProductiveNames
open I EssenceProduction

variable {X A W C : Type} {f : Frame X A W} {p : Production f} {r : Rules X A}
  {a b : A} {x : X}

/-- Each entry can be justified by further entries, possibly forever. -/
def Supported (p : Production f) (r : Rules X A) (e : X → A → Prop) :=
  (∀ s, Substance f s → ∀ a, e s a → p.express s a) ∧
  ∀ x, ¬ Substance f x → ∀ a,
    e x a → ∃ req, r a x req ∧ ∀ y, req y → e y a

def Possible (p : Production f) (r : Rules X A) (x : X) (a : A) :=
  ∃ e, Supported p r e ∧ e x a

theorem upper {e : X → A → Prop} (sol : Solution p r e) (hit : e x a) : Possible p r x a :=
  ⟨e,⟨fun s sub b => (sol.1 s sub b).mp,fun y mode b => (sol.2 y mode b).mp⟩,hit⟩

theorem widest : Solution p r (Possible p r) := by
  constructor
  · intro s sub a
    exact ⟨fun ⟨_,support,hit⟩ => support.1 s sub a hit,
      fun hit => upper least (.source sub hit)⟩
  intro x mode a
  constructor
  · rintro ⟨e,support,yes⟩
    obtain ⟨req,rule,use⟩ := support.2 x mode a yes
    exact ⟨_,rule,fun z h => ⟨e,support,use z h⟩⟩
  rintro ⟨req,rule,inputs⟩
  refine ⟨fun y b => Possible p r y b ∨ (y = x ∧ b = a),⟨?_,?_⟩,.inr ⟨rfl,rfl⟩⟩
  · rintro s sub b (⟨_,ok,yes⟩ | ⟨rfl,rfl⟩)
    · exact ok.1 _ sub _ yes
    exact (mode sub).elim
  · rintro y my b (⟨e,ok,yes⟩ | ⟨rfl,rfl⟩)
    · obtain ⟨_,law,hit⟩ := ok.2 _ my _ yes
      exact ⟨_,law,fun z use => .inl ⟨e,ok,hit z use⟩⟩
    exact ⟨_,rule,fun z use => .inl (inputs z use)⟩

open Classical

/-- Each rule uses just one attribute. Choose the least solution there
and the greatest solution everywhere else. -/
theorem mix (a : A) :
    Solution p r (fun x b => if b = a then Generated p r x b else Possible p r x b) := by
  constructor
  · intro s sub b
    simp only
    split
    · exact least.1 s sub b
    exact widest.1 s sub b
  intro y mode b
  by_cases same : b = a
  · simp only [ite_eq_left same]
    exact least.2 y mode b
  simp only [ite_eq_right same]
  exact widest.2 y mode b

/-- The exact cost of requiring I.16 growth in every solution. -/
theorem growthIff :
    (∀ e, Solution p r e → FiniteGrowth e) ↔
    ∀ (prior : List A) a, a ∉ prior →
      ∃ x, Generated p r x a ∧ ∀ b ∈ prior, ¬ Possible p r x b := by
  constructor
  · intro all prior a fresh
    obtain ⟨x,hit,omitted⟩ := (freshIff _).mp (all _ (mix a)) prior a fresh
    refine ⟨x,by simpa using hit,fun b mem => ?_⟩
    have ne : b ≠ a := fun eq => fresh (eq ▸ mem)
    simpa [ne] using omitted b mem
  intro sep e sol
  apply (freshIff _).mpr
  intro prior a fresh
  obtain ⟨x,hit,omitted⟩ := sep prior a fresh
  exact ⟨x,contained sol hit,fun b mem yes => omitted b mem (upper sol yes)⟩

/-- Every sufficient supply for a remains sufficient for b. This
compares local rules, including ones that never actually fire. -/
def Copies (p : Production f) (r : Rules X A) (a b : A) :=
  (∀ s, Substance f s → p.express s a → p.express s b) ∧
  ∀ x, ¬ Substance f x → ∀ req, r a x req →
    ∃ req', r b x req' ∧ ∀ z, req' z → req z

theorem copy (compatible : Copies p r a b) (hit : Generated p r x a) :
    Generated p r x b := by
  induction hit with
  | source sub h => exact .source sub (compatible.1 _ sub h)
  | apply mode rule _ ih =>
    obtain ⟨_,law,incl⟩ := compatible.2 _ mode _ rule
    exact .apply mode law fun z use => ih z (incl z use) compatible

/-- Every applicable rule for a member needs a member of this group. -/
def Dependent (p : Production f) (r : Rules X A) (a : A) (group : X → Prop) :=
  (∃ x, group x) ∧
  ∀ x, group x → ¬ Substance f x ∧ p.express x a ∧
    ∀ req, r a x req → (∀ z, req z → p.express z a) → ∃ z, req z ∧ group z

theorem regress (sol : Solution p r p.express)
    (same : Copies p r a b) (growth : FiniteGrowth p.express) (ne : a ≠ b) :
    Dependent p r a (fun x => p.express x a ∧ ¬ p.express x b) := by
  obtain ⟨x,yes,no⟩ := (freshIff _).mp growth [b] a (by simp [ne])
  refine ⟨⟨x,yes,no b (by simp)⟩,?_⟩
  rintro y ⟨hit,missing⟩
  have mode : ¬ Substance f y := fun s => missing (same.1 y s hit)
  refine ⟨mode,hit,?_⟩
  intro req step real
  obtain ⟨alt,rule,subset⟩ := same.2 _ mode _ step
  apply Classical.byContradiction
  intro none
  exact missing ((sol.2 y mode b).mpr ⟨_,rule,fun z hz => Classical.byContradiction
    fun fails => none ⟨z,subset z hz,real z (subset z hz),fails⟩⟩)

theorem missingIff (sol : Solution p r p.express) (hit : p.express x a) :
    ¬ Generated p r x a ↔ ∃ group, group x ∧ Dependent p r a group := by
  constructor
  · intro gap
    refine ⟨fun z => p.express z a ∧ ¬ Generated p r z a,⟨hit,gap⟩,⟨x,hit,gap⟩,?_⟩
    rintro y ⟨yes,no⟩
    have mode : ¬ Substance f y := fun sub => no (.source sub yes)
    refine ⟨mode,yes,?_⟩
    intro req rule real
    exact Classical.byContradiction fun none =>
      no (.apply mode rule fun z h => Classical.byContradiction fun fails =>
        none ⟨z,h,real z h,fails⟩)
  rintro ⟨group,member,_,dep⟩ der
  clear hit
  induction der with
  | source sub _ => exact (dep _ member).1 sub
  | apply mode rule inputs ih =>
    obtain ⟨z,use,inside⟩ := (dep _ member).2.2 _ rule fun y h => contained sol (inputs y h)
    exact ih z use inside dep

/-- A basic concept specifies which supplies suffice. Only the
attributes bearing this particular name are compared. -/
def Coherent (d : Concepts f p.express C) (r : Rules X A) (c : C) :=
  ∀ a b, d.name a = c → d.name b = c → Copies p r a b

def Separated (p : Production f) (r : Rules X A) :=
  ∀ a b, (∀ x, Generated p r x a ↔ Generated p r x b) → a = b

theorem separates (growth : FiniteGrowth (Generated p r)) : Separated p r := by
  intro a b same
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,hit,no⟩ := (freshIff _).mp growth [b] a (by simp [ne])
  exact no b (by simp) ((same x).mp hit)

theorem identifies {d : Concepts f p.express C} {c : C}
    (coherent : Coherent d r c) (sep : Separated p r)
    (left : d.name a = c) (right : d.name b = c) : a = b :=
  sep a b fun _ => ⟨copy (coherent a b left right),copy (coherent b a right left)⟩

/-- For arbitrary names, once the effects already separate attributes,
coherence has the entire cost of local name recognition. -/
theorem cost {d : Concepts f p.express C} {c : C} (sep : Separated p r) :
    Coherent d r c ↔ ∀ a b, d.name a = c → d.name b = c → a = b := by
  refine ⟨fun ok _ _ => identifies ok sep,?_⟩
  intro unique a b ha hb
  rw [unique a b ha hb]
  exact ⟨fun _ _ => id,fun _ _ _ rule => ⟨_,rule,fun _ => id⟩⟩

/-- An alternative to arbitrary labels. Describe a way of producing
things by its source expressions and the supplies it accepts for
modes. No comparison between attributes enters this description. -/
def meaning (p : Production f) (r : Rules X A) (a : A) (x : X) (u : X → Prop) :=
  (Substance f x ∧ p.express x a) ∨
    (¬ Substance f x ∧ ∃ req, r a x req ∧ ∀ z, req z → u z)

theorem meaningIff : meaning p r a = meaning p r b ↔ Copies p r a b ∧ Copies p r b a := by
  have forward {i j} (eq : meaning p r i = meaning p r j) : Copies p r i j := by
    constructor
    · intro s sub hit
      have label : meaning p r i s (fun _ => False) := .inl ⟨sub,hit⟩
      rw [eq] at label
      exact (label.resolve_right fun bad => bad.1 sub).2
    intro x mode req rule
    have label : meaning p r i x req := .inr ⟨mode,req,rule,fun _ => id⟩
    rw [eq] at label
    exact (label.resolve_left fun bad => mode bad.1).2
  have move {i j} (sim : Copies p r i j) {y u} : meaning p r i y u → meaning p r j y u := by
    rintro (⟨sub,hit⟩|⟨mode,req,rule,all⟩)
    · exact .inl ⟨sub,sim.1 _ sub hit⟩
    obtain ⟨_,law,incl⟩ := sim.2 _ mode _ rule
    exact .inr ⟨mode,_,law,fun z h => all z (incl z h)⟩
  exact ⟨fun eq => ⟨forward eq,forward eq.symm⟩,fun both =>
    funext fun _ => funext fun _ => propext ⟨move both.1,move both.2⟩⟩

theorem byMeaning {d : Concepts f p.express (X → (X → Prop) → Prop)}
    (named : d.name = meaning p r) (c) : Coherent d r c := by
  intro a b ha hb
  rw [named] at ha hb
  exact (meaningIff.mp (ha.trans hb.symm)).1

variable {N : Type} {family : X → Prop} {c : C}

/-- What the argument establishes before the question of exclusivity.
Every attribute with the specified concept works for every member.
In particular, that concept names at least one real attribute. -/
def Common (book : Account p N) (d : Concepts f p.express C)
    (family : X → Prop) (c : C) (g : X) (a : A) :=
  f.has g a ∧ d.name a = c ∧ EternalAspect f g a ∧ InfiniteInKind f g ∧
  ∀ x, family x → ModeOf f x g ∧ f.cause g x ∧ book.makes g x ∧
    ∀ b, (p.express x b ↔ d.name b = c) ∧
      (d.name b = c → ∀ e, Solution p book.rules e → e x b)

theorem shared (h : Ground f) (p : Production f) (book : Account p N)
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    (instances : Particulars d family c) (coherent : Coherent d book.rules c) :
    ∃ g a, Root f g ∧ Common book d family c g a := by
  obtain ⟨g,r,causes⟩ := p25 h p book.constitution book.unique book.makes book.transfer
    book.compose book.rules book.actual book.productive book.coverage
  obtain ⟨s,rs,always,_⟩ := coverageOnly h p.express p.articulate
  rw [r.1.2 s rs.1.1.1] at always
  have name {x b} (hx : family x) (hit : p.express x b) : d.name b = c :=
    (Sum.inl.inj (keyOfNeed h d present inheritance (instances.2 x hx).1 hit
      (instances.2 x hx).2)).symm
  have available := (coverageIff h).mp book.coverage
  obtain ⟨y,hy⟩ := instances.1
  obtain ⟨a,der⟩ := available y
  refine ⟨g,a,r,r.1.1.2.1 a,name hy (contained book.actual der),
    fun w => ⟨always w,r.1.1.2.1 a⟩,r.1.1.2.2.2,?_⟩
  intro x hx
  have ne : x ≠ g := fun eq => (instances.2 x hx).1 (eq.symm ▸ r.1.1.1)
  refine ⟨⟨r.1.1.1,ne,(r.2 x).1,(r.2 x).2.1.resolve_left ne⟩,(causes x).1,(causes x).2,?_⟩
  intro b
  obtain ⟨i,proof⟩ := available x
  have label := name hx (contained book.actual proof)
  have build (hb : d.name b = c) := copy (coherent i b label hb) proof
  exact ⟨⟨name hx,fun hb => contained book.actual (build hb)⟩,
    fun hb _ sol => contained sol (build hb)⟩

/-- Only the fibre of the proposed concept needs to be a singleton.
The other attributes can remain indistinguishable. -/
theorem exclusiveIff {book : Account p N} {d : Concepts f p.express C} {g : X}
    (common : Common book d family c g a) (someMember : ∃ x, family x) :
    AttributeOf d g family c a ↔ ∀ b, d.name b = c → b = a := by
  obtain ⟨has,label,eternal,infinite,all⟩ := common
  constructor
  · rintro ⟨_,_,_,_,only⟩ b hb
    obtain ⟨x,hx⟩ := someMember
    exact ((only x hx).2 b).mp (((all x hx).2.2.2 b).1.mpr hb)
  intro unique
  refine ⟨has,label,eternal,infinite,fun x hx => ⟨(all x hx).1,fun b => ?_⟩⟩
  rw [((all x hx).2.2.2 b).1]
  exact ⟨unique b,fun eq => eq.symm ▸ label⟩

end Ethica.Proofs.II.ProductiveNames

namespace Ethica.Proofs.II
open I EssenceProduction ProductiveNames

variable {X A W C N : Type} {f : Frame X A W}

/-- II.1. Separate a concept common to all the thoughts from
the stronger identification of a unique attribute of expression. -/
theorem p1 (h : Ground f) (p : Production f) (book : Account p N)
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    {thoughts : X → Prop} {thought : C} (mental : Particulars d thoughts thought)
    (coherent : Coherent d book.rules thought) (sep : Separated p book.rules) :
    ∃ g a, Root f g ∧ Common book d thoughts thought g a ∧ AttributeOf d g thoughts thought a := by
  obtain ⟨g,a,r,common⟩ := shared h p book d present inheritance mental coherent
  exact ⟨g,a,r,common,(exclusiveIff common mental.1).mpr fun _ hb =>
    identifies coherent sep hb common.2.1⟩

/-- II.2 applies precisely the same argument to the other family,
keeping one and the same production of essences. -/
theorem p2 (h : Ground f) (p : Production f) (book : Account p N)
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    {thoughts bodies : X → Prop} {thought extension : C}
    (mental : Particulars d thoughts thought) (physical : Particulars d bodies extension)
    (thinking : Coherent d book.rules thought) (extended : Coherent d book.rules extension)
    (sep : Separated p book.rules) (different : thought ≠ extension) :
    ∃ g a b, Root f g ∧ Common book d thoughts thought g a ∧ Common book d bodies extension g b ∧
      AttributeOf d g thoughts thought a ∧ AttributeOf d g bodies extension b ∧ a ≠ b := by
  obtain ⟨g,a,r,mind,ma⟩ := p1 h p book d present inheritance mental thinking sep
  obtain ⟨s,b,rs,body,ba⟩ := p1 h p book d present inheritance physical extended sep
  rw [r.1.2 s rs.1.1.1] at body ba
  exact ⟨g,a,b,r,mind,body,ma,ba,fun eq =>
    different (ma.2.1.symm.trans ((congrArg d.name eq).trans ba.2.1))⟩

end Ethica.Proofs.II
