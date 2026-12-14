import Ethica.Proofs.InTheObject
import Ethica.Proofs.OtherObjects
import Ethica.Proofs.Contribution

namespace Ethica.Proofs.II.ConstituentBody
open I Acting Determination EssenceProduction Contribution ConstitutiveActs InTheObject
  OtherObjects III.EssentialInputs

variable {X A W T Act K D N : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body x e : X} {now : W}
  {book : Account p N} {clock : Clock i q part}

/-- The production rules may consult substance. Among modes, their
verdict on admissible supplies is fixed by the inputs to which the
product is sensitive. No requirement that a particular input matter. -/
def Reads (book : Account p N) (m : Mechanism f Act K D) :=
  ∀ a y, ¬ Substance f y → ∀ u v, Contribution.Prior p book.rules a y u →
    Contribution.Prior p book.rules a y v →
    (∀ z, (Substance f z ∨ ∃ j k, sensitive m (z,j) (y,k)) → (u z ↔ v z)) →
    (step book.rules a y u ↔ step book.rules a y v)

/-- Locality for I.36 follows. Every consultation that can change
the answer is causal and I.18 supplies the source. -/
theorem localOfReads (h : Ground f) (read : Reads book m) : Local p book.rules := by
  obtain ⟨g,r,all⟩ := I.p18 h p
  intro a y mode u v left right agree
  apply read a y mode u v left right
  rintro z (sub|⟨j,k,change⟩)
  · rw [r.1.2 z sub]
    exact agree g (all y).1
  exact agree z (m.causal _ _ (necessary change))

theorem detectedInput (read : Reads book m) (mode : ¬ Substance f x)
    {a : A} (hit : ContributionAt p book.rules x e a) :
    ∃ j k, sensitive m (x,j) (e,k) := by
  obtain ⟨target,u,prior,yes,no⟩ := hit
  apply Classical.byContradiction
  intro none
  apply no
  refine (read _ _ target u _ prior (fun z h => prior z h.1) ?_).mp yes
  intro z known
  exact ⟨fun here => ⟨here,fun eq => (eq ▸ known : Substance f x ∨
    ∃ j k, sensitive m (x,j) (e,k)).elim mode none⟩,And.left⟩

/-- Laws of the one dated history used by II.12. Occurrence somewhere
is a further condition. I.36 alone gives no date for the effect. -/
structure Exercises (i : Ideas f) (q : Scope f T)
    (t : History f (W × T) Act) (m : Mechanism f Act K D) : Prop where
  law : Governed t m
  dates : Dates q t
  positive : ∀ v y b, t.acts v y b → Supplied t m v y
  reflects : IdeaInputs.Reflects i m
  somewhere : ∀ y, ¬ Substance f y → ∃ v u, q.present y v u

/-- A constitutive object is the referent of a persistent act.
Allow several such acts until the argument has excluded rivals. -/
def Object (clock : Clock i q part) (person x : X) :=
  Essential f clock.occurs person part (i.idea x)

/-- II.A5 applies to the effect, whose idea draws on a persistent
act of this person. Both permitted attributes remain possible. -/
def TwoKinds (clock : Clock i q part) (person : X) (m : Mechanism f Act K D) :=
  ∀ x, Object clock person x → ∀ e, ¬ Substance f e →
    ∀ v u, Happens q m v u (i.idea x) (i.idea e) → Allowed i e

/-- An indispensable production of I.36 has an actual occasion at
which the corresponding mental input matters. The occasion may be
different from the one at which the person was first given. -/
theorem perceived (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (live : f.holds now person)
    (away : ∃ v, ¬ f.holds v person) (obj : Object clock person x) :
    ∃ e a v u, ¬ Substance f e ∧ f.cause x e ∧ f.needs e x ∧
      p.express x a ∧ p.express e a ∧ ContributionAt p book.rules x e a ∧
      Happens q m v u x e ∧ Happens q m v u (i.idea x) (i.idea e) := by
  obtain ⟨gap,same⟩ := clock.presence away obj
  obtain ⟨_,_,_,all⟩ := I.p36 h p book (localOfReads h read) minimal
  obtain ⟨e,a,edge,need,hx,he,_,_,_,route⟩ := all now x ((same now).mpr live)
  have hit := (route gap.limited.1).2
  obtain ⟨v,u,current⟩ := ex.somewhere e hit.1
  have event : Happens q m v u x e := ⟨current,detectedInput read gap.limited.1 hit⟩
  have mental := (contribution h book ex.law ex.dates ex.positive ex.reflects
    clock.dates gap event).2.1
  exact ⟨e,a,v,u,hit.1,edge,need,hx,he,hit,event,mental⟩

/-- Attribute assignment is needed at the two ends of a contribution.
In particular a causal arrow alone does not identify its attribute. -/
def Typed (book : Account p N) (i : Ideas f) (domain : X → Prop) :=
  ∀ x, domain x → ∀ y a, ContributionAt p book.rules x y a →
    p.express x a → p.express y a → i.aspect x = a ∧ i.aspect y = a

theorem allowed (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (live : f.holds now person)
    (away : ∃ v, ¬ f.holds v person) {domain : X → Prop}
    (typed : Typed book i domain) (a5 : TwoKinds clock person m)
    (obj : Object clock person x) (eligible : domain x) : Allowed i x := by
  obtain ⟨y,a,v,u,mode,_,_,hx,hy,hit,_,mental⟩ :=
    perceived h book minimal read ex live away obj
  obtain ⟨left,right⟩ := typed x eligible y a hit hx hy
  unfold Allowed
  rw [left,← right]
  exact a5 x obj y mode v u mental

/-- II.A4 read at each living state. Some idea of a bodily
affection draws on one of this person’s acts. The body contributes
to the affection. Neither the body nor the affection is assumed
present at the chosen instant. -/
def Sensation (clock : Clock i q part) (m : Mechanism f Act K D) (person body : X) :=
  ∀ v, f.holds v person → ∃ e y, part y ∧ Happens q m v (clock.time v) y (i.idea e) ∧
    ∃ j k, sensitive m (body,j) (e,k)

theorem embodied (ex : Exercises i q t m) (a4 : Sensation clock m person body)
    (v) (alive : f.holds v person) : clock.occurs v body := by
  obtain ⟨e,_,_,active,j,k,hit⟩ := a4 v alive
  have requiresBody := requires ex.dates ex.positive hit v (clock.time v)
  apply Classical.byContradiction
  intro gone
  have gap : Apart q e := ⟨v,clock.time v,mt requiresBody gone,fun g s => clock.sources g s v⟩
  exact gone (requiresBody ((clock.dates.agreement gap.limited v _).mpr active.1))

/-- Separate competing individuals only in the two kinds admitted by
II.A5. No condition on the observer's information or on shared effects. -/
def Independent (clock : Clock i q part) (domain : X → Prop) (body : X) :=
  ∀ x, domain x → Allowed i x → x ≠ body →
    ∃ v, f.holds v x ∧ ¬ clock.occurs v body

/-- Measure how strong the separation premise is. It already
excludes even an occasional constituent idea of a rival in the two
kinds. The production argument is needed to get into those kinds. -/
theorem excludesOptional (ex : Exercises i q t m) (a4 : Sensation clock m person body)
    (thinks : Thinking f clock.occurs person part) {domain : X → Prop}
    (free : Independent clock domain body) (act : part (i.idea x))
    (eligible : domain x) (kind : Allowed i x) : x = body := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨v,here,gone⟩ := free x eligible kind ne
  have occurs := clock.entries x act v
    (clock.dates.complete x v _ ((clock.objects x act v).mpr here))
  exact gone (embodied ex a4 v ((thinks v).mpr ⟨_,act,occurs⟩))

/-- Conditions of II.11 before uniqueness is imposed. -/
structure Life (p : Production f) (clock : Clock i q part) (now : W) (person : X) : Prop where
  live : f.holds now person
  away : ∃ v, ¬ f.holds v person
  thinks : Thinking f clock.occurs person part
  mental : ∀ y, part y → p.express y i.thought
  dep : Dependence i clock.occurs part
  small : FiniteState f clock.occurs person part
  reduce : Reduce f clock.occurs person part

theorem unique (life : Life p clock now person)
    (each : ∀ x, Object clock person x → x = body) :
    Distinguish i clock.occurs person part := by
  apply (uniqueIff life.thinks life.dep).mpr
  have fixed (y) (base : Essential f clock.occurs person part y) : y = i.idea body := by
    have eq := ConstitutiveActs.idea life.thinks life.dep base
    have obj : Object clock person (i.object y) := by unfold Object; rwa [eq]
    exact eq.symm.trans (congrArg i.idea (each _ obj))
  exact fun y z one two => (fixed y one).trans (fixed z two).symm

end Ethica.Proofs.II.ConstituentBody

namespace Ethica.Proofs.II
open I EssenceProduction Contribution ConstitutiveActs ConstituentBody
variable {X A W T Act K D N : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body : X} {now : W} {clock : Clock i q part}

/-- II.13 for all persistent constituents, without assuming the
uniqueness premise of II.11. The attribute of the designated body
is given. The persistent idea and its actual object are derived. -/
theorem p13 (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ x, Object clock person x → domain x)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body) :
    (∀ x, Object clock person x ↔ x = body) ∧
    (∀ z, Initial clock.occurs part now z ↔ z = i.idea body) ∧
    f.holds now body ∧ i.aspect body = i.extension ∧
    ∃ g, Root f g ∧ ModeOf f body g ∧ ModeOf f (i.idea body) g ∧ Included p i g body := by
  have each (x) (obj : Object clock person x) :=
    excludesOptional ex a4 life.thinks free obj.1 (eligible x obj)
      (allowed h book minimal read ex life.live life.away typed a5 obj (eligible x obj))
  obtain ⟨g,x,r,base,initial,mind,_,inside,here,mode,_⟩ := identified h p clock
    life.live life.away life.thinks life.mental life.dep life.small life.reduce (unique life each)
  obtain rfl := each x base
  exact ⟨fun y => ⟨each y,fun eq => eq.symm ▸ base⟩,initial,here,extended,g,r,mode,mind,inside⟩

end Ethica.Proofs.II
