import Ethica.Proofs.ConstituentBody

namespace Ethica.Proofs.II.AnswerParts
open I AnswerOrder ConstitutiveActs ConstituentBody
variable {X A W Act K D J T : Type} {f : Frame X A W}
  {m : Mechanism f Act K D} {i : Ideas f} {x : X} {stock : X → Prop}
  {q : Scope f T} {t : History f (W × T) Act}

/-- A stock suffices if fixing its input rows determines every
answer at the given individual. -/
def Suffices (m : Mechanism f Act K D) (x : X) (stock : X → Prop) :=
  ∀ g, Root f g → ∀ k u v, (∀ z, stock z → u z = v z) →
    m.answer g x k u = m.answer g x k v

/-- Vary the source in tandem on the idea side. -/
def Relative (m : Mechanism f Act K D) (x : X) (stock : X → Prop) :=
  ∀ g, Root f g → ∀ k u v, u g = v g → (∀ z, stock z → u z = v z) →
    m.answer g x k u = m.answer g x k v

/-- Necessity uses only the comparison already needed at II.13. -/
theorem down (reflects : IdeaInputs.Reflects i m)
    (ok : Relative m (i.idea x) stock) :
    Suffices m x (fun z => stock (i.idea z)) := by
  intro g r k u v agree
  apply Classical.byContradiction
  intro diff
  obtain ⟨row,no⟩ := reflects _ r x k u v diff
  apply no
  apply ok _ r
  · simp [setSource]
  intro z yes
  unfold setSource push
  split
  · rfl
  split
  · rename_i eq
    exact agree (i.object z) (show stock (i.idea (i.object z)) by rw [eq]; exact yes)
  rfl

/-- Only require the converse comparison at the individual
being formed. No restriction on the source or other answers. -/
def Copies (i : Ideas f) (m : Mechanism f Act K D) (x : X) :=
  ∀ g, Root f g → ∀ k v w,
    m.answer g x k (pull i.idea v) = m.answer g x k (pull i.idea w) →
    ∀ row, m.answer g (i.idea x) k (setSource g row v) =
      m.answer g (i.idea x) k (setSource g row w)

theorem ofSameTests (law : SameTests i.idea m) (x : X) : Copies i m x :=
  fun g r k v w => (law g r x k v w).mp

theorem up (copy : Copies i m x)
    (ok : Suffices m x (fun z => stock (i.idea z))) :
    Relative m (i.idea x) stock := by
  intro g r k u v same agree
  have eq := copy g r k u v (ok g r k _ _ (fun z yes => agree _ yes)) (u g)
  rwa [asGiven,same,asGiven] at eq

/-- Postulate I read as joint physical determination. The
background may include external contributors. The parts need
not be the only indispensable inputs. -/
structure Formation (m : Mechanism f Act K D) (x : X)
    (pieces : J → X) (background : X → Prop) : Prop where
  many : ∃ j k : J, j ≠ k
  distinct : Function.Injective pieces
  separate : ∀ j, ¬ background (pieces j)
  joint : Suffices m x (fun z => background z ∨ ∃ j, pieces j = z)
  needed : ∀ stock, Suffices m x stock → ∀ j, stock (pieces j)

variable {pieces : J → X} {background : X → Prop}

theorem explains (reflects : IdeaInputs.Reflects i m) (copy : Copies i m x)
    (form : Formation m x pieces background)
    (bg : ∀ z, background z → stock (i.idea z)) :
    Relative m (i.idea x) stock ↔ ∀ j, stock (i.idea (pieces j)) := by
  refine ⟨fun ok => form.needed _ (down reflects ok),?_⟩
  intro has
  apply up copy
  intro g r k u v agree
  apply form.joint g r
  rintro z (extra|⟨j,rfl⟩)
  · exact agree _ (bg _ extra)
  exact agree _ (has j)

theorem multiple (reflects : IdeaInputs.Reflects i m)
    (form : Formation m x pieces background) (y : X) :
    ¬ Relative m (i.idea x) (fun z => z = y ∨ ∃ a, background a ∧ i.idea a = z) := by
  intro one
  have all := form.needed _ (down reflects one)
  have inj : Function.Injective i.idea := fun _ _ eq => by
    simpa only [i.faithful] using congrArg i.object eq
  have fixed (j) : i.idea (pieces j) = y := by
    rcases all j with yes|⟨a,h,eq⟩
    · exact yes
    exact (form.separate j (inj eq ▸ h)).elim
  obtain ⟨j,k,ne⟩ := form.many
  exact ne (form.distinct (inj ((fixed j).trans (fixed k).symm)))

theorem fromList (ok : ∀ z j k, m.uses (z,j) (x,k) → stock z) :
    Suffices m x stock := by
  intro g r k u v agree
  apply m.localAnswer
  intro y j used d
  rw [agree y (ok _ _ _ used)]

/-- Omitting an entire input row would give a sufficient stock
without that component. This also works for infinitely many keys. -/
theorem paired (reflects : IdeaInputs.Reflects i m) (form : Formation m x pieces background)
    (j : J) :
    (∃ a b, m.uses (pieces j,a) (x,b)) ∧
    (∃ c d, m.uses (i.idea (pieces j),c) (i.idea x,d)) := by
  constructor
  · apply Classical.byContradiction
    intro none
    have ok : Suffices m x (· ≠ pieces j) := by
      apply fromList
      rintro z a b used rfl
      exact none ⟨a,b,used⟩
    exact form.needed _ ok j rfl
  apply Classical.byContradiction
  intro none
  have ok : Suffices m (i.idea x) (· ≠ i.idea (pieces j)) := by
    apply fromList
    rintro z a b used rfl
    exact none ⟨a,b,used⟩
  have enough : Relative m (i.idea x) (· ≠ i.idea (pieces j)) :=
    fun g r k u v _ => ok g r k u v
  exact form.needed _ (down reflects enough) j rfl

theorem joint (ex : Exercises i q t m) (form : Formation m x pieces background)
    {v : W} {u : T} (here : q.present x v u) (mind : q.present (i.idea x) v u) :
    ∀ j, q.present (pieces j) v u ∧ q.present (i.idea (pieces j)) v u ∧
      f.cause (pieces j) x ∧ f.cause (i.idea (pieces j)) (i.idea x) := by
  intro j
  obtain ⟨⟨a,b,physical⟩,⟨c,d,mental⟩⟩ := paired ex.reflects form j
  obtain ⟨act,yes⟩ := (ex.dates _ _ _).mp here
  obtain ⟨act',yes'⟩ := (ex.dates _ _ _).mp mind
  exact ⟨(ex.dates _ _ _).mpr (ex.positive _ _ _ yes b _ a physical),
    (ex.dates _ _ _).mpr (ex.positive _ _ _ yes' d _ c mental),
    m.causal _ _ physical,m.causal _ _ mental⟩

variable {part : X → Prop} {person : X} {clock : Clock i q part}

/-- A supplier of the first act is active whenever the person lives.
Admitting it as a separate act of the person also forces the converse.
It would then be another persistent referent, contrary to II.13. -/
theorem border (ex : Exercises i q t m)
    (thinks : Thinking f clock.occurs person part)
    (only : ∀ y, Object clock person y ↔ y = x)
    (form : Formation m x pieces background)
    (j : J) (proper : pieces j ≠ x) :
    (∀ v, f.holds v person → clock.occurs v (i.idea (pieces j))) ∧
    ¬ part (i.idea (pieces j)) := by
  have base := (only x).mpr rfl
  obtain ⟨c,d,mental⟩ := (paired ex.reflects form j).2
  have all (v) (live : f.holds v person) : clock.occurs v (i.idea (pieces j)) := by
    obtain ⟨a,yes⟩ := (ex.dates _ _ _).mp ((base.2 v).mpr live)
    exact (ex.dates _ _ _).mpr (ex.positive _ _ _ yes d _ c mental)
  exact ⟨all,fun member => proper ((only _).mp ⟨member,fun v =>
    ⟨fun hit => (thinks v).mpr ⟨_,member,hit⟩,all v⟩⟩)⟩

structure Physical (i : Ideas f) (m : Mechanism f Act K D) (x : X)
    (pieces : J → X) (background : X → Prop) : Prop extends Formation m x pieces background where
  extended : ∀ j, i.aspect (pieces j) = i.extension
  proper : ∀ j, pieces j ≠ x

/-- The actual exercise of all the ideas and the stock test
are separate conclusions. The latter quantifies over arbitrary
input assignments, including assignments outside the history. -/
structure Components (i : Ideas f) (q : Scope f T) (m : Mechanism f Act K D)
    (v : W) (u : T) (x : X) (pieces : J → X) (background : X → Prop) : Prop where
  many : ∃ j k : J, j ≠ k
  distinct : Function.Injective (fun j => i.idea (pieces j))
  proper : ∀ j, i.idea (pieces j) ≠ i.idea x
  attributes : ∀ j, i.aspect (pieces j) = i.extension ∧ i.aspect (i.idea (pieces j)) = i.thought
  exercised : ∀ j, q.present (pieces j) v u ∧ q.present (i.idea (pieces j)) v u ∧
    f.cause (pieces j) x ∧ f.cause (i.idea (pieces j)) (i.idea x)
  needs : ∀ stock, Relative m (i.idea x) stock → ∀ j, stock (i.idea (pieces j))
  multiple : ∀ y, ¬ Relative m (i.idea x) (fun z => z = y ∨ ∃ a, background a ∧ i.idea a = z)
  full : ∀ stock, (∀ z, background z → stock (i.idea z)) →
    (Relative m (i.idea x) stock ↔ ∀ j, stock (i.idea (pieces j)))

theorem parts (ex : Exercises i q t m) (form : Physical i m x pieces background)
    (copy : Copies i m x)
    {v : W} {u : T} (here : q.present x v u) (mind : q.present (i.idea x) v u) :
    Components i q m v u x pieces background := by
  have inj : Function.Injective i.idea := fun _ _ eq => by
    simpa only [i.faithful] using congrArg i.object eq
  exact ⟨form.many,inj.comp form.distinct,fun j eq => form.proper j (inj eq),
    fun j => ⟨form.extended j,i.thinking _⟩,joint ex form.toFormation here mind,fun _ ok => form.needed _ (down ex.reflects ok),
    multiple ex.reflects form.toFormation,
    fun _ bg => explains ex.reflects copy form.toFormation bg⟩

end Ethica.Proofs.II.AnswerParts

namespace Ethica.Proofs.II
open I EssenceProduction Contribution ConstitutiveActs ConstituentBody AnswerParts PartII
variable {X A W T Act K D N J L : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f T} {t : History f (W × T) Act} {m : Mechanism f Act K D}
  {i : Ideas f} {part : X → Prop} {person body : X} {now : W} {clock : Clock i q part}

/-- II.15. At each of two levels the ideas of the physical parts
are exercised together and are jointly sufficient over the background.
The comparison of answers from II.7 is needed only at the body and its
immediate components. II.13 rules out counting any of those suppliers
as an additional constituent act of the person. -/
theorem p15 (h : Ground f) (book : Account p N)
    (minimal : Irredundant p book.rules) (read : Reads book m)
    (ex : Exercises i q t m) (life : Life p clock now person)
    {domain : X → Prop} (typed : Typed book i domain)
    (eligible : ∀ x, Object clock person x → domain x)
    (extended : i.aspect body = i.extension) (a4 : Sensation clock m person body)
    (a5 : TwoKinds clock person m) (free : Independent clock domain body)
    {pieces : J → X} {background : X → Prop} {children : J → L → X} {subBg : J → X → Prop}
    (form : Physical i m body pieces background)
    (sub : ∀ j, Physical i m (pieces j) (children j) (subBg j))
    (copy : Copies i m body) (innerCopy : ∀ j, Copies i m (pieces j)) :
    (∀ z, Initial clock.occurs part now z ↔ z = i.idea body) ∧
    (∀ v, f.holds v person → Components i q m v (clock.time v) body pieces background) ∧
    ∃ g, Root f g ∧ Included p i g body ∧ ∀ j, Included p i g (pieces j) ∧
      (∀ v, f.holds v person → clock.occurs v (i.idea (pieces j))) ∧
      ¬ part (i.idea (pieces j)) ∧
      (∀ v, f.holds v person → Components i q m v (clock.time v) (pieces j) (children j) (subBg j)) ∧
      ∀ k, Included p i g (children j k) ∧
        Path (IdeaOrder f i) (i.idea (children j k)) (i.idea body) := by
  obtain ⟨only,first,_⟩ := p13 h book minimal read ex life typed eligible extended a4 a5 free
  have atBody := (only body).mpr rfl
  have top (v) (live : f.holds v person) :=
    parts ex form copy (embodied ex a4 v live) ((atBody.2 v).mpr live)
  obtain ⟨g,root,_,_,all,_⟩ := II.byExpression h p i q clock.dates.dated
  refine ⟨first,top,g,root,all _,fun j => ?_⟩
  obtain ⟨on,off⟩ := border ex life.thinks only form.toFormation j (form.proper j)
  have inner (v) (live : f.holds v person) :=
    parts ex (sub j) (innerCopy j) ((top v live).exercised j).1 (on v live)
  have cause := ((top now life.live).exercised j).2.2.1
  refine ⟨all _,on,off,inner,fun k => ⟨all _,?_⟩⟩
  exact (all body).2.2.2 _ (.step ((inner now life.live).exercised k).2.2.1 (.edge cause))

end Ethica.Proofs.II
