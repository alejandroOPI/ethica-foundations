import Ethica.Proofs.SourceRoles

namespace Ethica.Proofs.II.FormalEssences
open I EssenceProduction ProductiveNames SourceRoles Formation
variable {X A W N C : Type} {f : Frame X A W} {p : Production f}
  {book : Account p N} {d : Concepts f p.express C} {x : X}

abbrev Stock (X A C : Type) := C ⊕ Referent X A → Prop

/-- Retain only the source expressions whose names are available.
Does every solution still produce a mode with this formal essence?
The witness may vary with the solution. -/
def Under (book : Account p N) (d : Concepts f p.express C) (n : N) (s : Stock X A C) :=
  ∀ e, Revision book (fun a => s (key d a)) e →
    ∃ y, ¬ Substance f y ∧ book.constitution.essence y = n ∧ ∃ a, e y a

/-- A conception may use just part of the stock. We do not require
adding an irrelevant resource to preserve successful formation. -/
def AvailableFrom (d : Concepts f p.express C) (x : X) (s : Stock X A C) :=
  ∃ u, d.form x u ∧ ∀ c, u c → s c

/-- Conceptual clause of II.D2. One account of conceiving a formal
essence works in both directions, for every mode presenting it. -/
def Reciprocal (book : Account p N) (d : Concepts f p.express C) :=
  ∃ conceive : N → Stock X A C → Prop, ∀ x, ¬ Substance f x →
    ∀ s, d.form x s ↔ conceive (book.constitution.essence x) s

/-- Only the aids indispensable to the absent mode need transfer.
The other mode need not be absent at the comparison. -/
def Shared (book : Account p N) (d : Concepts f p.express C) :=
  ∀ x w, ¬ f.holds w x → ∀ y, ¬ Substance f y →
    book.constitution.essence y = book.constitution.essence x →
    ∀ c, Requires d x c → Requires d y c

theorem modeAtGap (h : Ground f) {w} (gap : ¬ f.holds w x) : ¬ Substance f x := by
  obtain ⟨g,r,always,_⟩ := I.p19 h
  intro sub
  exact gap ((r.1.2 x sub).symm ▸ always w)

theorem Reciprocal.shared (h : Ground f) (law : Reciprocal book d) : Shared book d := by
  obtain ⟨read,agree⟩ := law
  intro x w gap y my eq c req u forms
  apply req u
  rw [agree x (modeAtGap h gap),← eq]
  exact (agree y my u).mp forms

/-- Test the least solution of II.6. A single mode then suffices for
every solution, even when the original witnesses differed. -/
theorem underIff {n : N} {s : Stock X A C} :
    Under book d n s ↔ ∃ y, ¬ Substance f y ∧ book.constitution.essence y = n ∧
      Forced book (fun a => s (key d a)) y := by
  constructor
  · intro all
    obtain ⟨y,my,eq,hit⟩ := all _ (restricted book _)
    exact ⟨y,my,eq,forcedIff.mpr hit⟩
  rintro ⟨y,my,eq,forced⟩ e rev
  exact ⟨y,my,eq,forced e rev⟩

/-- No assumption about the nature shared by two modes enters this
step. Establish the two tests separately for a particular mode. -/
def Tests (book : Account p N) (d : Concepts f p.express C) :=
  ∀ x, ¬ Substance f x → ∃ c, Requires d x c ∧ d.form x (· = c) ∧
    ∀ s : Stock X A C, Forced book (fun a => s (key d a)) x ↔ s c

theorem tests (h : Ground f) (book : Account p N) (d : Concepts f p.express C)
    (transfer : Transfer d) (a2 : AttributeA2 f (fun a => d.conceive a (· = key d a)))
    (need : NeedsSome d) (coherent : ∀ c, Coherent d book.rules c)
    (sep : Separated p book.rules) :
    Tests book d ∧ (∀ x a, p.express x a ↔ Generated p book.rules x a) := by
  have pass := formerPassage d transfer a2 fun _ _ eq => identifies (coherent _) sep eq rfl
  obtain ⟨g,r,_,each⟩ := II.p6 h p book d pass.presentations pass.inherits need coherent sep
  constructor
  · intro x mode
    obtain ⟨a,hit⟩ := p.articulate x g r.1.1.1 (r.2 x).1
    obtain ⟨_,_,req,alone⟩ := each x a mode hit
    exact ⟨_,req,singleResource h d transfer a2 mode hit,fun _ => alone.2.1 _⟩
  intro x a
  refine ⟨fun hit => ?_,contained book.actual⟩
  by_cases sub : Substance f x
  · exact .source sub hit
  exact (each x a sub hit).2.2.2.1

theorem Tests.one (test : Tests book d) (mode : ¬ Substance f x) (s : Stock X A C) :
    Forced book (fun a => s (key d a)) x ↔ AvailableFrom d x s := by
  obtain ⟨c,req,form,forced⟩ := test x mode
  rw [forced]
  exact ⟨fun hit => ⟨_,form,fun _ eq => eq.symm ▸ hit⟩,
    fun ⟨u,ok,part⟩ => part _ (req u ok)⟩

theorem price (h : Ground f) (test : Tests book d) :
    (∀ x w, ¬ f.holds w x → ∀ s,
      Under book d (book.constitution.essence x) s ↔ AvailableFrom d x s) ↔ Shared book d := by
  constructor
  · intro all x w gap y my eq c req u forms
    have forced := (test.one my u).mpr ⟨u,forms,fun _ => id⟩
    obtain ⟨v,ok,sub⟩ := (all x w gap u).mp (underIff.mpr ⟨y,my,eq,forced⟩)
    exact sub c (req v ok)
  intro share x w gap s
  have mx := modeAtGap h gap
  rw [underIff]
  constructor
  · rintro ⟨y,my,eq,forced⟩
    obtain ⟨u,ok,sub⟩ := (test.one my s).mp forced
    obtain ⟨c,req,form,_⟩ := test x mx
    have yes := sub c (share x w gap y my eq c req u ok)
    exact ⟨_,form,fun _ same => same.symm ▸ yes⟩
  exact fun ok => ⟨x,mx,rfl,(test.one mx s).mpr ok⟩

end Ethica.Proofs.II.FormalEssences

namespace Ethica.Proofs.II
open I EssenceProduction ProductiveNames SourceRoles Formation Conception FormalEssences PartII
variable {X A W N C H Act K V : Type} {f : Frame X A W} {p : Production f}
  {m : Mechanism f Act K V} {t : History f H Act} {family : X → Prop}

/-- The idea is formed from the idea of the source. The restriction
on concepts concerns what the idea represents. The act itself remains
a mode of thought under every comparison. -/
def Comprehended (book : Account p N) (d : Concepts f p.express C)
    (m : Mechanism f Act K V) (family : X → Prop) (object : X → X)
    (base y : X) (s : Stock X A C) :=
  Unfolds book m (book.constitution.essence (object base)) family object base (object y) y ∧
  Path (fun u v => f.needs (object v) (object u)) base y ∧ AvailableFrom d (object y) s

variable {book : Account p N} {d : Concepts f p.express C} {g : X}
  {idea object : X → X}

/-- Fix the actual derivations of the ideas before testing the
supplies of concepts. II.7 carries the cause of each object to a
path from the idea of the source. -/
theorem comprehension (h : Ground f) (r : Root f g)
    (back : ∀ x, object (idea x) = x)
    (der : ∀ x, Unfolds book m (book.constitution.essence g) family object (idea g) x (idea x))
    (x : X) (s : Stock X A C) :
    Comprehended book d m family object (idea g) (idea x) s ↔ AvailableFrom d x s := by
  obtain ⟨a,hit⟩ := p.articulate x g r.1.1.1 (r.2 x).1
  have source := p.efficacy g x a r.1.1.1 (r.1.1.2.1 a) hit
  have path := p7Contents h.cognition back (.edge source)
  unfold Comprehended
  rw [back x,back g]
  exact ⟨fun yes => yes.2.2,fun yes => ⟨der x,path,yes⟩⟩

/-- With a particular mode fixed, the comparison needs no condition
on other modes. Passing to the formal essence has exactly the cost
of sharing indispensable aids at the absent modes. -/
theorem comprehensionCost (h : Ground f) (r : Root f g) (test : Tests book d)
    (back : ∀ x, object (idea x) = x)
    (der : ∀ x, Unfolds book m (book.constitution.essence g) family object (idea g) x (idea x)) :
    (∀ x, ¬ Substance f x → ∀ s : Stock X A C,
      Forced book (fun a => s (key d a)) x ↔
        Comprehended book d m family object (idea g) (idea x) s) ∧
    ((∀ x w, ¬ f.holds w x → ∀ s,
      Under book d (book.constitution.essence x) s ↔
        Comprehended book d m family object (idea g) (idea x) s) ↔ Shared book d) := by
  simp only [comprehension h r back der]
  exact ⟨fun _ mx => test.one mx,price h test⟩

/-- II.8. Form a representative for each object. Compare the two
kinds of inclusion on arbitrary stocks, including the empty stock. -/
theorem p8 (h : Ground f) (p : Production f) (book : Account p N)
    (d : Concepts f p.express C) (transfer : Transfer d)
    (a2 : AttributeA2 f (fun a => d.conceive a (· = key d a)))
    (need : NeedsSome d) (coherent : ∀ c, Coherent d book.rules c)
    (growth : FiniteGrowth (Generated p book.rules)) (d2 : Reciprocal book d)
    {thought : C} (mental : Particulars d family thought)
    (object : X → X) (formation : FormationLaw book m family object)
    (calendar : Calendar t) (law : Enacts t m) (closed : ClosedAnswers m.test) :
    ∃ g, ∃ idea : X → X, Root f g ∧
      (∀ x, family (idea x) ∧ object (idea x) = x ∧ Necessary f (idea x) ∧
        ∀ v, Acting t v (idea x)) ∧
      ManyWays (Formation.Content p family object (idea g)) (f.has g) ∧
      ∀ x w, ¬ f.holds w x →
        (∃ a, f.has g a ∧ Comprehended book d m family object (idea g) (idea x) (· = key d a)) ∧
        ∀ s, Under book d (book.constitution.essence x) s ↔
          Comprehended book d m family object (idea g) (idea x) s := by
  have sep := separates growth
  have pass := formerPassage d transfer a2 fun _ _ eq => identifies (coherent _) sep eq rfl
  obtain ⟨g,_,i,r,_,_,each,many⟩ := II.p3 h p book d pass.presentations pass.inherits mental
    (coherent _) sep object formation calendar law closed
  obtain ⟨test,same⟩ := tests h book d transfer a2 need coherent sep
  have actual : FiniteGrowth p.express := by
    rw [show p.express = Generated p book.rules from funext fun x => funext fun a =>
      propext (same x a)]
    exact growth
  refine ⟨g,i,r,fun x => ?_,many actual,?_⟩
  · obtain ⟨mem,rep,_,_,nec,act,_⟩ := each x
    exact ⟨mem,rep,nec,act⟩
  have back (x) := (each x).2.1
  have der (x) := (each x).2.2.2.2.2.2.2
  obtain ⟨individual,cost⟩ := comprehensionCost h r test back der
  intro x w gap
  obtain ⟨a,hit⟩ := p.articulate x g r.1.1.1 (r.2 x).1
  exact ⟨⟨a,r.1.1.2.1 a,(individual x (modeAtGap h gap) _).mp
    (forcedIff.mpr ⟨a,(same x a).mp hit,rfl⟩)⟩,cost.mpr (d2.shared h) x w gap⟩

end Ethica.Proofs.II
