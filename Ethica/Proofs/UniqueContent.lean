import Ethica.Proofs.IdeaFormation
import Ethica.Proofs.IntellectualContent

namespace Ethica.Proofs.II.Uniqueness
open I Intellect

variable {X A W K : Type} {f : Frame X A W} {family : X → Prop} {object : X → X}
    {g : X} {see : A → K → Prop}

def Full (f : Frame X A W) (family : X → Prop) (object : X → X) (y : X) :=
  family y ∧ ∀ x, f.needs x (object y)

theorem fixes (r : Root f g) {y} (full : Full f family object y) : object y = g :=
  r.1.1.1.2 _ (full.2 g)

def Whole (_ : A) : Prop := True

/-- On descriptions of the essence, the I.25 individuation condition
now has exactly the cost of the distinctive appearances in I.9. -/
theorem cost (c : Constitution f (K → Prop)) (shows : ∀ u, c.components u = Appears see u) :
    Individuates c ↔ Distinctive see := by
  unfold Individuates
  rw [funext shows]
  exact recoverContent see

theorem recover (c : Constitution f (K → Prop)) (unique : Individuates c)
    (shows : ∀ u, c.components u = Appears see u) {u}
    (given : Account see Whole (c.essence g) u) : u = c.essence g := by
  apply unique
  rw [shows,shows]
  refine funext fun a => propext ⟨?_,given.2 a trivial⟩
  rintro ⟨k,hk,via⟩
  exact ⟨k,given.1 k hk,via⟩

/-- Use the very same components that individuate constitutions in I.25.
An analysis can be an arbitrary subdescription of the essence. It
need only retain the appearances accessible to the whole intellect. -/
theorem recovers (h : Ground f) (r : Root f g)
    (c : Constitution f (K → Prop)) (unique : Individuates c)
    (shows : ∀ u, c.components u = Appears see u) {u}
    (given : Account see Whole (c.essence g) u) :
    u = c.essence g ∧ Expressed see Whole (c.essence g) u ∧
      ∀ k, u k → ∃ a, f.has g a ∧ see a k := by
  have eq {v} (ok : Account see Whole (c.essence g) v) := recover c unique shows ok
  have sub := r.1.1.1
  have d4 (x) (s : Substance f x) (a) : f.has x a ↔ Appears see (c.essence x) a := by
    rw [← c.d4 x s,shows]
  have positive : ¬ Account see Whole (c.essence g) (fun _ => False) := by
    intro empty
    obtain ⟨series,_⟩ := h.abundant
    obtain ⟨_,impossible,_⟩ := empty.2 (series 0) trivial
      ((d4 g sub _).mp (r.1.1.2.1 _))
    exact impossible
  obtain ⟨w,actual⟩ := h.realized sub
  obtain ⟨s,rs,_,facts⟩ := I.p30 h c.essence see d4 Whole u actual
    (fun _ => positive) (fun _ => given)
  rw [r.1.2 s rs.1.1.1] at facts
  rcases facts with ⟨_,⟨v,_,account,_,visible,_⟩,iff⟩|⟨mode,_⟩
  · refine ⟨eq given,iff.mpr ⟨?_,?_⟩,?_⟩
    · intro z _ ok
      rw [eq ok,eq given]
      exact fun _ => id
    · intro v w hv hw
      rw [eq hv,eq hw]
      simp only [and_self]
      exact ⟨fun _ => id,fun _ _ => id⟩
    · rw [(eq account).trans (eq given).symm] at visible
      intro k hk
      obtain ⟨a,_,ha,via⟩ := visible k hk
      exact ⟨a,ha,via⟩
  exact (mode.2.1 rfl).elim

/-- Does a difference of thoughts always change their objects or
something they assert about them? This applies also to finite objects. -/
def Separates (family : X → Prop) (object : X → X) (claim : X → K → Prop) :=
  ∀ y z, family y → family z → object y = object z → claim y = claim z → y = z

end Ethica.Proofs.II.Uniqueness

namespace Ethica.Proofs.II
open I Conception Formation ProductiveNames Uniqueness

variable {X A W H D Act K V : Type} {f : Frame X A W} {m : Mechanism f Act K V}
  {t : History f H Act} {family : X → Prop}

/-- II.4. The infinite range here belongs to the idea of the
essence. Mere multiplicity need not identify that idea. The equality
of its contents precedes the separate question of numerical identity. -/
theorem sameAccount {C : Type} (h : Ground f) (p : Production f)
    (book : EssenceProduction.Account p (D → Prop))
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    {thought : C} (mental : Particulars d family thought)
    (coherent : Coherent d book.rules thought) (sep : Separated p book.rules)
    (object : X → X) (formation : FormationLaw book m family object)
    (calendar : Calendar t) (law : Enacts t m) (closed : ClosedAnswers m.test)
    (see : A → D → Prop) (shows : ∀ u, book.constitution.components u = Appears see u)
    (claim : X → D → Prop)
    (agrees : ∀ y, family y → Substance f (object y) →
      Intellect.Account see Whole (book.constitution.essence (object y)) (claim y)) :
    ∃ g b, Root f g ∧ Full f family object b ∧ Necessary f b ∧ (∀ w, Acting t w b) ∧
      (∀ y, Full f family object y → object y = g ∧
        claim y = book.constitution.essence g ∧ claim y = claim b ∧
        Intellect.Expressed see Whole (book.constitution.essence g) (claim y) ∧
        (∀ k, claim y k → ∃ a, f.has g a ∧ see a k) ∧
        Formation.Content p family object y = Formation.Content p family object b ∧
        (FiniteGrowth p.express → ManyWays (Formation.Content p family object y) (f.has g))) := by
  obtain ⟨g,_,i,r,_,_,each,many⟩ :=
    II.p3 h p book d present inheritance mental coherent sep object formation calendar law closed
  have full : Full f family object (i g) := by
    refine ⟨(each g).1,fun x => ?_⟩
    have need := (each x).2.2.2.2.2.2.1
    rw [(each x).2.1] at need
    exact need
  have matchClaim (y) (hy : Full f family object y) := by
    have rep := fixes r hy
    have given := agrees y hy.1 (rep.symm ▸ r.1.1.1)
    rw [rep] at given
    exact recovers h r book.constitution book.unique shows given
  have same (y) (hy : Full f family object y) :=
    (matchClaim y hy).1.trans (matchClaim _ full).1.symm
  obtain ⟨_,rep,_,_,necessary,active,_⟩ := each g
  refine ⟨g,i g,r,full,necessary,active,?_⟩
  intro y hy
  have equal : Formation.Content p family object y = Formation.Content p family object (i g) := by
    funext z a
    simp only [Formation.Content,fixes r hy,rep]
  obtain ⟨all,expressed,visible⟩ := matchClaim y hy
  exact ⟨fixes r hy,all,same y hy,expressed,visible,equal,equal.symm ▸ many⟩

/-- Numerical identity needs an additional principle of individuation
for thoughts. The I.25 principle individuates natures alone. -/
theorem p4 {C : Type} (h : Ground f) (p : Production f)
    (book : EssenceProduction.Account p (D → Prop))
    (d : Concepts f p.express C) (present : Presentations d) (inheritance : Inherits d)
    {thought : C} (mental : Particulars d family thought)
    (coherent : Coherent d book.rules thought) (sep : Separated p book.rules)
    (object : X → X) (formation : FormationLaw book m family object)
    (calendar : Calendar t) (law : Enacts t m) (closed : ClosedAnswers m.test)
    (see : A → D → Prop) (shows : ∀ u, book.constitution.components u = Appears see u)
    (claim : X → D → Prop)
    (agrees : ∀ y, family y → Substance f (object y) →
      Intellect.Account see Whole (book.constitution.essence (object y)) (claim y))
    (separate : Separates family object claim) :
    ∃ g b, Root f g ∧ Full f family object b ∧ Necessary f b ∧ (∀ w, Acting t w b) ∧
      object b = g ∧ claim b = book.constitution.essence g ∧
      Intellect.Expressed see Whole (book.constitution.essence g) (claim b) ∧
      (FiniteGrowth p.express → ManyWays (Formation.Content p family object b) (f.has g)) ∧
      ∀ y, Full f family object y → y = b := by
  obtain ⟨g,b,r,full,necessary,active,all⟩ := sameAccount h p book d present inheritance
    mental coherent sep object formation calendar law closed see shows claim agrees
  obtain ⟨rep,eq,_,expressed,_,_,many⟩ := all b full
  refine ⟨g,b,r,full,necessary,active,rep,eq,expressed,many,?_⟩
  intro y hy
  obtain ⟨obj,_,same,_⟩ := all y hy
  exact separate y b hy.1 full.1 (obj.trans rep.symm) same

end Ethica.Proofs.II
