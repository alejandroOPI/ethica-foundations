import Ethica.Proofs.ThoughtForm
import Ethica.Proofs.Aspects

namespace Ethica.Proofs.I.ThoughtForm

variable {X A W R K V H Act Key Answer Point : Type} {f : Frame X A W}

/-- Holding fixed what an act is about can suffice for the contrast,
even for an act concerning infinitely many objects. This requires a
dependence law for reports outside the proposed concept of thought. -/
theorem sameObjects {Obj : Type} (about : X → Obj → Prop)
    (o : Operations X R K V) {x y : X} {c : R}
    (outside : ∀ z j, j ≠ c → about x = about z → o.report x j = o.report z j)
    (same : about x = about y) (diff : o.kind x ≠ o.kind y) : Contrast o x c :=
  ⟨y,diff,fun j other => outside y j other same⟩

/-- I.32 specialized to the I.31 argument. This supplies the distinct
conceptual dependence needed in the general theorem. Exercise of will
and determination of events still require the laws of the history. -/
theorem willUnder {t : History f H Act} {m : Mechanism f Act Key Answer}
    (h : Ground f) (p : Production f) (op : Operation p t m) (d : Formation X A R)
    (exchange : Exchangeable f d.key d.conceive) (omits : Omission f d.key d.conceive)
    (access : Bearer f d) (inherits : Modal f p.express d)
    (o : Operations X R K V) {x : X} {thought : R}
    (discerns : Discerns (d.form x) o x)
    (different : Contrast o x thought) (other : ∃ b, d.key b ≠ thought) :
    ∃ g a, Root f g ∧ d.key a = thought ∧ p.express x a ∧ EternalAspect f g a ∧
      ConstrainedBy t x g ∧ ¬ FreeCause t x ∧ ∀ q : Scope f Point, WillRoutes t g x q := by
  obtain ⟨g,r,mode,_,_,_,_,_,_,_,_,⟨a,name,via,eternal,_⟩,_⟩ :=
    p31 h p d exchange omits access inherits o discerns different other
  obtain ⟨s,rs,driven,forced,_,routes⟩ :=
    willInHistories (Point := Point) h p op ⟨g,Ne.symm mode.2.1,mode.2.2.2⟩
  rw [r.1.2 s rs.1.1.1] at driven routes
  exact ⟨g,a,r,name,via,eternal,driven,forced,routes⟩

end Ethica.Proofs.I.ThoughtForm

namespace Ethica.Proofs.II

open I I.ThoughtForm
variable {X A W C K V : Type} {f : Frame X A W} {expr : X → A → Prop}

def Concepts.formation (d : Concepts f expr C) : Formation X A (C ⊕ Referent X A) :=
  ⟨key d,d.conceive,d.form⟩

/-- Derive the two conjuncts of Particulars using only the negative
part of I.31. The productive law and the identification of a mode's
attribute are not needed to get this far. A selected family of ways
of conceiving attributes, as in II.1, is sufficient. -/
theorem particularsOfContrast (h : Ground f) (d : Concepts f expr C)
    (present : Presentations d) (access : Bearer f d.formation)
    (o : Operations X (C ⊕ Referent X A) K V) {kind : X → Prop} {thought : C}
    (someAct : ∃ x, kind x) (other : ∃ a, d.name a ≠ thought)
    (discerns : ∀ x, kind x → Discerns (d.form x) o x)
    (contrast : ∀ x, kind x → Contrast o x (.inl thought)) :
    Particulars d kind thought := by
  obtain ⟨family,good,exchange,omits⟩ := present
  let restricted : Formation X A (C ⊕ Referent X A) := ⟨key d,family,d.form⟩
  have sub : Bearer f restricted := by
    rintro s hs a has j ⟨u,yes,no⟩
    exact access s hs a has j ⟨u,good _ _ yes,no⟩
  obtain ⟨a,diff⟩ := other
  refine ⟨someAct,fun x member => ?_⟩
  have need := requires (discerns x member) (contrast x member)
  exact ⟨excludes h exchange omits sub ⟨a,fun same => diff (Sum.inl.inj same)⟩ need,need⟩

theorem thoughtFromActs (h : Ground f) (art : Articulate f expr)
    (d : Concepts f expr C) (pass : Passage d) (access : Bearer f d.formation)
    (o : Operations X (C ⊕ Referent X A) K V) {kind : X → Prop} {thought : C}
    (someAct : ∃ x, kind x) (other : ∃ a, d.name a ≠ thought)
    (discerns : ∀ x, kind x → Discerns (d.form x) o x)
    (contrast : ∀ x, kind x → Contrast o x (.inl thought)) :
    ∃ g a, Root f g ∧ AttributeOf d g kind thought a :=
  byRecognition h art d pass (particularsOfContrast h d pass.presentations access o
    someAct other discerns contrast)

end Ethica.Proofs.II
