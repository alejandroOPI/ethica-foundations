import Ethica.Proofs.Derivation

namespace Ethica.Proofs.I.KindLimits

variable {X A W : Type} {f : Frame X A W} {s x y : X} {a : A}

/-- The reading of "another of the same nature" implicit in I.8.
Here the attribute constitutes a substance. -/
def substantial (f : Frame X A W) (x : X) (a : A) := Substance f x ∧ f.has x a

theorem substantialIff (sub : Substance f s) :
    InfiniteInKind f s ↔ ∀ a, ¬ Limited f (substantial f) a s := by
  constructor
  · rintro inf a ⟨y,ne,⟨_,hs⟩,⟨sy,hy⟩,edge⟩
    exact inf ⟨y,sy,ne,⟨a,hy,hs⟩,edge⟩
  · rintro all ⟨y,sy,ne,⟨a,hy,hs⟩,edge⟩
    exact all a ⟨y,ne,⟨sub,hs⟩,⟨sy,hy⟩,edge⟩

/-- With the later identification of the common substance (I.15),
an expression shared with a limiter must be shared with a mode
of this very substance. Production does not stipulate that the
substance expresses each of its attributes. -/
theorem expressionIff (h : Ground f) (p : Production f) (sub : Substance f s) :
    Limited f p.express a s ↔
      p.express s a ∧ ∃ y, ModeOf f y s ∧ p.express y a ∧ f.limitedBy s y := by
  constructor
  · rintro ⟨y,ne,hs,hy,edge⟩
    obtain ⟨g,r⟩ := root h
    obtain rfl := r.1.2 s sub
    exact ⟨hs,y,⟨sub,ne,(r.2 y).1,(r.2 y).2.1.resolve_left ne⟩,hy,edge⟩
  · rintro ⟨hs,y,mode,hy,edge⟩
    exact ⟨y,mode.2.1,hs,hy,edge⟩

/-- Conceive y while omitting x. Unlike the admissibility condition
in I.21, include every conceptual requirement of anything admitted. -/
def separable (f : Frame X A W) (y x : X) :=
  ∃ available : X → Prop, (∀ u v, f.needs u v → available u → available v) ∧
    available y ∧ ¬ available x

theorem separableIff : separable f y x ↔ ¬ Involves f y x := by
  constructor
  · rintro ⟨set,closed,yes,no⟩ path
    apply no
    clear no
    induction path with
    | self => exact yes
    | via step _ ih => exact ih (closed _ _ step yes)
  · intro apart
    exact ⟨fun u => ¬ Involves f u x,fun _ _ need away path => away (.via need path),
      apart,fun no => no (.self _)⟩

/-- Retain a proposed boundary only when the limiter is conceivable
without the thing it limits. This changes the relation, never the kind. -/
def restricted (f : Frame X A W) : Frame X A W :=
  { f with limitedBy := fun x y => f.limitedBy x y ∧ separable f y x }

/-- No boundary between distinct substances is lost. -/
theorem preserves : InfiniteInKind (restricted f) s ↔ InfiniteInKind f s := by
  constructor
  · rintro inf ⟨y,sy,ne,share,edge⟩
    exact inf ⟨y,sy,ne,share,edge,separableIff.mpr fun path =>
      ne (involvesSelf f sy path).symm⟩
  · rintro inf ⟨y,sy,ne,share,edge,_⟩
    exact inf ⟨y,sy,ne,share,edge⟩

/-- A4 together with efficacy already prevents independent limitation
through an attribute of s. This argument needs neither I.14 nor I.15. -/
theorem excludes (cognition : A4 f) (p : Production f) (sub : Substance f s)
    (has : f.has s a) : ¬ Limited (restricted f) p.express a s := by
  rintro ⟨y,_,_,hy,_,apart⟩
  have need := cognition s y (p.efficacy s y a sub has hy)
  exact separableIff.mp apart (.via need (.self s))

/-- On the conceptual reading of a kind, restricting the earlier
D2 predicate to independent limiters gives exactly the third
conclusion of I.8. Only the subject needs to be a substance. -/
theorem independentIff (sub : Substance f s) :
    NoIndependentLimit f s ↔ ∀ a, ¬ Limited (restricted f) (UnderAttribute f) a s := by
  constructor
  · rintro no a ⟨y,ne,⟨t,path,_,attr⟩,under,edge,apart⟩
    exact no ⟨y,a,ne,involvesSelf f sub path ▸ attr,under,edge,separableIff.mp apart⟩
  · rintro all ⟨y,a,ne,has,under,edge,apart⟩
    exact all a ⟨y,ne,⟨s,.self _,sub,has⟩,under,edge,separableIff.mpr apart⟩

end Ethica.Proofs.I.KindLimits
