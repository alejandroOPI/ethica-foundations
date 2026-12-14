import Ethica.Proofs.Foundations

namespace Ethica.Proofs.I.ConceivingParts

variable {X A W K : Type} (f : Frame X A W) {s y : X}

/-- I.12, "Adde quod". In the first case of the demonstration,
apply I.5 and I.2 to a proper part retaining substantial nature. -/
theorem apart (disc : Discernible f) (unity : AttributeUnity f) (fixed : FixedModes f)
    (whole : Substance f s) (part : Substance f y) (proper : y ≠ s) :
    ¬ Overlap f y s :=
  p2 f part whole proper (fun shared => proper (p5 f disc.substances unity fixed part whole shared))

/-- At the level of conceptual content there is a single stock
containing the whole's content and no content of any such part.
That stock need not support an actual way of forming the concept. -/
theorem disjointStock (disc : Discernible f) (unity : AttributeUnity f) (fixed : FixedModes f)
    (whole : Substance f s) (parts : X → Prop)
    (retain : ∀ x, parts x → Substance f x ∧ x ≠ s) :
    ∀ x, parts x → ∀ c, Content f x c → ¬ Content f s c :=
  fun x member c their ours =>
    apart f disc unity fixed whole (retain x member).1 (retain x member).2 ⟨c,their,ours⟩

/-- A stock uses a part as an aid if it includes one of that part's
attributes. Only attributes are resources in this reading of I.10. -/
def aid (parts : X → Prop) (b : A) := ∃ x, parts x ∧ f.has x b

theorem foreignAid (disc : Discernible f) (unity : AttributeUnity f) (fixed : FixedModes f)
    (whole : Substance f s) (parts : X → Prop)
    (retain : ∀ x, parts x → Substance f x ∧ x ≠ s)
    {a b : A} (has : f.has s a) (used : aid f parts b) : b ≠ a := by
  obtain ⟨x,member,attr⟩ := used
  rintro rfl
  exact disjointStock f disc unity fixed whole parts retain x member (.inr _)
    ⟨x,.self _,attr⟩ ⟨s,.self _,has⟩

variable (essence : X → K → Prop) (see : A → K → Prop)
  (form : A → (A → Prop) → Prop)

/-- Conceive the whole under the particular aspect at issue in I.12.
We count a presentation of what is perceived as constituting its
essence under that aspect. We do not demand every other aspect. -/
def presents (s : X) (a : A) (u : A → Prop) :=
  Appears see (essence s) a ∧ form a u

variable (d4 : Perceives f essence see)
  (disc : Discernible f) (unity : AttributeUnity f) (fixed : FixedModes f)
  (exchange : Exchangeable f id form) (omits : Omission f id form)
  {a : A} (whole : Substance f s) (has : f.has s a)
  (parts : X → Prop) (retain : ∀ x, parts x → Substance f x ∧ x ≠ s)

include d4 disc unity fixed exchange omits whole has retain in
/-- I.10 excludes the indispensability of each separate aid. -/
theorem individually (b : A) (used : aid f parts b) :
    ∃ u, presents essence see form s a u ∧ ¬ u b := by
  have ne := foreignAid f disc unity fixed whole parts retain has used
  have no : ¬ Indispensable (form a) b :=
    fun need => ne ((p10 f id form exchange omits whole has).1 b need)
  obtain ⟨u,ok,absent⟩ : ∃ u, form a u ∧ ¬ u b := by
    simpa only [Indispensable,Classical.not_forall,exists_prop] using no
  exact ⟨u,⟨(d4 s a).mp has,ok⟩,absent⟩

include d4 disc unity fixed exchange omits whole has retain in
/-- If each part has just one attribute, dismissing one aid dismisses
one entire part. The successful stock may depend on the part. -/
theorem partByPart (single : ∀ x, parts x → ∃ b, f.has x b ∧ ∀ c, f.has x c → c = b) :
    ∀ x, parts x → ∃ u, presents essence see form s a u ∧ ∀ c, f.has x c → ¬ u c := by
  intro x member
  obtain ⟨b,attr,only⟩ := single x member
  obtain ⟨u,ok,no⟩ := individually f essence see form d4 disc unity fixed exchange omits
    whole has parts retain b ⟨x,member,attr⟩
  exact ⟨u,ok,fun c hc => (only c hc).symm ▸ no⟩

include d4 disc unity fixed exchange omits whole has retain in
/-- Omit the entire family at once. It suffices that one successful
stock contains only finitely many aids belonging to the parts. The
stock and the family may themselves be infinite. No monotonicity
of successful presentation is needed. -/
theorem jointly (combine : Combine (form a))
    (few : ∃ u, form a u ∧ ∃ xs : List A, ∀ b, u b → aid f parts b → b ∈ xs) :
    ∃ u, presents essence see form s a u ∧ ∀ b, aid f parts b → ¬ u b := by
  obtain ⟨u,formed,xs,cover⟩ := few
  obtain ⟨v,done,subset,only⟩ := removeList _ combine _ formed xs
  refine ⟨v,⟨(d4 s a).mp has,done⟩,?_⟩
  intro b used inV
  have need := only b (cover b (subset b inV) used) inV
  exact foreignAid f disc unity fixed whole parts retain has used
    ((p10 f id form exchange omits whole has).1 b need)

include d4 disc unity fixed exchange omits whole has retain in
/-- Conversely, if every successful presentation employs at least
one part, closure under intersection forces every successful stock
to draw on infinitely many attributes of parts. -/
theorem inseparable (combine : Combine (form a))
    (requires : ∀ u, presents essence see form s a u → ∃ b, aid f parts b ∧ u b)
    (u : A → Prop) (formed : form a u) (xs : List A) :
    ∃ b, aid f parts b ∧ u b ∧ b ∉ xs := by
  apply Classical.byContradiction
  intro none
  obtain ⟨v,success,without⟩ := jointly f essence see form d4 disc unity fixed exchange omits
    whole has parts retain combine ⟨u,formed,xs,fun b inU used =>
      Classical.byContradiction fun absent => none ⟨b,used,inU,absent⟩⟩
  obtain ⟨b,used,inV⟩ := requires v success
  exact without b used inV

/-- "Et esse" has a different force if absence means absence from
an admissible world. Even one substantial part occurring somewhere
precludes the whole existing without all the parts by I.7. -/
theorem noAbsence (a4 : A4 f) (r : Reasons f) (s : X) (parts : X → Prop)
    (one : ∃ x, parts x ∧ Substance f x ∧ ∃ w, f.holds w x) :
    ¬ ∃ w, f.holds w s ∧ ∀ x, parts x → ¬ f.holds w x := by
  obtain ⟨x,member,sub,actual⟩ := one
  rintro ⟨w,_,none⟩
  exact none x member ((p7 f a4 r.substances sub actual).2 w)

end Ethica.Proofs.I.ConceivingParts
