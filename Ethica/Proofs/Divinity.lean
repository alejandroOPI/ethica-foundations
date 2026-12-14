import Ethica.Proofs.Foundations

namespace Ethica.Proofs.I

variable {X A W : Type} (f : Frame X A W)

def Abundant (A : Type) := ∃ series : Nat → A, ∀ i j, series i = series j → i = j

def Pairwise := ∀ a b, ∃ s, Substance f s ∧ f.has s a ∧ f.has s b

def Endowed := ∀ s, Substance f s → ∃ a, f.has s a

def Divine (s : X) := Substance f s ∧ (∀ a, f.has s a) ∧
  (∃ series : Nat → A, (∀ i j, series i = series j → i = j) ∧ ∀ i, f.has s (series i)) ∧
  InfiniteInKind f s

/-- One instance of the existential starting point of I.11's
last demonstration. If the witness is a mode, its substance is
present with it. Other objects need never occur. -/
def ExistingThing := ∃ w x, f.holds w x ∧ ∀ s, ModeOf f x s → f.holds w s

theorem hasBearer (a1 : A1 f) (real : ExistingThing f) :
    ∃ s, Substance f s ∧ ∃ w, f.holds w s := by
  obtain ⟨w,x,here,inheres⟩ := real
  rcases a1 x with sub | ⟨s,mode⟩
  · exact ⟨x,sub,w,here⟩
  · exact ⟨s,mode.1,w,inheres s mode⟩

theorem p11 (a1 : A1 f) (a4 : A4 f) (real : ExistingThing f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    (many : Abundant A) (joint : Pairwise f) (endowed : Endowed f) :
    ∃ g, Divine f g ∧ Necessary f g := by
  obtain ⟨g,sub,here⟩ := hasBearer f a1 real
  obtain ⟨a,seed⟩ := endowed g sub
  obtain ⟨series,injective⟩ := many
  have universal (b : A) : f.has g b := by
    obtain ⟨other,so,same,attr⟩ := joint a b
    have equal := p5 f separate unity fix so sub ⟨a,same,seed⟩
    exact equal ▸ attr
  have required : Necessary f g := fun w => Classical.byContradiction fun absent =>
    r.absence g sub ⟨w,absent⟩ (p7 f a4 r sub here).1
  have limitless := (p8 f a4 r separate unity fix sub here).2.1
  exact ⟨g,⟨sub,universal,⟨series,injective,fun i => universal _⟩,limitless⟩,required⟩

def Division (s : X) (parts : X → Prop) (w : W) :=
  (∃ x, parts x) ∧ (∀ x, parts x → x ≠ s) ∧
  (f.holds w s → ∀ x, parts x → Substance f x ∧ PartI.Shares f.has x s)

theorem sameNatureDivision (a4 : A4 f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {s : X} (sub : Substance f s) (actual : ∃ w, f.holds w s) : ¬ ∃ parts w, Division f s parts w := by
  rintro ⟨parts, w, ⟨x, member⟩, proper, retain⟩
  obtain ⟨sx, common⟩ := retain ((p7 f a4 r sub actual).2 w) x member
  exact proper x member (p5 f separate unity fix sx sub common)

theorem divineDivision (a4 : A4 f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {g : X} (god : Divine f g) (actual : ∃ w, f.holds w g) :
    ¬ ∃ parts w, Division f g parts w :=
  sameNatureDivision f a4 r separate unity fix god.1 actual

/-- A proposed division has at least two proper pieces present
together in an admissible state. This says nothing yet about
retaining substantial nature or the fate of the whole. -/
def Pieces (s : X) (parts : X → Prop) (w : W) :=
  (∃ x y, parts x ∧ parts y ∧ x ≠ y) ∧ ∀ x, parts x → x ≠ s ∧ f.holds w x

/-- The disputed step in the last sentence of I.12's demonstration.
If all resulting pieces have lost substantial nature, the substance
itself has ceased to exist. One survivor suffices to escape the rule. -/
def Exhausts (s : X) (parts : X → Prop) (w : W) :=
  (∀ x, parts x → ¬ Substance f x) → ¬ f.holds w s

/-- Three readings of a connection between a proper piece and
the whole under the proposed attribute. They can be tested
separately. None requires the piece to be a substance. -/
def LinkedPart (s : X) (a : A) (x : X) :=
  UnderAttribute f x a ∨ f.cause s x ∨ Overlap f x s

/-- I.12, first case. Derive what a surviving substantial piece
would have to be like before saying what a division preserves. -/
theorem substantialPiece (a4 : A4 f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {s x : X} {a : A} (whole : Substance f s) (attr : f.has s a)
    (part : Substance f x) (proper : x ≠ s) (here : ∃ w, f.holds w x) :
    Necessary f x ∧ InfiniteInKind f x ∧ r.inner x ∧
    ¬ PartI.Shares f.has x s ∧ ¬ LinkedPart f s a x := by
  obtain ⟨always,inf,_⟩ := p8 f a4 r separate unity fix part here
  have apart : ¬ PartI.Shares f.has x s :=
    fun common => proper (p5 f separate unity fix part whole common)
  refine ⟨always,inf,(p7 f a4 r part here).1,apart,?_⟩
  rintro (under|made|shared)
  · have path := (underIff f separate unity fix whole attr x).mp under
    exact proper (involvesSelf f part path).symm
  · exact p6 f a4 part (Ne.symm proper) made
  · exact p2 f part whole proper apart shared

/-- I.12. A true conception implying division must admit an outcome.
Leave both the connection of the pieces and the exhaustion premise
visible. Even without exhaustion we can say what survives. -/
theorem linkedPieces (a4 : A4 f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {s : X} (sub : Substance f s) (actual : ∃ w, f.holds w s)
    {a : A} (attr : f.has s a) (parts : X → Prop) (w : W)
    (cut : Pieces f s parts w) (link : ∀ x, parts x → LinkedPart f s a x) :
    f.holds w s ∧ (∀ x, parts x → ¬ Substance f x) ∧ ¬ Exhausts f s parts w := by
  have live := (p7 f a4 r sub actual).2 w
  have none (x) (member : parts x) (sx : Substance f x) : False := by
    obtain ⟨ne,here⟩ := cut.2 x member
    exact (substantialPiece f a4 r separate unity fix sub attr sx ne ⟨w,here⟩).2.2.2.2
      (link x member)
  exact ⟨live,none,fun loss => loss none live⟩

/-- At least one piece has all of its conceptual requirements
among the pieces. Its own concept is allowed. -/
def FromPieces (parts : X → Prop) :=
  ∃ x, parts x ∧ ∀ y, f.needs x y → parts y

theorem fromPiecesIff (a1 : A1 f) (parts : X → Prop) :
    FromPieces f parts ↔ ∃ x, parts x ∧ Substance f x := by
  constructor
  · rintro ⟨x,member,within⟩
    rcases a1 x with sub|⟨t,mode⟩
    · exact ⟨x,member,sub⟩
    · exact ⟨t,within _ mode.2.2.2,mode.1⟩
  · rintro ⟨x,member,sub⟩
    exact ⟨x,member,fun y h => (sub.2 y h).symm ▸ member⟩

/-- This interpretation of an exhaustive division has exactly
the force of the final dilemma in the demonstration. -/
theorem exhaustionIff (a1 : A1 f) (s : X) (parts : X → Prop) (w : W) :
    Exhausts f s parts w ↔ (f.holds w s → FromPieces f parts) := by
  rw [fromPiecesIff f a1]
  constructor
  · intro loss live
    exact Classical.byContradiction fun no => loss (fun x h sx => no ⟨x,h,sx⟩) live
  · intro retain none live
    obtain ⟨x,member,sx⟩ := retain live
    exact none x member sx

/-- True divisibility under an attribute requires a possible
outcome. If the whole survives, at least one piece must be
intelligible using only the resulting pieces. -/
def DivisibleUnder (s : X) (a : A) :=
  ∃ parts w, Pieces f s parts w ∧ (∀ x, parts x → LinkedPart f s a x) ∧
    (f.holds w s → FromPieces f parts)

theorem p12 (a1 : A1 f) (a4 : A4 f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    {s : X} (sub : Substance f s) (actual : ∃ w, f.holds w s) :
    ∀ a, f.has s a → ¬ DivisibleUnder f s a := by
  rintro a attr ⟨parts,w,cut,link,retain⟩
  exact (linkedPieces f a4 r separate unity fix sub actual attr parts w cut link).2.2
    ((exhaustionIff f a1 s parts w).mpr retain)

/-- I.13. Identify any proposed divine bearer with the necessary
witness from I.11. No link between the pieces and the whole is
assumed here. Endowment suffices to compare a substance with God.
The argument precedes I.14 and does not presuppose its conclusion. -/
theorem p13 (a1 : A1 f) (a4 : A4 f) (real : ExistingThing f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    (many : Abundant A) (joint : Pairwise f) (endowed : Endowed f) :
    (∃ g, Divine f g) ∧ ∀ g, Divine f g → Necessary f g ∧
      ∀ parts w, Pieces f g parts w →
        (∀ x, parts x → ModeOf f x g) ∧ ¬ FromPieces f parts ∧ ¬ Exhausts f g parts w := by
  obtain ⟨u,divine,live⟩ := p11 f a1 a4 real r separate unity fix many joint endowed
  refine ⟨⟨u,divine⟩,?_⟩
  intro g god
  have identify (x) (sx : Substance f x) : x = g := by
    obtain ⟨a,has⟩ := endowed x sx
    exact p5 f separate unity fix sx god.1 ⟨a,has,god.2.1 a⟩
  have here : Necessary f g := identify u divine.1 ▸ live
  refine ⟨here,?_⟩
  intro parts w cut
  have none (x) (member : parts x) (sx : Substance f x) : False :=
    (cut.2 x member).1 (identify _ sx)
  have outside : ¬ FromPieces f parts := by
    intro independent
    obtain ⟨x,member,sx⟩ := (fromPiecesIff f a1 parts).mp independent
    exact none x member sx
  refine ⟨?_,outside,fun loss => loss none (here w)⟩
  intro x member
  obtain ⟨s,mode⟩ := (a1 x).resolve_left (none _ member)
  exact identify s mode.1 ▸ mode

def Sole (g : X) := Divine f g ∧ ∀ s, Substance f s → s = g

theorem p14 (a1 : A1 f) (a4 : A4 f) (real : ExistingThing f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    (many : Abundant A) (joint : Pairwise f) (endowed : Endowed f) :
    ∃ g, Sole f g ∧ Necessary f g := by
  obtain ⟨g, god, required⟩ := p11 f a1 a4 real r separate unity fix many joint endowed
  refine ⟨g, ⟨god, ?_⟩, required⟩
  intro s sub
  obtain ⟨a, attr⟩ := endowed s sub
  exact p5 f separate unity fix sub god.1 ⟨a, attr, god.2.1 a⟩

theorem p15 (a1 : A1 f) (a4 : A4 f) (real : ExistingThing f) (r : SubstanceReasons f)
    (separate : DiscernibleOn f (Substance f)) (unity : AttributeUnity f) (fix : FixedModes f)
    (many : Abundant A) (joint : Pairwise f) (endowed : Endowed f) :
    ∃ g, Sole f g ∧ ∀ x, f.inside x g ∧ (x = g ∨ f.needs x g) ∧
      ∀ w, f.holds w x → f.holds w g := by
  obtain ⟨g, ⟨god, only⟩, required⟩ := p14 f a1 a4 real r separate unity fix many joint endowed
  refine ⟨g, ⟨god, only⟩, fun x => ⟨?_, ?_, fun w _ => required w⟩⟩
  · rcases a1 x with sub | ⟨s, sub, _, inside, _⟩
    · exact (only x sub) ▸ sub.1
    · exact (only s sub) ▸ inside
  · rcases a1 x with sub | ⟨s, sub, _, _, concept⟩
    · exact Or.inl (only x sub)
    · exact Or.inr ((only s sub) ▸ concept)

end Ethica.Proofs.I
