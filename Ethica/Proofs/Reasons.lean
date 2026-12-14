import Ethica.Proofs.IdentityTests

namespace Ethica.Proofs.I

variable {X A W : Type} (f : Frame X A W)

/-- Relative to the original variation principle, demand that
a distinct producer be present where its effect occurs. -/
def PresentExplanation :=
  ∀ x w v, f.holds w x → ¬ f.holds v x →
    ∃ y, f.cause y x ∧ y ≠ x ∧ f.holds w y

theorem variation (r : CausalAccount f) : PresentExplanation f := by
  intro x w v here absent
  obtain ⟨req,rule,acts⟩ := r.covers w x here
  apply Classical.byContradiction
  intro none
  apply absent
  apply r.sufficient x req rule
  exact fun y used => (none ⟨y,r.produces x req rule y used,r.external x req rule y used,
    r.present w y x (acts y used)⟩).elim

theorem oldExplanation (r : CausalAccount f) : Explanation f := by
  intro x w v here absent
  obtain ⟨y,causes,diff,_⟩ := variation f r x w v here absent
  exact ⟨y,causes,diff⟩

/-- A representation theorem for the hypothesis, not a way to
infer actual causal mechanisms. The reconstructed schedule uses
the observed presence of the effect itself. -/
theorem accountIff : Nonempty (CausalAccount f) ↔ PresentExplanation f := by
  refine ⟨fun ⟨r⟩ => variation f r,fun law => ?_⟩
  let rules := fun x (req : X → Prop) =>
    (Necessary f x ∧ ∀ y, ¬ req y) ∨
    ∃ y, f.cause y x ∧ y ≠ x ∧ ∀ z, req z ↔ z = y
  have supplier (x req) (rule : rules x req) (y) (used : req y) : f.cause y x ∧ y ≠ x := by
    rcases rule with ⟨_,empty⟩ | ⟨z,cause,diff,only⟩
    · exact (empty y used).elim
    · rw [(only y).mp used]
      exact ⟨cause,diff⟩
  refine ⟨⟨rules,fun w y x => f.holds w y ∧ f.holds w x,
    fun x req rule y used => (supplier x req rule y used).1,
    fun x req rule y used => (supplier x req rule y used).2,
    fun _ _ _ act => act.1,?_,?_⟩⟩
  · intro w x here
    by_cases absent : ∃ v, ¬ f.holds v x
    · obtain ⟨v,no⟩ := absent
      obtain ⟨y,cause,ne,present⟩ := law x w v here no
      exact ⟨fun z => z = y,Or.inr ⟨y,cause,ne,fun _ => Iff.rfl⟩,
        fun z eq => ⟨eq.symm ▸ present,here⟩⟩
    · exact ⟨fun _ => False,Or.inl ⟨fun v => Classical.byContradiction fun no =>
        absent ⟨v,no⟩,fun _ => id⟩,fun _ h => h.elim⟩
  · rintro x req (⟨necessary,_⟩ | ⟨y,_,_,only⟩) w active
    · exact necessary w
    · exact (active y ((only y).mpr rfl)).2

/-- On one substance, the modal cost of any adequate account
can be stated exactly. An uninstantiated nature is still possible
in the domain of discourse. -/
theorem substanceAlternatives (a4 : A4 f) (r : CausalAccount f) {s : X}
    (sub : Substance f s) :
    (∃ w, f.holds w s) → SelfGrounded f r s ∧ FromItself f s := by
  rintro ⟨w,actual⟩
  obtain ⟨own,always⟩ := fromAccount f a4 r sub ⟨w,actual⟩
  exact ⟨own,(intrinsicIff w).mpr ⟨always,sub.2⟩⟩

/-- A6 as agreement with a real bearer of a nature. I.8s2
allows the essence of an absent mode to be understood through
its substance. -/
def representedAt (w : W) (x : X) :=
  ∃ y, f.holds w y ∧ (y = x ∨ ModeOf f x y)

/-- I.8s2 allows access to a nature through its bearer. Under Ground
this is universal, including for a mode that never occurs. It cannot
supply the occurrence premise for I.30. -/
theorem allNatures {f : Frame X A W} (h : Ground f) (w : W) (x : X) :
    representedAt f w x := by
  obtain ⟨g,r,always,_⟩ := p19 h
  refine ⟨g,always w,?_⟩
  rcases h.classification x with s | ⟨t,m⟩
  · exact Or.inl (r.1.2 _ s).symm
  · exact Or.inr (r.1.2 t m.1 ▸ m)

theorem substanceTruth {s : X} (sub : Substance f s) (w : W) :
    representedAt f w s ↔ f.holds w s := by
  constructor
  · rintro ⟨y,here,rfl | mode⟩
    · exact here
    · exact (mode.2.1 (sub.2 _ mode.2.2.2).symm).elim
  · exact fun here => ⟨s,here,Or.inl rfl⟩

/-- The further claim that a true idea stays true is exactly
the missing modal step for a represented substance. -/
theorem stableTruthIff {s : X} (sub : Substance f s) {w : W} (truth : representedAt f w s) :
    (∀ v, representedAt f w s → representedAt f v s) ↔ Necessary f s :=
  ⟨fun stable v => (substanceTruth f sub v).mp (stable v truth),
    fun always v _ => (substanceTruth f sub v).mpr (always v)⟩

/-- Once a universal sole substance occurs and the production
laws hold, the mere existence of some account has exactly the
modal strength of the necessary presence at issue in I.7. -/
theorem accountCost (a1 : A1 f) (a4 : A4 f) (p : Production f) {g : X}
    (sub : Substance f g) (every : ∀ a, f.has g a) (only : ∀ s, Substance f s → s = g)
    (here : ∃ w, f.holds w g) :
    Nonempty (CausalAccount f) ↔ Necessary f g := by
  refine ⟨fun ⟨r⟩ => (fromAccount f a4 r sub here).2,fun necessary => (accountIff f).mpr ?_⟩
  intro x u v _ absent
  have diff : g ≠ x := fun eq => absent (eq ▸ necessary v)
  obtain ⟨s,mode⟩ := (a1 x).resolve_left (fun sx => diff (only x sx).symm)
  have inside : f.inside x g := only s mode.1 ▸ mode.2.2.1
  obtain ⟨a,express⟩ := p.articulate x g sub inside
  exact ⟨g,p.efficacy g x a sub (every a) express,diff,necessary u⟩

/-- Merely asking for some way to mark intrinsic existence has the
strength of the variation principle, even without a production law. -/
theorem reasonCost : Nonempty (Reasons f) ↔ Explanation f := by
  constructor
  · rintro ⟨r⟩ x w v here absent
    exact (r.explain w x here).resolve_left (r.absence x ⟨v,absent⟩)
  · intro explain
    refine ⟨Necessary f,?_,fun _ ⟨w,no⟩ always => no (always w)⟩
    intro w x here
    by_cases missing : ∃ v, ¬ f.holds v x
    · obtain ⟨v,no⟩ := missing
      exact Or.inr (explain x w v here no)
    · exact Or.inl (fun v => Classical.byContradiction fun no => missing ⟨v,no⟩)

/-- With A3 read as a causal equation, the outstanding positive
principle concerns exactly those occurrences supplied by no other cause. -/
theorem givenCost (given : Determined f) (inner : X → Prop) :
    PositiveReason f inner ↔
    ∀ w x, f.holds w x → f.cause x x → (∀ y, f.cause y x → y = x) → inner x := by
  constructor
  · exact fun law w x here _ only => (law w x here).resolve_right
      (fun ⟨y,hy,ne⟩ => ne (only y hy))
  · intro law w x here
    by_cases outside : ∃ y, f.cause y x ∧ y ≠ x
    · exact Or.inr outside
    have only : ∀ y, f.cause y x → y = x := fun y h =>
      Classical.byContradiction fun ne => outside ⟨y,h,ne⟩
    obtain ⟨y,_,cause⟩ := (given w x).mp here
    exact Or.inl (law w x here (only y cause ▸ cause) only)

/-- The additional explanatory demand on modes that change their presence.
The producer need not be present with the effect. -/
def ModeExplanation := ∀ x s, ModeOf f x s → ∀ w v, f.holds w x → ¬ f.holds v x →
  ∃ y, f.cause y x ∧ y ≠ x

theorem modeCost (a1 : A1 f) (reasons : Nonempty (SubstanceReasons f)) :
    Nonempty (Reasons f) ↔ ModeExplanation f := by
  rw [reasonCost]
  refine ⟨fun law x _ _ => law x,?_⟩
  obtain ⟨book⟩ := reasons
  intro law x w v live gap
  rcases a1 x with sub | ⟨s,mode⟩
  · exact (book.explain x sub w live).resolve_left (book.absence x sub ⟨v,gap⟩)
  · exact law x s mode w v live gap

def FormerGround :=
  A1 f ∧ A4 f ∧ Possible f ∧ Explanation f ∧ Discernible f ∧ AttributeUnity f ∧
    FixedModes f ∧ Abundant A ∧ Pairwise f ∧ Endowed f

theorem formerIff : FormerGround f ↔ Ground f ∧ Possible f ∧ ModeExplanation f ∧ Discernible f := by
  constructor
  · rintro ⟨a1,a4,possible,explain,sep,unity,fix,many,joint,endowed⟩
    obtain ⟨series,distinct⟩ := many
    obtain ⟨g,sub,_⟩ := joint (series 0) (series 0)
    obtain ⟨w,actual⟩ := possible g
    have start : ExistingThing f := ⟨w,g,actual,fun s mode =>
      (mode.2.1 (sub.2 s mode.2.2.2).symm).elim⟩
    obtain ⟨r⟩ := (reasonCost f).mpr explain
    exact ⟨⟨a1,a4,start,⟨r.substances⟩,sep.substances,unity,fix,
      ⟨series,distinct⟩,joint,endowed⟩,possible,(fun x _ _ => explain x),sep⟩
  · rintro ⟨h,possible,modes,sep⟩
    have book := (modeCost f h.classification h.reasons).mpr modes
    exact ⟨h.classification,h.cognition,possible,(reasonCost f).mp book,sep,
      h.unity,h.fixed,h.abundant,h.joint,h.endowed⟩

/-- The stronger schedule can be recovered retrospectively. This step
uses production and the conclusions about the sole substance. -/
theorem withProduction (p : Production f) (h : Ground f) : Nonempty (CausalAccount f) := by
  obtain ⟨g,r,necessary,_⟩ := p19 h
  exact (accountCost f h.classification h.cognition p r.1.1.1 r.1.1.2.1 r.1.2
    (h.realized r.1.1.1)).mpr necessary

theorem allModesReal (possible : Possible f) {C : Type} (d : Presentation X A C) (g : X) (y : C) :
    RealContent f d g y ↔ About f d g y := by
  refine ⟨realAbout d,?_⟩
  rintro (aspect | ⟨x,mode,item⟩)
  · exact Or.inl aspect
  · obtain ⟨w,here⟩ := possible x
    exact Or.inr ⟨x,w,mode,here,item⟩

namespace ReasonTests

open Models

theorem profileOnly (present : Bool → Unit → Prop) :
    Divine (bare (fun (_ : Unit) _ => True) present) () :=
  ⟨sub _ _ _,fun _ => trivial,⟨id,fun _ _ eq => eq,fun _ => trivial⟩,
    fun ⟨_,_,ne,_⟩ => ne rfl⟩

/-- A reflexive equation can preserve whatever value was already
assigned. Even A3 read as the two directions of that equation
does not justify the sufficient-reason assumption. -/
theorem circular :
    Divine changing () ∧ Determined changing ∧ ExistingThing changing ∧ A4 changing ∧
    representedAt changing true () ∧ ¬ representedAt changing false () ∧
    ¬ Nonempty (CausalAccount changing) := by
  have s : Substance changing () := sub _ _ _
  have absent : ¬ changing.holds false () := Bool.false_ne_true
  exact ⟨profileOnly _,withoutSelf.1,⟨true,(),rfl,fun _ _ => rfl⟩,withoutSelf.2.1,
    (substanceTruth changing s true).mpr rfl,
    fun truth => absent ((substanceTruth changing s false).mp truth),
    fun ⟨r⟩ => absent ((fromAccount changing withoutSelf.2.1 r s ⟨true,rfl⟩).2 false)⟩

def vacant := bare (fun (_ : Unit) _ => True) (fun _ _ => False)

theorem neverPresent :
    A1 vacant ∧ A4 vacant ∧ Pairwise vacant ∧ Endowed vacant ∧
    Discernible vacant ∧ AttributeUnity vacant ∧ FixedModes vacant ∧ Abundant Nat ∧
    Nonempty (CausalAccount vacant) ∧ ¬ ExistingThing vacant ∧
    Divine vacant () ∧ ¬ ∃ g, Divine vacant g ∧ Necessary vacant g := by
  refine ⟨fun _ => Or.inl (sub _ _ _),fun _ _ eq => Eq.symm eq,
    fun _ _ => ⟨(),sub _ _ _,trivial,trivial⟩,fun _ _ => ⟨0,trivial⟩,
    fun _ _ ne => (ne rfl).elim,fun _ _ _ _ _ _ => Iff.rfl,fixed _ _,many,
    (accountIff _).mpr (fun _ _ _ h _ => False.elim h),?_,profileOnly _,?_⟩
  · rintro ⟨_,_,h,_⟩
    exact h
  · rintro ⟨_,_,always⟩
    exact always false

/-- The two modes 1 and 2 alternate. Each causes the other.
The source is present but does not produce either mode. -/
def alternating : Frame Nat Nat Bool := { Witness.frame with
  holds := fun w x => (x = 1 → w = true) ∧ (x = 2 → w = false)
  cause := fun y x => (y = 0 ∧ x ≠ 1 ∧ x ≠ 2) ∨ (y = 1 ∧ x = 2) ∨ (y = 2 ∧ x = 1) }

theorem missingSource :
    Ground alternating ∧ Possible alternating ∧ ModeExplanation alternating ∧
      Discernible alternating ∧ ¬ Nonempty (CausalAccount alternating) := by
  rw [← and_assoc (b := Discernible alternating), ← and_assoc (b := ModeExplanation alternating ∧ Discernible alternating), ← and_assoc, ← formerIff]
  have prior := Witness.ground
  have separate : Discernible alternating := Witness.labelTests rfl
  refine ⟨⟨prior.classification,?_,?_,?_,separate,prior.unity,prior.fixed,prior.abundant,
    prior.joint,prior.endowed⟩,?_⟩
  · rintro y x (⟨zero,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩)
    · exact Or.inl zero
    · exact Or.inr (by decide)
    · exact Or.inr Nat.one_ne_zero
  · intro x
    by_cases eq : x = 1
    · exact ⟨true,fun _ => rfl,fun bad => by omega⟩
    · exact ⟨false,fun bad => (eq bad).elim,fun _ => rfl⟩
  · intro x _ _ _ absent
    by_cases one : x = 1
    · exact ⟨2,Or.inr (Or.inr ⟨rfl,one⟩),by omega⟩
    by_cases two : x = 2
    · exact ⟨1,Or.inr (Or.inl ⟨rfl,two⟩),by omega⟩
    exact (absent ⟨fun h => (one h).elim,fun h => (two h).elim⟩).elim
  · intro h
    have here : alternating.holds true 1 := ⟨fun _ => rfl,fun h => by omega⟩
    have absent : ¬ alternating.holds false 1 := fun h => Bool.false_ne_true (h.1 rfl)
    obtain ⟨y,cause,_,live⟩ := (accountIff _).mp h 1 true false here absent
    have two : y = 2 := by simp [alternating] at cause; exact cause
    exact Bool.false_ne_true (live.2 two).symm

def dormant : Frame Nat Nat Bool := { Witness.frame with
  holds := fun w x => x = 0 ∨ w = true ∧ x ≠ 1 }

def production : Production dormant where
  express := Witness.production.express
  articulate := Witness.production.articulate
  efficacy := Witness.production.efficacy

theorem partialDomain : Ground dormant where
  classification := Witness.ground.classification
  cognition := Witness.ground.cognition
  existing := ⟨true,2,Or.inr ⟨rfl,by decide⟩,fun _ mode => Or.inl (Witness.only mode.1)⟩
  reasons := ⟨(sourceAccount dormant 0 (fun w x => w = true ∧ x ≠ 1)
    (fun _ => Or.inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

theorem unrealized :
    Ground dormant ∧ Nonempty (Production dormant) ∧ ¬ FormerGround dormant ∧
    Root dormant 0 ∧ Necessary dormant 0 ∧ ModeOf dormant 1 0 ∧
    (∀ w, representedAt dormant w 1 ∧ ¬ dormant.holds w 1) ∧
    dormant.holds true 2 ∧ ¬ dormant.holds false 2 := by
  have mode : ModeOf dormant 1 0 := ⟨Witness.sub,Nat.one_ne_zero,Or.inr rfl,Or.inl rfl⟩
  have absent (w) : ¬ dormant.holds w 1 :=
    fun h => h.elim Nat.one_ne_zero (fun h => h.2 rfl)
  obtain ⟨g,r,always,_⟩ := p19 partialDomain
  have zero := Witness.only r.1.1.1
  subst g
  refine ⟨partialDomain,⟨production⟩,?_,r,always,mode,
    fun w => ⟨⟨0,always w,Or.inr mode⟩,absent w⟩,Or.inr ⟨rfl,by decide⟩,
    fun h => h.elim (by decide : 2 ≠ 0) (fun h => Bool.false_ne_true h.1)⟩
  intro former
  obtain ⟨w,here⟩ := ((formerIff _).mp former).2.1 1
  exact absent w here

theorem absentContent :
    ThroughAttribute dormant Witness.restricted ∧
    About dormant Witness.restricted 0 (.inl 1) ∧
    ¬ InNature dormant Witness.restricted (.inl 1) := by
  have via : ThroughAttribute dormant Witness.restricted := Witness.limitedIntellect.2.1
  refine ⟨via,Or.inr ⟨1,unrealized.2.2.2.2.2.1,rfl⟩,?_⟩
  obtain ⟨_,_,range⟩ := literalRange partialDomain Witness.restricted via
  have classified := (range (InNature dormant Witness.restricted)).mp (fun _ h => h)
  intro real
  rcases classified _ real with ⟨_,_,eq⟩ | ⟨x,w,_,here,eq⟩
  · cases eq
  · simp [Witness.restricted] at eq
    split at eq
    · contradiction
    · cases eq
      exact (unrealized.2.2.2.2.2.2.1 w).2 here

/-- Keep the same subjects, inherence, requirements and dates as Witness.
Vary only the attribute labels on modes and the provision of causes for
modes. The substance keeps all attributes and its own causal edge. -/
def restricted (labels causes : Bool) : Frame Nat Nat Bool :=
  { Witness.frame with
    has := fun x a => x = 0 ∨ (labels = true ∧ x = a+1)
    cause := fun y x => (x = 0 ∨ causes = true) ∧ Witness.frame.cause y x }

/-- Each global requirement can fail independently of the other.
Both varying modes 1 and 2 remain in the domain in all four cases. -/
theorem globalCosts (labels causes : Bool) :
    let f := restricted labels causes
    (Discernible f ↔ labels = true) ∧ (Nonempty (Reasons f) ↔ causes = true) := by
  intro f
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro disc
    cases labels
    · exfalso
      apply (discernibilityCost f).mp disc 1 2 (by decide)
      constructor
      · intro a
        simp [f,restricted]
      · intro m
        simp [Modifications,f,restricted,Witness.frame]
    · rfl
  · rintro rfl
    apply (discernibilityCost f).mpr
    rintro x y ne ⟨same,mods⟩
    apply (discernibilityCost Witness.frame).mp Witness.separate x y ne
    exact ⟨fun a => by simpa [f,restricted,Witness.frame] using same a,mods⟩
  · intro reasons
    obtain ⟨_,edge,_⟩ := (reasonCost f).mp reasons 1 true false (.inr rfl)
      (by simp [f,restricted,Witness.frame])
    exact edge.1.resolve_left (by decide)
  · rintro rfl
    apply (reasonCost f).mpr
    intro x _ _ _ gone
    exact ⟨0,⟨.inr rfl,.inl rfl⟩,fun eq => gone (.inl eq.symm)⟩

/-- Construct the shared foundation on the unchanged domain, even when two
present modes have identical profiles and unexplained variation. -/
theorem scopedGround (labels causes : Bool) : Ground (restricted labels causes) := by
  let f := restricted labels causes
  have only {x} (s : Substance f x) := Witness.only (x := x) s
  have book : SubstanceReasons f :=
    ⟨(· = 0),fun _ s _ _ => .inl (only s),fun _ s ⟨_,absent⟩ _ => absent (.inl (only s))⟩
  refine ⟨Witness.ground.classification,(fun y x edge => Witness.ground.cognition y x edge.2),
    Witness.ground.existing,⟨book⟩,?_,?_,?_,Witness.ground.abundant,?_,?_⟩
  · exact fun _ _ sx sy ne => (ne ((only sx).trans (only sy).symm)).elim
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl
  · exact fun a b => ⟨0,Witness.sub,.inl rfl,.inl rfl⟩
  · exact fun _ s => ⟨0,.inl (only s)⟩

theorem scopedRoot (labels causes : Bool) :
    ∃ g, Root (restricted labels causes) g :=
  root (scopedGround labels causes)

end ReasonTests

/-- With at least one state and A1 and A4 fixed, the remaining
premises of the I.14 reconstruction can all be recovered. -/
theorem monismCost (w : W) (a1 : A1 f) (a4 : A4 f) :
    (∃ g, Sole f g ∧ Necessary f g) ↔
      ExistingThing f ∧ Nonempty (SubstanceReasons f) ∧ DiscernibleOn f (Substance f) ∧
      AttributeUnity f ∧ FixedModes f ∧ Abundant A ∧ Pairwise f ∧ Endowed f := by
  constructor
  · rintro ⟨g,⟨god,only⟩,always⟩
    obtain ⟨series,inj,_⟩ := god.2.2.1
    have endowed : Endowed f := fun s sub => ⟨series 0,(only s sub).symm ▸ god.2.1 _⟩
    have unique : NoSharing f := fun x y sx sy _ => (only x sx).trans (only y sy).symm
    obtain ⟨disc,unity,fixed⟩ := (substanceSharingCost f endowed).mp unique
    refine ⟨⟨w,g,always w,fun s mode => (only s mode.1).symm ▸ always w⟩,
      (substanceReasonCost f a4).mpr ?_,disc,unity,fixed,⟨series,inj⟩,
      fun a b => ⟨g,god.1,god.2.1 a,god.2.1 b⟩,endowed⟩
    exact fun s sub _ => (only s sub).symm ▸ always
  rintro ⟨real,⟨book⟩,disc,unity,fixed,many,pair,endowed⟩
  exact p14 f a1 a4 real book disc unity fixed many pair endowed

/-- The shared foundation places no further requirement on the
discernibility of modes or the explanation of their variation. -/
theorem groundCost :
    Ground f ↔ Nonempty W ∧ A1 f ∧ A4 f ∧ ∃ g, Sole f g ∧ Necessary f g := by
  constructor
  · intro h
    obtain ⟨w,_⟩ := h.existing
    exact ⟨⟨w⟩,h.classification,h.cognition,
      (monismCost f w h.classification h.cognition).mpr ⟨h.existing,h.reasons,
        h.distinction,h.unity,h.fixed,h.abundant,h.joint,h.endowed⟩⟩
  · rintro ⟨⟨w⟩,a1,a4,one⟩
    obtain ⟨real,book,disc,unity,fix,many,joint,endowed⟩ := (monismCost f w a1 a4).mp one
    exact ⟨a1,a4,real,book,disc,unity,fix,many,joint,endowed⟩

/-- At any occupied state it suffices that *some* substance
be present. The uniqueness argument then identifies the bearer. -/
theorem inherenceCost (a1 : A1 f) :
    (∃ g, Root f g) ↔
      (∃ g, Sole f g) ∧
      ∀ w, (∃ x, f.holds w x) → ∃ s, Substance f s ∧ f.holds w s := by
  constructor
  · rintro ⟨g,sole,all⟩
    refine ⟨⟨g,sole⟩,?_⟩
    rintro w ⟨x,here⟩
    exact ⟨g,sole.1.1,(all x).2.2 w here⟩
  rintro ⟨⟨g,god,only⟩,occupied⟩
  refine ⟨g,⟨god,only⟩,fun x => ?_⟩
  have present (w) (here : f.holds w x) : f.holds w g := by
    obtain ⟨s,sub,live⟩ := occupied w ⟨x,here⟩
    exact only s sub ▸ live
  rcases a1 x with sub | ⟨s,sub,_,inside,needs⟩
  · exact ⟨(only x sub) ▸ sub.1,.inl (only x sub),present⟩
  exact ⟨(only s sub) ▸ inside,.inr (only s sub ▸ needs),present⟩

theorem Root.necessaryIff {f : Frame X A W} {g : X} (rooted : Root f g) :
    Necessary f g ↔ ∀ w, ∃ x, f.holds w x := by
  refine ⟨fun always w => ⟨g,always w⟩,?_⟩
  intro occupied w
  obtain ⟨x,here⟩ := occupied w
  exact (rooted.2 x).2.2 w here

/-- The one-object example has an actual thing and meets the
causal equation. Its empty state still separates I.15 from I.14. -/
theorem ReasonTests.emptyState :
    let f := Models.changing
    A1 f ∧ A4 f ∧ Determined f ∧ ExistingThing f ∧ Root f () ∧
      ¬ (∃ g, Sole f g ∧ Necessary f g) := by
  intro f
  obtain ⟨god,eq,actual,a4,_⟩ := ReasonTests.circular
  have root : Root f () :=
    ⟨⟨god,fun _ _ => rfl⟩,fun _ => ⟨rfl,.inl rfl,fun _ => id⟩⟩
  refine ⟨fun _ => .inl god.1,a4,eq,actual,root,?_⟩
  rintro ⟨⟨⟩,_,always⟩
  obtain ⟨_,here⟩ := root.necessaryIff.mp always false
  exact Bool.false_ne_true here

end Ethica.Proofs.I
