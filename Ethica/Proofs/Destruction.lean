import Ethica.PartIII.Conatus
import Ethica.Proofs.Duration

namespace Ethica.Proofs.III

open I II

variable {X A W T N Act K V : Type} {f : Frame X A W}
  {t : History f W Act} {m : Mechanism f Act K V}
  (q : Scope f T) (nature : X → W → N)

/-- A set of explanatory inputs is sufficient at the occurrence
if the same facts, together with the nature of the living subject,
settle that it does not continue through the interval. -/
def AccountsFor (x : X) (w : W) (now later : T) (inputs : X → Prop) :=
  ∀ v, q.present x v now → nature x w = nature x v →
    (∀ y, inputs y → nature y w = nature y v) → ¬ q.present x v later

/-- III.4. With the subject and all its intrinsic facts held fixed,
every sufficient causal account must contain a varying outside input.
The same comparison works simultaneously for every such account. -/
theorem lossReport {x : X} {w : W} {now later : T} (loss : Loss q x w now later)
    (openEnd : OpenDuration q nature x now later) :
    ∃ v, nature x w = nature x v ∧ q.present x v now ∧ q.present x v later ∧
      ∀ inputs, AccountsFor q nature x w now later inputs →
        ∃ y, inputs y ∧ y ≠ x ∧ nature y w ≠ nature y v := by
  obtain ⟨v,same,early,late⟩ := openEnd w loss.1
  refine ⟨v,same,early,late,fun inputs account => ?_⟩
  apply Classical.byContradiction
  intro none
  exact account v early same (fun y used => Classical.byContradiction fun ne =>
    none ⟨y,used,fun eq => ne (eq.symm ▸ same),ne⟩) late

/-- The informational reading has an exact cost. At every possible
loss, exclude the empty supplement to the nature of the subject. -/
theorem ownAccountIff (x : X) (now later : T) :
    OpenDuration q nature x now later ↔
      ∀ w, Loss q x w now later → ¬ AccountsFor q nature x w now later (fun _ => False) := by
  constructor
  · intro free w loss self
    obtain ⟨_,_,_,_,all⟩ := lossReport q nature loss free
    obtain ⟨_,impossible,_⟩ := all _ self
    exact impossible
  · intro no w here
    by_cases stays : q.present x w later
    · exact ⟨w,rfl,here,stays⟩
    apply Classical.byContradiction
    intro never
    exact no w ⟨here,stays⟩ fun v early same _ late => never ⟨v,same,early,late⟩

/-- A test of the individual records whether it continues. This need
not be an act of knowledge on the part of the subject. -/
def RecordsLife (t : History f W Act) (m : Mechanism f Act K V)
    (x : X) (date : T) (k : K) (yes : V) :=
  ∀ w, q.present x w date ↔ Readout t m w x k yes

/-- The last edge entering the subject's organization when a
dependency is traced back from x. The source can be indirect. -/
def Enters (inside : X → Prop) (x y : X) :=
  ¬ inside y ∧ ∃ z, inside z ∧ f.cause y z ∧
    f.needs z y ∧ (z = x ∨ PartII.Path f.cause z x)

/-- Unlike the global hypothesis in I.33, this excludes only
regresses that vary while the nature of x stays fixed AND that
remain entirely within the individual. -/
def LocalDescent (t : History f W Act) (m : Mechanism f Act K V)
    (inside : X → Prop) (x : X) (k : K) :=
  ∃ w v, nature x w = nature x v ∧ ∃ a : Nat → X × K, a 0 = (x,k) ∧
    ∀ n, inside (a n).1 ∧ m.uses (a (n+1)) (a n) ∧ Varies t m w v (a n)

theorem along {a : Nat → X × K} (edges : ∀ n, m.uses (a (n+1)) (a n)) (n : Nat) :
    (a n).1 = (a 0).1 ∨ PartII.Path f.cause (a n).1 (a 0).1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have cause := m.causal _ _ (edges n)
    exact Or.inr (ih.elim (fun eq => .edge (eq ▸ cause)) (fun path => .step cause path))

theorem crossing {inside : X → Prop} {x : X} {k : K} {w v : W}
    (a4 : A4 f) (own : inside x) (a : Nat → X × K) (start : a 0 = (x,k))
    (steps : ∀ n, m.uses (a (n+1)) (a n) ∧ Varies t m w v (a n)) :
    (∀ n, inside (a n).1) ∨
    ∃ y j, Enters (f := f) inside x y ∧ Varies t m w v (y,j) ∧ PartII.Path f.cause y x := by
  apply Classical.or_iff_not_imp_right.mpr
  intro none n
  induction n with
  | zero => rw [start]; exact own
  | succ n ih =>
    apply Classical.byContradiction
    intro out
    have edge := m.causal _ _ (steps n).1
    have route := along (m := m) (a := a) (fun i => (steps i).1) n
    rw [start] at route
    exact none ⟨_,_,⟨out,(a n).1,ih,edge,a4 _ _ edge,route⟩,(steps (n+1)).2,
      route.elim (fun eq => .edge (by change (a n).1 = x at eq; exact eq ▸ edge)) (fun path => .step edge path)⟩

/-- Any difference in continuation has an upstream cause. Without
a restriction on internal regresses this is a genuine disjunction. -/
theorem originOfLoss (h : Ground f) (p : Production f) (op : Operation p t m)
    {inside : X → Prop} {x : X} (own : inside x) {now later : T}
    {k : K} {yes : V} (record : RecordsLife q t m x later k yes)
    {w : W} (loss : Loss q x w now later)
    {v : W} (same : nature x w = nature x v) (continuation : q.present x v later) :
    LocalDescent nature t m inside x k ∨
      ∃ y j, Enters (f := f) inside x y ∧ Varies t m w v (y,j) ∧ PartII.Path f.cause y x := by
  have differs : Varies t m w v (x,k) :=
    fun eq => loss.2 ((record w).mpr ((eq yes).mpr ((record v).mp continuation)))
  obtain ⟨g,r,all⟩ := I.totalOperation h p op
  have source := (r.1.2 _ (t.divine w).1).trans (r.1.2 _ (t.divine v).1).symm
  obtain ⟨a,start,steps⟩ := traceFrom op.law source all differs
  rcases crossing (t := t) (m := m) h.cognition own a start steps with internal | enters
  · exact Or.inl ⟨w,v,same,a,start,fun n => ⟨internal n,steps n⟩⟩
  · exact Or.inr enters

/-- III.4, tracing the determination of a dated loss. The other case
is a comparison with the same nature and a longer duration. -/
theorem traceLoss (h : Ground f) (p : Production f) (op : Operation p t m)
    {inside : X → Prop} {x : X} (own : inside x) {now later : T}
    {k : K} {yes : V} (record : RecordsLife q t m x later k yes)
    (openEnd : OpenDuration q nature x now later)
    (localOrder : ¬ LocalDescent nature t m inside x k)
    {w : W} (loss : Loss q x w now later) :
    ∃ v y j, nature x w = nature x v ∧ q.present x v now ∧ q.present x v later ∧
      Enters (f := f) inside x y ∧ Varies t m w v (y,j) ∧ PartII.Path f.cause y x := by
  obtain ⟨v,same,early,late,_⟩ := lossReport q nature loss openEnd
  obtain ⟨y,j,external⟩ :=
    (originOfLoss q nature h p op own record loss same late).resolve_left localOrder
  exact ⟨v,y,j,same,early,late,external⟩

/-- A globally grounded mechanism cannot represent even two different
answers to this test. The local condition in III.4 is essential here. -/
theorem fixedLifetime (h : Ground f) (p : Production f) (op : Operation p t m)
    {x : X} {now later : T} {k : K} {yes : V}
    (record : RecordsLife q t m x later k yes) (base : GroundedAt m x)
    (openEnd : OpenDuration q nature x now later) {w : W} (loss : Loss q x w now later) :
    False := by
  obtain ⟨g,_,a,stable⟩ := pointwiseAction h p op base
  obtain ⟨v,_,_,late⟩ := openEnd w loss.1
  obtain ⟨b,acts,hit⟩ := (record v).mp late
  rw [(stable v).2 _ acts] at hit
  exact loss.2 ((record w).mpr ⟨a,(stable w).1.1,hit⟩)

open PartIII

/-- Interpret being in the same subject as belonging to its
essence (II.D2). The subject determines its essential features.
A destructive capacity has a witness with a sufficient explanation. -/
structure ConstitutionAt (world : World X) (now later : T) : Prop where
  continues : ∀ z, OpenDuration q nature z now later
  essential : ∀ x z, world.internalTo x z → ∀ w t, q.present x w t ↔ q.present z w t
  shared : ∀ x z, world.internalTo x z → ∀ w v, nature z w = nature z v → nature x w = nature x v
  fatal : ∀ y x, world.canDestroy y x →
    ∃ w, Loss q x w now later ∧ AccountsFor q nature x w now later (· = y)

variable {world : World X} {now later : T}

/-- III.5. Carry the explanation across an essential connection.
No closure rule for the capacity to destroy is needed. -/
theorem essentialContraries (c : ConstitutionAt q nature world now later) : E3P5 world := by
  rintro y x danger ⟨z,yIn,xIn⟩
  obtain ⟨w,loss,account⟩ := c.fatal y x danger
  have link := c.essential x z xIn
  have ends : Loss q z w now later :=
    ⟨(link w now).mp loss.1,fun live => loss.2 ((link w later).mpr live)⟩
  have explains : AccountsFor q nature z w now later (· = y) :=
    fun v early same given late =>
      account v ((link v now).mpr early) (c.shared x z xIn w v same) given ((link v later).mpr late)
  obtain ⟨v,same,_,_,outside⟩ := lossReport q nature ends (c.continues z)
  obtain ⟨j,rfl,_,varies⟩ := outside _ explains
  exact varies (c.shared j z yIn w v same)

/-- III.6 up to structural opposition. The final equivalence measures
the additional content of the transition to an active response. -/
theorem structuralAt (h : Ground f) (p : Production f)
    (c : ConstitutionAt q nature world now later)
    (manifest : ∀ x g, Root f g → Power f g x → world.expressesPower x) :
    StructuralOpposition world ∧ (ActiveStriving world ↔ OppositionImpliesResistance world) := by
  obtain ⟨g,r,profile,_,_⟩ := I.p34 h p
  obtain ⟨s,rs,_,range,_⟩ := I.p16 h p.express
  rw [r.1.2 s rs.1.1.1] at range
  have power := fun x => manifest x g r (Eq.mpr (congrFun profile x) (range.mp p.articulate x))
  have opposed := structural_reading world power (essentialContraries q nature c)
  exact ⟨opposed,fun active x y _ danger _ => (active x).2 y danger,active_reading world opposed⟩

end Ethica.Proofs.III
