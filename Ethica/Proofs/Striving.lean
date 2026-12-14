import Ethica.Proofs.Conatus

namespace Ethica.Proofs.III

open PartIII

variable {X S A W H Rule Move N : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : Life world S Move}

/-- An actual nature prescribes the contribution its bearer makes alone
(none) or with a partner (some y). This is the bearer's contribution,
not the outcome after interference by other things. -/
structure Dynamics (l : Life world S Move) (o : I.Order f H Rule) (N : Type) where
  essence : X → N
  response : N → Option X → Move
  perform : Rule → Option X → Move
  nature : ∀ g x, I.Divine f g → response (essence x) = perform (o.law g x)
  internal : ∀ w x rule, o.acts w x rule → ∀ c, l.internal x (perform rule c)

/-- Interpret expression of power by the production of an effect by
a thing that itself follows from divine nature. -/
structure Embodiment (l : Life world S Move) (o : I.Order f H Rule)
    (p : I.Production f) : Prop where
  ground : I.Ground f
  real : I.Realizes p o
  effective : ∀ w x a, o.acts w x a → f.cause x (o.event x a)
  manifests : ∀ x g y, I.Root f g → I.Follows p g x → f.cause x y → world.expressesPower x
  lift : DestructionLifts world
  response : OppositionImpliesResistance world

variable (d : Dynamics l o N)

include d in
theorem activeMoves (b : Embodiment l o p) :
    ActiveStriving world ∧ ∀ x, (∃ y, f.cause x y) ∧ ∃ a, Safeguard l x a := by
  have op := I.Order.operation b.real
  have recorded := I.eventReading b.ground p op.exercise (fun _ _ _ follows => op.possible follows)
  have localEvents := (I.eventLocalIff o.history).mpr b.effective
  have effects (x) : ∃ y, f.cause x y := by
    obtain ⟨y,_,cause,_⟩ := I.probeEffect b.ground p localEvents recorded x trivial
    exact ⟨y,cause⟩
  obtain ⟨g,r,profile,_,_⟩ := I.p34 b.ground p
  obtain ⟨z, rz, causes⟩ := I.p18 b.ground p
  rw [r.1.2 _ rz.1.1.1] at causes
  have power (x) : world.expressesPower x := by
    obtain ⟨y, produced⟩ := effects x
    exact b.manifests x g y r (Eq.mp (congrFun profile x) (causes x).1) produced
  have available (x) : ∃ a, l.internal x a := by
    obtain ⟨_, _, enabled⟩ := I.uniqueActions b.ground p o b.real
    obtain ⟨rule, given, _⟩ := enabled o.initial x
    exact ⟨_, d.internal _ _ _ given.1 none⟩
  obtain ⟨active, safe⟩ := resistance l b.lift power b.response available
  exact ⟨active, fun x => ⟨effects x, safe x⟩⟩

def Exercise (x : X) (c : Option X) (a : Move) :=
  ∃ w rule, o.acts w x rule ∧ d.perform rule c = a

def Exertion (x : X) (c : Option X) (a : Move) :=
  Exercise d x c a ∧ Safeguard l x a

/-- Against a witnessed threat, compare two possible next steps
from exactly the same living state. This covers every contribution
of the subject, even the one it makes in company with the threat.
No rule combines the two moves or guarantees victory. -/
theorem alternative (h : I.Ground f) (real : I.Realizes p o) {x y : X}
    (danger : world.canDestroy y x) :
    ∃ s a, l.alive x s ∧ l.source y a ∧ ¬ l.alive x (l.step s a) ∧
      ∀ c, ∃ b, Exercise d x c b ∧ b ≠ a ∧ l.alive x (l.step s b) := by
  obtain ⟨s,a,before,source,after⟩ := l.destruction y x danger
  obtain ⟨_,_,enabled⟩ := I.uniqueActions h p o real
  obtain ⟨rule,act,_⟩ := enabled o.initial x
  refine ⟨s,a,before,source,after,fun c => ?_⟩
  have alive := l.preserves x s _ before (d.internal _ _ _ act.1 c)
  exact ⟨_,⟨o.initial,rule,act.1,rfl⟩,fun eq => after (eq ▸ alive),alive⟩

def Striving (x : X) (n : N) :=
  world.expressesPower x ∧ (∀ y, world.canDestroy y x → world.resists x y) ∧
  ∀ c a, d.response n c = a ↔ Exertion d x c a

/-- Only the profiles of actual essences need to be identifiable. -/
def Distinguishes := ∀ x n, d.response n = d.response (d.essence x) → n = d.essence x

theorem determinedExercise (b : Embodiment l o p) (x : X) (c : Option X) (a : Move) :
    Exercise d x c a ↔ d.response (d.essence x) c = a := by
  constructor
  · rintro ⟨w, rule, acts, result⟩
    rw [d.nature (o.source w) x (o.divine w), ← ((o.rule w x rule).mp acts).2]
    exact result
  · intro result
    obtain ⟨_, _, enabled⟩ := I.uniqueActions b.ground p o b.real
    obtain ⟨rule, det, _⟩ := enabled o.initial x
    refine ⟨o.initial, rule, det.1, ?_⟩
    rwa [((o.rule _ _ _).mp det.1).2, ← d.nature _ _ (o.divine _)]

theorem contribution (b : Embodiment l o p) (x : X) (c : Option X) (a : Move) :
    Exertion d x c a ↔ d.response (d.essence x) c = a := by
  refine ⟨fun exert => (determinedExercise d b x c a).mp exert.1, fun same => ?_⟩
  have exercise := (determinedExercise d b x c a).mpr same
  refine ⟨exercise, ?_⟩
  obtain ⟨w, rule, acts, rfl⟩ := exercise
  rw [internalPreservation]
  exact d.internal w x rule acts c

/-- Forget the names of powers. A candidate here is an arbitrary
prescription of a move in each setting, including prescriptions that
no name denoted in the starting model. -/
def profiles : Dynamics l o (Option X → Move) where
  essence x := d.response (d.essence x)
  response := id
  perform := d.perform
  nature := d.nature
  internal := d.internal

/-- III.7 in the domain of dispositions. III.6 and the causal
argument still have to show that the actual prescription strives.
Identification of prescriptions needs only function equality. -/
theorem strivingMoves (b : Embodiment l o p) (x : X) (r : Option X → Move) :
    Striving (profiles d) x r ↔ r = d.response (d.essence x) := by
  constructor
  · intro strive
    funext c
    exact ((contribution d b x c _).mp ((strive.2.2 c _).mp rfl)).symm
  · rintro rfl
    obtain ⟨power,resists⟩ := (activeMoves d b).1 x
    exact ⟨power,resists,fun c a => (contribution d b x c a).symm⟩

/-- The same plan of responses can have more than one name. -/
theorem strivingProfile (b : Embodiment l o p) (x : X) (n : N) :
    Striving d x n ↔ d.response n = d.response (d.essence x) :=
  strivingMoves d b x (d.response n)

theorem identityOfDistinction (b : Embodiment l o p) (unique : Distinguishes d) (x : X) :
    ∀ n, Striving d x n ↔ n = d.essence x := by
  intro n
  rw [strivingProfile d b]
  exact ⟨unique x n, congrArg d.response⟩

theorem identityIff (b : Embodiment l o p) :
    (∀ x n, Striving d x n → n = d.essence x) ↔ Distinguishes d :=
  ⟨fun same x n profile => same x n ((strivingProfile d b x n).mpr profile),
    fun unique x n => (identityOfDistinction d b unique x n).mp⟩

/-- The unimpeded path can always be continued. Sustaining the
subject's own contribution imposes no bound on the number of steps. -/
theorem unimpededMoves (h : I.Ground f) (real : I.Realizes p o) (x : X) (s : S) (live : l.alive x s)
    (partners : Nat → Option X) :
    ∃ path : Nat → S, ∃ acts : Nat → Move, path 0 = s ∧ ∀ t,
      l.alive x (path t) ∧ path (t+1) = l.step (path t) (acts t) ∧
      Exertion d x (partners t) (acts t) := by
  obtain ⟨_,_,enabled⟩ := I.uniqueActions h p o real
  obtain ⟨rule,given,_⟩ := enabled o.initial x
  let acts := fun t => d.perform rule (partners t)
  let path : Nat → S := Nat.rec s (fun t state => l.step state (acts t))
  have exert (t) : Exertion d x (partners t) (acts t) := by
    refine ⟨⟨o.initial,rule,given.1,rfl⟩,?_⟩
    rw [internalPreservation]
    exact d.internal _ _ _ given.1 _
  have stays := persists l x path acts live (fun _ => rfl) (fun t => (exert t).2.1)
  exact ⟨path, acts, rfl, fun t => ⟨stays t, rfl, exert t⟩⟩

end Ethica.Proofs.III
