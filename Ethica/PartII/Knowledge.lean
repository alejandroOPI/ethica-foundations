import Ethica.PartII.Embodiment

namespace Ethica.PartII

variable {State Observation Value Idea : Type}

def Determines (observe : State → Observation) (target : State → Value) : Prop :=
  ∀ first second, observe first = observe second → target first = target second

theorem indistinguishable (observe : State → Observation) (target : State → Value)
    {first second : State} (same : observe first = observe second)
    (different : target first ≠ target second) : ¬ Determines observe target :=
  fun adequate => different (adequate first second same)

namespace Contact

structure Scene where
  body : Bool
  external : Bool
  hiddenPart : Bool
  lifespan : Nat
  outsideDuration : Nat

def impression (scene : Scene) := scene.body == scene.external

def first : Scene := ⟨true, true, true, 1, 2⟩
def second : Scene := ⟨false, false, false, 2, 1⟩

theorem e2p24 : ¬ Determines impression Scene.hiddenPart :=
  indistinguishable impression _ (first := first) (second := {first with hiddenPart := false})
    rfl (by decide)

theorem e2p25 : ¬ Determines impression Scene.external :=
  indistinguishable impression _ (first := first) (second := second) rfl (by decide)

theorem e2p27 : ¬ Determines impression Scene.body :=
  indistinguishable impression _ (first := first) (second := second) rfl (by decide)

theorem e2p28 : ¬ Determines impression (fun scene => (scene.body, scene.external)) :=
  fun clear => e2p25 fun left right same => congrArg Prod.snd (clear left right same)

theorem e2p29 (reflect : Bool → Idea) : ¬ Determines (fun scene => reflect (impression scene)) Scene.body :=
  fun adequate => e2p27 fun left right same => adequate left right (congrArg reflect same)

theorem e2p30 : ¬ Determines impression Scene.lifespan :=
  indistinguishable impression _ (first := first) (second := {first with lifespan := 2})
    rfl (by decide)

theorem e2p31 : ¬ Determines impression Scene.outsideDuration :=
  indistinguishable impression _ (first := first) (second := {first with outsideDuration := 1})
    rfl (by decide)

theorem perfect_signal : Determines (fun scene : Scene => (scene.body, scene.external)) Scene.external :=
  fun _ _ same => congrArg Prod.snd same

end Contact

theorem e2p26 (impression : State → Observation) (perception : Observation → Value) :
    Determines impression (fun state => perception (impression state)) :=
  fun _ _ same => congrArg perception same

theorem e2p32 (ideaOf : State → Idea) (denote : Idea → State)
    (faithful : ∀ state, denote (ideaOf state) = state)
    (divine : Idea → State → Prop) (canonical : ∀ idea state, divine idea state → idea = ideaOf state) :
    ∀ idea state, divine idea state → denote idea = state := by
  intro idea state represented
  rw [canonical idea state represented, faithful]

theorem e2p33 (positive divine accurate : Idea → Prop)
    (included : ∀ idea, positive idea → divine idea)
    (truth : ∀ idea, divine idea → accurate idea) :
    ¬ ∃ idea, positive idea ∧ ¬ accurate idea := by
  rintro ⟨idea, content, falsehood⟩
  exact falsehood (truth idea (included idea content))

theorem e2p34 (adequate divine accurate : Idea → Prop)
    (complete : ∀ idea, adequate idea → divine idea)
    (truth : ∀ idea, divine idea → accurate idea) :
    ∀ idea, adequate idea → accurate idea :=
  fun idea clear => truth idea (complete idea clear)

theorem e2p35 (observe : State → Observation) (target : State → Value)
    (predict : Observation → Value) (coverage : ∀ signal, ∃ state, observe state = signal ∧
      predict signal = target state) {actual : State}
    (error : predict (observe actual) ≠ target actual) : ¬ Determines observe target := by
  obtain ⟨alternative, same, fits⟩ := coverage (observe actual)
  intro clear
  exact error (fits.trans (clear alternative actual same))

theorem e2p36 (law : State → Idea → Value) (observe : State → Observation)
    (idea : Idea) {first second : State} (same : observe first = observe second)
    (different : law first idea ≠ law second idea) :
    PartI.Determinate (fun state subject value => value = law state subject) ∧
    ¬ Determines observe (fun state => law state idea) ∧
    Determines id (fun state => law state idea) :=
  ⟨PartI.e1p29 _ law id (fun _ _ _ => Iff.rfl),
   indistinguishable observe _ same different,
   fun _ _ equal => congrArg (fun state => law state idea) equal⟩

theorem e2p37 (common : State → Prop) (all : ∀ state, common state)
    (particular other : State) (different : other ≠ particular) :
    ¬ (∀ state, common state → state = particular) :=
  fun individuates => different (individuates other (all other))

theorem e2p38 (observe : State → Observation) (property : State → Value)
    (constant : ∀ first second, property first = property second) :
    Determines observe property :=
  fun first second _ => constant first second

theorem e2p39 (observe : State → Observation) (property : State → Value)
    (accessible : State → Prop)
    (common : ∀ first second, accessible first → accessible second → property first = property second) :
    Determines (fun state : {x // accessible x} => observe state.val) (fun state => property state.val) :=
  e2p38 _ _ fun first second => common _ _ first.property second.property

theorem e2p40 (observe : State → Observation) (first second : State → Value)
    (combine : Value → Value → Idea) (left : Determines observe first)
    (right : Determines observe second) :
    Determines observe (fun state => combine (first state) (second state)) :=
  fun earlier later same => congr (congrArg combine (left earlier later same)) (right earlier later same)

inductive Kind where
  | imagination
  | reason
  | intuition

open Kind

theorem e2p41 (kind : Idea → Kind) (adequate accurate : Idea → Prop)
    (higher : ∀ idea, kind idea ≠ imagination → adequate idea)
    (truth : ∀ idea, adequate idea → accurate idea) (idea : Idea) :
    (kind idea ≠ imagination → accurate idea) ∧ (¬ accurate idea → kind idea = imagination) := by
  have reliable := fun proof => truth idea (higher idea proof)
  refine ⟨reliable, fun error => ?_⟩
  cases same : kind idea with
  | imagination => rfl
  | reason | intuition => exact (error (reliable (by rw [same]; intro bad; cases bad))).elim

theorem e2p42 [DecidableEq Value] (observe : State → Observation) (target : State → Value)
    (clear : Determines observe target) (answer : Value) :
    Determines observe (fun state => decide (target state = answer)) := by
  intro first second same
  exact congrArg (fun value => decide (value = answer)) (clear first second same)

def Knows (accessible : State → State → Prop) (claim : State → Prop) (state : State) : Prop :=
  ∀ other, accessible state other → claim other

theorem e2p43 (accessible : State → State → Prop)
    (transitive : ∀ first second third, accessible first second → accessible second third →
      accessible first third) (claim : State → Prop) (state : State)
    (clear : Knows accessible claim state) : Knows accessible (Knows accessible claim) state :=
  fun middle first last second => clear last (transitive state middle last first second)

theorem true_without_knowledge :
    let claim := fun state : Bool => state = true
    claim true ∧ ¬ Knows (fun _ _ => True) claim true :=
  ⟨rfl, fun knows => Bool.false_ne_true (knows false trivial)⟩

theorem e2p44 (accessible : State → State → Prop) (claim : State → Prop)
    (invariant : ∀ first second, claim first → claim second) (state : State) (actual : claim state) :
    Knows accessible claim state :=
  fun other _ => invariant state other actual

theorem e2p45 (involves : Idea → State → Prop) (object : Idea → State) (god : State)
    (depicts : ∀ idea, involves idea (object idea))
    (ground : ∀ idea, involves idea (object idea) → involves idea god) :
    ∀ idea, involves idea god :=
  fun idea => ground idea (depicts idea)

theorem e2p46 (observation : State → Idea) (essence : State → Value)
    (common : ∀ first second, essence first = essence second) : Determines observation essence :=
  e2p38 observation essence common

theorem e2p47 (possesses adequate involves : Idea → Prop)
    (sample : ∃ idea, possesses idea)
    (universal : ∀ idea, involves idea)
    (common : ∀ idea, involves idea → adequate idea) :
    ∃ idea, possesses idea ∧ involves idea ∧ adequate idea := by
  obtain ⟨idea, actual⟩ := sample
  exact ⟨idea, actual, universal idea, common idea (universal idea)⟩

theorem e2p48 (causes : Idea → Idea → Prop) (volition : Idea → Prop)
    (regress : ∀ depth thing, volition thing → PartI.Chain causes volition depth thing)
    (act : Idea) (given : volition act) : ¬ (∀ source, causes source act → source = act) := by
  intro free
  obtain ⟨_, source, distinct, cause, _⟩ := regress 1 act given
  exact distinct (free source cause)

theorem e2p49 (affirms : Idea → Value → Prop) (volition : Value → Prop)
    (attached : ∀ value, volition value → ∃ idea, affirms idea value)
    (constitutive : ∀ idea value, affirms idea value → volition value) :
    ∀ value, volition value ↔ ∃ idea, affirms idea value := by
  intro value
  refine ⟨attached value, ?_⟩
  rintro ⟨idea, assertion⟩
  exact constitutive idea value assertion

end Ethica.PartII
