import Ethica.Proofs.Necessity

namespace Ethica.Proofs.V

open PartIII

variable {X A W S T Move : Type} {f : I.Frame X A W} {world : World X}
  (l : III.Life world T Move) (x : X) (probe : X → S → Prop)

/-- Each working part can contribute a test to the current
evidence. An inactive part supplies no positive signal. -/
def available (t : T) (s : S) (k : X) := IV.working l x t k ∧ probe k s

theorem stillAvailable (all : IV.exhaustive l) (lift : DestructionLifts world)
    (t : T) {a : Move} {y : X} (source : l.source y a) (peace : Compatible world y x) :
    IV.Refines (available l x probe (l.step t a)) (available l x probe t) := by
  have stays (k : X) (live : IV.working l x t k) : IV.working l x (l.step t a) k :=
    Classical.byContradiction fun lost =>
      ((IV.workingPart l all lift y x).2 ⟨t,a,k,source,live,lost⟩).2 peace
  intro s u same
  funext k
  have eq := congrFun same k
  exact propext ⟨fun h => ⟨h.1,(Eq.mp eq ⟨stays k h.1,h.2⟩).2⟩,
    fun h => ⟨h.1,(Eq.mpr eq ⟨stays k h.1,h.2⟩).2⟩⟩

def ordered (link : X → X → Prop) (first : X) : List X → Prop
  | [] => True
  | z :: zs => PartII.Path link first z ∧ ordered link z zs

variable (i : II.Ideas f) (effect : Move → X) (task : X → S → Prop)

/-- Each requested idea must have an actual means of producing
its bodily counterpart. The instruction for it must still be
executable immediately before taking the step. -/
def enact (t : T) (first : X) : List X → Prop
  | [] => True
  | z :: zs => ∃ a, i.idea (effect a) = z ∧ PartII.Path f.cause first (effect a) ∧
      IV.exercises (available l x probe t) (task z) ∧
      enact (l.step t a) (effect a) zs

/-- Require the means for each member individually. No assumption
says that executing one leaves the later ones executable. -/
def supplied (z : X) :=
  ∃ a y, i.idea (effect a) = z ∧ l.source y a ∧ Compatible world y x

theorem enactOrder {t first plan} (run : enact l x probe i effect task t first plan) :
    ordered f.cause first (plan.map i.object) := by
  induction plan generalizing t first with
  | nil => exact trivial
  | cons z zs ih =>
    obtain ⟨a,eq,path,_,next⟩ := run
    subst z
    simp only [List.map_cons, i.faithful, ordered]
    exact ⟨path,ih next⟩

/-- The bodily order is already necessary by the definition of execution.
The converse preserves the later instructions using IV.26 and IV.30. -/
theorem executableOrder (all : IV.exhaustive l) (lift : DestructionLifts world) (plan : List X)
    (means : ∀ z, z ∈ plan → supplied l x i effect z)
    (first : X) (t : T)
    (clear : ∀ z, z ∈ plan → IV.Run (available l x probe t) (task z)) :
    enact l x probe i effect task t first plan ↔
      ordered f.cause first (plan.map i.object) := by
  induction plan generalizing first t with
  | nil => exact Iff.rfl
  | cons z zs ih =>
    have tail (a y) (source : l.source y a) (peace : Compatible world y x) :
        ∀ w, w ∈ zs → IV.Run (available l x probe (l.step t a)) (task w) := by
      intro w mem
      have preserves := stillAvailable l x probe all lift t source peace
      have executable := (IV.rationalQuestions (available l x probe t) (available l x probe (l.step t a))).1
      apply (executable _).mpr
      have prior := (IV.executable _ _).mp (clear w (List.mem_cons_of_mem _ mem))
      exact fun s u same => prior s u (preserves s u same)
    have tailMeans := fun w (mem : w ∈ zs) => means w (List.mem_cons_of_mem _ mem)
    obtain ⟨a,y,image,source,peace⟩ := means z List.mem_cons_self
    subst z
    simp only [List.map_cons, i.faithful, ordered]
    constructor
    · intro run
      simpa only [List.map_cons,i.faithful,ordered] using enactOrder l x probe i effect task run
    · rintro ⟨edge,rest⟩
      exact ⟨a,rfl,edge,(IV.exerciseIff _ _).mpr (clear _ List.mem_cons_self),
        (ih tailMeans _ _ (tail a y source peace)).mpr rest⟩

/-- V.1 is applied only at targets in this particular plan. -/
theorem planOrder (a4 : I.A4 f) (plan : List X)
    (means : ∀ z, z ∈ plan → supplied l x i effect z)
    (first : X) (ok : II.FiniteAnalysis f (· ∈ plan.map i.object)) :
    ordered (II.IdeaOrder f i) (i.idea first) plan ↔
      ordered f.cause first (plan.map i.object) := by
  induction plan generalizing first with
  | nil => exact Iff.rfl
  | cons z zs ih =>
    obtain ⟨a,_,eq,_⟩ := means z List.mem_cons_self
    subst z
    simp only [List.map_cons,i.faithful] at ok ⊢
    exact and_congr (p1 a4 i _ ok _ _ List.mem_cons_self)
      (ih (fun w mem => means w (List.mem_cons_of_mem _ mem)) _
        (II.narrowAnalysis ok (fun _ mem => List.mem_cons_of_mem _ mem)))

theorem p10 (a4 : I.A4 f) (all : IV.exhaustive l) (lift : DestructionLifts world) (plan : List X)
    (means : ∀ z, z ∈ plan → supplied l x i effect z)
    (first : X) (t : T)
    (clear : ∀ z, z ∈ plan → IV.Run (available l x probe t) (task z)) :
    (enact l x probe i effect task t first plan ↔ ordered f.cause first (plan.map i.object)) ∧
    (II.FiniteAnalysis f (· ∈ plan.map i.object) →
      (enact l x probe i effect task t first plan ↔
        ordered (II.IdeaOrder f i) (i.idea first) plan)) := by
  have bodily := executableOrder l x probe i effect task all lift plan means first t clear
  exact ⟨bodily,fun ok => bodily.trans (planOrder l x i effect a4 plan means first ok).symm⟩

end Ethica.Proofs.V
