import Ethica.PartV.Remedies

namespace Ethica.PartV

open PartII PartIII PartIV
variable {Person Idea State : Type}

theorem e5p21 (body trace imagines remembers : Nat → Prop)
    (embodied : ∀ time, trace time → body time)
    (images : ∀ time, imagines time → trace time)
    (memory : ∀ time, remembers time → trace time) :
    ∀ time, ¬ body time → ¬ imagines time ∧ ¬ remembers time :=
  fun time ended => ⟨fun image => ended (embodied time (images time image)),
    fun remembered => ended (embodied time (memory time remembered))⟩

structure Mind (Person Idea : Type) where
  embodied : Person → Nat → Prop
  remembers : Person → Nat → Prop
  essence : Person → Idea
  timeless : Idea → Prop
  constituent : Person → Idea → Prop

variable (mind : Mind Person Idea)

def HasEternalPart (person : Person) : Prop :=
  ∃ idea, mind.constituent person idea ∧ mind.timeless idea

theorem e5p22 (inGod : Idea → Prop)
    (represented : ∀ person, inGod (mind.essence person))
    (eternalEssence : ∀ person, inGod (mind.essence person) → mind.timeless (mind.essence person)) :
    ∀ person, ∃ idea, idea = mind.essence person ∧ inGod idea ∧ mind.timeless idea :=
  fun person => ⟨_, rfl, represented person, eternalEssence person (represented person)⟩

theorem e5p23 (eternalEssence : ∀ person, mind.timeless (mind.essence person))
    (identity : ∀ person, mind.constituent person (mind.essence person)) :
    ∀ person, HasEternalPart mind person :=
  fun person => ⟨_, identity person, eternalEssence person⟩

def mortal : Mind Unit Unit where
  embodied := fun _ time => time < 80
  remembers := fun _ time => time < 80
  essence := id
  timeless := fun _ => True
  constituent := Eq

theorem eternity_without_memory :
    HasEternalPart mortal () ∧ mortal.remembers () 1 ∧
    (∀ time, mortal.remembers () time → mortal.embodied () time) ∧
    ∀ time, 80 ≤ time → ¬ mortal.embodied () time ∧ ¬ mortal.remembers () time :=
  ⟨e5p23 mortal (fun _ => trivial) (fun _ => rfl) (), by change 1 < 80; decide, fun _ memory => memory,
    fun _ ended => ⟨Nat.not_lt_of_ge ended, Nat.not_lt_of_ge ended⟩⟩

theorem e5p24 (ground : Nat → Nat)
    (step : ∀ count, ground count < ground (count+1)) {less more : Nat}
    (increase : less < more) : ground less < ground more :=
  e4p38 increase ground step

theorem e5p25 (knowledge virtue : Idea → Nat) (third : Idea)
    (highest : Best knowledge third)
    (align : ∀ first second, knowledge first ≤ knowledge second → virtue first ≤ virtue second) :
    Best virtue third :=
  e4p28 knowledge virtue third highest align

theorem e5p26 (ability desire : Person → Nat) (multiplier : Nat)
    (positive : 0 < multiplier) (law : ∀ person, desire person = ability person * multiplier)
    {first second : Person} (more : ability first < ability second) : desire first < desire second := by
  rw [law first, law second]
  exact Nat.mul_lt_mul_of_pos_right more positive

theorem e5p27 (virtue peace : Idea → Nat) (third : Idea) (highest : Best virtue third)
    (rank : ∀ first second, virtue first ≤ virtue second → peace first ≤ peace second) :
    Best peace third :=
  e4p28 virtue peace third highest rank

theorem e5p28 (origin : Kind) (prior : origin ≠ .intuition)
    (adequacy : origin ≠ .imagination) : origin = .reason := by
  cases origin with
  | reason => rfl
  | intuition => exact (prior rfl).elim
  | imagination => exact (adequacy rfl).elim

theorem e5p29 (essence : State → Idea) (understand : Idea → Bool)
    (present : State → Bool) {first second : State}
    (same : essence first = essence second) (change : present first ≠ present second) :
    understand (essence first) = understand (essence second) ∧
    ¬ (∀ state, understand (essence state) = present state) := by
  have invariant := congrArg understand same
  refine ⟨invariant, fun dated => change ?_⟩
  rw [← dated, ← dated second, invariant]

theorem e5p30 (knows : Idea → Prop) (self body ground : Idea)
    (awareness : knows self ∧ knows body)
    (closure : ∀ idea, knows idea → knows ground) : knows ground :=
  closure body awareness.2

theorem e5p31 (depends : Idea → Idea → Prop) (intuition : Idea)
    (source : ∀ person, depends intuition (mind.essence person))
    (eternal : ∀ person, mind.timeless (mind.essence person)) (person : Person) :
    ∃ idea, mind.timeless idea ∧ depends intuition idea :=
  ⟨_, eternal person, source person⟩

theorem e5p32 (peace : Idea → Nat) (third : Idea) (highest : Best peace third)
    (sample : ∃ idea, 0 < peace idea) (attributedToGod : Idea → Prop)
    (aware : ∀ idea, 0 < peace idea → attributedToGod idea) :
    0 < peace third ∧ attributedToGod third := by
  obtain ⟨idea, joyful⟩ := sample
  have delight := Nat.lt_of_lt_of_le joyful (highest idea)
  exact ⟨delight, aware third delight⟩

theorem e5p33 (timeless : Idea → Prop) (love : Idea → Idea)
    (closure : ∀ idea, timeless idea → timeless (love idea))
    {source : Idea} (eternal : timeless source) :
    ∀ count : Nat, timeless (Nat.rec source (fun _ prior => love prior) count) := by
  intro count
  induction count with
  | zero => exact eternal
  | succ _ ih => exact closure _ ih

theorem e5p34 (passion image body : Nat → Prop)
    (needs : ∀ time, passion time → image time)
    (embodiment : ∀ time, ¬ body time → ¬ image time) :
    ∀ time, ¬ body time → ¬ passion time :=
  fun time gone feeling => embodiment time gone (needs time feeling)

theorem e5p35 (perfection love : Idea → Nat) (unbounded : Unbounded perfection)
    (express : ∀ idea, perfection idea ≤ love idea) : Unbounded love := by
  intro bound
  obtain ⟨idea, exceeds⟩ := unbounded bound
  exact ⟨idea, Nat.lt_of_lt_of_le exceeds (express idea)⟩

theorem e5p36 (divine human expressed : Idea → Prop)
    (restriction : ∀ idea, human idea ↔ divine idea ∧ expressed idea) :
    (∀ idea, human idea → divine idea) ∧
    (∀ idea, expressed idea → (human idea ↔ divine idea)) := by
  refine ⟨fun idea loves => ((restriction idea).mp loves).1, ?_⟩
  intro idea localExpression
  exact ⟨fun loves => ((restriction idea).mp loves).1,
    fun loves => (restriction idea).mpr ⟨loves, localExpression⟩⟩

theorem e5p37 (timeless : Idea → Prop) (removes : State → Idea → Prop)
    (conflict : ∀ state idea, removes state idea → ¬ timeless idea)
    {love : Idea} (eternal : timeless love) : ¬ ∃ state, removes state love := by
  rintro ⟨state, cancels⟩
  exact conflict state love cancels eternal

theorem e5p38 (total less more : Nat) (rise : less < more) (bounded : more ≤ total) :
    total - more < total - less := by omega

theorem e5p39 (capacity eternal total : Nat)
    (majority : total < 2 * capacity) (conversion : capacity ≤ eternal) :
    total - eternal < eternal := by omega

theorem e5p40 (first second total : Nat) (bounded : second ≤ total) :
    first < second ↔ total - second < total - first := by omega

theorem e5p41 (value : Idea → Nat) (virtue : Idea)
    (best : Best value virtue) (judgment : Bool → Idea → Nat)
    (independent : ∀ belief idea, judgment belief idea = value idea) :
    Best (judgment false) virtue ∧ Best (judgment true) virtue := by
  have stable (belief : Bool) : Best (judgment belief) virtue := by
    intro other
    rw [independent, independent]
    exact best other
  exact ⟨stable false, stable true⟩

theorem e5p42 (divine blessed expressed adequate active passive : Idea → Prop)
    (restriction : ∀ idea, blessed idea ↔ divine idea ∧ expressed idea)
    (intellectual : ∀ idea, divine idea → adequate idea)
    (law : ActivityLaw adequate active passive)
    (exclusive : ∀ idea, active idea → ¬ passive idea) :
    ∀ idea, blessed idea → active idea ∧ ¬ passive idea := by
  intro idea joy
  have clear := intellectual idea ((e5p36 divine blessed expressed restriction).1 idea joy)
  exact ⟨(law idea).1 clear, e5p3 adequate active passive law exclusive clear⟩

theorem nonpassivity_without_blessedness :
    ∃ blessed active passive : Bool → Prop,
      (∀ idea, blessed idea → active idea ∧ ¬ passive idea) ∧
      (∃ idea, blessed idea) ∧ (∃ idea, ¬ passive idea ∧ ¬ blessed idea) :=
  ⟨fun idea => idea = true, fun _ => True, fun _ => False,
   fun _ _ => ⟨trivial, id⟩, ⟨true, rfl⟩, ⟨false, id, by decide⟩⟩

end Ethica.PartV
