import Ethica.PartIII.Conatus
import Ethica.PartII.Knowledge

namespace Ethica.PartIII

variable {Thing Idea : Type}

def ActivityLaw (adequate active passive : Idea → Prop) : Prop :=
  ∀ idea, (adequate idea → active idea) ∧ (¬ adequate idea → passive idea)

theorem e3p1 (adequate complete active passive : Idea → Prop)
    (cause : ∀ idea, adequate idea ↔ complete idea)
    (action : ∀ idea, complete idea → active idea)
    (passion : ∀ idea, ¬ complete idea → passive idea) : ActivityLaw adequate active passive :=
  fun idea => ⟨fun clear => action idea ((cause idea).mp clear),
    fun unclear => passion idea (fun full => unclear ((cause idea).mpr full))⟩

theorem e3p2 (kind : Thing → Bool) (causes : Thing → Thing → Prop)
    (closed : ∀ first second, causes first second → kind first = kind second)
    {body mind : Thing} (different : kind body ≠ kind mind) : ¬ causes body mind ∧ ¬ causes mind body :=
  ⟨fun cause => different (closed _ _ cause), fun cause => different (closed _ _ cause).symm⟩

theorem e3p3 (adequate active passive : Idea → Prop) [DecidablePred adequate]
    (law : ActivityLaw adequate active passive)
    (exclusive : ∀ idea, active idea → ¬ passive idea) :
    ∀ idea, (active idea → adequate idea) ∧ (passive idea → ¬ adequate idea) := by
  intro idea
  constructor
  · intro action
    by_cases clear : adequate idea
    · exact clear
    · exact (exclusive idea action ((law idea).2 clear)).elim
  · exact fun passion clear => exclusive idea ((law idea).1 clear) passion

theorem e3p7 (essence striving power : Thing → Prop)
    (essential : ∀ act, essence act ↔ power act)
    (directed : ∀ act, power act ↔ striving act) :
    ∀ act, essence act ↔ striving act :=
  fun act => (essential act).trans (directed act)

theorem e3p8 (persists interference : Nat → Prop)
    (initial : persists 0) (loss : ∀ time, persists time → ¬ persists (time+1) → interference time)
    [DecidablePred persists] (clear : ∀ time, ¬ interference time) : ∀ time, persists time := by
  intro time
  induction time with
  | zero => exact initial
  | succ time ih =>
    by_cases continues : persists (time+1)
    · exact continues
    · exact (clear time (loss time ih continues)).elim

theorem e3p9 (strives aware : Nat → Prop) (indefinite : ∀ time, strives time)
    (reflect : ∀ time, strives time → aware time) : ∀ time, strives time ∧ aware time :=
  fun time => ⟨indefinite time, reflect time (indefinite time)⟩

theorem e3p10 (world : World Thing) (opposed : E3P5 world) {idea body mind : Thing}
    (embodied : world.internalTo body mind) (excludes : world.canDestroy idea body) :
    ¬ world.internalTo idea mind :=
  fun present => opposed idea body excludes ⟨mind, present, embodied⟩

theorem e3p11 (body mind : Nat → Int) (offset : Int)
    (parallel : ∀ time, mind time = body time + offset) (first last : Nat) :
    mind last - mind first = body last - body first := by
  rw [parallel last, parallel first]
  omega

theorem parallel_order_not_gain :
    ∃ body mind : Nat → Int, (∀ first last, body first < body last → mind first < mind last) ∧
      mind 1 - mind 0 ≠ body 1 - body 0 := by
  refine ⟨fun time => time, fun time => 2 * (time : Int), ?_, by decide⟩
  intro first last less
  change (first : Int) < last at less
  change 2 * (first : Int) < 2 * (last : Int)
  omega

theorem e3p12 (bodily mental : Thing → Int) (seek : Thing → Prop)
    (parallel : ∀ thing, mental thing = bodily thing)
    (policy : ∀ thing, 0 < mental thing → seek thing) :
    ∀ thing, 0 < bodily thing → seek thing := by
  intro thing good
  apply policy
  rw [parallel thing]
  exact good

theorem e3p13 (gain : Thing → Int) (exclude : Thing → Thing) (seek : Thing → Prop)
    (relief : ∀ thing, gain (exclude thing) = -gain thing)
    (policy : ∀ thing, 0 < gain thing → seek thing) :
    ∀ thing, gain thing < 0 → seek (exclude thing) := by
  intro thing bad
  apply policy
  rw [relief]
  omega

theorem e3p14 (episode : Nat → Thing → Prop) (felt : Thing → Prop)
    (restore : ∀ cue, felt cue → ∀ time, episode time cue → ∀ other, episode time other → felt other)
    {first second : Thing} (together : PartII.Associated episode first second) :
    (felt first → felt second) ∧ (felt second → felt first) := by
  obtain ⟨time, left, right⟩ := together
  exact ⟨PartII.e2p18 episode felt restore ⟨time, left, right⟩,
    PartII.e2p18 episode felt restore ⟨time, right, left⟩⟩

end Ethica.PartIII
