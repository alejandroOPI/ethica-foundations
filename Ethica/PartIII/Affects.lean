import Ethica.PartIII.Activity

namespace Ethica.PartIII

structure Affect where
  joy : Nat
  pain : Nat
  deriving DecidableEq

namespace Affect

def add (first second : Affect) : Affect :=
  ⟨first.joy + second.joy, first.pain + second.pain⟩

def reverse (feeling : Affect) : Affect := ⟨feeling.pain, feeling.joy⟩
def positive (strength : Nat) : Affect := ⟨strength, 0⟩
def negative (strength : Nat) : Affect := ⟨0, strength⟩
def seeks (feeling : Affect) : Prop := feeling.pain < feeling.joy
def avoids (feeling : Affect) : Prop := feeling.joy < feeling.pain
def mixed (feeling : Affect) : Prop := 0 < feeling.joy ∧ 0 < feeling.pain
def toward (loved : Bool) (feeling : Affect) := if loved then feeling else feeling.reverse
def desire (feeling : Affect) := feeling.joy + feeling.pain

end Affect

open Affect
variable {Object Feature : Type}

def Association (cue : Object → Feature → Prop) (response : Feature → Affect → Prop)
    (thing : Object) (feeling : Affect) : Prop :=
  ∃ feature, cue thing feature ∧ response feature feeling

theorem e3p15 (thing : Object) (feeling : Affect) :
    ∃ cue : Object → Unit → Prop, ∃ response : Unit → Affect → Prop,
      Association cue response thing feeling :=
  ⟨fun _ _ => True, fun _ result => result = feeling, (), trivial, rfl⟩

theorem e3p16 (cue : Object → Feature → Prop) (response : Feature → Affect → Prop)
    {first second : Object} {feature : Feature} {feeling : Affect}
    (similar : cue first feature ∧ cue second feature)
    (learned : response feature feeling) :
    Association cue response first feeling ∧ Association cue response second feeling :=
  ⟨⟨feature, similar.1, learned⟩, ⟨feature, similar.2, learned⟩⟩

theorem e3p17 (strength : Nat) (nonzero : 0 < strength) :
    mixed ((negative strength).add (positive strength)) ∧
    ¬ seeks ((negative strength).add (positive strength)) ∧
    ¬ avoids ((negative strength).add (positive strength)) := by
  simp [mixed, seeks, avoids, add, negative, positive, nonzero]

theorem e3p18 (image : Nat → Object) (reaction : Object → Affect)
    {past now : Nat} (same : image past = image now) :
    reaction (image past) = reaction (image now) :=
  congrArg reaction same

theorem e3p19 (strength : Nat) (nonzero : 0 < strength) :
    seeks (toward true (positive strength)) ∧ avoids (toward true (negative strength)) :=
  ⟨nonzero, nonzero⟩

theorem e3p20 (strength : Nat) (nonzero : 0 < strength) :
    seeks (toward false (negative strength)) := nonzero

theorem e3p21 (weaker stronger : Affect) (rise : weaker.joy < stronger.joy)
    (hurt : weaker.pain < stronger.pain) :
    (toward true weaker).joy < (toward true stronger).joy ∧
    (toward true weaker).pain < (toward true stronger).pain :=
  ⟨rise, hurt⟩

def attributed [DecidableEq Object] (source target : Object) (effect : Affect) : Affect :=
  if source = target then effect else ⟨0, 0⟩

theorem e3p22 [DecidableEq Object] (source : Object) (feeling : Affect) :
    attributed source source (toward true feeling) = feeling := by
  simp [attributed, toward]

theorem e3p23 (weaker stronger : Affect) (rise : weaker.joy < stronger.joy)
    (hurt : weaker.pain < stronger.pain) :
    (toward false weaker).pain < (toward false stronger).pain ∧
    (toward false weaker).joy < (toward false stronger).joy :=
  ⟨rise, hurt⟩

theorem e3p24 [DecidableEq Object] (source : Object) (feeling : Affect) :
    attributed source source (toward false feeling) = feeling.reverse := by
  simp [attributed, toward]

def endorses (loved : Bool) (feeling : Affect) : Prop := seeks (toward loved feeling)

theorem e3p25 (feeling : Affect) :
    (seeks feeling → endorses true feeling) ∧ (avoids feeling → ¬ endorses true feeling) :=
  ⟨fun good => good, fun bad good => Nat.lt_asymm bad good⟩

theorem e3p26 (feeling : Affect) :
    (avoids feeling → endorses false feeling) ∧ (seeks feeling → ¬ endorses false feeling) :=
  ⟨fun bad => bad, fun good bad => Nat.lt_asymm good bad⟩

def imitate (similar : Bool) (prior observed : Affect) : Affect :=
  if similar then prior.add observed else prior

theorem e3p27 (observed : Affect) : imitate true ⟨0, 0⟩ observed = observed := by
  simp [imitate, add]

theorem e3p28 (pursue remove : Affect → Prop)
    (policy : ∀ feeling, seeks feeling → pursue feeling)
    (relief : ∀ feeling, pursue feeling.reverse → remove feeling) (feeling : Affect) :
    (seeks feeling → pursue feeling) ∧ (avoids feeling → remove feeling) :=
  ⟨policy feeling, fun bad => relief feeling (policy feeling.reverse bad)⟩

theorem e3p29 (observed : Affect) :
    (seeks (imitate true ⟨0, 0⟩ observed) ↔ seeks observed) ∧
    (avoids (imitate true ⟨0, 0⟩ observed) ↔ avoids observed) := by
  rw [e3p27]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem e3p30 [DecidableEq Object] (actor : Object) (observed : Affect) :
    attributed actor actor (imitate true ⟨0, 0⟩ observed) = observed := by
  rw [e3p27]
  simp [attributed]

theorem e3p31 {own other : Nat} (left : 0 < own) (right : 0 < other) :
    own < (imitate true (positive own) (positive other)).joy ∧
    mixed (imitate true (positive own) (negative other)) := by
  simp [imitate, positive, negative, add, mixed, left, right]

theorem e3p32 (mine theirs : Prop) (exclusive : mine → ¬ theirs)
    (plan : Prop → Prop) (closure : ∀ first second, plan first → (first → second) → plan second)
    (desire : plan mine) : plan (¬ theirs) :=
  closure mine _ desire exclusive

theorem e3p33 (loveReturned : Object → Prop) (pleasing pursue : Object → Prop)
    (means : ∀ act, loveReturned act → pleasing act)
    (social : ∀ act, pleasing act → pursue act) :
    ∀ act, loveReturned act → pursue act :=
  fun act returned => social act (means act returned)

theorem e3p34 {weaker stronger baseline : Nat} (increase : weaker < stronger) :
    (imitate true (positive baseline) (positive weaker)).joy <
    (imitate true (positive baseline) (positive stronger)).joy :=
  Nat.add_lt_add_left increase baseline

def jealousy (ours theirs : Nat) : Affect := negative (theirs - ours)

theorem e3p35 (ours theirs : Nat) (closer : ours < theirs) :
    avoids (jealousy ours theirs) ∧ (jealousy ours theirs).pain = theirs - ours :=
  ⟨Nat.sub_pos_of_lt closer, rfl⟩

theorem e3p36 (episode : Nat → Object → Prop) (desired : Object → Prop)
    (restore : ∀ cue, desired cue → ∀ time, episode time cue → ∀ other, episode time other → desired other)
    {object context : Object} (same : PartII.Associated episode object context) :
    desired object → desired context :=
  PartII.e2p18 episode desired restore same

theorem e3p37 (first second : Affect) (joy : first.joy ≤ second.joy)
    (pain : first.pain ≤ second.pain) (strict : first.joy < second.joy ∨ first.pain < second.pain) :
    first.desire < second.desire := by
  unfold desire
  omega

theorem e3p38 {former : Nat} (hatred : Nat) (loved : 0 < former) :
    hatred < ((negative hatred).add (negative former)).pain :=
  Nat.lt_add_of_pos_right loved

theorem e3p39 (motive fear : Nat) :
    (seeks ((positive motive).add (negative fear)) ↔ fear < motive) ∧
    (motive < fear → avoids ((positive motive).add (negative fear))) := by
  simp [seeks, avoids, add, positive, negative]

end Ethica.PartIII
