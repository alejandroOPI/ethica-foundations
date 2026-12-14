import Ethica.Proofs.Derivation

namespace Ethica.Proofs.I

variable {X A W Point : Type} {f : Frame X A W}

/-- Allow two modifications together to imply a third when neither
one alone need suffice. Repeating an input recovers a unary rule. -/
def JointClosed (joint : X → X → X → Prop) (set : X → Prop) :=
  ∀ y z x, joint y z x → set y → set z → set x

def FromGroup (q : Scope f Point) (joint : X → X → X → Prop) (profile : A → Prop) (x : X) :=
  ∀ set, JointClosed joint set →
    (∀ a y, profile a → q.direct a y → set y) → set x

def SeparateResults (q : Scope f Point) (joint : X → X → X → Prop) (profile : A → Prop) (x : X) :=
  ∃ a, profile a ∧ FromGroup q joint (· = a) x

theorem unaryGroup (q : Scope f Point) (g x : X) :
    FromGroup q (fun y z u => y = z ∧ Link q y u) (f.has g) x ↔ FromNature q g x := by
  constructor
  · intro all set closed seed
    exact all set (fun _ _ _ rule yes _ => closed _ _ rule.2 yes) seed
  · intro all set closed seed
    exact all set (fun _ _ link yes => closed _ _ _ ⟨rfl,link⟩ yes yes) seed

/-- Exact condition for reducing an explanation from the whole
nature to one attribute, without restricting the arity to one. -/
theorem separateIff (q : Scope f Point) (joint : X → X → X → Prop) (profile : A → Prop) :
    (∀ x, FromGroup q joint profile x → SeparateResults q joint profile x) ↔
      JointClosed joint (SeparateResults q joint profile) := by
  have all {x} (one : SeparateResults q joint profile x) : FromGroup q joint profile x := by
    obtain ⟨a,has,derives⟩ := one
    intro set closed seed
    exact derives set closed (by intro b y eq rule; exact seed b y (eq.symm ▸ has) rule)
  constructor
  · intro reduce y z x rule hy hz
    apply reduce
    exact fun set closed seed => closed y z x rule (all hy set closed seed) (all hz set closed seed)
  · intro closed x forced
    apply forced _ closed
    exact fun a y has direct => ⟨a,has,fun _ _ seed => seed a y rfl direct⟩

/-- If a chronology is admitted, the old direct law has exactly
the strength of its desired temporal conclusion under Ground.
It cannot independently justify that conclusion. -/
theorem datedIff (h : Ground f) (q : Scope f Point) :
    DatedLaws q ↔ (∀ a x, q.direct a x → Unbounded q x) ∧
      ∀ y x, q.via y x → ∀ w t, q.present y w t → q.present x w t := by
  exact ⟨fun laws => ⟨fun _ _ rule => (p21 h q rule).2.2 laws,laws.transmits⟩,
    fun ⟨all,preserve⟩ => ⟨fun _ _ _ _ rule w t _ _ => all _ _ rule w t,preserve⟩⟩

/-- The limiting thing may force the candidate it is intended
to exclude. The semantic separation premise rules this out. -/
theorem separationIff (q : Scope f Point) (kind : X → A → Prop) :
    SeparatesLimits q kind ↔ ∀ a x y, y ≠ x → kind x a → kind y a → f.limitedBy x y →
      ¬ (∀ set, AdmissibleUnder q a set → set y → set x) := by
  constructor
  · intro cut a x y ne left right limit forced
    obtain ⟨set,ok,yes,no⟩ := cut a x y ne left right limit
    exact no (forced set ok yes)
  · intro free a x y ne left right limit
    apply Classical.byContradiction
    intro none
    exact free a x y ne left right limit (fun set ok yes =>
      Classical.byContradiction fun no => none ⟨set,ok,yes,no⟩)

end Ethica.Proofs.I
