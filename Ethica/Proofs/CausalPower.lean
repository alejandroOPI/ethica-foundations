import Ethica.Proofs.Order

namespace Ethica.Proofs.I.CausalPower

variable {X A W N : Type} {f : Frame X A W}
  {c : Constitution f N} {via : N → X → Prop}

/-- A cause acts through its own actuality. This reads "qua" as a
relation between a nature and an effect, before identifying any nature
with an essence. The bearer can vary from one effect to another. -/
def Direct (c : Constitution f N) (n : N) (x : X) :=
  ∃ y, c.existence y = n ∧ f.cause y x

/-- A power can also reach an effect through one of its causes.
The equation by itself permits a claim to justify itself. -/
def Solution (c : Constitution f N) (via : N → X → Prop) :=
  ∀ n x, via n x ↔ Direct c n x ∨ ∃ y, via n y ∧ f.cause y x

inductive Trace (c : Constitution f N) (n : N) : X → Prop
  | start {x} : Direct c n x → Trace c n x
  | relay {y x} : Trace c n y → f.cause y x → Trace c n x

theorem least (c : Constitution f N) : Solution c (Trace c) := by
  intro n x
  constructor
  · intro proof
    cases proof with
    | start direct => exact .inl direct
    | relay prev cause => exact .inr ⟨_,prev,cause⟩
  · rintro (direct | ⟨_,prev,cause⟩)
    · exact .start direct
    · exact .relay prev cause

theorem contained (law : Solution c via) {n x} (path : Trace c n x) : via n x := by
  induction path with
  | start direct => exact (law _ _).mpr (.inl direct)
  | relay _ cause ih => exact (law _ _).mpr (.inr ⟨_,ih,cause⟩)

/-- Test the claim against every solution of the same causal equation.
This concerns the attribution of power, without varying nature's laws. -/
def Universal (c : Constitution f N) (n : N) :=
  ∀ via, Solution c via → ∀ x, via n x

theorem traceIff : Universal c n ↔ ∀ x, Trace c n x :=
  ⟨fun all => all _ (least c),fun paths _ law x => contained law (paths x)⟩

/-- A relay into a substance can only return to that substance.
No such step can introduce a new power in a finite derivation. -/
theorem origin (a4 : A4 f) {n x} (path : Trace c n x) (sub : Substance f x) :
    n = c.existence x := by
  induction path with
  | start direct =>
    obtain ⟨y,eq,edge⟩ := direct
    rw [sub.2 y (a4 _ _ edge)] at eq
    exact eq.symm
  | @relay y x _ edge ih =>
    have eq := sub.2 y (a4 _ _ edge)
    subst y
    exact ih sub

theorem actual (a4 : A4 f) {g : X} (sub : Substance f g)
    (all : ∀ x, f.cause g x) (c : Constitution f N) (n : N) :
    Universal c n ↔ n = c.existence g := by
  rw [traceIff]
  exact ⟨fun paths => origin a4 (paths g) sub,
    fun eq x => .start ⟨g,eq.symm,all x⟩⟩

/-- An individual solution need only avoid using a relay back to
the very same thing as its sole justification. Longer cycles can stay. -/
def Explained (c : Constitution f N) (via : N → X → Prop) :=
  ∀ n x, via n x → Direct c n x ∨ ∃ y, y ≠ x ∧ via n y ∧ f.cause y x

theorem traced (c : Constitution f N) : Explained c (Trace c) := by
  intro n x proof
  induction proof with
  | start direct => exact .inl direct
  | @relay y x prev edge ih =>
    by_cases same : y = x
    · exact same ▸ ih
    · exact .inr ⟨y,same,prev,edge⟩

theorem single (a4 : A4 f) {g : X} (sub : Substance f g)
    (all : ∀ x, f.cause g x) (law : Solution c via) (why : Explained c via) (n : N) :
    (∀ x, via n x) ↔ Universal c n := by
  refine ⟨fun every => ?_,fun yes => yes _ law⟩
  rcases why n g (every g) with direct | ⟨y,ne,_,cause⟩
  · exact (actual a4 sub all c n).mpr (origin a4 (.start direct) sub)
  · exact (ne (sub.2 _ (a4 y g cause))).elim

/-- The unrestricted equation leaves exactly one freedom in the set
of universal powers. Any superset of the source's actuality works. -/
theorem possible (a4 : A4 f) {g : X} (sub : Substance f g)
    (all : ∀ x, f.cause g x) (c : Constitution f N) (s : N → Prop) :
    (∃ via, Solution c via ∧ ∀ n, (∀ x, via n x) ↔ s n) ↔ s (c.existence g) := by
  constructor
  · rintro ⟨via,law,range⟩
    exact (range _).mp ((actual a4 sub all c _).mpr rfl via law)
  · intro yes
    refine ⟨fun n x => Trace c n x ∨ s n,?_,?_⟩
    · intro n x
      constructor
      · rintro (path | extra)
        · rcases (least c n x).mp path with hit | ⟨y,prev,edge⟩
          · exact .inl hit
          · exact .inr ⟨y,.inl prev,edge⟩
        · exact .inr ⟨g,.inr extra,all x⟩
      · rintro (hit | ⟨_,prev | extra,edge⟩)
        · exact .inl (.start hit)
        · exact .inl (.relay prev edge)
        · exact .inr extra
    · intro n
      exact ⟨fun every => (every g).elim (fun path => (origin a4 path sub).symm ▸ yes) id,
        fun extra _ => .inr extra⟩

end Ethica.Proofs.I.CausalPower
