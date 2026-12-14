import Ethica.Proofs.ConstitutiveAnswer

namespace Ethica.Proofs.II
open I ConstitutiveAnswer

namespace SourceClosure

variable {N X L : Type}

/-- A branch follows direct explanatory inputs. At a source it
stays put so the source is still tested, even on a finite graph. -/
def step (uses : N → N → Prop) (y x : N) :=
  uses y x ∨ (y = x ∧ ¬ ∃ z, uses z x)

def reaches (uses : N → N → Prop) (base : N → Prop) (x : N) :=
  ∀ path : Nat → N, path 0 = x → (∀ n, step uses (path (n+1)) (path n)) →
    ∃ n, base (path n)

/-- A derivation starts from a designated premise. Else it must
account for a nonempty family of inputs, including every side input.
The dependency relation is fixed before selecting the premises. -/
inductive Derivation (uses : N → N → Prop) (base : N → Prop) : N → Prop where
  | given {x} : base x → Derivation uses base x
  | infer {x} : (∃ y, uses y x) → (∀ y, uses y x → Derivation uses base y) →
      Derivation uses base x

variable {uses : N → N → Prop} {base source : N → Prop} {x : N}

theorem Derivation.cut (tree : Derivation uses base x)
    (expand : ∀ y, base y → Derivation uses source y) :
    Derivation uses source x := by
  induction tree with
  | given h => exact expand _ h
  | infer live _ ih => exact .infer live ih

theorem Derivation.nonempty (tree : Derivation uses base x) : ∃ y, base y := by
  induction tree with
  | given h => exact ⟨_,h⟩
  | infer live _ ih =>
    obtain ⟨y,edge⟩ := live
    exact ih y edge

theorem Derivation.meets (tree : Derivation uses base x) : reaches uses base x := by
  induction tree with
  | given h =>
    intro path start _
    exact ⟨0,start.symm ▸ h⟩
  | infer live _ ih =>
    intro path start route
    have edge := route 0
    rw [start] at edge
    obtain ⟨n,hit⟩ := ih _ (edge.resolve_right (fun h => h.2 live))
      (fun j => path (j+1)) rfl (fun j => route (j+1))
    exact ⟨n+1,hit⟩

/-- Failure of derivability yields a whole branch avoiding the
designated sources. No common bound on branch lengths is required. -/
theorem avoids (bad : ¬ Derivation uses base x) :
    ∃ path : Nat → N, path 0 = x ∧
      (∀ n, step uses (path (n+1)) (path n)) ∧ ∀ n, ¬ base (path n) := by
  let B := {y : N // ¬ Derivation uses base y}
  have next : ∀ y : B, ∃ z : B, step uses z.val y.val := by
    intro y
    by_cases live : ∃ z, uses z y.val
    · apply Classical.byContradiction
      intro none
      exact y.property (.infer live fun z edge => Classical.byContradiction fun no =>
        none ⟨⟨z,no⟩,Or.inl edge⟩)
    exact ⟨y,.inr ⟨rfl,live⟩⟩
  let path : Nat → B := Nat.rec ⟨x,bad⟩ (fun _ y => Classical.choose (next y))
  exact ⟨fun n => (path n).val,rfl,fun n => Classical.choose_spec (next (path n)),
    fun n atBase => (path n).property (.given atBase)⟩

theorem branches : reaches uses base x ↔ Derivation uses base x := by
  refine ⟨fun h => Classical.byContradiction fun bad => ?_,Derivation.meets⟩
  obtain ⟨path,start,edges,miss⟩ := avoids bad
  obtain ⟨n,hit⟩ := h path start edges
  exact miss n hit

/-- A local response law may use just the declared inputs. Test
sources with no inputs can vary independently between records. -/
def localLaw (uses : N → N → Prop) (law : N → (N → Prop) → Prop) :=
  ∀ z u v, (∀ y, uses y z → u y = v y) → law z u = law z v

def obeys (uses : N → N → Prop) (law : N → (N → Prop) → Prop) (u : N → Prop) :=
  ∀ z, (∃ y, uses y z) → u z = law z u

/-- Can the answer at this test vary independently of the indicated
observations? Compare records under the same local laws, for every
choice of laws respecting the dependency graph. -/
def determined (uses : N → N → Prop) (base : N → Prop) (x : N) :=
  ∀ law, localLaw uses law → ∀ u v, obeys uses law u → obeys uses law v →
    (∀ y, base y → u y = v y) → u x = v x

theorem sound (tree : Derivation uses base x) : determined uses base x := by
  intro law localTo u v left right fixed
  induction tree with
  | given h => exact fixed _ h
  | infer live _ ih => rw [left _ live,right _ live,localTo _ u v ih]

/-- A missing derivation produces two records with one common law.
The first answers yes throughout. The second answers yes exactly at
derivable tests. Agreement at the observed tests costs no constraint
on unobserved sources or on a cycle that avoids them. -/
theorem countermodel (bad : ¬ Derivation uses base x) :
    ∃ law u v, localLaw uses law ∧ obeys uses law u ∧ obeys uses law v ∧
      (∀ y, base y → u y = v y) ∧ u x ≠ v x := by
  let law (z : N) (u : N → Prop) := base z ∨ ∀ y, uses y z → u y
  refine ⟨law,fun _ => True,Derivation uses base,?_,?_,?_,?_,fun eq => bad (eq.mp trivial)⟩
  · intro z u v eq
    exact propext (or_congr Iff.rfl (forall_congr' fun y =>
      forall_congr' fun hit => (eq y hit).to_iff))
  · exact fun _ _ => (eq_true (.inr fun _ _ => trivial)).symm
  · intro z live
    apply propext
    constructor
    · intro tree
      cases tree with
      | given h => exact .inl h
      | infer _ all => exact .inr all
    exact fun h => h.elim Derivation.given (.infer live)
  exact fun _ h => (eq_true (.given h)).symm

theorem exactTest : determined uses base x ↔ reaches uses base x := by
  rw [branches]
  refine ⟨fun all => Classical.byContradiction fun bad => ?_,sound⟩
  obtain ⟨law,u,v,localTo,left,right,same,diff⟩ := countermodel bad
  exact diff (all law localTo u v left right same)

/-- II.11C reading. Every aspect of the idea must trace back to a
test constitutive of this mind. An observed test itself is allowed. -/
def adequate (inputs : X × L → X × L → Prop) (mind : X) (visible : L → Prop) (e : X) :=
  ∀ k, determined inputs (fun u => u.1 = mind ∧ visible u.2) (e,k)

/-- This definition mentions neither the mind nor its visibility.
No requirement on the inputs of a premise is made here. -/
def consequence (inputs : X × L → X × L → Prop) (premises : X → Prop) (e : X) :=
  ∀ k, Derivation inputs (fun u => premises u.1) (e,k)

/-- A proposed inference has to survive every common response law.
If a side input is missing, one pair of records agrees on every
aspect of every premise and still disagrees on the conclusion. -/
theorem consequenceIff {inputs : X × L → X × L → Prop} {premises : X → Prop} {e : X} :
    consequence inputs premises e ↔
      ∀ law, localLaw inputs law → ∀ u v, obeys inputs law u → obeys inputs law v →
        (∀ x, premises x → ∀ j, u (x,j) = v (x,j)) → ∀ k, u (e,k) = v (e,k) := by
  refine ⟨fun proof law localTo u v left right agree k =>
    sound (proof k) law localTo u v left right (fun y h => agree y.1 h y.2),?_⟩
  intro all k
  apply Classical.byContradiction
  intro bad
  obtain ⟨law,u,v,localTo,left,right,agree,diff⟩ := countermodel bad
  exact diff (all law localTo u v left right (fun x hx j => agree (x,j) hx) k)

end SourceClosure
open SourceClosure

/-- II.40. Close all aspects under substitution of the causal
accounts of the premises in the very same mind. The test type is
inhabited so that a genuine premise must also be exhibited. -/
theorem p40 {X L : Type} [Nonempty L] {inputs : X × L → X × L → Prop}
    {mind e : X} {visible : L → Prop} {premises : X → Prop}
    (given : ∀ x, premises x → adequate inputs mind visible x)
    (proof : consequence inputs premises e) :
    adequate inputs mind visible e ∧ ∃ x, premises x := by
  constructor
  · intro k
    exact sound ((proof k).cut fun y h => branches.mp (exactTest.mp (given y.1 h y.2)))
  obtain ⟨k⟩ := ‹Nonempty L›
  obtain ⟨y,h⟩ := (proof k).nonempty
  exact ⟨y.1,h⟩


namespace SourceClosure

variable {X A W O Act L D : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
  {visible : L → Prop} {o : Observer i O} {e : X}

/-- An aspect of the constitutive idea may already be present.
Every other test must have a strictly earlier source on any
infinite chain, as in the II.34 account. -/
theorem earlier (all : adequate l.uses (i.idea o.subject) visible (i.idea e)) (k : L) :
    (i.idea e = i.idea o.subject ∧ visible k) ∨ covered o l visible (i.idea e) k := by
  by_cases seen : i.idea e = i.idea o.subject ∧ visible k
  · exact Or.inl seen
  right
  intro path start chain
  obtain ⟨n,hit⟩ := exactTest.mp (all k) path start (fun j => .inl (chain j))
  cases n with
  | zero => rw [start] at hit; exact (seen hit).elim
  | succ n => exact ⟨n,hit⟩

/-- An operational consequence, kept apart from the logical cut.
I.29 (total) produces the actual acts. II.11C settles each readout. Test
separation then identifies the entire act, even if it varies. -/
theorem whole [Nonempty L] (o : Observer i O) (h : Ground f)
    (op : Operation p t l) (access : readable o t l visible)
    {premises : X → Prop}
    (given : ∀ x, premises x → adequate l.uses (i.idea o.subject) visible x)
    (proof : consequence l.uses premises (i.idea e)) :
    First o.toActivity (i.idea o.subject) ∧
    ∃ actual : W → Act, (∀ w, t.acts w (i.idea e) (actual w)) ∧
      Profiles.Settled (o.view (i.idea o.subject)) actual o.now := by
  have all := (p40 given proof).1
  obtain ⟨_,first,_,eq,_⟩ := focused h o.toActivity o.a3 o.focus o.absent
  subst_vars
  obtain ⟨_,_,law⟩ := I.totalOperation h p op
  let actual (w) := Classical.choose (law w (i.idea e)).2
  have recorded (w) : t.acts w (i.idea e) (actual w) :=
    (Classical.choose_spec (law w (i.idea e)).2).1.1
  have only (w a) (act : t.acts w (i.idea e) a) : a = actual w :=
    (Classical.choose_spec (law w (i.idea e)).2).2 a act
  refine ⟨first,actual,recorded,fun v same => op.separate _ _ fun k => ?_⟩
  rcases earlier all k with ⟨here,see⟩ | chain
  · have stable : ∀ z, Readout t l o.now (i.idea e) k z ↔ Readout t l v (i.idea e) k z := by
      rw [here]
      exact access _ first v same k see
    obtain ⟨a,act,value⟩ := (stable _).mp ⟨_,recorded o.now,rfl⟩
    rw [only _ _ act] at value
    exact value.symm
  have test : expresses t l (i.idea e) k (fun w => l.test (actual w) k) :=
    ⟨id,fun w a act => by rw [only w a act]; rfl⟩
  exact (throughFirst o h op test access chain).2 v same

end SourceClosure

end Ethica.Proofs.II
