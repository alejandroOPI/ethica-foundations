import Ethica.Proofs.Privation
import Ethica.Proofs.Intuition

namespace Ethica.Proofs.II

open PartII
variable {X A W S K U V : Type} {f : I.Frame X A W} {i : Ideas f}
  (b : EvidenceBook i S K) (stock : K → Prop) (domains : U → S → Prop)

/-- What can be read together, with the names of the other entries hidden. -/
def EvidenceBook.view (s : S) (k : {k // stock k}) := b.about s k.val

/-- II.40 scholium 2. A sign can suggest any answer. Reason starts
from shared properties in a fixed family of domains and closes under consequence. For intuition
observe what the source law prescribes under one attribute. Require
the chosen tests to separate the natures of the subjects in question. -/
inductive Provenance : Kind → {D : Type} → (S → D) → Prop where
  | sign {D : Type} (target : S → D) (cue : K) (read : stock cue)
      (stimulus excluded : Nat → X → Prop) (now : Nat) (rule : X)
      (memory : ∀ s, Trace stimulus excluded now (b.about s cue) ∧
        Stored stimulus (b.about s cue) rule now) :
      Provenance .imagination target
  | experience {D : Type} (target : S → D) (cue : K) (read : stock cue)
      (stimulus excluded : Nat → X → Prop) (now : Nat)
      (trace : ∀ s, Trace stimulus excluded now (b.about s cue)) :
      Provenance .imagination target
  | common {D : Type} (target : S → D) (shared : ∀ s t, target s = target t) :
      Provenance .reason target
  | relative {D R : Type} (target : S → D) (pick : R → U)
      (cover : ∀ s, ∃ r, domains (pick r) s)
      (stable : ∀ r s t, domains (pick r) s → domains (pick r) t → target s = target t)
      (closed : ∀ r s t, domains (pick r) s → b.view stock s = b.view stock t → domains (pick r) t) :
      Provenance .reason target
  | infer {D E R : Type} (facts : R → S → D) (combine : (R → D) → E)
      (premises : ∀ r, Provenance .reason (facts r)) :
      Provenance .reason (fun s => combine (fun r => facts r s))
  | intuit {T Move H Rule N D : Type} {world : PartIII.World X}
      {l : III.Life world T Move} {o : I.Order f H Rule}
      (p : I.Production f) (d : III.Dynamics l o N) (g : X) (root : I.Root f g)
      (subject : S → X) (a : A)
      (mode : ∀ s, ¬ I.Substance f (subject s))
      (express : ∀ s, p.express (subject s) a)
      (tests : Option X → Prop)
      (read : ({k // stock k} → X) → Option X → Move)
      (seen : ∀ s c, tests c → read (b.view stock s) c = d.perform (o.law g (subject s)) c)
      (separate : ∀ s t, (∀ c, tests c →
        d.response (d.essence (subject s)) c = d.response (d.essence (subject t)) c) →
        d.essence (subject s) = d.essence (subject t))
      (applyTo : N → D) :
      Provenance .intuition (fun s => applyTo (d.essence (subject s)))

variable {b stock domains} {kind : Kind} {target : S → V} (h : I.Ground f)

theorem Provenance.clear (route : Provenance b stock domains kind target) (higher : kind ≠ .imagination) :
    Determines (b.view stock) target := by
  induction route with
  | sign | experience => exact (higher rfl).elim
  | common _ shared => exact constantReport _ _ shared
  | relative _ pick cover stable closed =>
    intro s
    obtain ⟨r,here⟩ := cover s
    exact regionReport _ _ (domains (pick r)) (stable r) (closed r) s here
  | infer facts combine _ ih =>
    exact functionalReport _ facts combine (fun r => ih r (by intro eq; cases eq))
  | intuit p d g root subject _ _ _ tests read seen separate applyTo =>
    have known := Ethica.Proofs.V.readNature d root.1.1 subject (b.view stock) tests
      (fun s t same c check => (seen s c check).symm.trans
        ((congrArg (fun row => read row c) same).trans (seen t c check))) separate
    exact fun s t same => congrArg applyTo (known s t same)

/-- Even when more is visible, reasoning from these common properties
cannot separate cases with identical memberships in the given domains. -/
theorem Provenance.limit (route : Provenance b stock domains kind target)
    (rational : kind = .reason) {s t : S}
    (same : ∀ u, domains u s ↔ domains u t) : target s = target t := by
  induction route with
  | sign | experience | intuit => cases rational
  | common _ shared => exact shared _ _
  | relative _ pick cover stable _ =>
    obtain ⟨r,here⟩ := cover s
    exact stable r _ _ here ((same _).mp here)
  | infer _ combine _ ih => exact congrArg combine (funext fun r => ih r rfl)

namespace EvidenceBook

variable (b) (can : (K → Prop) → Prop) (target : S → V)

theorem viewIff (s t : S) (stock : K → Prop) :
    b.view stock s = b.view stock t ↔ b.agrees s t stock :=
  ⟨fun same k ok => congrFun same ⟨k,ok⟩,
    fun agree => funext fun k => agree k.val k.property⟩

/-- Any proposed answer can be affirmed or excluded on some usable grounds. -/
def distinguishes :=
  ∀ s v, ∃ ks, can ks ∧ (b.licenses s ks (fun t => target t = v) ∨
    b.licenses s ks (fun t => target t ≠ v))

/-- The alternative can depend on which entries can be inspected together. -/
def confused :=
  ∃ s, ∀ ks, can ks → ∃ t, b.agrees s t ks ∧ target s ≠ target t

variable (law : b.Parallel)

include h law in
theorem verdictIff :
    b.distinguishes can target ↔
      ∀ s, ∃ ks, can ks ∧ ∀ t, b.agrees s t ks → target s = target t := by
  constructor
  · intro decide s
    obtain ⟨ks,ok,yes|no⟩ := decide s (target s)
    · exact ⟨ks,ok,fun t same => ((b.licenseIff h law _ _ _).mp yes t same).symm⟩
    · exact (b.justified h law no rfl).elim
  · intro fixes s v
    obtain ⟨ks,ok,all⟩ := fixes s
    refine ⟨ks,ok,?_⟩
    by_cases eq : target s = v
    · exact Or.inl ((b.licenseIff h law _ _ _).mpr fun t same => (all t same).symm.trans eq)
    · exact Or.inr ((b.licenseIff h law _ _ _).mpr fun t same yes => eq ((all t same).trans yes))

include h law in
theorem failureIff : ¬ b.distinguishes can target ↔ b.confused can target := by
  rw [b.verdictIff h can target law]
  constructor
  · intro no
    apply Classical.byContradiction
    intro clear
    apply no
    intro s
    apply Classical.byContradiction
    intro none
    apply clear
    refine ⟨s,fun ks ok => ?_⟩
    apply Classical.byContradiction
    intro unique
    exact none ⟨ks,ok,fun t same => Classical.byContradiction fun ne => unique ⟨t,same,ne⟩⟩
  · rintro ⟨s,gap⟩ fixes
    obtain ⟨ks,ok,all⟩ := fixes s
    obtain ⟨t,same,ne⟩ := gap ks ok
    exact ne (all t same)

end EvidenceBook

variable {can : (K → Prop) → Prop} (law : b.Parallel)
  (route : Provenance b stock domains kind target) (usable : can stock)

include h law route usable in
/-- II.41. Higher knowledge licenses the actual answer. An error
about this question can arise only with the first kind, and requires
a positive prompting image and the privation identified in II.35. -/
theorem globalKinds :
    (kind ≠ .imagination → ∀ s v,
      b.licenses s stock (fun t => target t = v) ↔ target s = v) ∧
    ∀ s v prompt image, b.mistaken can prompt image (fun t => target t = v) s →
      kind = .imagination ∧ prompt (b.idea s image) ∧ b.missing can (fun t => target t = v) s := by
  have clear := route.clear
  constructor
  · intro higher s v
    refine ⟨fun yes => b.justified h law yes,fun eq => ?_⟩
    exact (b.licenseIff h law _ _ _).mpr fun t same =>
      (clear higher s t ((b.viewIff _ _ _).mpr same)).symm.trans eq
  · intro s v prompt image err
    obtain ⟨present,falsehood,gap⟩ :=
      (exclusionReport b h law can prompt image (fun t => target t = v) s).2.1.mp err
    refine ⟨?_,present,gap⟩
    apply Classical.byContradiction
    intro higher
    obtain ⟨t,same,yes⟩ := gap stock usable
    exact falsehood ((clear higher s t ((b.viewIff _ _ _).mpr same)).trans yes)

include h law route usable in
/-- II.42. The exclusion of knowledge by signs requires a further
condition. A procedure learned by rote can answer every test. -/
theorem globalVerdicts :
    (kind ≠ .imagination → b.distinguishes can target) ∧
    ((b.distinguishes can target ↔ kind ≠ .imagination) ↔
      (kind = .imagination → b.confused can target)) := by
  have positive (higher : kind ≠ .imagination) : b.distinguishes can target := by
    have knows := (globalKinds h law route usable).1 higher
    apply (b.verdictIff h can target law).mpr
    exact fun s => ⟨stock,usable,fun t same =>
      ((b.licenseIff h law _ _ _).mp ((knows s _).mpr rfl) t same).symm⟩
  refine ⟨positive,fun iff first => (b.failureIff h can target law).mp
    (fun all => iff.mp all first),fun gap => ⟨?_,positive⟩⟩
  exact fun all first => (b.failureIff h can target law).mpr (gap first) all

namespace Provenance

/-- Apply one fixed operation to a rational derivation, or to the
essence identified in a single intuitive act. -/
theorem transform {D : Type} (route : Provenance b stock domains kind target)
    (higher : kind ≠ .imagination) (op : V → D) :
    Provenance b stock domains kind (fun s => op (target s)) := by
  cases kind with
  | imagination => exact (higher rfl).elim
  | reason => exact .infer (fun _ : Unit => target) (fun data => op (data ())) (fun _ => route)
  | intuition =>
    cases route with
    | intuit p d g root subject a mode expr tests read seen separate extract =>
      exact .intuit p d g root subject a mode expr tests read seen separate (fun n => op (extract n))

open Classical in
private noncomputable def recover [Nonempty V] (answers : V → Prop) : V :=
  if yes : ∃ v, answers v then Classical.choose yes else Classical.choice (inferInstance : Nonempty V)

private theorem recovers [Nonempty V] (v : V) : recover (fun w => v = w) = v := by
  have yes : ∃ w, v = w := ⟨v,rfl⟩
  unfold recover
  rw [dite_eq_left yes]
  exact (Classical.choose_spec yes).symm

/-- One account of all verdicts can be turned back into an account
of the value. Uniqueness is needed only on realized verdict tables. -/
theorem verdicts [Nonempty V] (higher : kind ≠ .imagination) :
    Provenance b stock domains kind target ↔
    Provenance b stock domains kind (fun s v => target s = v) := by
  refine ⟨fun route => route.transform higher (fun x v => x = v),fun table => ?_⟩
  have derives := table.transform higher recover
  simpa only [recovers] using derives

/-- For reason, II.40 also assembles separate demonstrations,
one for each proposal. No common intuitive act is inferred from
different acts about different subjects. -/
theorem rationalTests [Nonempty V] :
    Provenance b stock domains .reason target ↔
    ∀ v, Provenance b stock domains .reason (fun s => target s = v) := by
  have higher : Kind.reason ≠ .imagination := by intro eq; cases eq
  refine ⟨fun route v => route.transform higher (· = v),fun proofs => ?_⟩
  apply (verdicts higher).mpr
  exact .infer (fun v s => target s = v) id proofs

end Provenance

end Ethica.Proofs.II
