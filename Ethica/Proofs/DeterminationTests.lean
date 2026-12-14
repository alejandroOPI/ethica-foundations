import Ethica.Proofs.AspectTests

namespace Ethica.Proofs.III.DeterminationTests

open I I.Witness II V

/-- Change only the links between modes. A4 holds by construction.
The same body, mind, event observations and presentation of each
attribute will be used under both choices of link. -/
def network (link : Nat → Nat → Prop) : Frame Nat Nat Bool := { frame with
  needs := fun x y => y = 0 ∨ (x ≠ 0 ∧ link y x)
  cause := fun y x => y = 0 ∨ (x ≠ 0 ∧ link y x) }

variable {link : Nat → Nat → Prop}

theorem unique {x} (s : Substance (network link) x) : x = 0 :=
  (s.2 0 (Or.inl rfl)).symm

theorem laws (link) : Ground (network link) := by
  have zero : Substance (network link) 0 :=
    ⟨Or.inl rfl,fun _ h => h.resolve_right (fun h => h.1 rfl)⟩
  refine ⟨?_,fun _ _ h => h,⟨true,1,Or.inr rfl,fun _ _ => Or.inr rfl⟩,
    ⟨(sourceAccount _ 0 (fun w _ => w = true) (fun _ => Or.inl rfl)
      (fun _ _ => Iff.rfl)).reasons.substances⟩,?_,?_,?_,ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ s => ⟨0,Or.inl (unique s)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    · exact Or.inr ⟨0,zero,eq,Or.inr rfl,Or.inl rfl⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [unique sx,unique sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [unique sx,unique sy]
    exact fun _ => Iff.rfl

def ideas (link) : Ideas (network link) where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := presentation.idea
  object := presentation.object
  faithful := presentation.faithful
  aspect := channel
  thinking := presentation.thinking

def person (link) : Mind (ideas link) where
  subject := observer.subject
  body := observer.body
  now := observer.now
  event := observer.event
  sees := observer.sees
  act := observer.act
  before := observer.before
  asymmetric := observer.asymmetric
  thinking := observer.thinking
  actual := observer.actual
  fidelity := observer.fidelity
  a3 := observer.a3
  focus := observer.focus
  transient := observer.transient
  localize := observer.localize
  occurrence := observer.occurrence
  discriminate := observer.discriminate
  extended := observer.extended

def concepts (link) : Concepts (network link) Tests.products.express Nat where
  name := id
  conceive a u := u (.inl a)
  form x u := u (.inl (channel x))

theorem passage (link) : Passage (concepts link) := by
  apply formerPassage _ _ (fun _ _ _ _ _ => rfl) (fun _ _ eq => eq)
  intro x a _ via u ok
  change channel x = a at via
  subst a
  exact ok

theorem singular (link) (x) : ¬ Substance (network link) ((ideas link).idea x) := by
  intro s
  have ne := unique s
  change 3*x+3 = 0 at ne
  omega

theorem own (link) : OwnConcept (ideas link) (concepts link) :=
  fun _ _ _ ok => ok

def restricted (x y) := channel x = channel y

def explanations (link) : ExplanationBy (concepts link) where
  via role x := role = .inl (channel x)
  coverage _ _ _ _ _ := ⟨_,rfl⟩
  a4 _ _ eq := by subst_vars; exact fun _ ok => ok

theorem compatible :
    Ground (network restricted) ∧ Passage (concepts restricted) ∧
    OwnConcept (ideas restricted) (concepts restricted) ∧ StockLaw (concepts restricted) ∧
    (∀ x role, (explanations restricted).via role x ↔ role = .inl (channel x)) ∧
    (network restricted).cause 3 6 ∧ (network restricted).cause 6 3 ∧
    ¬ (network restricted).cause (person restricted).body (person restricted).mind ∧
    ¬ (network restricted).cause (person restricted).mind (person restricted).body := by
  have stock : StockLaw (concepts restricted) := by
    intro x y _ my need u ok
    rcases need with eq | ⟨_,same⟩
    · subst y
      exact (my ⟨Or.inl rfl,fun _ h => h.resolve_right (fun h => h.1 rfl)⟩).elim
    · change channel y = channel x at same
      change u (.inl (channel y))
      rw [same]
      exact ok
  exact ⟨laws _,passage _,own _,stock,fun _ _ => Iff.rfl,Or.inr ⟨by decide,rfl⟩,Or.inr ⟨by decide,rfl⟩,
    III.inheritedKeys (person restricted) (laws _) (passage _) (singular _) (fun _ _ => rfl) (own _) (stockSufficient stock)⟩

def unrestricted (_ _ : Nat) := True

/-- Every mode has exactly the expected explanatory role. Both
unqualified edges survive. Even the weaker dependency law fails. -/
theorem crossed :
    Ground (network unrestricted) ∧ Passage (concepts unrestricted) ∧
    OwnConcept (ideas unrestricted) (concepts unrestricted) ∧
    (∀ x, ¬ Substance (network unrestricted) x →
      ∀ role, (explanations unrestricted).via role x ↔ role = .inl (channel x)) ∧
    ¬ AspectCause (ideas unrestricted) (explanations unrestricted).toRoles 1 6 ∧
    ¬ AspectCause (ideas unrestricted) (explanations unrestricted).toRoles 6 1 ∧
    (network unrestricted).cause (person unrestricted).body (person unrestricted).mind ∧
    (network unrestricted).cause (person unrestricted).mind (person unrestricted).body ∧
    ¬ PassNeeds (concepts unrestricted) ∧ ¬ StockLaw (concepts unrestricted) := by
  have h := laws unrestricted
  have pass := passage unrestricted
  have mind := singular unrestricted 1
  have body := (II.bodyReport (person unrestricted) h).2.2.2
  have fails : ¬ PassNeeds (concepts unrestricted) := by
    intro law
    have eq := (dependencyCost h pass (own unrestricted) (fun _ _ => rfl)).mp law
      _ _ mind body (Or.inr ⟨by decide,trivial⟩)
    exact Nat.one_ne_zero eq
  obtain ⟨_,_,roles⟩ := II.fromRoles h (fun x _ _ _ => ⟨channel x,rfl⟩)
    (fun _ _ _ s _ _ => Or.inl (unique s)) _ pass (explanations unrestricted)
  obtain ⟨bm,mb⟩ := viaAspect (person unrestricted) h (explanations unrestricted).toRoles pass
    (singular _) (fun _ _ => rfl)
  exact ⟨h,pass,own _,fun x mode => (roles x _ mode rfl).2,bm,mb,
    Or.inr ⟨by decide,trivial⟩,Or.inr ⟨by decide,trivial⟩,fails,
    fun stock => fails (stockSufficient stock)⟩

/-- If modes have no indispensable concepts, their inventories can
respect every dependence without ruling out either causal edge. -/
def free : Concepts (network unrestricted) Tests.products.express Nat :=
  { concepts unrestricted with form := fun _ _ => True }

theorem withoutOwn :
    Passage free ∧ StockLaw free ∧ ¬ OwnConcept (ideas unrestricted) free ∧
    (network unrestricted).cause (person unrestricted).body (person unrestricted).mind ∧
    (network unrestricted).cause (person unrestricted).mind (person unrestricted).body := by
  refine ⟨formerPassage _ (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => rfl)
    (fun _ _ eq => eq), fun _ _ _ _ _ _ _ => trivial,?_,
    Or.inr ⟨by decide,trivial⟩,Or.inr ⟨by decide,trivial⟩⟩
  exact fun need => need _ (singular unrestricted 1) (fun _ => False) trivial

/-- Mode 3 also needs some aid. Neither particular aid is necessary.
Thus its indispensable resources travel to mode 6, while one stock
sufficient for 6 does not suffice for 3. -/
def assisted : Concepts (network restricted) Tests.products.express Nat :=
  { concepts restricted with
    form := fun x u =>
      u (.inl (channel x)) ∧ (x = 3 → u (.inl 1) ∨ u (.inl 2)) }

theorem strictlyWeaker :
    Passage assisted ∧ OwnConcept (ideas restricted) assisted ∧
    PassNeeds assisted ∧ ¬ StockLaw assisted := by
  have pass : Passage assisted := by
    refine ⟨(passage restricted).presentations,?_,(passage restricted).recognizes⟩
    intro x a _ via c need u ok
    change channel x = a at via
    subst a
    have first := need (fun r => u r ∨ r = .inl 1)
      ⟨Or.inl ok,fun _ => Or.inl (Or.inr rfl)⟩
    have second := need (fun r => u r ∨ r = .inl 2)
      ⟨Or.inl ok,fun _ => Or.inr (Or.inr rfl)⟩
    exact first.elim id (fun a => second.resolve_right (fun b =>
      (by decide : (1 : Nat) ≠ 2) (Sum.inl.inj (a.symm.trans b))))
  have needed : OwnConcept (ideas restricted) assisted := fun _ _ _ ok => ok.1
  refine ⟨pass,needed,(dependencyCost (laws _) pass needed (fun _ _ => rfl)).mpr ?_,?_⟩
  · intro x y _ my needs
    rcases needs with eq | ⟨_,same⟩
    · subst y
      exact (my ⟨Or.inl rfl,fun _ h => h.resolve_right (fun h => h.1 rfl)⟩).elim
    · exact same
  · intro law
    have bad := law 6 3 (singular restricted 1) (singular restricted 0)
      (Or.inr ⟨by decide,rfl⟩) (fun c => c = .inl 0)
      ⟨rfl,fun h => (by decide : (6 : Nat) ≠ 3) h |>.elim⟩
    rcases bad.2 rfl with eq | eq <;> cases eq

end Ethica.Proofs.III.DeterminationTests
