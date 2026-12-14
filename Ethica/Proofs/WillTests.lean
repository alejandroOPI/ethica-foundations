import Ethica.Proofs.Volition
import Ethica.Proofs.TruthTests

namespace Ethica.Proofs.II.Tests

open I I.Witness V

/-- The same reported event, with two different repertoires. -/
theorem noExplicitConcept :
    Ground frame ∧ Correspondence contact ∧ SelfKnowledge contact ∧
    PartII.Determines (fun _ : Bool => ()) (fun w => frame.has (order.source w)) ∧
    (∃ e, observer.event observer.body e ∧ observer.sees (presentation.idea e)) ∧
    (¬ ∃ g, Root frame g ∧ observer.sees (presentation.idea g)) ∧
    ¬ ConsciousCauses observer observer.sees := by
  have no (g) (r : Root frame g) : ¬ observer.sees (presentation.idea g) := by
    rw [only r.1.1.1]
    exact (by decide : 3 ≠ 9)
  refine ⟨ground, agreement, embodiedObserver.2.2.2.2.2.1,
    fixedProfile ground order _, ⟨2, rfl, rfl⟩, fun ⟨g, rootG, seen⟩ => no g rootG seen, ?_⟩
  intro causes
  exact (by decide : 3 ≠ 9) (causes 2 rfl 0 (Or.inl rfl))

def concepts (y : Nat) := y = 9 ∨ ∃ x, frame.cause x 2 ∧ y = presentation.idea x

theorem explicitConcept :
    ConsciousCauses observer concepts ∧
    concepts (presentation.idea 0) ∧ concepts (presentation.idea 1) ∧
    Adequate (essenceView presentation) ∧ Inquiry presentation concepts 2 0 ∧
    ¬ concepts (presentation.idea 4) := by
  have causes : ConsciousCauses observer concepts := by
    intro e seen y cause
    change 3*e+3 = 9 at seen
    have eq : e = 2 := by omega
    subst e
    exact Or.inr ⟨y, cause, rfl⟩
  obtain ⟨g, r, _, _, divine, body, clear, _, paths⟩ := II.conceptReport ground production
    contact ⟨2, rfl⟩ concepts (fun _ seen => Or.inl seen) causes
  have eq := only r.1.1.1
  subst g
  refine ⟨causes, divine, body, clear, (paths 2 rfl).1, ?_⟩
  rintro (same | ⟨x, cause, same⟩)
  · exact (by decide : 15 ≠ 9) same
  · have four : 4 = x := by simpa only [presentation.faithful] using congrArg presentation.object same
    subst x
    exact correlation.2.2.2 2 rfl cause

/-- Topic n has idea 3n+3. A volition can have the same token or a
separate token 3n+4. Alternate topics receive opposite polarities. -/
def topic (v : Nat) := v / 3 - 1
def verdict (n : Nat) := decide (n % 2 = 0)

def acts (k : Nat) (test : Nat → Nat → Prop) : Acts presentation Nat Bool where
  will v := ∃ n, v = 3*n+3+k
  topic := topic
  affirms v := verdict (topic v)
  conceived := test
  meaning n b := b = verdict n
  question _ b := b

def token (t v : Nat) := t = v
def paired (t v : Nat) := t = topic v
def withholding (t v : Nat) := t = v ∨ ∃ n, t = 3*n+4 ∧ v = 3*n+3

theorem coherent (k test) : (acts k test).Coherent :=
  ⟨fun v _ => ⟨verdict (topic v), rfl⟩, fun _ _ _ h => h⟩

theorem individuates {k : Nat} (small : k ≤ 1) (test) : (acts k test).IndividuatesActs := by
  rintro u v ⟨x, rfl⟩ ⟨y, rfl⟩ eq _
  change topic (3*x+3+k) = topic (3*y+3+k) at eq
  unfold topic at eq
  omega

theorem finiteActs (k test) : ∀ v, (acts k test).will v → ModeWithGap scope v := by
  rintro _ ⟨n, rfl⟩
  exact finiteAbove (by omega)

theorem realize :
    Ground frame ∧ Origin scope ∧ (acts 0 token).RequiresIdea ∧
    (acts 0 token).Suspension ∧ (acts 0 token).Extensional ∧
    (∃ u v, (acts 0 token).will u ∧ (acts 0 token).will v ∧
      (acts 0 token).affirms u = true ∧ (acts 0 token).affirms v = false) ∧
    ∀ v, (acts 0 token).will v → v = presentation.idea (topic v) := by
  have a3 : (acts 0 token).RequiresIdea := by
    rintro _ ⟨n, rfl⟩ t active
    have eq : (acts 0 token).topic (3*n+3+0) = n := by
      change topic (3*n+3) = n
      unfold topic
      omega
    rw [eq]
    exact active
  have suspend : (acts 0 token).Suspension := by
    intro t x here no
    have eq : (acts 0 token).topic (3*x+3) = x := by
      change topic (3*x+3) = x
      unfold topic
      omega
    exact (no ⟨_, ⟨x, rfl⟩, eq, here⟩).elim
  have ext : (acts 0 token).Extensional := fun u _ same => same.1 (.inr u) rfl
  exact ⟨ground, origin, a3, suspend, ext,
    ⟨3, 6, ⟨0, rfl⟩, ⟨1, rfl⟩, rfl, rfl⟩,
    fun v will => (II.pairedWill ground scope calendar origin _ (finiteActs _ _) a3 (coherent _ _)
      (individuates (by decide : 0 ≤ 1) _) suspend ext v will).2.2.1⟩

theorem pairedActs :
    (acts 1 paired).RequiresIdea ∧ (acts 1 paired).Suspension ∧
    (acts 1 paired).Coherent ∧ (acts 1 paired).IndividuatesActs ∧
    (acts 1 paired).Constitutive 4 (presentation.idea 0) ∧
    4 ≠ presentation.idea 0 ∧ ¬ (acts 1 paired).Extensional := by
  have same (n) : (acts 1 paired).Constitutive (3*n+4) (presentation.idea n) := by
    have eq : topic (3*n+4) = topic (3*n+3) := by unfold topic; omega
    constructor
    · rintro (w | t) live
      · exact Or.inr (live.resolve_left (by omega))
      · exact (show t = topic (3*n+4) from live).trans eq
    · rintro (w | t) live
      · exact Or.inr (live.resolve_left (by change 3*n+3 ≠ 0; omega))
      · exact (show t = topic (3*n+3) from live).trans eq.symm
  have decodes (n) : (acts 1 paired).topic (3*n+4) = n := by
    change topic (3*n+4) = n
    unfold topic
    omega
  refine ⟨?_, ?_, coherent _ _, individuates (Nat.le_refl _) _, same 0,
    (by decide : 4 ≠ 3), fun ext => (by decide : 4 ≠ 3) (ext _ _ (same 0))⟩
  · rintro _ ⟨n, rfl⟩
    rw [decodes n]
    exact (same n).1
  · intro t x here no
    exact (no ⟨_, ⟨x, rfl⟩, decodes x, (same x).2 t here⟩).elim

theorem suspended :
    (acts 1 withholding).RequiresIdea ∧ (acts 1 withholding).Coherent ∧
    (acts 1 withholding).IndividuatesActs ∧ (acts 1 withholding).Extensional ∧
    ¬ (acts 1 withholding).Suspension ∧
    ∃ v, (acts 1 withholding).will v ∧
      ¬ (acts 1 withholding).Constitutive v (presentation.idea (topic v)) := by
  have a3 : (acts 1 withholding).RequiresIdea := by
    rintro _ ⟨n, rfl⟩ t active
    have eq : (acts 1 withholding).topic (3*n+3+1) = n := by
      change topic (3*n+4) = n
      unfold topic
      omega
    rw [eq]
    cases t with
    | inl w => exact Or.inr (active.resolve_left (by omega))
    | inr t =>
      rcases active with rfl | ⟨m, _, impossible⟩
      · exact Or.inr ⟨n, rfl, rfl⟩
      · omega
  have smaller {x y} (test : withholding x y) : y ≤ x := by
    rcases test with eq | ⟨_, _, _⟩ <;> omega
  have ext : (acts 1 withholding).Extensional := fun x y same =>
    Nat.le_antisymm (smaller (same.2 (.inr y) (Or.inl rfl))) (smaller (same.1 (.inr x) (Or.inl rfl)))
  have no : ¬ (acts 1 withholding).Constitutive 4 (presentation.idea (topic 4)) := by
    intro same
    have less : 4 ≤ 3 := smaller (same.2 (.inr 3) (Or.inl rfl))
    omega
  have will : (acts 1 withholding).will 4 := ⟨0, rfl⟩
  have unique := individuates (Nat.le_refl 1) withholding
  refine ⟨a3, coherent _ _, unique, ext, ?_, 4, will, no⟩
  intro suspend
  exact no (((acts 1 withholding).essenceIff a3 (coherent _ _) unique).mpr
    ((acts 1 withholding).active (coherent _ _) suspend) 4 will)

def opposite : Acts presentation Nat Bool := { acts 1 withholding with
  will := fun v => (acts 0 token).will v ∨ (acts 1 withholding).will v
  affirms := fun v => decide (v % 3 = 0) }

/-- Every idea is active, but permitting opposite verdicts about the
same content defeats the reverse dependence of this particular act. -/
theorem dividedVerdict :
    opposite.RequiresIdea ∧ opposite.Suspension ∧ opposite.IndividuatesActs ∧
      opposite.Extensional ∧ ¬ opposite.Coherent ∧ opposite.will 4 ∧
      ¬ opposite.Constitutive 4 (presentation.idea (opposite.topic 4)) := by
  have decode (n : Nat) : opposite.topic (3*n+3) = n := by
    change topic (3*n+3) = n
    unfold topic
    omega
  have a3 : opposite.RequiresIdea := by
    rintro v (⟨n, rfl⟩ | held)
    · rw [decode n]
      exact fun _ h => h
    · exact suspended.1 _ held
  have choose : opposite.Suspension := by
    intro t x here no
    exact (no ⟨3*x+3, Or.inl ⟨x, rfl⟩, decode x, here⟩).elim
  have unique : opposite.IndividuatesActs := by
    intro u v hu hv eq sign
    change topic u = topic v at eq
    unfold topic at eq
    change decide (u % 3 = 0) = decide (v % 3 = 0) at sign
    simp only [decide_eq_decide] at sign
    rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have four : opposite.will 4 := Or.inr ⟨0, rfl⟩
  have no : ¬ opposite.Constitutive 4 (presentation.idea (opposite.topic 4)) := by
    intro same
    have promise : withholding 3 4 := same.2 (.inr 3) (Or.inl rfl)
    rcases promise with eq | ⟨n, _, _⟩ <;> omega
  exact ⟨a3, choose, unique, suspended.2.2.2.1,
    fun coherent' => no ((opposite.essenceIff a3 coherent' unique).mpr
      (opposite.active coherent' choose) _ four), four, no⟩

end Ethica.Proofs.II.Tests
