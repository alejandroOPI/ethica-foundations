import Ethica.Proofs.LastingImage
import Ethica.Proofs.JointContactTests

namespace Ethica.Proofs.II.LastingImageTests
open I AnswerOrder AnswerParts ConstitutiveActs ConstituentBody InTheObject
  PerceptualRange PerceptualRangeTests JointContact LastingImage

/-- Compare two occasions in the II.14 history, starting at the
state with 10 present. No temporal order on states is assumed. -/
def locus (b e : Nat) := b = 3 ∧ (e = 9 ∨ e = 11)

theorem original : Contact clock mech locus nextState 3 10 9 :=
  ⟨⟨rfl,.inl rfl⟩,JointContactTests.ten.2⟩

theorem tracking : Tracks ideas (Received clock mech locus 3) M := by
  have one : III.Fits (possible (Received clock mech locus 3) (· = nextState)) 1 :=
    ⟨fun _ => 9,fun _ => ⟨_,rfl,received.mpr ⟨10,original⟩⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  exact (II.p14 ground book minimal reads exercises life typed eligible rfl sensation kinds
    free locus one).2.1

def exchange (n : Nat) := if n = 10 then 12 else if n = 12 then 10 else n

theorem involution (n) : exchange (exchange n) = n := by
  by_cases a : n = 10 <;> by_cases b : n = 12 <;> simp_all [exchange]

theorem repeated : Matches mech 9 11 exchange := by
  have eq (g k u) : mech.answer g 11 k (pull exchange u) = mech.answer g 9 k u := by
    have left (z) (hit : link z 9) : link (exchange z) 11 := by
      simp [link,ConstituentBodyTests.partner,exchange] at *
      rcases hit with rfl|rfl|rfl <;> decide
    have right (z) (hit : link z 11) : link (exchange z) 9 := by
      simp [link,ConstituentBodyTests.partner,exchange] at *
      rcases hit with rfl|rfl|rfl <;> decide
    apply propext
    constructor
    · intro all z hit
      simpa only [pull,involution] using all _ (left z hit)
    exact fun all z hit => all _ (right z hit)
  intro g _ k u v
  rw [eq,eq]

theorem copies {x : Nat} (ne : x ≠ 0) : Copies ideas mech x := by
  intro g r k v w eq row
  have zero := Witness.only r.1.1.1
  subst g
  have test (u : Table Nat Unit Prop) :
      mech.answer 0 (ideas.idea x) k (setSource 0 row u) =
      mech.answer 0 x k (pull ideas.idea u) := by
    have back (z) : setSource 0 row u (z+20) = pull ideas.idea u z := by
      simp [setSource,pull,ideas]
    apply propext
    constructor
    · intro all z hit
      rw [← back]
      exact all _ ((shift ne _).mpr ⟨_,hit,rfl⟩)
    intro all z hit
    obtain ⟨y,edge,rfl⟩ := (shift ne z).mp hit
    rw [back]
    exact all _ edge
  rwa [test,test]

theorem sameTests : ∀ g, Root frame g → ∀ k u v,
    Agree ideas mech g 9 k u v ↔
    Agree ideas mech g 11 k (pull exchange u) (pull exchange v) :=
  mental reflects (copies (by decide)) (copies (by decide)) repeated

/-- During 10's absence, the new idea of 11 needs 32 and can
dispense with 30. Without exchanging roles even a complete match
of physical distinctions is impossible. -/
theorem replacement :
    clock.occurs nextState 10 ∧ ¬ clock.occurs now 10 ∧
    M nextState 29 ∧ ¬ M now 29 ∧ M now 31 ∧ clock.occurs now 12 ∧
    IncludesNature frame 11 12 ∧ ¬ Matches mech 9 11 id ∧
    Relative mech 31 (· ≠ 30) ∧
    (∀ stock, Relative mech 31 stock → stock 32) ∧
    ¬ Relative mech 29 (· ≠ 30) := by
  have away := JointContactTests.distinct.2.2.2.1
  have here : clock.occurs now 11 := by simp [Clock.occurs,q,present,now]
  obtain ⟨_,_,_,active,nature,old,no,seen,needed⟩ :=
    recurrence ground.cognition exercises tracking original away here ⟨rfl,.inr rfl⟩ rfl
      (σ := exchange) rfl involution rfl repeated
  refine ⟨JointContactTests.distinct.2.2.1,away,old,no,seen,active,nature,
    fun eq => displaced exercises original away here (fun _ => rfl) eq rfl,
    ?_,needed,fun ok => ((JointContactTests.nine _).mp ok).2.2 rfl⟩
  intro g r k u v _ agree
  apply mech.localAnswer
  intro z j used d
  have ne : z ≠ 30 := by
    rintro rfl
    have edge : link 30 31 := used
    simp [link,ConstituentBodyTests.partner] at edge
  rw [agree z ne]

/-- A judgment that ignores this exchange of roles cannot correctly
locate 10 on both occasions, even if it uses all the copied tests. -/
theorem noDetector :
    ¬ ∃ judge : Nat → Prop,
      (∀ e z, (∀ g, Root frame g → ∀ k u v,
        Agree ideas mech g e k u v ↔
        Agree ideas mech g z k (pull exchange u) (pull exchange v)) →
        (judge (ideas.idea e) ↔ judge (ideas.idea z))) ∧
      ∀ w e, Received clock mech locus 3 w e → (judge (ideas.idea e) ↔ clock.occurs w 10) := by
  rintro ⟨judge,stable,correct⟩
  have old := received.mpr ⟨10,original⟩
  have here : clock.occurs now 11 := by simp [Clock.occurs,q,present,now]
  have current := received.mpr ⟨12,(recurrence ground.cognition exercises tracking original
    replacement.2.1 here ⟨rfl,.inr rfl⟩ rfl (σ := exchange) rfl involution rfl repeated).2.2.1⟩
  exact replacement.2.1 ((correct _ _ current).mp
    ((stable 9 11 sameTests).mp ((correct _ _ old).mpr replacement.1)))

end Ethica.Proofs.II.LastingImageTests
