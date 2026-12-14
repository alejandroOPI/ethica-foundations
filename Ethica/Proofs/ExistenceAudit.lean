import Ethica.Proofs.AttributeCuts
import Ethica.Proofs.AttributeTests
import Ethica.Proofs.HumanEssence

namespace Ethica.Proofs.I.ExistenceAudit
open AttributeCuts
variable {X A W R : Type} {f : Frame X A W}

/-- I.7 conditional on a specified bearer. With a test state, the following
equivalences are decided by the same issue of actual occurrence. -/
theorem atBearer (w : W) (a4 : A4 f) (r : SubstanceReasons f) {s : X}
    (sub : Substance f s) :
    ((∃ v, f.holds v s) ↔ r.inner s) ∧
    (r.inner s ↔ Necessary f s) ∧
    ((∀ v, ¬ f.holds v s) ↔ ¬ r.inner s) := by
  have live : r.inner s → Necessary f s :=
    fun own v => Classical.byContradiction fun no => r.absence s sub ⟨v,no⟩ own
  have eq : (∃ v, f.holds v s) ↔ r.inner s :=
    ⟨fun actual => (p7 f a4 r sub actual).1,fun own => ⟨w,live own w⟩⟩
  exact ⟨eq,⟨live,fun all => eq.mp ⟨w,all w⟩⟩,
    ⟨fun none own => none w (live own w),fun no v here => no (eq.mp ⟨v,here⟩)⟩⟩

/-- Without any existence premise even a divine bearer equipped
with an account can fail to have an inner reason. -/
theorem empty :
    let f := ReasonTests.vacant
    Divine f () ∧ A4 f ∧ Nonempty (SubstanceReasons f) ∧
    ∀ r : SubstanceReasons f, ¬ r.inner () ∧ ¬ Necessary f () := by
  obtain ⟨_,a4,_,_,_,_,_,_,⟨book⟩,_,divine,_⟩ := ReasonTests.neverPresent
  exact ⟨divine,a4,⟨book.reasons.substances⟩,fun r =>
    ⟨r.absence () divine.1 ⟨false,id⟩,fun all => all false⟩⟩

/-- Existence of something with its bearer is enough for I.11. We
need an attribute only for the *chosen* bearer.
The crossing condition replaces pairwise joint possession. -/
theorem seed (a4 : A4 f) (dist : DiscernibleOn f (Substance f))
    (unity : AttributeUnity f) (fixed : FixedModes f)
    (many : Abundant A) (cross : Crosses f) {s : X}
    (sub : Substance f s) (attr : ∃ a, f.has s a) (actual : ∃ w, f.holds w s)
    (r : SubstanceReasons f) : Divine f s ∧ Necessary f s := by
  have has := full unity cross sub attr
  obtain ⟨seq,inj⟩ := many
  obtain ⟨live,inf,_⟩ := p8 f a4 r dist unity fixed sub actual
  exact ⟨⟨sub,has,⟨seq,inj,fun _ => has _⟩,inf⟩,live⟩

/-- A single existential input to I.11 supplies both I.7 and I.8.
No nonempty state type is assumed separately in this direction. -/
theorem source (a1 : A1 f) (a4 : A4 f) (r : SubstanceReasons f)
    (dist : DiscernibleOn f (Substance f)) (unity : AttributeUnity f)
    (fixed : FixedModes f) (many : Abundant A) (cross : Crosses f)
    (endowed : Endowed f) :
    ExistingThing f ↔ ∃ s, Divine f s ∧ Necessary f s ∧ ∃ w, f.holds w s := by
  constructor
  · intro real
    obtain ⟨s,sub,here⟩ := hasBearer f a1 real
    obtain ⟨divine,always⟩ := seed a4 dist unity fixed many cross sub (endowed s sub) here r
    exact ⟨s,divine,always,here⟩
  rintro ⟨s,divine,_,w,here⟩
  exact ⟨w,s,here,fun t mode => (mode.2.1 (divine.1.2 t mode.2.2.2).symm).elim⟩

/-- Anchor each later use in the same witness. The equality with
the I.11 bearer uses I.5 and endowment, never necessity. -/
theorem anchored (a1 : A1 f) (real : ExistingThing f) (own : NoSharing f)
    (endowed : Endowed f) (many : Abundant A) (cross : Crosses f) :
    ∃ w, ∀ s, Substance f s → f.holds w s := by
  obtain ⟨g,sub,w,here⟩ := hasBearer f a1 real
  have sole := (soleIff own endowed many sub).mpr cross
  exact ⟨w,fun s ss => (sole.2 s ss).symm ▸ here⟩

/-- II.10 supplies the I.7 witness under the hypothesis it refutes.
It needs no antecedent claim that every substance is realized. -/
theorem candidate {x h : X} (actual : ∃ w, f.holds w h)
    (relation : II.HumanEssence.Constitutes f x h) : ∃ w, f.holds w x := by
  obtain ⟨w,here⟩ := actual
  exact ⟨w,(relation w).mpr here⟩

/-- If there is an outside aid to try, the I.10 omission premise is
also necessary for the separate-omission conclusion. -/
theorem omissionCost (key : A → R) (form : A → (R → Prop) → Prop)
    (exchange : Exchangeable f key form) (outside : ∀ a, ∃ c, c ≠ key a) :
    Omission f key form ↔ ∀ s a, Substance f s → f.has s a →
      ∀ c, Indispensable (form a) c → c = key a := by
  constructor
  · exact fun omission _ _ sub has => (p10 f key form exchange omission sub has).1
  intro all s a sub has
  obtain ⟨c,ne⟩ := outside a
  apply Classical.byContradiction
  intro none
  exact ne (all s a sub has c (fun u success =>
    Classical.byContradiction fun no => none ⟨u,success,c,ne,no⟩))

/-- On the existing witness, allow precisely the complete stock.
Every permutation preserves success but no aid is dispensable. -/
theorem fullStock :
    let form := fun (_ : Nat) (u : Nat → Prop) => ∀ c, u c
    Ground Witness.frame ∧ Exchangeable Witness.frame id form ∧
    ¬ Omission Witness.frame id form ∧ Indispensable (form 0) 1 ∧
    form 0 (fun _ => True) := by
  exact ⟨Witness.ground,fun _ _ _ _ _ rename _ _ _ ok c => ok (rename c),
    fun omission => by
      obtain ⟨_,ok,c,_,no⟩ := omission 0 0 Witness.sub (.inl rfl)
      exact no (ok c),fun _ yes => yes 1,fun _ => trivial⟩

end Ethica.Proofs.I.ExistenceAudit
