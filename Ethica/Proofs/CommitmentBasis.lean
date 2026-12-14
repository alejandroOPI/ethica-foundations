import Ethica.Proofs.SourceExpressions
import Ethica.Proofs.Growth
import Ethica.Proofs.ActingPredecessors
import Ethica.Proofs.MinimalGround

namespace Ethica.Proofs.I.CommitmentBasis
open EssenceProduction Determination Cancellation
variable {X A W H B T K V : Type} {f : Frame X A W} {p : Production f}
  {t : History f H B} {m : Mechanism f B K V}

/-- These are projections on the given mode and its own bearer. -/
theorem bearer {x s : X} (mode : ModeOf f x s) :
    f.needs x s ∧ x ≠ s ∧ ∀ y, f.needs s y → y = s :=
  ⟨mode.2.2.2,mode.2.1,mode.1.2⟩

theorem inhabited (h : Ground f) : Nonempty W := ⟨h.existing.choose⟩

/-- In the presence of the other operation laws we can replace
arbitrary realization by the two specific tables for these uses. -/
theorem twoTables (op : Operation p t m) (w : H) (x : X)
    (enable : m.enabled (t.source w) x) :
    (∃ a, Fits t m w x a) ∧ Ready t m w x ∧ t.present w x := by
  obtain ⟨a,ok⟩ := op.represent _ _ enable (Readout t m w)
  exact ⟨⟨a,ok⟩,op.represent _ _ enable (erased t m w x),
    op.manifest w x ⟨a,(op.law w x a).mpr ⟨enable,ok⟩⟩⟩

/-- With exercise dates fixed, projection to world presence costs
exactly the inclusion of each date in that world's inventory. -/
theorem projection {q : Scope f T} {s : History f (W × T) B} (d : Acting.Dates q s) :
    (∀ w u x b, s.acts (w,u) x b → f.holds w x) ↔
      ∀ w u x, q.present x w u → f.holds w x :=
  ⟨fun h w u x hit => by obtain ⟨b,hb⟩ := (d x w u).mp hit; exact h w u x b hb,
   fun h w u x b hb => h w u x ((d x w u).mpr ⟨b,hb⟩)⟩

/-- With a singleton substantial supply for every rule, generation
and expression really do agree. A general account need only give
containment in the other direction. -/
theorem generated {g : X} (r : Root f g)
    (lift : ∀ x a, p.express x a → p.express g a) :
    Generated p (SourceExpressions.direct p r lift).rules = p.express := by
  funext x a
  apply propext
  refine ⟨contained (SourceExpressions.direct p r lift).actual,fun hit => ?_⟩
  by_cases sub : Substance f x
  · exact .source sub hit
  exact .apply (req := (· = g)) sub ⟨hit,rfl⟩
    (fun y eq => eq.symm ▸ Generated.source r.1.1.1 (lift x a hit))

open Witness
/-- Modify the existing co-singleton example only at the source.
Every attribute now has an actual seed. -/
def seeded : Production frame where
  express x a := x = 0 ∨ x ≠ a
  articulate x _ _ _ := ⟨x+1,.inr (by omega)⟩
  efficacy _ _ _ s _ _ := Or.inl (only s)

theorem generatedLimit :
    Ground frame ∧ ∃ d : Account seeded (Nat → Prop),
      Generated seeded d.rules = seeded.express ∧
      DifferentRanges (Generated seeded d.rules) ∧
      Matched (Generated seeded d.rules) (frame.has 0) ∧
      ¬ ManyWays (Generated seeded d.rules) (frame.has 0) ∧
      ¬ FiniteGrowth (Generated seeded d.rules) := by
  have diff : DifferentRanges seeded.express := by
    intro a b eq
    have left : (a = 0 ∨ a ≠ a) ↔ (a = 0 ∨ a ≠ b) := Iff.of_eq (congrFun eq a)
    have right : (b = 0 ∨ b ≠ a) ↔ (b = 0 ∨ b ≠ b) := Iff.of_eq (congrFun eq b)
    omega
  obtain ⟨g,r,_,_,pairs⟩ := rangePlenitude ground _ diff
  have zero := only r.1.1.1
  subst g
  have lift : ∀ x a, seeded.express x a → seeded.express 0 a := fun _ _ _ => .inl rfl
  refine ⟨ground,SourceExpressions.direct seeded r lift,?_⟩
  rw [generated r lift]
  have fail : ¬ ManyWays seeded.express (frame.has 0) := by
    rintro ⟨ways,xs,inj,_,_,fresh⟩
    have same (i) (lt : i < 2) : xs 2 = ways i :=
      Classical.byContradiction fun ne => fresh i 2 lt (.inr ne)
    exact Nat.zero_ne_one (inj _ _ ((same 0 (by decide)).symm.trans (same 1 (by decide))))
  exact ⟨rfl,diff,pairs,fail,fun growth =>
    fail (increasingEffects growth id (fun _ _ h => h) _ (fun _ => Or.inl rfl))⟩

-- The unit history is equivalent to the bare divine predicate, with no laws.
theorem unitHistory :
    Nonempty (History f Unit Unit) ↔ ∃ g, Divine f g := by
  constructor
  · rintro ⟨t⟩
    exact ⟨_,t.divine ()⟩
  rintro ⟨g,divine⟩
  exact ⟨⟨(),fun _ => g,fun _ => divine,fun _ _ => False,fun _ _ _ => False,
    fun x _ => x,fun _ _ _ => False⟩⟩

-- An occupation requirement for the source in every world eliminates the
-- need for both remaining fields. No classification or state is used.
theorem occupied (a4 : A4 f) (p : Production f) (t : History f H B)
    (live : ∀ w, ∃ i, f.holds w (t.source i)) : ∃ g, Sole f g ∧ Necessary f g := by
  have only (s : X) (sub : Substance f s) : s = t.source t.initial := by
    obtain ⟨a,expr⟩ := p.articulate s s sub sub.1
    exact (sub.2 _ (a4 _ _ (p.efficacy _ _ _ (t.divine t.initial).1
      ((t.divine t.initial).2.1 a) expr))).symm
  refine ⟨_,⟨t.divine _,only⟩,fun w => ?_⟩
  obtain ⟨i,hit⟩ := live w
  exact only _ (t.divine i).1 ▸ hit

end Ethica.Proofs.I.CommitmentBasis
namespace Ethica.Proofs.I.BasisAudit
open GroundAudit MinimalGround CommitmentBasis II

theorem strongerWitness (c : Context) (d : Field) (need : Needed c d) :
    ∃ X A W : Type, ∃ f : Frame X A W, Row f d ∧ MutualA4 f ∧ Given f c := by
  have un (f : Frame Unit Nat Bool) (refl : f.cause () ()) : Nonempty (Production f) :=
    ⟨⟨fun _ _ => True,fun _ _ _ _ => ⟨0,trivial⟩,fun _ _ _ _ _ _ => refl⟩⟩
  have vac : Given ReasonTests.vacant .history := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,god,_⟩ := ReasonTests.neverPresent
    exact ⟨un _ rfl,unitHistory.mpr ⟨_,god⟩⟩
  have change : Given Models.changing .history := by
    obtain ⟨_,_,_,_,rt,_⟩ := ReasonTests.emptyState
    exact ⟨un _ rfl,unitHistory.mpr ⟨_,rt.1.1⟩⟩
  cases c with
  | initial =>
    cases d
    · exact ⟨_,_,_,_,vacant,fun _ _ => eq_comm,trivial⟩
    · exact ⟨_,_,_,_,changingOnly,fun _ _ => eq_comm,trivial⟩
    · exact ⟨_,_,_,_,same,fun _ _ => eq_comm,trivial⟩
    · exact ⟨_,_,_,_,shared,fun _ _ => eq_comm,trivial⟩
    · exact ⟨_,_,_,_,twins,fun _ _ => Iff.rfl,trivial⟩
    · exact ⟨_,_,_,_,finite,fun _ _ => eq_comm,trivial⟩
    · exact ⟨_,_,_,_,separate,fun _ _ => eq_comm,trivial⟩
    · exact ⟨_,_,_,_,extra,fun _ _ => eq_comm,trivial⟩
  | production =>
    rcases need with rfl|rfl|rfl|rfl
    · exact ⟨_,_,_,_,vacant,fun _ _ => eq_comm,vac.1⟩
    · exact ⟨_,_,_,_,changingOnly,fun _ _ => eq_comm,change.1⟩
    · exact ⟨_,_,_,_,finite,fun _ _ => eq_comm,⟨⟨fun _ _ => True,fun _ _ _ _ => ⟨(),trivial⟩,
        fun _ _ _ _ _ _ => rfl⟩⟩⟩
    exact ⟨_,_,_,_,separate,fun _ _ => eq_comm,⟨⟨Eq,fun x _ _ _ => ⟨x,rfl⟩,
      fun _ _ _ _ same hit => same.trans hit.symm⟩⟩⟩
  | history =>
    rcases need with rfl|rfl
    · exact ⟨_,_,_,_,vacant,fun _ _ => eq_comm,vac⟩
    exact ⟨_,_,_,_,changingOnly,fun _ _ => eq_comm,change⟩

theorem strongerBasis (c : Context) (retain : Field → Prop) :
    (∀ (X A W : Type) (f : Frame X A W), A1 f → MutualA4 f → Given f c →
      (∀ d, retain d → holds f d) → ∃ g, Sole f g ∧ Necessary f g) ↔
      ∀ d, Needed c d → retain d := by
  constructor
  · intro enough d need
    obtain ⟨_,_,_,f,row,strong,data⟩ := strongerWitness c d need
    apply Classical.byContradiction
    intro missing
    exact fails f row (enough _ _ _ f row.2.1 strong data fun k keep =>
      (row.2.2.2 k).mpr fun eq => missing (eq ▸ keep))
  intro keep X A W f a1 a4 data use
  have production (p : Production f) (real : ExistingThing f) (r : Nonempty (SubstanceReasons f))
      (many : Abundant A) (joint : Pairwise f) : ∃ g, Sole f g ∧ Necessary f g := by
    obtain ⟨s,sub,present⟩ := hasBearer f a1 real
    obtain ⟨reason⟩ := r
    have only (t) (other : Substance f t) : t = s := by
      obtain ⟨a,left⟩ := p.articulate t t other other.1
      obtain ⟨b,right⟩ := p.articulate s s sub sub.1
      obtain ⟨u,third,ha,hb⟩ := joint a b
      exact (other.2 u ((a4 u t).mp (p.efficacy u t a third ha left))).symm.trans
        (sub.2 u ((a4 u s).mp (p.efficacy u s b third hb right)))
    have all (a : A) : f.has s a := by
      obtain ⟨t,other,hit,_⟩ := joint a a
      exact only t other ▸ hit
    obtain ⟨series,inj⟩ := many
    exact ⟨s,⟨⟨sub,all,⟨series,inj,fun _ => all _⟩,
      fun ⟨t,other,ne,_⟩ => ne (only t other)⟩,only⟩,(I.p7 f a4.forward reason sub present).2⟩
  have get (d) (need : Needed c d) : holds f d := use _ (keep _ need)
  cases c with
  | initial =>
    obtain ⟨r⟩ : Nonempty (SubstanceReasons f) := get .reasons trivial
    exact p14 f a1 a4.forward (get .existing trivial) r (get .distinction trivial)
      (get .unity trivial) (get .fixed trivial) (get .abundant trivial)
      (get .joint trivial) (get .endowed trivial)
  | production =>
    obtain ⟨p⟩ := data
    exact production p (get .existing (.inl rfl)) (get .reasons (.inr (.inl rfl)))
      (get .abundant (.inr (.inr (.inl rfl)))) (get .joint (.inr (.inr (.inr rfl))))
  | history =>
    obtain ⟨⟨p⟩,hist⟩ := data
    obtain ⟨g,sub,all,⟨series,inj,_⟩,_⟩ := unitHistory.mp hist
    exact production p (get .existing (.inl rfl)) (get .reasons (.inr rfl))
      ⟨series,inj⟩ (fun a b => ⟨g,sub,all a,all b⟩)
end Ethica.Proofs.I.BasisAudit
