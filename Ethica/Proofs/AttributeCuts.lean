import Ethica.Proofs.GroundAudit
import Ethica.Proofs.ProductionCost

namespace Ethica.Proofs.I.AttributeCuts
open Models
variable {X A W : Type} {f : Frame X A W}

/-- Every nontrivial division of the attributes is crossed by a
substance. No particular pair is required to occur together. -/
def Crosses (f : Frame X A W) :=
  ∀ P : A → Prop, (∃ a, P a) → (∃ b, ¬ P b) →
    ∃ s, Substance f s ∧ (∃ a, P a ∧ f.has s a) ∧ ∃ b, ¬ P b ∧ f.has s b

theorem crosses (joint : Pairwise f) : Crosses f := by
  rintro P ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨s,sub,u,v⟩ := joint a b
  exact ⟨s,sub,⟨a,ha,u⟩,b,hb,v⟩

/-- If even one attribute of a bearer were missing, its very
profile would be a cut. Unity alone closes the profile. -/
theorem full (unity : AttributeUnity f) (cross : Crosses f)
    {s : X} (sub : Substance f s) (seed : ∃ a, f.has s a) : ∀ a, f.has s a := by
  intro a
  apply Classical.byContradiction
  intro missing
  obtain ⟨t,st,⟨b,left,right⟩,c,no,yes⟩ := cross (f.has s) seed ⟨a,missing⟩
  exact no ((unity s t sub st ⟨b,left,right⟩ c).mpr yes)

/-- Under I.5 and endowment a cut is exactly the remaining
obstacle to one all-bearing substance, given a substance to start
with. Nothing here has a modal conclusion. -/
theorem soleIff (own : NoSharing f) (endowed : Endowed f) (many : Abundant A)
    {x : X} (sub : Substance f x) : Sole f x ↔ Crosses f := by
  refine ⟨fun sole => crosses (fun a b => ⟨x,sub,sole.1.2.1 a,sole.1.2.1 b⟩),fun cross => ?_⟩
  obtain ⟨_,unity,_⟩ := (substanceSharingCost f endowed).mp own
  have all := full unity cross sub (endowed x sub)
  have only (s) (ss : Substance f s) : s = x := by
    obtain ⟨a,has⟩ := endowed s ss
    exact own s x ss sub ⟨a,has,all a⟩
  obtain ⟨seq,inj⟩ := many
  exact ⟨⟨sub,all,⟨seq,inj,fun _ => all _⟩,fun ⟨s,ss,ne,_⟩ => ne (only s ss)⟩,only⟩

/-- Each state contains something with its bearer. Witnesses
can vary freely across states. This is a substantive alternative
to starting with one actual thing and invoking I.7. -/
def Occupied (f : Frame X A W) :=
  ∀ w, ∃ x, f.holds w x ∧ ∀ s, ModeOf f x s → f.holds w s

theorem bearerAt (a1 : A1 f) (live : Occupied f) (w : W) :
    ∃ s, Substance f s ∧ f.holds w s := by
  obtain ⟨x,here,tracks⟩ := live w
  rcases a1 x with sub | ⟨s,m⟩
  · exact ⟨x,sub,here⟩
  exact ⟨s,m.1,tracks s m⟩

/-- Recover I.14 with no appeal to I.7, A4 or later production.
Once I.5 and the attribute conditions hold, state-by-state
occupation is exactly the cost of the modal conclusion. -/
theorem split (w : W) (a1 : A1 f) (many : Abundant A) (endowed : Endowed f) :
    (∃ g, Sole f g ∧ Necessary f g) ↔
      NoSharing f ∧ Crosses f ∧ Occupied f := by
  constructor
  · rintro ⟨g,sole,always⟩
    have own : NoSharing f := fun x y sx sy _ => (sole.2 x sx).trans (sole.2 y sy).symm
    exact ⟨own,(soleIff own endowed many sole.1.1).mp sole,
      fun v => ⟨g,always v,fun s m => (sole.2 s m.1).symm ▸ always v⟩⟩
  rintro ⟨own,cross,live⟩
  obtain ⟨g,sub,_⟩ := bearerAt a1 live w
  have sole := (soleIff own endowed many sub).mpr cross
  refine ⟨g,sole,fun v => ?_⟩
  obtain ⟨s,ss,here⟩ := bearerAt a1 live v
  exact sole.2 s ss ▸ here

/-- The forward route from I.4–5. Only the one-way A4 needed
to assemble the shared Ground is supplied at the last step. -/
theorem assemble (w : W) (a1 : A1 f) (a4 : A4 f) (many : Abundant A)
    (endowed : Endowed f) (dist : DiscernibleOn f (Substance f))
    (unity : AttributeUnity f) (fixed : FixedModes f)
    (cross : Crosses f) (live : Occupied f) : Ground f :=
  (groundCost f).mpr ⟨⟨w⟩,a1,a4,(split w a1 many endowed).mpr
    ⟨fun _ _ => p5 f dist unity fixed,cross,live⟩⟩

/-- The cuts test strictly less than pairwise possession before
unity. The existing hub model has production and no monism. -/
theorem overlap :
    Crosses ProductionCost.overlap ∧ ¬ Pairwise ProductionCost.overlap ∧
    ¬ NoSharing ProductionCost.overlap := by
  obtain ⟨_,_,_,hub,_,_,bad,plural⟩ := ProductionCost.hubInsufficient
  refine ⟨?_,bad,plural⟩
  rintro P ⟨a,ha⟩ ⟨b,hb⟩
  by_cases p : P 0
  · obtain ⟨s,ss,u,v⟩ := hub b
    exact ⟨s,ss,⟨0,p,u⟩,b,hb,v⟩
  obtain ⟨s,ss,u,v⟩ := hub a
  exact ⟨s,ss,⟨a,ha,v⟩,0,p,u⟩

theorem disconnected : NoSharing islands ∧ Occupied islands ∧ ¬ Crosses islands := by
  refine ⟨?_,fun _ => ⟨0,trivial,fun _ _ => trivial⟩,?_⟩
  · rintro _ _ _ _ ⟨_,a,b⟩
    exact a.trans b.symm
  · intro cross
    obtain ⟨_,_,⟨_,ha,ua⟩,_,hb,ub⟩ := cross (· = 0) ⟨0,rfl⟩ ⟨1,by decide⟩
    exact hb (ub.symm.trans (ua.trans ha))

theorem vacantState : NoSharing changing ∧ Crosses changing ∧ ¬ Occupied changing := by
  obtain ⟨_,_,_,_,_,_,joint,_⟩ := ProductionCost.missingNecessity
  refine ⟨fun _ _ _ _ _ => rfl,crosses joint,fun live => ?_⟩
  obtain ⟨_,here,_⟩ := live false
  exact Bool.false_ne_true here

theorem duplicates : Discernible Twins.frame ∧ Crosses Twins.frame ∧
    Occupied Twins.frame ∧ ¬ NoSharing Twins.frame := by
  obtain ⟨_,apart,_,_,_,joint,_⟩ := Twins.duplicate
  refine ⟨apart,crosses joint,fun _ => ⟨(true,true),trivial,fun _ _ => trivial⟩,?_⟩
  intro own
  exact (by decide : (true,true) ≠ (false,true))
    (own _ _ (Twins.sub true) (Twins.sub false) ⟨0,.inl rfl,.inl rfl⟩)

/-- A restricted retrospective route to I.4. Each substance needs
only one realized expression with efficacy for that substance.
No rule for modes and no universal bearer are presupposed. -/
theorem discern (a4 : A4 f) {express : X → A → Prop}
    (seed : ∀ s, Substance f s → ∃ a, express s a ∧ ∃ t, Substance f t ∧ f.has t a)
    (law : ∀ s t a, Substance f s → Substance f t → express s a → f.has t a → f.cause t s) :
    DiscernibleOn f (Substance f) ∧ FixedModes f := by
  have privateMark (s) (ss : Substance f s) : ∃ a, f.has s a ∧
      ∀ t, Substance f t → f.has t a → t = s := by
    obtain ⟨a,expr,t,st,has⟩ := seed s ss
    have only (u) (su : Substance f u) (hit : f.has u a) : u = s :=
      ss.2 _ (a4 _ _ (law _ _ _ ss su expr hit))
    exact ⟨a,only t st has ▸ has,only⟩
  constructor
  · intro s t ss st ne
    obtain ⟨a,has,only⟩ := privateMark s ss
    exact ⟨.feature a,has,fun hit => ne (only _ st hit).symm⟩
  · intro s t ss st same
    obtain ⟨a,has,only⟩ := privateMark s ss
    rw [only t st ((same a).mp has)]
    exact fun _ => Iff.rfl

/-- After numerical uniqueness, one existing thing and A4, the
substance fragment of the sufficient reason premise is equivalent
to occupancy. This does not derive occupation from one state. -/
theorem reasonsIff (a1 : A1 f) (a4 : A4 f) (real : ExistingThing f)
    {g : X} (sole : Sole f g) :
    Nonempty (SubstanceReasons f) ↔ Occupied f := by
  rw [substanceReasonCost f a4]
  constructor
  · intro law w
    obtain ⟨s,sub,here⟩ := hasBearer f a1 real
    have always := law s sub here w
    exact ⟨s,always,fun t m => ((sole.2 s sub).trans (sole.2 t m.1).symm) ▸ always⟩
  · intro live s sub _ w
    obtain ⟨t,st,here⟩ := bearerAt a1 live w
    exact ((sole.2 t st).trans (sole.2 s sub).symm) ▸ here

end Ethica.Proofs.I.AttributeCuts
