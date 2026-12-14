import Ethica.Proofs.Reasons

namespace Ethica.Proofs.I.ProductionCost

variable {X A W : Type} {f : Frame X A W}

/-- I.6 constrains the production rule even before any appeal to I.5 or I.14.
The attribute may have no bearer at all. -/
theorem pins (a4 : A4 f) (p : Production f) {s : X} (sub : Substance f s) :
    ∃ a, p.express s a ∧ ∀ t, Substance f t → f.has t a → t = s := by
  obtain ⟨a,hit⟩ := p.articulate s s sub sub.1
  exact ⟨a,hit,fun t st has => Classical.byContradiction fun ne =>
    p6 f a4 sub ne (p.efficacy t s a st has hit)⟩

def Realized (f : Frame X A W) := ∀ a, ∃ s, Substance f s ∧ f.has s a

theorem privateAttribute (a4 : A4 f) (p : Production f) (real : Realized f)
    {s : X} (sub : Substance f s) :
    f.cause s s ∧ ∃ a, f.has s a ∧ ∀ t, Substance f t → f.has t a → t = s := by
  obtain ⟨a,hit,pin⟩ := pins a4 p sub
  obtain ⟨t,st,has⟩ := real a
  have own : f.has s a := pin t st has ▸ has
  exact ⟨p.efficacy s s a sub own hit,a,own,pin⟩

/-- A retrospective test of the hypotheses of I.5. Production is a later premise. -/
theorem sharingIff (a4 : A4 f) (p : Production f) (real : Realized f) :
    NoSharing f ↔ AttributeUnity f := by
  constructor
  · intro unique x y sx sy share
    rw [unique x y sx sy share]
    exact fun _ => Iff.rfl
  · intro unity x y sx sy share
    obtain ⟨_,a,has,pin⟩ := privateAttribute a4 p real sy
    exact pin x sx ((unity x y sx sy share a).mpr has)

/-- Only the expressions of substances are needed for numerical uniqueness.
No infinity or existential premise is required for this implication. -/
theorem identify (a4 : A4 f) (p : Production f) (joint : Pairwise f)
    {x y : X} (sx : Substance f x) (sy : Substance f y) : x = y := by
  obtain ⟨a,_,left⟩ := pins a4 p sx
  obtain ⟨b,_,right⟩ := pins a4 p sy
  obtain ⟨t,st,ha,hb⟩ := joint a b
  exact (left t st ha).symm.trans (right t st hb)

theorem sole (a4 : A4 f) (p : Production f) (many : Abundant A) (joint : Pairwise f) :
    ∃ g, Sole f g := by
  obtain ⟨series,inj⟩ := many
  obtain ⟨g,sg,_⟩ := joint (series 0) (series 0)
  have only (s) (sub : Substance f s) : s = g := identify a4 p joint sub sg
  have all (a) : f.has g a := by
    obtain ⟨t,st,h,_⟩ := joint a a
    exact only t st ▸ h
  exact ⟨g,⟨sg,all,⟨series,inj,fun _ => all _⟩,fun ⟨x,sx,ne,_⟩ => ne (only x sx)⟩,only⟩

/-- Hold the expression relation fixed in both directions. Unlike p16Cor,
the forward direction cannot start with a sole bearer or Ground. -/
theorem productionIff (a1 : A1 f) (a4 : A4 f) (many : Abundant A)
    {express : X → A → Prop} (art : Articulate f express) :
    Pairwise f ∧ Efficacy f express ↔ ∃ g, Sole f g ∧ ∀ x, f.cause g x := by
  constructor
  · rintro ⟨joint,eff⟩
    obtain ⟨g,god,only⟩ := sole a4 ⟨express,art,eff⟩ many joint
    refine ⟨g,⟨god,only⟩,fun x => ?_⟩
    have inside : f.inside x g := by
      rcases a1 x with sx | ⟨s,sub,_,here,_⟩
      · rw [← only x sx]
        exact sx.1
      · exact only s sub ▸ here
    obtain ⟨a,hit⟩ := art x g god.1 inside
    exact eff g x a god.1 (god.2.1 a) hit
  · rintro ⟨g,⟨god,only⟩,cause⟩
    refine ⟨fun a b => ⟨g,god.1,god.2.1 a,god.2.1 b⟩,?_⟩
    intro s x a sub _ _
    rw [only s sub]
    exact cause x

/-- The full conclusion of I.18, including the presence clause of I.15.
No discernibility, fixed modes, attribute unity or modal reason is assumed. -/
theorem immanenceIff (a1 : A1 f) (a4 : A4 f) (many : Abundant A)
    {express : X → A → Prop} (art : Articulate f express) :
    (Pairwise f ∧ Efficacy f express ∧
      ∀ w, (∃ x, f.holds w x) → ∃ s, Substance f s ∧ f.holds w s) ↔
      ∃ g, Root f g ∧ ∀ x, f.cause g x ∧ f.inside x g := by
  constructor
  · rintro ⟨joint,eff,occupied⟩
    obtain ⟨g,one,cause⟩ := (productionIff a1 a4 many art).mp ⟨joint,eff⟩
    obtain ⟨s,r⟩ := (inherenceCost f a1).mpr ⟨⟨g,one⟩,occupied⟩
    have eq := one.2 s r.1.1.1
    subst s
    exact ⟨g,r,fun x => ⟨cause x,(r.2 x).1⟩⟩
  · rintro ⟨g,r,all⟩
    obtain ⟨joint,eff⟩ := (productionIff a1 a4 many art).mpr ⟨g,r.1,fun x => (all x).1⟩
    exact ⟨joint,eff,((inherenceCost f a1).mp ⟨g,r⟩).2⟩

/-- A separate, weaker use of production. Every mode gets an external cause
even if different modes use different bearers. Preserve all intrinsic
judgments about substances. -/
theorem extendReasons (a1 : A1 f) (p : Production f) (real : Realized f)
    (r : SubstanceReasons f) : ∃ q : Reasons f, ∀ s, Substance f s → (q.inner s ↔ r.inner s) := by
  refine ⟨⟨fun x => Substance f x ∧ r.inner x,?_,fun x miss h => r.absence x h.1 miss h.2⟩,
    fun _ sub => ⟨And.right,fun h => ⟨sub,h⟩⟩⟩
  intro w x here
  by_cases sx : Substance f x
  · exact (r.explain x sx w here).imp_left fun m => ⟨sx,m⟩
  obtain ⟨s,sub,_,inside,_⟩ := (a1 x).resolve_left sx
  obtain ⟨a,hit⟩ := p.articulate x s sub inside
  obtain ⟨t,st,has⟩ := real a
  exact .inr ⟨t,p.efficacy t x a st has hit,fun eq => sx (eq ▸ st)⟩

theorem necessityIff (a1 : A1 f) (a4 : A4 f) (many : Abundant A) (joint : Pairwise f)
    (p : Production f) (real : ExistingThing f) :
    Nonempty (SubstanceReasons f) ↔ ∃ g, Sole f g ∧ Necessary f g ∧ ∀ x, f.cause g x := by
  constructor
  · rintro ⟨r⟩
    obtain ⟨g,one,cause⟩ := (productionIff a1 a4 many p.articulate).mp ⟨joint,p.efficacy⟩
    obtain ⟨s,sub,actual⟩ := hasBearer f a1 real
    exact ⟨g,one,one.2 s sub ▸ (p7 f a4 r sub actual).2,cause⟩
  · rintro ⟨g,one,nec,_⟩
    apply (substanceReasonCost f a4).mpr
    intro s sub _
    rw [one.2 s sub]
    exact nec

theorem twinsExcluded : ¬ Nonempty (Production Twins.frame) := by
  obtain ⟨laws,_,_,_,many,joint,_,_,plural⟩ := Twins.duplicate
  rintro ⟨p⟩
  obtain ⟨g,_,only⟩ := sole laws.2.1 p many joint
  exact plural ⟨g,only⟩

theorem missingNecessity :
    let f := Models.changing
    A1 f ∧ A4 f ∧ Determined f ∧ ExistingThing f ∧ Root f () ∧ Abundant Nat ∧
      Pairwise f ∧ Nonempty (Production f) ∧ ¬ Nonempty (SubstanceReasons f) := by
  intro f
  obtain ⟨a1,a4,eq,real,root,no⟩ := ReasonTests.emptyState
  have joint : Pairwise f := fun _ _ => ⟨(),root.1.1.1,trivial,trivial⟩
  let p : Production f := ⟨fun _ _ => True,fun _ _ _ _ => ⟨0,trivial⟩,fun _ _ _ _ _ _ => rfl⟩
  refine ⟨a1,a4,eq,real,root,Models.many,joint,⟨p⟩,fun r => ?_⟩
  obtain ⟨g,one,nec,_⟩ := (necessityIff a1 a4 Models.many joint p real).mp r
  exact no ⟨g,one,nec⟩

/-- Both substances bear 0. Only a private attribute expresses each one. -/
def overlap := Models.bare (fun (x : Bool) a => a = 0 ∨ decide (a = 1) = x) (fun _ _ => True)

theorem hubInsufficient :
    Models.Laws overlap ∧ FixedModes overlap ∧ Abundant Nat ∧ Hub overlap 0 ∧
      Realized overlap ∧ Nonempty (Production overlap) ∧ ¬ Pairwise overlap ∧ ¬ NoSharing overlap := by
  have laws : Models.Laws overlap := Models.laws _ _ (fun _ => ⟨true,trivial⟩)
    (fun _ => ⟨0,.inl rfl⟩)
  have hub : Hub overlap 0 := fun a => ⟨decide (a = 1),Models.sub _ _ _,.inl rfl,.inr rfl⟩
  let p : Production overlap := {
    express := fun x a => a ≠ 0 ∧ decide (a = 1) = x
    articulate := by
      intro x _ _ _
      cases x
      · exact ⟨2,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    efficacy := by
      intro y x a _ has hit
      change a = 0 ∨ decide (a = 1) = y at has
      exact (has.resolve_left hit.1).symm.trans hit.2 }
  have shared : ¬ NoSharing overlap := fun unique => Bool.false_ne_true
    (unique false true (Models.sub _ _ _) (Models.sub _ _ _) ⟨0,.inl rfl,.inl rfl⟩)
  refine ⟨laws,Models.fixed _ _,Models.many,hub,?_,⟨p⟩,?_,shared⟩
  · intro a
    obtain ⟨s,sub,_,has⟩ := hub a
    exact ⟨s,sub,has⟩
  · exact fun joint => shared fun _ _ sx sy _ => identify laws.2.1 p joint sx sy

end Ethica.Proofs.I.ProductionCost
