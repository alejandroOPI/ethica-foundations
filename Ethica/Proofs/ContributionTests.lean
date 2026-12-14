import Ethica.Proofs.ContributionCost
import Ethica.Proofs.PositiveDeterminationTests

namespace Ethica.Proofs.I.ContributionTests
open Witness EssenceProductionTests EssenceProduction Contribution

theorem localRules : Local spread (equations true) := by
  intro a x mode u v _ _ agree
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  constructor
  · rintro ⟨req,⟨y,link,rfl⟩,yes⟩
    refine ⟨_,⟨y,link,rfl⟩,?_⟩
    rintro _ rfl
    exact (agree _ (compatible true _ x (.inr ⟨pos,a,link⟩))).mp (yes _ rfl)
  · rintro ⟨req,⟨y,link,rfl⟩,yes⟩
    refine ⟨_,⟨y,link,rfl⟩,?_⟩
    rintro _ rfl
    exact (agree _ (compatible true _ x (.inr ⟨pos,a,link⟩))).mpr (yes _ rfl)

theorem six : ¬ ForcedCoverage spread (without (equations true) 6) := by
  intro cover
  obtain ⟨a,yes⟩ := (coverageIff ground).mp cover 3
  cases yes with
  | source s _ => exact (by decide : (3 : Nat) ≠ 0) (only s)
  | apply _ rule _ =>
    obtain ⟨⟨y,edge,rfl⟩,ne⟩ := rule
    simp [input] at edge
    exact ne edge.symm

theorem nine :
    frame.cause 9 6 ∧ ¬ Loss spread (equations true) 9 := by
  refine ⟨.inr ⟨by decide,.inr (.inr ⟨rfl,rfl⟩)⟩,?_⟩
  rintro ⟨y,a,yes,gone⟩
  apply gone
  clear gone
  induction yes with
  | source s hit => exact .source s hit
  | @apply z a req mode rule inputs ih =>
    by_cases used : req 9
    · obtain ⟨b,edge,rfl⟩ := rule
      change 9 = b at used
      subst b
      have eq : z = 6 := by unfold input at edge; omega
      subst z
      have spec := contained (reduced true) (inputs 9 rfl)
      have zero : a = 0 := by simpa [sparse] using spec
      subst a
      refine .apply mode (req := (· = 0)) ⟨⟨0,by simp [input],rfl⟩,by decide⟩ ?_
      rintro _ rfl
      exact .source sub (.inl rfl)
    · exact .apply mode ⟨rule,used⟩ ih

theorem essentialSix : ∃ y a, ContributionAt spread (equations true) 6 y a :=
  ofLoss (breaksCoverage ground allCovered six)

theorem alternate : ContributionAt spread (equations true) 9 6 0 := by
  refine ⟨fun s => (by decide : (6 : Nat) ≠ 0) (only s),(· = 9),?_,
    ⟨_,⟨9,.inl ⟨rfl,rfl⟩,rfl⟩,fun _ h => h⟩,?_⟩
  · rintro _ rfl
    refine ⟨by decide,.apply (fun s => (by decide : (9 : Nat) ≠ 0) (only s))
      (req := (· = 0)) ⟨⟨0,by simp [input],rfl⟩,by decide⟩ ?_⟩
    rintro _ rfl
    exact .source sub (.inl rfl)
  · rintro ⟨_,⟨b,_,rfl⟩,given⟩
    exact (given b rfl).2 (given b rfl).1

theorem spare : Retains spread (equations true) (· ≠ 1) := by
  rintro a y mode req ⟨b,edge,rfl⟩ prior
  refine ⟨_,⟨b,edge,rfl⟩,?_⟩
  rintro z eq
  change z = b at eq
  unfold input at edge
  exact ⟨eq,by omega⟩

/-- In the original frame 1 has an effect. Deleting its outgoing
arrows leaves the same rule system, still local and fully productive. -/
theorem idle :
    frame.cause 1 2 ∧ ¬ Irredundant spread (equations true) ∧
    Ground (trim frame (· ≠ 1)) ∧ FiniteGrowth spread.express ∧
    (∃ d : Account (retained spread (· ≠ 1)) (Nat → Prop),
      d.rules = equations true ∧ Local (retained spread (· ≠ 1)) d.rules) ∧
    (trim frame (· ≠ 1)).holds true 1 ∧ ¬ ∃ y, (trim frame (· ≠ 1)).cause 1 y := by
  have mode : ¬ Substance frame 1 := fun s => Nat.one_ne_zero (only s)
  refine ⟨.inr ⟨by decide,.inr (.inl rfl)⟩,fun minimal =>
    minimal _ spare true 1 (.inr rfl) mode rfl,trimGround ground _,growth,
    ⟨account PositiveDeterminationTests.account _,rfl,stillLocal localRules spare⟩,.inr rfl,?_⟩
  rintro ⟨_,_,s|ne⟩
  · exact mode s
  · exact ne rfl

namespace Paired

/-- Every attribute has its own pair of modes. The source can
produce either directly. Each partner can also produce the other. -/
def pair (x a : Nat) := x = 2*a+1 ∨ x = 2*a+2

def system : Production frame where
  express x a := x = 0 ∨ pair x a
  articulate x _ _ _ := ⟨(x-1)/2,by unfold pair; omega⟩
  efficacy _ _ _ s _ _ := .inl (only s)

theorem many : FiniteGrowth system.express := by
  apply growthOfDistinctive
  intro a
  refine ⟨2*a+1,.inr (.inl rfl),fun b hit => ?_⟩
  change 2*a+1 = 0 ∨ pair (2*a+1) b at hit
  unfold pair at hit
  omega

def rules : Rules Nat Nat := fun a y req =>
  pair y a ∧ ∃ z, (z = 0 ∨ (pair z a ∧ z ≠ y)) ∧ req = (· = z)

theorem direct {x a cut} (survives : cut ≠ 0) (hit : system.express x a) :
    Generated system (without rules cut) x a := by
  rcases hit with eq|member
  · subst x
    exact .source sub (.inl rfl)
  refine .apply (fun s => ?_) (req := (· = 0))
    ⟨⟨member,0,.inl rfl,rfl⟩,survives⟩ ?_
  · have := only s
    unfold pair at member
    omega
  rintro _ rfl
  exact .source sub (.inl rfl)

def book : Account system (Nat → Prop) where
  constitution := profiles frame
  unique _ _ eq := eq
  makes y x := y = 0 ∨ x ≠ 0
  transfer y x _ edge := ground.cognition _ _ edge
  compose y z x left right := by
    rcases right with rfl|ne
    · exact .inl (left.resolve_right (fun no => no rfl))
    exact .inr ne
  rules := rules
  actual := by
    refine ⟨fun _ _ _ => Iff.rfl,?_⟩
    intro x mode a
    constructor
    · intro hit
      refine ⟨(· = 0),⟨hit.resolve_left (fun eq => mode (eq.symm ▸ sub)),0,.inl rfl,rfl⟩,?_⟩
      rintro _ rfl
      exact .inl rfl
    rintro ⟨_,⟨member,_⟩,_⟩
    exact .inr member
  productive := by
    rintro a x _ mode ⟨_,z,_,rfl⟩ _
    exact ⟨z,rfl,.inr (fun eq => mode (eq.symm ▸ sub))⟩
  coverage := by
    apply (coverageIff ground).mpr
    intro x
    exact ⟨(x-1)/2,restore (direct Nat.one_ne_zero (by change x = 0 ∨ pair x _; unfold pair; omega))⟩

theorem locality : Local system rules := by
  intro a y mode u v _ _ agree
  have swap (s t : Nat → Prop) (same : ∀ z, frame.cause z y → (s z ↔ t z)) :
      step rules a y s → step rules a y t := by
    rintro ⟨_,⟨member,z,edge,rfl⟩,given⟩
    refine ⟨_,⟨member,z,edge,rfl⟩,?_⟩
    intro i eq
    change i = z at eq
    subst i
    apply (same z _).mp (given z rfl)
    rcases edge with zero|⟨partner,ne⟩
    · exact .inl zero
    unfold pair at member partner
    exact .inr ⟨by omega,by omega⟩
  exact ⟨swap u v agree,swap v u (fun z h => (agree z h).symm)⟩

theorem needed : Irredundant system rules := by
  apply routesIff.mpr
  intro _ x _ mode
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
  let a := (x-1)/2
  have member : pair x a := by unfold pair a; omega
  obtain ⟨y,partner,ne⟩ : ∃ y, pair y a ∧ x ≠ y := by
    rcases member with h|h
    · exact ⟨_,.inr rfl,by omega⟩
    exact ⟨_,.inl rfl,by omega⟩
  have other : y ≠ 0 := by unfold pair at partner; omega
  refine ⟨y,a,fun s => other (only s),(· = x),?_,
    ⟨_,⟨partner,x,.inr ⟨member,ne⟩,rfl⟩,fun _ h => h⟩,?_⟩
  · rintro _ rfl
    exact ⟨ne,direct other (.inr member)⟩
  rintro ⟨_,⟨_,b,_,rfl⟩,given⟩
  exact (given b rfl).2 (given b rfl).1

theorem live : FiniteGrowth system.express ∧
    (∀ x, x ≠ 0 → ¬ Loss system rules x) ∧
    ∀ x, x ≠ 0 → ∃ y a, x ≠ y ∧ frame.cause x y ∧ ContributionAt system rules x y a := by
  obtain ⟨_,_,_,all⟩ := p36 ground system book locality needed
  refine ⟨many,?_,?_⟩
  · rintro x ne ⟨y,a,der,gone⟩
    exact gone (direct ne (contained book.actual der))
  intro x ne
  obtain ⟨y,a,edge,_,_,_,_,_,_,hit⟩ := all true x (.inr rfl)
  obtain ⟨different,route⟩ := hit fun s => ne (only s)
  exact ⟨y,a,different,edge,route⟩

theorem disconnected :
    Irredundant (retained system (· = 0)) rules ∧
    ¬ Local (retained system (· = 0)) rules := by
  have minimal := stillNeeded needed (· = 0)
  refine ⟨minimal,fun loc => ?_⟩
  obtain ⟨_,_,_,all⟩ := p36 (trimGround ground _) _ (account book _) loc minimal
  obtain ⟨_,_,⟨_,edge⟩,_⟩ := all true 1 (.inr rfl)
  exact Nat.one_ne_zero (edge.elim only id)

end Paired
end Ethica.Proofs.I.ContributionTests
