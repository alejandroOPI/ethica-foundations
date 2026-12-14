import Ethica.Proofs.ConstituentBody
import Ethica.Proofs.ContributionTests

namespace Ethica.Proofs.II.ConstituentBodyTests
open I Acting Determination EssenceProduction Contribution ConstitutiveActs ConstituentBody
  OtherObjects III.EssentialInputs AnswerOrder InTheObject
open I.ContributionTests.Paired (pair rules)

/-- Use the paired rules of I.36. Partners 3 and 4 express
extension, partners 1 and 2 express thought. The person is 9.
In the separated case 4 exists in the state without 3. In the
tied case both are absent there. -/
def model (split : Bool) : Frame Nat Nat Bool := { Witness.frame with
  holds := fun w x => w = true ∨ (x ≠ 9 ∧ x ≠ 3 ∧ (x ≠ 4 ∨ split = true)) }

variable {b : Bool}

theorem foundation (b) : Ground (model b) where
  classification := Witness.ground.classification
  cognition := Witness.ground.cognition
  existing := ⟨true,9,.inl rfl,fun _ _ => .inl rfl⟩
  reasons := ⟨(sourceAccount (model b) 0 (model b).holds (fun _ => .inl rfl)
    (fun _ _ => ⟨Or.inr,fun h => h.elim (by rintro rfl; exact .inr (by simp)) id⟩)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

def system (b) : Production (model b) where
  express := ContributionTests.Paired.system.express
  articulate := ContributionTests.Paired.system.articulate
  efficacy := ContributionTests.Paired.system.efficacy

def account (b) : Account (system b) (Nat → Prop) where
  constitution := profiles (model b)
  unique _ _ eq := eq
  makes := ContributionTests.Paired.book.makes
  transfer y x _ edge := (foundation b).cognition y x edge
  compose := ContributionTests.Paired.book.compose
  rules := rules
  actual := ContributionTests.Paired.book.actual
  productive := ContributionTests.Paired.book.productive
  coverage := ContributionTests.Paired.book.coverage

def partner (x : Nat) := if x % 2 = 1 then x+1 else x-1

theorem paired {x y a} (hx : pair x a) (hy : pair y a) (ne : x ≠ y) :
    x = partner y := by unfold pair at *; unfold partner; split <;> omega

theorem edge (e) (pos : e ≠ 0) : (model b).cause (partner e) e :=
  .inr ⟨pos,by unfold partner; split <;> omega⟩

theorem irredundant (b) : Irredundant (system b) (account b).rules := by
  apply routesIff.mpr
  intro _ x _ mode
  have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  let a := (x-1)/2
  have hx : pair x a := by unfold pair a; omega
  have hy : pair (partner x) a := by unfold pair partner a; split <;> omega
  have ny : partner x ≠ 0 := by unfold pair at hy; omega
  have ne : x ≠ partner x := by unfold partner; split <;> omega
  refine ⟨partner x,a,fun s => ny (Witness.only s),(· = x),?_,
    ⟨_,⟨hy,x,.inr ⟨hx,ne⟩,rfl⟩,fun _ h => h⟩,?_⟩
  · rintro _ rfl
    refine ⟨ne,.apply mode (req := (· = 0)) ⟨⟨hx,0,.inl rfl,rfl⟩,ny⟩ ?_⟩
    intro i heq
    change i = 0 at heq
    subst i
    exact .source Witness.sub (.inl rfl)
  rintro ⟨_,⟨_,z,_,rfl⟩,hit⟩
  exact (hit z rfl).2 (hit z rfl).1

def name (x : Nat) := if x = 3 then 1 else if x = 4 then 2 else x+10

def ideas (b) : Ideas (model b) where
  thought := 0
  extension := 1
  distinct := by decide
  idea := name
  object y := if y = 1 then 3 else if y = 2 then 4 else y-10
  faithful := by intro x; unfold name; repeat' first | omega | split
  aspect x := if x ≥ 10 then 0 else (x-1)/2
  thinking := by intro x; unfold name; repeat' first | omega | split

def q (b) : Scope (model b) Unit where
  present x v _ := x = 0 ∨ v = true
  direct _ _ := False
  via z y := y ≠ 0 ∧ z = partner y

def history (b) : History (model b) (Bool × Unit) Unit where
  initial := (true,())
  source _ := 0
  divine _ := Witness.divine
  present v y := (q b).present y v.1 v.2
  acts v y _ := (q b).present y v.1 v.2
  event x _ := x
  precedes _ _ _ := False

def mech (b) : Mechanism (model b) Unit Unit Prop where
  test _ _ := True
  enabled _ _ := True
  uses z y := y.1 ≠ 0 ∧ z.1 = partner y.1
  causal := by
    rintro z y ⟨ne,eq⟩
    rw [eq]
    exact edge _ ne
  answer _ y _ u := y = 0 ∨ u (partner y) () True
  localAnswer := by
    intro g y k u v agree
    by_cases zero : y = 0
    · simp [zero]
    exact propext (or_congr Iff.rfl (agree _ _ ⟨zero,rfl⟩ True))

theorem active {y : Nat} (hy : y ≠ 0) :
    sensitive (mech b) (partner y,()) (y,()) := by
  obtain ⟨g,r⟩ := I.root (foundation b)
  refine ⟨g,r,fun z _ _ => z = partner y,fun _ _ _ => False,?_,?_⟩
  · intro z j ne
    funext d
    exact propext ⟨fun eq => ne (Prod.ext eq rfl),False.elim⟩
  intro eq
  exact (eq.mp (.inr rfl)).elim hy id

theorem reads (b) : Reads (account b) (mech b) := by
  intro a y mode u v _ _ same
  have ny : y ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  have direct (left right : Nat → Prop)
      (agree : ∀ z, (Substance (model b) z ∨ ∃ j k, sensitive (mech b) (z,j) (y,k)) →
        (left z ↔ right z)) : step rules a y left → step rules a y right := by
    rintro ⟨_,⟨hy,z,hz,rfl⟩,hit⟩
    refine ⟨_,⟨hy,z,hz,rfl⟩,?_⟩
    intro i heq
    change i = z at heq
    subst i
    apply (agree z _).mp (hit _ rfl)
    rcases hz with zero|⟨member,ne⟩
    · exact .inl (zero.symm ▸ Witness.sub)
    rw [paired member hy ne]
    exact .inr ⟨_,_,active ny⟩
  exact ⟨direct _ _ same,direct _ _ (fun z e => (same z e).symm)⟩

theorem positive {x : Nat} (ne : x ≠ 0) : partner x ≠ 0 := by
  unfold partner; split <;> omega

theorem pairedNames {x : Nat} (ne : x ≠ 0) : partner (name x) = name (partner x) := by
  unfold name partner
  repeat' first | omega | split

theorem reflects (b) : IdeaInputs.Reflects (ideas b) (mech b) := by
  intro g r x k u v diff
  have ne : x ≠ 0 := by rintro rfl; simp [mech] at diff
  have zero := Witness.only r.1.1.1
  subst g
  have pos (z) : name z ≠ 0 := by unfold name; repeat' first | omega | split
  have same (t : Table Nat Unit Prop) :
      (mech b).answer 0 (name x) k (setSource 0 (fun _ _ => False)
        (push name (ideas b).object t)) = (mech b).answer 0 x k t := by
    have back : (ideas b).object (name (partner x)) = partner x := (ideas b).faithful _
    simp only [mech,pairedNames ne,setSource,push,back,pos,ne,ite_false,ite_true,false_or]
  exact ⟨fun _ _ => False,fun eq => diff ((same u).symm.trans (eq.trans (same v)))⟩

theorem exercises (b) : Exercises (ideas b) (q b) (history b) (mech b) where
  law := by
    intro w x a
    simp [history,q,Fits,Readout,mech]
    by_cases zero : x = 0
    · simp [zero]
    simp [zero,positive zero]
  dates := by simp [history,Dates]
  positive := by
    rintro v y _ hit k z j ⟨ne,rfl⟩
    exact ⟨(),.inr (hit.resolve_left ne)⟩
  reflects := reflects b
  somewhere y _ := ⟨true,(),.inr rfl⟩

def members (b : Bool) (y : Nat) := y = 1 ∨ (y = 2 ∧ b = false)

theorem candidates {x} (act : members b (name x)) : x = 3 ∨ (x = 4 ∧ b = false) := by
  unfold members name at act
  split at act
  · exact .inl ‹_›
  split at act
  · exact .inr ⟨‹_›,(act.resolve_left (by decide)).2⟩
  omega

def clock (b) : Clock (ideas b) (q b) (members b) where
  dates := {
    dated := fun z => (q b).present ((ideas b).object z)
    sound := fun _ _ _ => id
    complete := by intro x w u; rw [(ideas b).faithful]; exact id
    realized := by
      intro x gap v u
      rw [(ideas b).faithful]
      have ne : x ≠ 0 := fun eq => gap.1 (eq.symm ▸ Witness.sub)
      have pos : name x ≠ 0 := by unfold name; repeat' first | omega | split
      simp [q,ideas,pos,ne] }
  time _ := ()
  objects := by
    intro x part v
    rcases candidates part with rfl|⟨rfl,rfl⟩ <;> simp [model,q]
  entries := by
    intro x part v
    change (q b).present ((ideas b).object ((ideas b).idea x)) v () → _
    rw [(ideas b).faithful]
    rcases candidates part with rfl|⟨rfl,rfl⟩ <;> simp [q,ideas,name]
  sources x s _ := .inl (Witness.only s)

theorem life (b) : Life (system b) (clock b) true 9 where
  live := .inl rfl
  away := ⟨false,by simp [model]⟩
  thinks := by
    intro v
    constructor
    · intro live
      exact ⟨1,.inl rfl,.inr (by simpa [model] using live)⟩
    rintro ⟨y,rfl|⟨rfl,_⟩,hit⟩ <;> exact .inl (hit.resolve_left (by decide))
  mental := by
    rintro y (rfl|⟨rfl,_⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  dep := by rintro y (rfl|⟨rfl,_⟩) ne <;> exact (ne rfl).elim
  small := ⟨true,.inl rfl,[1,2],by rintro _ (rfl|⟨rfl,_⟩) _ <;> simp⟩
  reduce := by
    intro u v hu hv
    simp [model] at hu hv
    subst u v
    exact ⟨true,.inl rfl,fun _ _ yes => ⟨yes,yes⟩⟩

abbrev domain (x : Nat) := 3 ≤ x ∧ x ≤ 6

theorem typed (b) : Typed (account b) (ideas b) domain := by
  rintro x ⟨lo,hi⟩ y a route hx hy
  have ny : y ≠ 0 := fun eq => route.1 (eq.symm ▸ Witness.sub)
  change x = 0 ∨ pair x a at hx
  change y = 0 ∨ pair y a at hy
  simp [ideas,pair] at *
  constructor <;> split <;> omega

theorem eligible (b) : ∀ x, Object (clock b) 9 x → domain x := by
  intro x obj
  rcases candidates obj.1 with rfl|⟨rfl,_⟩ <;> decide

theorem sensation (b) : Sensation (clock b) (mech b) 9 3 := by
  intro v live
  exact ⟨4,1,.inl rfl,⟨.inr (by simpa [model] using live),(),(),active (y := 2) (by decide)⟩,
    (),(),active (y := 4) (by decide)⟩

theorem kinds (b) : TwoKinds (clock b) 9 (mech b) := by
  rintro x obj e _ v u ⟨_,j,k,hit⟩
  have use : name x = partner (name e) := (necessary hit).2
  have eq : e = 3 ∨ e = 4 := by
    rcases candidates obj.1 with rfl|⟨rfl,_⟩ <;>
      unfold partner name at use <;> repeat' first | omega | split at use
  rcases eq with rfl | rfl <;> exact .inl rfl

theorem free : Independent (clock true) domain 3 := by
  rintro x ⟨lo,hi⟩ _ ne
  exact ⟨false,.inr ⟨by omega,ne,.inr rfl⟩,by simp [Clock.occurs,q]⟩

theorem separated :
    (∀ x, Object (clock true) 9 x ↔ x = 3) ∧
    (∀ z, Initial (clock true).occurs (members true) true z ↔ z = 1) ∧
    (model true).holds true 3 ∧ ∃ g, Root (model true) g ∧ ModeOf (model true) 3 g ∧
      ModeOf (model true) 1 g ∧ Included (system true) (ideas true) g 3 := by
  obtain ⟨obj,initial,here,_,rest⟩ := II.p13 (foundation true) (account true)
    (irredundant true) (reads true) (exercises true) (life true)
    (typed true) (eligible true) rfl (sensation true) (kinds true) free
  exact ⟨obj,initial,here,rest⟩

theorem tied :
    Life (system false) (clock false) true 9 ∧
    Sensation (clock false) (mech false) 9 3 ∧ TwoKinds (clock false) 9 (mech false) ∧
    (∀ x, Object (clock false) 9 x ↔ x = 3 ∨ x = 4) ∧
    Happens (q false) (mech false) true () 3 4 ∧ Happens (q false) (mech false) true () 4 3 ∧
    ¬ Independent (clock false) domain 3 ∧
    ¬ Distinguish (ideas false) (clock false).occurs 9 (members false) := by
  have three : Object (clock false) 9 3 :=
    ⟨.inl rfl,by intro v; simp [Clock.occurs,q,ideas,name,model]⟩
  have four : Object (clock false) 9 4 :=
    ⟨.inr ⟨rfl,rfl⟩,by intro v; simp [Clock.occurs,q,ideas,name,model]⟩
  refine ⟨life false,sensation false,kinds false,fun x => ⟨fun h =>
    (candidates h.1).imp_right And.left,?_⟩,
    ⟨.inr rfl,(),(),active (y := 4) (by decide)⟩,
    ⟨.inr rfl,(),(),active (y := 3) (by decide)⟩,?_,?_⟩
  · rintro (rfl|rfl)
    · exact three
    exact four
  · intro free
    exact (by decide : (4 : Nat) ≠ 3)
      (excludesOptional (exercises false) (sensation false) (life false).thinks free
        four.1 (by decide) (.inl rfl))
  intro sep
  exact (by decide : (1 : Nat) ≠ 2)
    ((uniqueIff (life false).thinks (life false).dep).mp sep _ _ three four)

/-- Keep the tied frame, dates, actions and bodily sensation.
Restrict the constitutive acts to 1. The identification holds while
the independent existence test still fails at 4. -/
def restricted : Clock (ideas false) (q false) (· = 1) where
  dates := (clock false).dates
  time := (clock false).time
  objects x act := (clock false).objects x (.inl act)
  entries x act := (clock false).entries x (.inl act)
  sources := (clock false).sources

theorem stronger :
    (∀ x, Object restricted 9 x ↔ x = 3) ∧
    Sensation restricted (mech false) 9 3 ∧ TwoKinds restricted 9 (mech false) ∧
    ¬ Independent restricted domain 3 := by
  refine ⟨fun x => ⟨fun h => ?_,?_⟩,?_,?_,?_⟩
  · have act : name x = 1 := h.1
    unfold name at act
    repeat' first | omega | split at act
  · rintro rfl
    exact ⟨rfl,by intro v; simp [Clock.occurs,restricted,clock,q,ideas,name,model]⟩
  · intro v live
    exact ⟨4,1,rfl,⟨.inr (by simpa [model] using live),(),(),active (y := 2) (by decide)⟩,
      (),(),active (y := 4) (by decide)⟩
  · exact fun x obj => kinds false x ⟨.inl obj.1,obj.2⟩
  exact tied.2.2.2.2.2.2.1

end Ethica.Proofs.II.ConstituentBodyTests
