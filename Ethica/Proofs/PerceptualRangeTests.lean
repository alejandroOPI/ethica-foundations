import Ethica.Proofs.PerceptualRange
import Ethica.Proofs.ConstituentBodyTests
import Ethica.Proofs.Outlook

namespace Ethica.Proofs.II.PerceptualRangeTests
open I Acting Determination EssenceProduction Contribution ConstitutiveActs ConstituentBody
  OtherObjects III.EssentialInputs AnswerOrder InTheObject PerceptualRange
open I.ContributionTests.Paired (pair rules)
open ConstituentBodyTests (partner paired)

abbrev State := Option Bool
def frame : Frame Nat Nat State := { Witness.frame with
  cause := fun z x => z = 0 ∨ x ≠ 0
  holds := fun w x => w ≠ none ∨ (x ≠ 17 ∧ x ≠ 3) }

theorem ground : Ground frame where
  classification := Witness.ground.classification
  cognition _ _ h := h
  existing := ⟨some false,17,.inl (by decide),fun _ _ => .inl (by decide)⟩
  reasons := ⟨(sourceAccount frame 0 frame.holds (fun _ => .inl rfl)
    (fun _ _ => ⟨Or.inr,fun h => h.elim (by rintro rfl; exact .inr (by simp)) id⟩)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

def system : Production frame where
  express := ContributionTests.Paired.system.express
  articulate := ContributionTests.Paired.system.articulate
  efficacy _ _ _ s _ _ := .inl (Witness.only s)

def book : Account system (Nat → Prop) where
  constitution := profiles frame
  unique _ _ eq := eq
  makes := ContributionTests.Paired.book.makes
  transfer _ _ _ edge := edge
  compose := ContributionTests.Paired.book.compose
  rules := rules
  actual := ContributionTests.Paired.book.actual
  productive := ContributionTests.Paired.book.productive
  coverage := ContributionTests.Paired.book.coverage

theorem minimal : Irredundant system book.rules := by
  apply routesIff.mpr
  intro _ x _ mode
  obtain ⟨y,a,target,u,prior,yes,no⟩ :=
    routesIff.mp ContributionTests.Paired.needed true x (.inr rfl) mode
  refine ⟨y,a,target,u,?_,yes,no⟩
  intro z given
  obtain ⟨ne,route⟩ := prior _ given
  refine ⟨ne,?_⟩
  clear prior yes no given ne
  induction route with
  | source s hit => exact .source s hit
  | apply mode rule _ ih => exact .apply mode rule ih

/-- Each block of twenty repeats the physical input tests at the
next order of ideas. The extra contacts have two common inputs.
Paired sources still witness all the productive rules of I.36. -/
def link (z y : Nat) := y ≠ 0 ∧ (z = partner y ∨
  ((y%20 = 7 ∨ y%20 = 9 ∨ y%20 = 11 ∨ y%20 = 12) ∧
    (z = y/20*20+3 ∨ z = y/20*20+5)))

def ideas : Ideas frame where
  thought := 11
  extension := 1
  distinct := by decide
  idea x := x+20
  object y := y-20
  faithful := by intro; omega
  aspect x := if x ≥ 20 then 11 else 1
  thinking := by intro; simp

def present (w : State) (x : Nat) :=
  x = 0 ∨ (w ≠ none ∧ ((x%20 = 9 ∨ x%20 = 10) → w = some true) ∧
    ((x%20 = 11 ∨ x%20 = 12) → w = some false))

def q : Scope frame Unit where
  present x v _ := present v x
  direct _ _ := False
  via := link

def history : History frame (State × Unit) Unit where
  initial := (some false,())
  source _ := 0
  divine _ := Witness.divine
  present v y := present v.1 y
  acts v y _ := present v.1 y
  event x _ := x
  precedes _ _ _ := False

def mech : Mechanism frame Unit Unit Prop where
  test _ _ := True
  enabled _ _ := True
  uses z y := link z.1 y.1
  causal _ _ hit := .inr hit.1
  answer _ y _ u := ∀ z, link z y → u z () True
  localAnswer := by
    intro g y k u v agree
    exact propext ⟨fun h z hz => (agree z () hz True).mp (h z hz),
      fun h z hz => (agree z () hz True).mpr (h z hz)⟩

theorem active {z y} (hit : link z y) : sensitive mech (z,()) (y,()) := by
  obtain ⟨g,r⟩ := I.root ground
  refine ⟨g,r,fun _ _ _ => True,fun x _ _ => x ≠ z,?_,?_⟩
  · intro x j ne
    funext d
    exact propext ⟨fun _ eq => ne (Prod.ext eq rfl),fun _ => trivial⟩
  exact fun eq => eq.mp (fun _ _ => trivial) z hit rfl

theorem reads : Reads book mech := by
  intro a y mode u v _ _ same
  have ny : y ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  have direct (left right : Nat → Prop)
      (agree : ∀ z, (Substance frame z ∨ ∃ j k, sensitive mech (z,j) (y,k)) →
        (left z ↔ right z)) : step rules a y left → step rules a y right := by
    rintro ⟨_,⟨hy,z,hz,rfl⟩,hit⟩
    refine ⟨_,⟨hy,z,hz,rfl⟩,?_⟩
    intro i heq
    change i = z at heq
    subst i
    apply (agree z _).mp (hit _ rfl)
    rcases hz with zero|⟨member,ne⟩
    · exact .inl (zero.symm ▸ Witness.sub)
    exact .inr ⟨_,_,active ⟨ny,.inl (paired member hy ne)⟩⟩
  exact ⟨direct _ _ same,direct _ _ (fun z e => (same z e).symm)⟩

theorem shift {x} (ne : x ≠ 0) (z) : link z (x+20) ↔ ∃ y, link y x ∧ z = y+20 := by
  have eq : partner (x+20) = partner x + 20 := by unfold partner; split <;> split <;> omega
  unfold link
  rw [eq]
  constructor
  · intro h
    exact ⟨z-20,by omega,by omega⟩
  rintro ⟨y,hit,rfl⟩
  omega

theorem reflects : IdeaInputs.Reflects ideas mech := by
  intro g r x k u v diff
  have ne : x ≠ 0 := by rintro rfl; simp [mech,link] at diff
  have zero := Witness.only r.1.1.1
  subst g
  have same (s : Table Nat Unit Prop) :
      mech.answer 0 (x+20) k (setSource 0 (fun _ _ => False)
        (push ideas.idea ideas.object s)) = mech.answer 0 x k s := by
    have back (z) : setSource 0 (fun _ _ => False) (push ideas.idea ideas.object s)
        (z+20) = s z := by simp [setSource,push,ideas]
    apply propext
    constructor
    · intro all z hit
      simpa only [back] using all (z+20) ((shift ne _).mpr ⟨_,hit,rfl⟩)
    intro all z hit
    obtain ⟨y,edge,rfl⟩ := (shift ne z).mp hit
    rw [back]
    exact all _ edge
  exact ⟨fun _ _ => False,fun eq => diff ((same u).symm.trans (eq.trans (same v)))⟩

theorem pairedDate {x} (_ne : x ≠ 0) (w) : present w (partner x) ↔ present w x := by
  unfold present partner
  split <;> refine or_congr (by omega) (and_congr_right fun _ =>
    and_congr (imp_congr_left (by omega)) (imp_congr_left (by omega)))

theorem supplied {x z w} (yes : present w x) (hit : link z x) : present w z := by
  rcases hit with ⟨ne,rfl|⟨_,ext⟩⟩
  · exact (pairedDate ne w).mpr yes
  exact .inr ⟨(yes.resolve_left ne).1,by omega,by omega⟩

theorem exercises : Exercises ideas q history mech where
  law := by
    intro w x a
    simp [history,I.Fits,Readout,mech]
    constructor
    · exact fun h _ used => supplied h used
    intro h
    by_cases zero : x = 0
    · exact .inl zero
    exact (pairedDate zero _).mp (h _ ⟨zero,.inl rfl⟩)
  dates := by simp [history,q,Dates]
  positive := fun _ _ _ yes _ _ _ hit => ⟨(),supplied yes hit⟩
  reflects := reflects
  somewhere := by
    intro y _
    by_cases special : y%20 = 11 ∨ y%20 = 12
    · exact ⟨some false,(),.inr ⟨by decide,by omega,fun _ => rfl⟩⟩
    exact ⟨some true,(),.inr ⟨by decide,fun _ => rfl,fun h => (special h).elim⟩⟩

def clock : Clock ideas q (· = 23) where
  dates := {
    dated := fun z => q.present (ideas.object z)
    sound := fun _ _ _ => id
    complete := by intro x w u; rw [ideas.faithful]; exact id
    realized := by
      intro x gap w u
      rw [ideas.faithful]
      have ne : x ≠ 0 := fun eq => gap.1 (eq.symm ▸ Witness.sub)
      simp [ideas,q,present,ne] }
  time _ := ()
  objects := by
    intro x h w
    change x+20 = 23 at h
    rw [show x = 3 by omega]
    simp [q,present,frame]
  entries := by
    intro x h w
    change x+20 = 23 at h
    rw [show x = 3 by omega]
    simp [q,ideas,present]
  sources x s _ := .inl (Witness.only s)

abbrev now : State := some false
abbrev nextState : State := some true

theorem life : Life system clock now 17 where
  live := .inl (by decide)
  away := ⟨none,by simp [frame]⟩
  thinks := by intro v; simp [Clock.occurs,clock,frame,q,present]
  mental := by rintro _ rfl; exact .inr (.inl rfl)
  dep := by rintro _ rfl ne; exact (ne rfl).elim
  small := ⟨now,.inl (by decide),[23],by rintro _ rfl _; exact .head _⟩
  reduce := by
    intro u v hu hv
    refine ⟨u,hu,?_⟩
    rintro _ rfl yes
    exact ⟨yes,by simpa [Clock.occurs,clock,q,present,frame] using hv⟩

abbrev domain (x : Nat) := x = 3 ∨ x = 4

theorem typed : Typed book ideas domain := by
  intro x hx y a route left right
  have ne : y ≠ 0 := fun eq => route.1 (eq.symm ▸ Witness.sub)
  change x = 0 ∨ pair x a at left
  change y = 0 ∨ pair y a at right
  unfold domain at hx
  simp [ideas,pair] at *
  constructor <;> split <;> omega

theorem eligible : ∀ x, Object clock 17 x → domain x := by
  intro x obj
  have h : x+20 = 23 := obj.1
  exact .inl (by omega)

theorem sensation : Sensation clock mech 17 3 := by
  intro w live
  have yes : w ≠ none := by simpa [frame] using live
  exact ⟨7,23,rfl,⟨.inr ⟨yes,by simp [ideas],by simp [ideas]⟩,(),(),active ⟨by decide,.inr
    ⟨.inl rfl,.inl rfl⟩⟩⟩,(),(),active ⟨by decide,.inr ⟨.inl rfl,.inl rfl⟩⟩⟩

theorem kinds : TwoKinds clock 17 mech := by
  intro x _ e _ _ _ _
  simp [Allowed,ideas]
  omega

theorem free : Independent clock domain 3 := by
  rintro x (rfl|rfl) _ ne
  · exact (ne rfl).elim
  exact ⟨none,.inr (by decide),by simp [Clock.occurs,q,present]⟩

def place (x e : Nat) := x = 3 ∧ (e = 7 ∨ e = 9)
abbrev B := Received clock mech place 3
abbrev M := Perceived clock mech now

theorem incoming (w e) : B w e ↔ (e = 7 ∨ e = 9) ∧ present w e := by
  refine ⟨fun h => ⟨h.1.2,h.2.2.1.1⟩,?_⟩
  rintro ⟨eq,yes⟩
  refine ⟨⟨rfl,eq⟩,?_,⟨yes,(),(),active ?_⟩,5,by decide,rfl,yes,(),(),active ?_⟩
  · rcases eq with rfl|rfl <;> rfl
  all_goals unfold link; omega

theorem visible (w y) : M w y ↔
    (y = 24 ∨ y = 27 ∨ y = 29 ∨ y = 31 ∨ y = 32) ∧ present w y := by
  have first := (II.p13 ground book minimal reads exercises life typed eligible
    rfl sensation kinds free).2.1
  constructor
  · rintro ⟨_,z,init,yes,j,k,hit⟩
    have eq : z = 23 := (first _).mp init
    have use : link z y := necessary hit
    unfold link partner at use
    exact ⟨by split at use <;> omega,yes⟩
  rintro ⟨eq,yes⟩
  refine ⟨?_,23,(first _).mpr rfl,yes,(),(),active ?_⟩
  · change y-20+20 = y
    omega
  unfold link partner
  split <;> omega

abbrev early := (· = now)
abbrev late := (· = nextState)
abbrev both (w : State) := w ≠ none

theorem before : III.Capacity (possible B early) 1 ∧ III.Capacity (possible M early) 4 := by
  constructor
  · apply (III.listCapacity _ _).mp
    refine ⟨fun _ => 7,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro y
    simp only [possible,early,exists_eq_left,incoming]
    rcases Classical.em (y = 7 ∨ y = 9) with (rfl|rfl)|no <;> simp [present,now] <;> omega
  apply (III.listCapacity _ _).mp
  let a (j : Fin 4) := if j.val = 0 then 24 else if j.val = 1 then 27 else j.val+29
  refine ⟨a,?_,?_⟩
  · intro j k eq
    unfold a at eq
    apply Fin.ext
    repeat' first | omega | split at eq
  intro y
  simp only [possible,early,exists_eq_left,visible]
  constructor
  · rintro ⟨rfl|rfl|rfl|rfl|rfl,h⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · simp [present,now] at h
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  rintro ⟨j,rfl⟩
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> simp [a,present,now] <;> decide

theorem after : III.Capacity (possible B late) 2 ∧ III.Capacity (possible M late) 3 := by
  constructor
  · apply (III.listCapacity _ _).mp
    refine ⟨fun j => 7+2*j.val,fun _ _ eq => Fin.ext (by dsimp at eq; omega),?_⟩
    intro y
    simp only [possible,late,exists_eq_left,incoming]
    constructor
    · rintro ⟨rfl|rfl,_⟩
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    rintro ⟨j,rfl⟩
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl|rfl <;> simp [present,nextState]
  apply (III.listCapacity _ _).mp
  let a (j : Fin 3) := if j.val = 0 then 24 else 25+2*j.val
  refine ⟨a,?_,?_⟩
  · intro j k eq
    unfold a at eq
    apply Fin.ext
    repeat' first | omega | split at eq
  intro y
  simp only [possible,late,exists_eq_left,visible]
  constructor
  · rintro ⟨rfl|rfl|rfl|rfl|rfl,h⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    all_goals simp [present,nextState] at h
  rintro ⟨j,rfl⟩
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> simp [a,present,nextState]

/-- The external recipient 5 is affected at 11. Both inputs
are exercised on this occasion. The same test fails later. -/
def response (v : State) (x y : Nat) :=
  x = 5 ∧ y = 11 ∧ Happens q mech v () 3 y ∧ Happens q mech v () x y

theorem controlled : Controls B response ∧ response now 5 11 ∧ ¬ response nextState 5 11 := by
  have test (v) : response v 5 11 ↔ v = now := by
    constructor
    · intro hit
      exact ((show present v 11 from hit.2.2.1.1).resolve_left (by decide)).2.2 (.inl rfl)
    rintro rfl
    have yes : present now 11 := by simp [present,now]
    exact ⟨rfl,rfl,⟨yes,(),(),active (by unfold link; omega)⟩,
      yes,(),(),active (by unfold link; omega)⟩
  refine ⟨?_,(test _).mpr rfl,fun h => (by decide : nextState ≠ now) ((test _).mp h)⟩
  intro v w same x y
  have seven := same 7
  have nine := same 9
  have eq : v = w := by
    cases v with
    | none => cases w <;> simp_all [incoming,present]
    | some a =>
      cases w with
      | none => simp [incoming,present] at seven
      | some b => cases a <;> cases b <;> simp_all [incoming,present]
  rw [eq]

/-- Replacing the first opportunity loses two other ideas. Adding
the second to the first retains them and adds the new idea of 9. -/
theorem comparison :
    Tracks ideas B M ∧ III.Fits (possible M late) 2 ∧
    fresh M early late 29 ∧ ¬ III.Fits (possible M late) 4 ∧
    III.Fits (possible M both) 5 ∧ Controls M response ∧ (∀ y, ¬ M none y) := by
  obtain ⟨many,law,novel,add,out,alive⟩ := II.p14 ground book minimal reads exercises life typed
    eligible rfl sensation kinds free place after.1.1
  have gain : fresh B early late 9 := by simp [fresh,possible,early,late,incoming,present,now,nextState]
  have one : III.Fits (fresh B early both) 1 :=
    ⟨fun _ => 9,fun _ => ⟨⟨nextState,by decide,nextStateHit⟩,gain.2⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨law,many,novel _ _ _ gain,fun fit => (by decide : ¬ 4 ≤ 3) (after.2.2 _ fit),
    add _ _ 4 1 (by rintro _ rfl; decide) before.2.1 one,out _ controlled.1,
    fun y seen => (by simp [frame] : ¬ frame.holds none 17) (alive _ y seen)⟩
  where nextStateHit : B nextState 9 := by simp [incoming,present,nextState]

end Ethica.Proofs.II.PerceptualRangeTests
