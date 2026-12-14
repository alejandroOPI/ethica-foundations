import Ethica.Proofs.Participation
import Ethica.Proofs.DeterminationTests

namespace Ethica.Proofs.II.ParticipationTests
open I I.Unobserved III.DeterminationTests

/-- Idea 9 concerns event 2 of body 1. Its inputs run through
12, 15, 18 and so on. Output 3 responds to 9. -/
def feeds (y x : Nat) := 9 ≤ x ∧ y = x+3
def links (y x : Nat) := feeds y x ∨ (y = 9 ∧ x = 3)
abbrev frame := network links
abbrev mind := person links

def production : Production frame where
  express := Tests.products.express
  articulate x _ _ _ := ⟨V.channel x,rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (unique sub)

def edges (a b : Nat × Unit) := links a.1 b.1

theorem causal (a b) (use : edges a b) : frame.cause a.1 b.1 :=
  Or.inr ⟨by unfold edges links feeds at use; omega,use⟩

noncomputable def ground := Classical.choose (I.root (laws links))
theorem rooted : Root frame ground := Classical.choose_spec (I.root (laws links))

def noneSeen (_ : Nat × Unit) := False
abbrev rules := propagate edges noneSeen causal
noncomputable abbrev casesOf := histories edges noneSeen rooted
def listed (i : Nat × Unit) := i.1 = 6 ∨ i.1 = 15
def privateOnly (i : Nat × Unit) := i.1 = 6

theorem chain (x : Nat) (large : 9 ≤ x) : escapes edges noneSeen (x,()) := by
  refine ⟨fun n => (x+3*n,()),rfl,fun n => ⟨?_,id⟩⟩
  left
  change 9 ≤ x+3*n ∧ x+3*(n+1) = x+3*n+3
  omega

theorem covered : Covers rules.uses listed 9 := by
  intro c start path
  have one : edges (c 1) (c 0) := path 0
  have two : edges (c 2) (c 1) := path 1
  unfold edges links feeds at one two
  exact ⟨2,Or.inr (by omega)⟩

theorem quiet (x : Nat) (small : x = 6) (w v) :
    record casesOf rules listed w x = record casesOf rules listed v x := by
  have no (k : Unit) : ¬ escapes edges noneSeen (x,k) := by
    rintro ⟨c,start,path⟩
    have step := (path 0).1
    rw [start] at step
    unfold edges links feeds at step
    simp [small] at step
  funext k a
  change (listed (x,k) ∧ ∃ b : Unit → Prop, b = bit edges noneSeen w x ∧ b k = a) =
    (listed (x,k) ∧ ∃ b : Unit → Prop, b = bit edges noneSeen v x ∧ b k = a)
  simp [bit,no]

def claim : Judgment Bool Unit Prop where
  signal _ := ()
  reality w := w = true
  interpret _ := False
  supported _ := ⟨false,rfl,by simp⟩

theorem unclear : ¬ Adequate claim :=
  fun clear => Bool.false_ne_true ((Iff.of_eq (clear false true rfl)).mpr rfl)

def scope : Scope frame Unit where
  present _ w _ := w = true
  direct _ _ := False
  via := links

theorem limited (x : Nat) (positive : 0 < x) : ModeWithGap scope x :=
  ⟨fun sub => Nat.ne_of_gt positive (unique sub),fun all => Bool.false_ne_true (all false ())⟩

theorem closed : ThoughtSources (ideas links) scope := by
  intro y x _ step
  rcases step with step | ⟨rfl,_⟩
  case inr => exact ⟨limited 2 (by decide),rfl⟩
  have eq : y = 3*x+3+3 := step.2
  have form : y = (ideas links).idea (x+1) := by
    change y = 3*(x+1)+3
    omega
  rw [form,(ideas links).faithful]
  exact ⟨limited _ (Nat.succ_pos _),rfl⟩

theorem access : Access mind claim scope casesOf rules listed 2 := by
  refine ⟨?_,⟨fun a => a (),?_⟩,covered,fun _ => by change ¬ (9 = 6 ∨ 9 = 15); decide,limited 2 (by decide),closed,
    fun _ _ edge => edge⟩
  · intro z first w v _
    have eq : z = 6 := (firstIdea _ mind.a3 mind.focus z).mp first
    exact quiet _ (by omega) w v
  · intro w a ha
    change a = bit edges noneSeen w 9 at ha
    subst a
    exact propext ⟨fun yes => ⟨yes,chain 9 (by decide)⟩,And.left⟩

theorem onlyPrivate :
    ¬ Covers rules.uses privateOnly 9 ∧
    ¬ IV.WithOthers claim mind.mind (record casesOf rules privateOnly) ∧
    IV.WithOthers claim mind.mind (record casesOf rules listed) := by
  have op := operation production edges noneSeen causal rooted
  refine ⟨?_,?_,jointAccount (laws links) op mind claim listed access.own access.meaning covered⟩
  · intro cover
    obtain ⟨c,start,path⟩ := chain 9 (by decide)
    obtain ⟨n,hit⟩ := cover c (congrArg Prod.fst start) (fun n => (path n).1)
    have big := (path n).1
    unfold edges links feeds at big
    change (c n).1 = 6 at hit
    omega
  · intro joint
    apply unclear
    intro w v same
    apply joint w v same
    intro z other
    funext k a
    change z ≠ 6 at other
    simp [record,privateOnly,other]

/-- The same input graph with a constant local law. Failing to
cover a chain permits variation but need not force it. -/
theorem redundant :
    ¬ Covers rules.uses privateOnly 9 ∧
    ∃ (u : History frame Bool (Unit → Prop)) (l : Mechanism frame (Unit → Prop) Unit Prop),
      l.uses = rules.uses ∧ Operation production u l ∧
      ∀ w v a b, u.acts w 9 a → u.acts v 9 b → a = b := by
  let every := fun _ : Nat × Unit => True
  refine ⟨onlyPrivate.1,_,propagate edges every causal,rfl,operation production edges every causal rooted,?_⟩
  intro w v a b left right
  have no (k : Unit) : ¬ escapes edges every (9,k) :=
    fun yes => hidden _ _ yes trivial
  change a = bit edges every w 9 at left
  change b = bit edges every v 9 at right
  rw [left,right]
  funext k
  simp [bit,no]

def send (code : Prop → Prop) : III.Response frame Bool Prop Prop where
  input _ w := w = true
  answer u y k := y = 3 ∧ ∃ b, u 9 b ∧ code b = k
  localInputs := by
    intro u v y same
    by_cases hit : y = 3
    · subst y
      rw [same 9 (Or.inr ⟨by decide,Or.inr ⟨rfl,rfl⟩⟩)]
    · simp [hit]

theorem visible (code) : ReadsPower production mind.sees (send code).probe := by
  intro g _ u v left right agree a _
  have present (s : Nat → Prop) :
      (send code).probe s 3 (true,code (true = true)) ↔ s 9 :=
    ⟨fun ⟨_,_,⟨yes,_⟩,_⟩ => yes,fun yes => ⟨rfl,_,⟨yes,rfl⟩,rfl⟩⟩
  have same := (present u).symm.trans ((agree _ _).trans (present v))
  have eq : u = v := by
    funext z
    apply propext
    exact ⟨fun yes => (show z = 9 from left z yes).symm ▸
      same.mp ((show z = 9 from left z yes) ▸ yes),fun yes =>
      (show z = 9 from right z yes).symm ▸ same.mpr ((show z = 9 from right z yes) ▸ yes)⟩
  rw [eq]

theorem hit (code) : (send code).produces 9 3 := by
  refine ⟨(true,code (true = true)),fun same => ?_⟩
  obtain ⟨_,_,⟨bad,_⟩,_⟩ := same.mp ⟨rfl,_,⟨rfl,rfl⟩,rfl⟩
  exact bad

theorem passes : (send id).reveals 9 3 := by
  intro w v same
  have answer : (send id).effect 9 3 w (w = true) := ⟨rfl,_,⟨rfl,rfl⟩,rfl⟩
  rw [same] at answer
  obtain ⟨_,b,⟨_,eq⟩,value⟩ := answer
  exact (eq.trans value).symm

theorem shared :
    ∃ y w v, (send id).suffers claim.signal 9 y ∧ claim.signal w = claim.signal v ∧
      (send id).effect 9 y w ≠ (send id).effect 9 y v ∧
      AnotherIdea mind scope casesOf rules listed 2 w v := by
  have family : PartII.Determines ((send id).family 9) ((send id).input 9) :=
    fun w v same => passes w v (((send id).together 9 w v).mp same 3 (hit id))
  exact (III.throughOthers (laws links) (operation production edges noneSeen causal rooted)
    (send id) access rfl (visible id) rfl family).2 unclear

/-- Here the observed consequence agrees with the downstream
actor's complete act. It repeats the answer at 9 under the same
law that transmits information from 15 through 12. -/
theorem downstream (w : Bool) (a : Unit → Prop) (act : casesOf.acts w 3 a) (k : Prop) :
    (send id).effect 9 3 w k ↔ a () = k := by
  have free : escapes edges noneSeen (3,()) := by
    obtain ⟨c,start,path⟩ := chain 9 (by decide)
    refine ⟨fun n => Nat.casesOn n (3,()) c,rfl,?_⟩
    intro n
    cases n with
    | zero => exact ⟨show edges (c 0) (3,()) from by rw [start]; exact Or.inr ⟨rfl,rfl⟩,id⟩
    | succ n => exact path n
  change a = bit edges noneSeen w 3 at act
  have eq : a () = (w = true) := by rw [act]; exact propext ⟨And.left,fun on => ⟨on,free⟩⟩
  rw [eq]
  exact ⟨fun ⟨_,_,⟨_,same⟩,out⟩ => same.trans out,fun yes => ⟨rfl,_,⟨rfl,rfl⟩,yes⟩⟩

theorem external :
    ¬ (send id).acts claim.signal 9 3 ∧
    ∃ w v, (send id).effect 9 3 w ≠ (send id).effect 9 3 v ∧
      record casesOf rules listed w 15 ≠ record casesOf rules listed v 15 := by
  have loss := (send id).passion claim rfl (hit id) passes unclear
  have result := IV.isolatedResponse (laws links) (operation production edges noneSeen causal rooted)
    (send id) access rfl (fun _ live => Or.inr (live.resolve_left (by decide))) (visible id) rfl loss
  obtain ⟨w,v,_,diff,z,other,_,_,_,changed⟩ := result.2.2.2.2
  refine ⟨result.2.2.1,w,v,diff,?_⟩
  have eq : (ideas links).idea z = 15 := by
    apply Classical.byContradiction
    intro ne
    apply changed
    funext k a
    have notMind : (ideas links).idea z ≠ 6 := by
      intro same
      change 3*z+3 = 6 at same
      change z ≠ 1 at other
      omega
    simp [record,listed,ne,notMind]
  rwa [eq] at changed

theorem lost :
    let r := send (fun _ => True)
    IV.WithOthers claim mind.mind (record casesOf rules listed) ∧ ¬ Adequate claim ∧
      r.produces 9 3 ∧ ¬ ∃ y, r.suffers claim.signal 9 y := by
  refine ⟨onlyPrivate.2.2,unclear,hit _,?_⟩
  rintro ⟨y,_,w,v,_,gap⟩
  apply gap
  funext k
  simp [III.Response.effect,III.Response.alone,send]
  exact fun _ _ => ⟨fun _ => ⟨v = true,Iff.rfl⟩,fun _ => ⟨w = true,Iff.rfl⟩⟩

end Ethica.Proofs.II.ParticipationTests
