import Ethica.Proofs.TemporalRecall
import Ethica.Proofs.Witness

namespace Ethica.Proofs.II.TemporalRecallTests

open TemporalRecall Phase I BodilyDispositions Imagery Coactivation

/-- In the child's calendar 1 names the child, 2 to 4 are solar
cues, and 5 to 8 stand for Peter, Paul, Simeon and James. -/
def sun (p : Phase) := 2 + rank p
abbrev peter := 5
abbrev paul := 6
abbrev simeon := 7
abbrev james := 8

def met (n x : Nat) :=
  ((n = 0 ∨ n = 3 ∨ n = 6) ∧ (x = 2 ∨ x = peter)) ∨
  ((n = 1 ∨ n = 7) ∧ (x = 3 ∨ x = paul)) ∨
  ((n = 2 ∨ n = 8) ∧ (x = 4 ∨ x = simeon)) ∨
  (n = 5 ∧ (x = 4 ∨ x = james))

def archive := imprint met 2

def token (n : Nat) := 10 + n%10

/-- The very same calendar determines whether the visitors are
present and whether the body is undergoing a given affection. -/
def frame : Frame Nat Nat (Option Nat) where
  inside := Witness.frame.inside
  needs := Witness.frame.needs
  cause y x := Witness.frame.needs x y
  common := Witness.frame.common
  holds w x := x = 0 ∨ ∃ n, w = some n ∧
    (x%100 = 1 ∨ x%100 = token n ∨ met n (x%100))
  has := Witness.frame.has
  limitedBy := Witness.frame.limitedBy

def account : CausalAccount frame where
  rule e req := (e ≠ 0 → req 0) ∧ ∀ y, req y → y ≠ e ∧ e ≠ 0
  exerts w y e := frame.holds w y ∧ (y = 0 → frame.holds w e)
  produces _ _ rule _ take := Or.inr (rule.2 _ take).2
  external _ _ rule _ take := (rule.2 _ take).1
  present _ _ _ on := on.1
  covers := by
    intro w e here
    refine ⟨fun x => x = 0 ∧ e ≠ 0,⟨fun ne => ⟨rfl,ne⟩,?_⟩,?_⟩
    · rintro _ ⟨rfl,ne⟩
      exact ⟨Ne.symm ne,ne⟩
    · rintro _ ⟨rfl,_⟩
      exact ⟨Or.inl rfl,fun _ => here⟩
  sufficient e _ rule _ all := by
    by_cases zero : e = 0
    · exact Or.inl zero
    · exact (all 0 (rule.1 zero)).2 rfl

theorem ground : Ground frame where
  classification := Witness.ground.classification
  cognition _ _ edge := edge
  existing := ⟨none,0,Or.inl rfl,fun _ h => Or.inl (Witness.only h.1)⟩
  reasons := ⟨account.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+100
  object x := x-100
  faithful := by intro x; omega
  aspect x := if 100 ≤ x then 0 else 1
  thinking := by intro x; simp [show 100 ≤ x+100 by omega]

theorem body (n) : frame.holds (some n) (ideas.idea 1) :=
  .inr ⟨n,rfl,.inl rfl⟩

theorem fidelity (n x) : frame.holds (some n) (ideas.idea x) → frame.holds (some n) x := by
  simp [frame,ideas]
  exact Or.inr

def child : Observer ideas (Option Nat) where
  act := (· = ideas.idea 1)
  before _ _ := False
  asymmetric _ _ h := h.elim
  thinking := ⟨_,rfl⟩
  now := some 6
  actual := by rintro _ rfl; exact body 6
  fidelity := fidelity 6
  subject := 1
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; simpa only [ideas.faithful] using congrArg ideas.object eq
  absent := ⟨none,by simp [frame]⟩
  object := (· = 1)
  includes := rfl
  view _ w := w

def d : Trials child Nat where
  date := some
  actual := by rintro n _ rfl; exact body n
  fidelity := fidelity
  event n x z := x = 1 ∧ z = token n

theorem active (n) :
    ∃ req, account.rule (token n) req ∧ req 1 ∧ (∀ x, met n x → req x) ∧
      ∀ z, req z → account.exerts (d.date n) z (token n) := by
  refine ⟨fun x => x = 0 ∨ x = 1 ∨ met n x,
    ⟨fun _ => .inl rfl,?_⟩,.inr (.inl rfl),fun _ h => .inr (.inr h),?_⟩
  · intro z acts
    unfold met peter paul simeon james at acts
    unfold token
    omega
  intro z take
  refine ⟨?_,fun _ => .inr ⟨n,rfl,.inr (.inl (Nat.mod_eq_of_lt (by unfold token; omega)))⟩⟩
  rcases take with rfl|rfl|visit
  · exact Or.inl rfl
  · exact Or.inr ⟨n,rfl,.inl rfl⟩
  · have small : z < 100 := by unfold met peter paul simeon james at visit; omega
    exact Or.inr ⟨n,rfl,.inr (.inr (by rwa [Nat.mod_eq_of_lt small]))⟩

theorem laws (n) : Registration (d.during n) account (d.event n) where
  dated := by
    rintro _ _ _ ⟨_,rfl⟩ w
    simp [frame,ideas,token]
  active := by
    rintro _ _ _ ⟨rfl,rfl⟩
    obtain ⟨req,rule,b,_,acts⟩ := active n
    exact ⟨req,rule,b,acts⟩
  stable := by
    intro _ _ _ _ _ use v same
    have eq : d.date n = v := same
    exact eq ▸ use

theorem registered : d.Registered account 1 :=
  ⟨laws,⟨0,token 0,⟨rfl,rfl⟩,p12 _ ground (laws 0) _ rfl _ ⟨rfl,rfl⟩⟩,
    fun bad => (bad rfl).elim⟩

theorem hit {t x} (metThen : met t x) : contact d.event account d.date t 1 x (token t) := by
  obtain ⟨req,rule,b,has,acts⟩ := active t
  exact ⟨⟨rfl,rfl⟩,by unfold met peter paul simeon james at metThen; omega,
    req,rule,b,has _ metThen,acts⟩

/-- During replay, the event carries the marks released by the
solar cues. Switch off the solar sweep to test simple association. -/
def ink (sweep : Bool) (x z k : Nat) :=
  x = k ∧ (z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 15 ∨
    ∃ p, (sweep = true ∨ p = morning) ∧ (k = sun p ∨ archive.active (z-10) (sun p) k))

theorem day (n) (anchor) : Day d 1 archive (ink true) n sun anchor := by
  have light (p) : lit d 1 archive (ink true) n (sun p) := by
    intro k key
    exact ⟨token n,⟨rfl,rfl⟩,key,.inr (.inr (.inr (.inr
      ⟨p,.inl rfl,.inl (show sun p = k from key).symm⟩)))⟩
  exact ⟨light _,fun _ _ => light _⟩

theorem linked {n} (small : n < 10) (p) :
    coupled d 1 archive (ink true) n (sun p) := by
  intro _ x k key act
  have eq : token n - 10 = n := by unfold token; omega
  exact ⟨token n,⟨rfl,rfl⟩,key,.inr (.inr (.inr (.inr
    ⟨p,.inl rfl,.inr (eq.symm ▸ act)⟩)))⟩

theorem visit {n t x p} (old : t < n) (whenSeen : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5)
    (light : met t (sun p)) (person : met t x) :
    Visit d account 1 archive (ink true) n sun t p x := by
  refine ⟨old,light,person,?_,fun _ _ => ⟨Nat.le_refl _,fun _ _ _ => id⟩⟩
  intro y saw
  refine ⟨_,hit saw,fun k => ⟨fun mark => mark.1,fun code => ⟨code,?_⟩⟩⟩
  rcases whenSeen with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))

def quiet (_ _ : Nat) := False

theorem clear (n x) : ¬ veto d 1 quiet n x := fun ⟨_,_,no⟩ => no

abbrev sees := scene d 1 (ink true) quiet

theorem remember {n t x p} (anchor : Phase) (old : t < n) (small : n < 10)
    (whenSeen : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5)
    (light : met t (sun p)) (person : met t x) :
    sees n sun t p x :=
  (sceneIff ground registered (day n anchor) (visit old whenSeen light person)
    (linked small p) (clear n _)).mpr (clear n _)

/-- On the second morning Paul and Simeon are absent, yet
placed in the pictured future. When Simeon appears again Peter
and Paul are assigned to the pictured past. -/
theorem childDay :
    met 3 (sun morning) ∧ met 3 peter ∧
    ¬ frame.holds (d.date 3) paul ∧ ¬ frame.holds (d.date 3) simeon ∧
    sees 3 sun 1 noon paul ∧ tense morning noon = .gt ∧
    sees 3 sun 2 evening simeon ∧ tense morning evening = .gt ∧
    met 8 simeon ∧ met 8 (sun evening) ∧
    sees 8 sun 0 morning peter ∧ tense evening morning = .lt ∧
    sees 8 sun 1 noon paul ∧ tense evening noon = .lt := by
  refine ⟨?_,?_,?_,?_,remember morning (by decide) (by decide) (by decide) ?_ ?_,rfl,
    remember morning (by decide) (by decide) (by decide) ?_ ?_,rfl,?_,?_,
    remember evening (by decide) (by decide) (by decide) ?_ ?_,rfl,
    remember evening (by decide) (by decide) (by decide) ?_ ?_,rfl⟩ <;>
    simp [met,sun,rank,peter,paul,simeon,james,frame,d,token]

theorem neverTogether : ∀ n, ¬ (met n simeon ∧ met n james) := by
  intro n
  simp [met,simeon,james,peter,paul]
  omega

/-- The traces of the two evenings were never paired. Nevertheless
parallel excitation makes both visitors appear next morning. -/
theorem simultaneous :
    (∀ n, ¬ (met n simeon ∧ met n james)) ∧
    met 6 (sun morning) ∧ ¬ frame.holds (d.date 6) simeon ∧ ¬ frame.holds (d.date 6) james ∧
    sees 6 sun 2 evening simeon ∧ sees 6 sun 5 evening james := by
  refine ⟨neverTogether,?_,?_,?_,
    remember morning (by decide) (by decide) (by decide) ?_ ?_,
    remember morning (by decide) (by decide) (by decide) ?_ ?_⟩ <;>
    simp [met,sun,rank,peter,paul,simeon,james,frame,d,token]

/-- If the light just recalls the companion it had, nothing makes
the noon cue appear. The physical morning probe is complete and
coupled to the old traces. -/
theorem morningOnly :
    lit d 1 archive (ink false) 6 (sun morning) ∧
    coupled d 1 archive (ink false) 6 (sun morning) ∧
    presents d 1 (ink false peter) quiet 0 (token 0) 6 peter ∧
    ¬ Day d 1 archive (ink false) 6 sun morning ∧
    ¬ scene d 1 (ink false) quiet 6 sun 1 noon paul := by
  have light : lit d 1 archive (ink false) 6 (sun morning) := by
    intro k yes
    exact ⟨16,⟨rfl,rfl⟩,yes,.inr (.inr (.inr (.inr
      ⟨morning,.inr rfl,.inl (show sun morning = k from yes).symm⟩)))⟩
  have link : coupled d 1 archive (ink false) 6 (sun morning) := by
    intro _ _ _ key active
    exact ⟨16,⟨rfl,rfl⟩,key,.inr (.inr (.inr (.inr ⟨morning,.inr rfl,.inr active⟩)))⟩
  have visit : met 0 peter := by simp [met]
  have trigger : met 0 (sun morning) := by simp [met,sun,rank]
  have replayed := imprintReplay met (n := 2) (by decide : 0 < 6) trigger
    (Nat.le_refl _) peter visit peter rfl
  have present : presents d 1 (ink false peter) quiet 0 (token 0) 6 peter := by
    apply (p17 d ground registered (hit visit) (.inr rfl)
      ⟨peter,rfl,.inl rfl⟩ (by decide) (clear _ _)).mpr
    rintro _ ⟨rfl,_⟩
    exact link light _ _ rfl replayed
  have dark : ¬ carries d 1 (ink false (sun noon)) 6 (sun noon) := by
    rintro ⟨_,⟨_,rfl⟩,_,response⟩
    obtain ⟨p,rfl,act⟩ : ∃ p, p = morning ∧ archive.active 6 (sun p) (sun noon) := by
      simpa [token,sun,rank] using response
    have seen : archive.imaged 6 (sun morning) (sun noon) :=
      fun _ equ => (show sun noon = _ from equ) ▸ act
    obtain ⟨_,s,_,am,pm⟩ := (imprintIff met 2 6 (sun morning) (sun noon)).mp seen
    simp [met,sun,rank,peter,paul,simeon,james] at am pm
    omega
  refine ⟨light,link,present,fun all => dark (all.all noon _ rfl),?_⟩
  rintro ⟨⟨_,appears⟩,_⟩
  obtain ⟨_,⟨_,rfl⟩,_,_,_,_,_,all,_⟩ := appears
  obtain ⟨z,event,_,yes⟩ := all (sun noon) ⟨rfl,.inr (.inl rfl)⟩
  exact dark ⟨z,event,yes⟩

/-- Vary attention within the one imagined day. A turn of attention
is not a new evening or a new physical encounter. -/
def chosen (step : Nat) := if step%2 = 0 then 2 else 5

def single (t x : Nat) := ∀ k, archive.code x k → archive.retained t k 6

theorem available {t : Nat} (either : t = 2 ∨ t = 5) :
    archive.responds 6 (sun evening) t := by
  intro k key
  refine (archive.retainedIff t k 6).mpr
    ⟨by omega,⟨sun evening,?_,key⟩,Nat.le_refl _,fun _ _ _ => id⟩
  rcases either with rfl|rfl <;> simp [archive,imprint,met,sun,rank]

theorem singleIff {t x} (either : t = 2 ∨ t = 5) :
    single t x ↔ met t x :=
  selectedIff met (available either)

/-- One responding trace suffices for exclusivity. The alternating
schedule is extra. Always selecting the earlier evening is equally
compatible with the traces. -/
theorem alternation (n : Nat) :
    archive.responds 6 (sun evening) (chosen n) ∧
    ¬ (single (chosen n) simeon ∧ single (chosen n) james) ∧
    single (chosen (2*n)) simeon ∧ single (chosen (2*n+1)) james ∧
    archive.responds 6 (sun evening) 2 ∧ single 2 simeon ∧ ¬ single 2 james := by
  have either : chosen n = 2 ∨ chosen n = 5 := by unfold chosen; split <;> simp
  have even : chosen (2*n) = 2 := by unfold chosen; split <;> omega
  have odd : chosen (2*n+1) = 5 := by unfold chosen; split <;> omega
  have seen : single 2 simeon := (singleIff (.inl rfl)).mpr (by simp [met])
  have other : single 5 james := (singleIff (.inr rfl)).mpr (by simp [met])
  rw [even,odd]
  exact ⟨available either,fun both =>
    neverTogether _ ⟨(singleIff either).mp both.1,(singleIff either).mp both.2⟩,
    seen,other,available (.inl rfl),seen,fun both =>
      neverTogether 2 ⟨(singleIff (.inl rfl)).mp seen,(singleIff (.inl rfl)).mp both⟩⟩

/-- For past, present or future reference, change the anchor on
the imagined calendar. Position 5 is the second evening. Retention
itself has no index for the time to which a picture is referred. -/
def placed (anchor : Nat) (relation : Ordering) (step x : Nat) :=
  compare (3 + rank evening) anchor = relation ∧ single (chosen step) x

theorem allTenses (relation : Ordering) :
    ∃ anchor, ∀ n, placed anchor relation (2*n) simeon ∧
      placed anchor relation (2*n+1) james ∧
      ¬ (placed anchor relation n simeon ∧ placed anchor relation n james) := by
  have reference : ∃ anchor, compare (3 + rank evening) anchor = relation := by
    cases relation
    · exact ⟨6,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨anchor,eq⟩ := reference
  refine ⟨anchor,fun n => ?_⟩
  obtain ⟨_,apart,left,right,_⟩ := alternation n
  exact ⟨⟨eq,left⟩,⟨eq,right⟩,fun both => apart ⟨both.1.2,both.2.2⟩⟩

end Ethica.Proofs.II.TemporalRecallTests
