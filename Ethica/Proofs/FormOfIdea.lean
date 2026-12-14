import Ethica.Proofs.Perception
import Ethica.Proofs.CompositeMind

namespace Ethica.Proofs.II

open I PartII

variable {X A W V K : Type} {f : Frame X A W} {i : Ideas f}

namespace Form

/-- Names remember the level at which an idea is taken as object. -/
def level (i : Ideas f) (x : X) : Nat → X
  | 0 => x
  | n+1 => i.idea (level i x n)

/-- Interpret one individual by the extended starting point of a
series of ideas. This interpretation is confined to such series.
An arbitrary name can have no extended starting point. -/
def bearer (i : Ideas f) (z x : X) :=
  i.aspect x = i.extension ∧ ∃ n, level i x n = z

def expression (i : Ideas f) (z : X) := (bearer i z, i.aspect z)

variable {x y : X}

theorem notIdea (ext : i.aspect x = i.extension) (z : X) : x ≠ i.idea z :=
  fun eq => i.distinct ((i.thinking z).symm.trans ((congrArg i.aspect eq.symm).trans ext))

/-- No two extended sources can meet. Even different levels from
one such source have different names. -/
theorem unique (ex : i.aspect x = i.extension) (ey : i.aspect y = i.extension)
    (m n : Nat) (eq : level i x m = level i y n) : x = y ∧ m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨eq,rfl⟩
    | succ n => exact (notIdea ex _ eq).elim
  | succ m ih =>
    cases n with
    | zero => exact (notIdea ey _ eq.symm).elim
    | succ n =>
      obtain ⟨same,num⟩ := ih n (by simpa only [level,i.faithful] using congrArg i.object eq)
      exact ⟨same,congrArg Nat.succ num⟩

theorem underlying (ex : i.aspect x = i.extension) (n : Nat) :
    bearer i (level i x n) = (· = x) := by
  funext y
  apply propext
  exact ⟨fun ⟨ey,m,eq⟩ => (unique ey ex m n eq).1,fun eq => eq.symm ▸
    (show bearer i (level i x n) x from ⟨ex,n,rfl⟩)⟩

theorem thought (ex : i.aspect x = i.extension) (n : Nat) :
    expression i (level i x (n+1)) = ((· = x),i.thought) :=
  Prod.ext (underlying ex _) (i.thinking _)

/-- Which predicates could describe the individual without choosing
a level? Require only invariance under taking an idea once. -/
def invariant (i : Ideas f) (P : X → Prop) := ∀ z, P z ↔ P (i.idea z)

theorem along {P : X → Prop} (law : invariant i P) (x : X) (n : Nat) :
    P x ↔ P (level i x n) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact ih.trans (law _)

theorem bearerInvariant (i : Ideas f) (x : X) :
    invariant i (fun z => bearer i z x) := by
  intro z
  constructor
  · rintro ⟨ext,n,rfl⟩
    exact ⟨ext,n+1,rfl⟩
  · rintro ⟨ext,n,eq⟩
    cases n with
    | zero => exact (notIdea ext z eq).elim
    | succ n =>
      exact ⟨ext,n,by simpa only [level,i.faithful] using congrArg i.object eq⟩

/-- On every series with an extended starting point the proposed
identity makes precisely the identifications forced by one-step
invariance. The second name need not be given with a series. -/
theorem finest (witness : ∃ b, bearer i x b) :
    bearer i x = bearer i y ↔ ∀ P : X → Prop, invariant i P → (P x ↔ P y) := by
  constructor
  · intro same P law
    obtain ⟨b,hb⟩ := witness
    have hy : bearer i y b := same ▸ hb
    obtain ⟨_,m,eq⟩ := hb
    obtain ⟨_,n,other⟩ := hy
    rw [← eq,← other]
    exact (along law b m).symm.trans (along law b n)
  · intro all
    funext b
    exact propext (all _ (bearerInvariant i b))

/-- The price of treating a fact as a property of this individual
independently of the level is exact coincidence along its series.
Presence in one world is an important special case. -/
theorem descends (ex : i.aspect x = i.extension) (P : X → Prop) :
    (∃ Q : (X → Prop) → Prop, ∀ n, P (level i x n) ↔ Q (bearer i (level i x n))) ↔
    ∀ n, P (level i x n) ↔ P (level i x (n+1)) := by
  constructor
  · rintro ⟨Q,read⟩ n
    rw [read n,read (n+1),underlying ex n,underlying ex (n+1)]
  · intro steps
    refine ⟨fun _ => P x,fun n => ?_⟩
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (steps n).symm.trans ih

/-- The object operation cannot act on the denotation alone.
Erasing the level before applying it would identify the body
under extension with its idea under thought. -/
theorem noDecoder (ex : i.aspect x = i.extension) :
    ¬ ∃ decode : ((X → Prop) × A) → ((X → Prop) × A),
      ∀ n, decode (expression i (level i x (n+1))) = expression i (level i x n) := by
  rintro ⟨decode,all⟩
  have same := (thought ex 0).trans (thought ex 1).symm
  have eq := (all 0).symm.trans ((congrArg decode same).trans (all 1))
  exact i.distinct ((i.thinking x).symm.trans ((congrArg Prod.snd eq.symm).trans ex))

/-- An information state can have many encodings. Require the code
to distinguish the states in the observer's range. -/
structure Display (o : Observer i V) where
  write : V → X → Prop
  read : ∀ s t, write (o.view (i.idea o.subject) s) = write (o.view (i.idea o.subject) t) →
    o.view (i.idea o.subject) s = o.view (i.idea o.subject) t

variable {o : Observer i V} (a : Display o)

def Display.atLevel (n : Nat) (w : W) :=
  repeatForm i (a.write (o.view (i.idea o.subject) w)) n

theorem Display.same (n : Nat) (s t : W) :
    a.atLevel n s = a.atLevel n t ↔ o.view (i.idea o.subject) s = o.view (i.idea o.subject) t :=
  (sameForm i _ _ n).trans ⟨a.read s t,congrArg a.write⟩

/-- Iterate the act of knowing, changing the level of the report
at each step. This is a statement about information partitions. -/
def Display.knowsAgain (P : W → Prop) : Nat → W → Prop
  | 0 => Knows (fun s t => o.view (i.idea o.subject) s = o.view (i.idea o.subject) t) P
  | n+1 => Knows (fun s t => a.atLevel (n+1) s = a.atLevel (n+1) t) (knowsAgain P n)

theorem Display.iterated (P : W → Prop) (n : Nat) (w : W) :
    a.knowsAgain P n w ↔
      Knows (fun s t => o.view (i.idea o.subject) s = o.view (i.idea o.subject) t) P w := by
  induction n generalizing w with
  | zero => exact Iff.rfl
  | succ n ih =>
    refine ⟨fun known => (ih w).mp (known w rfl),fun known v same => (ih v).mpr ?_⟩
    exact fun z next => known z (((a.same _ _ _).mp same).trans next)

end Form

open Form

/-- II.21 and the scholium. Keep the same relation of an idea to
its object at both levels. Identity of the individual and identity
of expression are stated separately from identity of names. -/
theorem p21 (o : Observer i V) (h : Ground f) (p : Production f)
    {r : CausalAccount f} {body : X} (ev : BodyEvidence o p r body K) :
    let m := i.idea o.subject
    o.subject = body ∧ First o.toActivity m ∧ Represents i m body ∧
      Represents i (i.idea m) m ∧ bearer i m = bearer i body ∧
      expression i (i.idea m) = expression i m ∧ i.idea m ≠ m ∧
      ∀ (a : Display o) (P : W → Prop) (n : Nat) (w : W),
        a.knowsAgain P n w ↔ Knows (fun s t => o.view m s = o.view m t) P w := by
  obtain ⟨_,eq,ext,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  subst body
  exact ⟨rfl,(firstIdea o.toActivity o.a3 o.focus _).mpr rfl,⟨i.faithful _,rfl⟩,
    ⟨i.faithful _,rfl⟩,(underlying ext 1).trans (underlying ext 0).symm,
    (thought ext 1).trans (thought ext 0).symm,
    fun same => (by decide : 2 ≠ 1) (unique ext ext 2 1 same).2,Display.iterated⟩

end Ethica.Proofs.II
