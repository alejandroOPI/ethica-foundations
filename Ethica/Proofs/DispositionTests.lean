import Ethica.Proofs.BodilyDispositions
import Ethica.Proofs.IdeaEvents
import Ethica.Proofs.Witness

namespace Ethica.Proofs.II.DispositionTests

open I BodilyDispositions

/-- The first bit selects a stimulus from 2 to the body 1.
The second sets an external condition for recipient 3. -/
abbrev Trial := Bool × Bool
abbrev body := 1
def date (s : Trial) : Option Trial := some s
def internal (b : Bool) := 4 + b.toNat
def output (b c : Bool) := 6 + 2*b.toNat + c.toNat

def event (s : Trial) (x y : Nat) :=
  (x = 1 ∧ y = internal s.1) ∨ (x = 3 ∧ y = output s.1 s.2)

def state (s : Trial) (x : Nat) :=
  x % 20 ≤ 3 ∨ x % 20 = internal s.1 ∨ x % 20 = output s.1 s.2 ∨
    x % 20 = 10 + s.2.toNat

def live (w : Option Trial) (x : Nat) :=
  x = 0 ∨ ∃ s, w = some s ∧ state s x

/-- Events 4 and 5 require body and stimulus. For each output
6 through 9, the two bodies, a particular received disposition
and a particular external condition are all required. -/
def inputs (e z : Nat) :=
  (4 ≤ e ∧ e ≤ 5 ∧ (z = 1 ∨ z = 2)) ∨
  (6 ≤ e ∧ e ≤ 9 ∧ (z = 1 ∨ z = 3 ∨ z = 4+(e-6)/2 ∨ z = 10+(e-6)%2)) ∨
  (e ≠ 0 ∧ (e < 4 ∨ 9 < e) ∧ z = 0)

def frame : Frame Nat Nat (Option Trial) where
  inside := Witness.frame.inside
  needs e z := z = 0 ∨ inputs e z
  cause z e := z = 0 ∨ inputs e z
  common _ _ := True
  holds := live
  has := Witness.frame.has
  limitedBy _ _ := False

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+20
  object y := y-20
  faithful := by intro x; omega
  aspect y := if 20 ≤ y then 0 else 1
  thinking := by intro x; simp [show 20 ≤ x+20 by omega]

theorem agrees (x : Nat) (pos : x ≠ 0) : IdeaEvents.agrees ideas x := by
  intro w
  simp [frame,ideas,live,state,pos]

theorem here (s x) : frame.holds (date s) (ideas.idea x) ↔ frame.holds (date s) x := by
  by_cases zero : x = 0
  · subst x
    simp [frame,ideas,date,live,state]
  · exact agrees x zero _

theorem absent : ¬ frame.holds none 1 := by simp [frame,live]

theorem alive (s) : frame.holds (date s) 1 :=
  Or.inr ⟨s,rfl,Or.inl (by decide)⟩

theorem bits (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

/-- The stimulus acts toward exactly one disposition. The remaining
nonzero inputs exert whenever present. -/
def acts (w : Option Trial) (z e : Nat) :=
  if z = 0 then live w e else
    live w z ∧ (z = 2 → ∃ s, w = some s ∧ e = internal s.1)

theorem sufficient (w e) (active : ∀ z, inputs e z → acts w z e) : live w e := by
  by_cases zero : e = 0
  · exact Or.inl zero
  by_cases ordinary : e < 4 ∨ 9 < e
  · exact active 0 (Or.inr (Or.inr ⟨zero,ordinary,rfl⟩))
  by_cases early : e ≤ 5
  · have h := active 2 (Or.inl ⟨by omega,early,Or.inr rfl⟩)
    obtain ⟨s,rfl,eq⟩ := h.2 rfl
    exact Or.inr ⟨s,rfl,Or.inr (Or.inl (by omega))⟩
  have first := active (4+(e-6)/2) (Or.inr (Or.inl
    ⟨by omega,by omega,Or.inr (Or.inr (Or.inl rfl))⟩))
  have second := active (10+(e-6)%2) (Or.inr (Or.inl
    ⟨by omega,by omega,Or.inr (Or.inr (Or.inr rfl))⟩))
  simp only [acts,live,state,internal,output] at first second
  split at first
  · omega
  split at second
  · omega
  obtain ⟨s,rfl,left⟩ := first.1.resolve_left (by omega)
  obtain ⟨t,eq,right⟩ := second.1.resolve_left (by omega)
  cases eq
  clear first second
  rw [Nat.mod_eq_of_lt (show 4+(e-6)/2 < 20 by omega)] at left
  rw [Nat.mod_eq_of_lt (show 10+(e-6)%2 < 20 by omega)] at right
  have sum := Nat.mod_add_div (e-6) 2
  have := bits s.1
  have := bits s.2
  exact Or.inr ⟨s,rfl,Or.inr (Or.inr (Or.inl (by rw [Nat.mod_eq_of_lt (by omega)]; unfold output; omega)))⟩

theorem required (w e) (yes : live w e) : ∀ z, inputs e z → acts w z e := by
  intro z req
  unfold acts
  split
  · exact yes
  have nonzero : e ≠ 0 := by unfold inputs at req; omega
  obtain ⟨s,rfl,here⟩ := yes.resolve_left nonzero
  refine ⟨Or.inr ⟨s,rfl,?_⟩,fun two => ⟨s,rfl,?_⟩⟩ <;>
    have := bits s.1 <;> have := bits s.2 <;>
    simp only [inputs,state,internal,output] at req here ⊢ <;> omega

def account : CausalAccount frame where
  rule e req := req = inputs e
  exerts := acts
  produces := by rintro _ _ rfl _ yes; exact Or.inr yes
  external := by rintro _ _ rfl _ yes; unfold inputs at yes; omega
  present := by
    intro w z e yes
    unfold acts at yes
    split at yes
    · exact Or.inl (by assumption)
    · exact yes.1
  covers w e yes := ⟨_,rfl,required w e yes⟩
  sufficient := by rintro e _ rfl w all; exact sufficient w e all

theorem onlyRoot {x} (s : Substance frame x) : x = 0 := (s.2 0 (Or.inl rfl)).symm

theorem ground : Ground frame := by
  have zero : Substance frame 0 := by
    refine ⟨Or.inl rfl,fun _ h => h.resolve_right ?_⟩
    simp [inputs]
  refine ⟨?_,fun _ _ h => h,⟨none,0,Or.inl rfl,fun _ h => (h.2.1
    (onlyRoot h.1).symm).elim⟩,⟨account.reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ sub => ⟨0,Or.inl (onlyRoot sub)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,Or.inl rfl⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl

def trials (j : Bool) : Trial := (j,false)
def profile := outward event body account date

theorem uses (s e) (hit : event s 1 e) : IdeaEvents.input account (date s) 1 e := by
  have eq := (hit.resolve_right (fun h => (by decide : 1 ≠ 3) h.1)).2
  have := bits s.1
  have bounds : 4 ≤ e ∧ e ≤ 5 := by unfold internal at eq; omega
  exact ⟨inputs e,rfl,Or.inl ⟨bounds.1,bounds.2,Or.inl rfl⟩,
    required _ _ (Or.inr ⟨s,rfl,Or.inr (Or.inl (by omega))⟩)⟩

theorem inputIff (s e) : event s 1 e ↔ e = internal s.1 := by
  simp [event]

theorem incoming (s : Trial) : received event account date s body (internal s.1) := by
  have := bits s.1
  have lo : 4 ≤ internal s.1 := by unfold internal; omega
  have hi : internal s.1 ≤ 5 := by unfold internal; omega
  exact ⟨2,Or.inl ⟨rfl,rfl⟩,by decide,inputs _,rfl,
    Or.inl ⟨lo,hi,Or.inl rfl⟩,Or.inl ⟨lo,hi,Or.inr rfl⟩,
    required _ _ (Or.inr ⟨s,rfl,Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega)))⟩)⟩

theorem profileIff (s : Trial) (t y : Nat) :
    profile s t y ↔ t = 3 ∧ y = output s.1 s.2 := by
  constructor
  · rintro ⟨hit,ne,_⟩
    exact hit.resolve_left fun h => ne h.1
  · rintro ⟨rfl,rfl⟩
    have := bits s.1
    have := bits s.2
    have lo : 6 ≤ output s.1 s.2 := by unfold output; omega
    have hi : output s.1 s.2 ≤ 9 := by unfold output; omega
    exact ⟨Or.inr ⟨rfl,rfl⟩,by decide,inputs _,rfl,
      Or.inr (Or.inl ⟨lo,hi,Or.inr (Or.inl rfl)⟩),Or.inr (Or.inl ⟨lo,hi,Or.inl rfl⟩),
      required _ _ (Or.inr ⟨s,rfl,Or.inr (Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega))))⟩)⟩

def response (e : Nat) (condition : Bool) (t y : Nat) :=
  t = 3 ∧ y = 6 + 2*(e-4) + condition.toNat

theorem law : ∀ s, ∃ e, received event account date s body e ∧
    ∀ t y, profile s t y ↔ response e s.2 t y := by
  intro s
  refine ⟨_,incoming s,?_⟩
  intro t y
  rw [profileIff]
  simp [response,internal,output]

/-- Each target response uses the particular internal state and
the external setting, in addition to the two changing bodies. -/
theorem joint (s t y) (hit : profile s t y) :
    ∀ req, account.rule y req →
      req body ∧ req t ∧ req (internal s.1) ∧ req (10+s.2.toNat) := by
  obtain ⟨rfl,rfl⟩ := (profileIff s t y).mp hit
  rintro req rfl
  obtain ⟨left,right⟩ := s
  cases left <;> cases right <;> simp [inputs,body,internal,output]

theorem distinct : Distinguishes profile trials := by
  intro j k ne
  refine ⟨3,output j false,?_⟩
  rw [profileIff,profileIff]
  cases j <;> cases k <;> simp_all [trials,output]

/-- Hold the external condition fixed and compare what the body
can do after each of the two different stimulations. -/
theorem positive :
    ∃ es : Bool → Nat, Function.Injective es ∧ ∀ j, repertoire event body (es j) ∧
      frame.holds (date (trials j)) (es j) ∧
      ∃ y, y ≠ body ∧ frame.cause body (es j) ∧ frame.cause y (es j) :=
  fromContact event body account date Prod.snd response trials false (fun _ => rfl)
    law distinct

def outside (j : Bool) : Trial := (false,j)

/-- Vary only the external condition. The two different outputs
are still caused jointly by body and target, under the same law.
Neither is a second occurrence in the acting body. -/
theorem externalOnly :
    Distinguishes profile outside ∧
    (∀ j, profile (outside j) 3 (output false j)) ∧
    (∀ e, repertoire (fun j => event (outside j)) body e ↔ e = 4) ∧
    ¬ (∃ es : Bool → Nat, Function.Injective es ∧
      ∀ j, repertoire (fun k => event (outside k)) body (es j)) ∧
    ¬ (∃ reply, ResponseLaw (fun j => event (outside j)) body
      (fun j => profile (outside j)) reply) := by
  have differ : Distinguishes profile outside := by
    intro j k ne
    refine ⟨3,output false j,?_⟩
    rw [profileIff,profileIff]
    cases j <;> cases k <;> simp_all [outside,output]
  have one (e) : repertoire (fun j => event (outside j)) body e ↔ e = 4 :=
    ⟨fun ⟨j,h⟩ => (inputIff _ _).mp h,fun eq => ⟨false,(inputIff _ _).mpr eq⟩⟩
  have no : ¬ (∃ es : Bool → Nat, Function.Injective es ∧
      ∀ j, repertoire (fun k => event (outside k)) body (es j)) := by
    rintro ⟨es,inj,hit⟩
    exact Bool.false_ne_true (inj (((one _).mp (hit false)).trans ((one _).mp (hit true)).symm))
  exact ⟨differ,fun j => (profileIff _ _ _).mpr ⟨rfl,rfl⟩,one,no,
    fun ⟨reply,fit⟩ => no (lowerBound _ _ _ reply id fit differ)⟩

end Ethica.Proofs.II.DispositionTests
