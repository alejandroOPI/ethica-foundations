import Ethica.Proofs.DispositionTests
import Ethica.Proofs.Possibilities

namespace Ethica.Proofs.II.ImageTrials

open DispositionTests BodilyDispositions

/-- Look at the recipient in DispositionTests. The stimulus and the
external setting both change after the first joint impression. -/
def setting : Nat → Trial
  | 0 => (false,false)
  | _+1 => (true,true)

private theorem present (s : Trial) : frame.holds (date s) (ideas.idea 3) :=
  (here s 3).mpr (Or.inr ⟨s,rfl,Or.inl (by decide)⟩)

def observer : Observer ideas (Option Trial) where
  act y := y = ideas.idea 3
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_,rfl⟩
  now := date (setting 0)
  actual := by rintro _ rfl; exact present _
  fidelity x := (here _ x).mp
  subject := 3
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; simpa only [ideas.faithful] using congrArg ideas.object eq
  absent := ⟨none,by simp [frame,live]⟩
  object x := x = 3
  includes := rfl
  view _ w := w

def d : Trials observer Nat where
  date n := date (setting n)
  event n := event (setting n)
  actual := by rintro _ _ rfl; exact present _
  fidelity n x := (here (setting n) x).mp

theorem eventIff (n e : Nat) : d.event n 3 e ↔ e = if n = 0 then 6 else 9 := by
  cases n <;> simp [d,event,setting,output]

private theorem profileOf (n e : Nat) (occur : d.event n 3 e) : profile (setting n) 3 e :=
  (profileIff _ _ _).mpr (occur.resolve_left (fun h => (by decide : (3 : Nat) ≠ 1) h.1))

theorem laws (n : Nat) : Registration (d.during n) account (d.event n) := by
  constructor
  · rintro x e (rfl : x = 3) occur
    apply agrees
    rw [(eventIff n e).mp occur]
    split <;> decide
  · rintro x e (rfl : x = 3) occur
    obtain ⟨_,_,req,rule,member,_,acts⟩ := profileOf n e occur
    exact ⟨req,rule,member,acts⟩
  · intro x e _ _ u act v same
    have eq : d.date n = v := same
    exact eq ▸ act

theorem reg : d.Registered account 3 := by
  have occur := (eventIff 0 6).mpr rfl
  exact ⟨laws,⟨0,6,occur,p12 _ ground (laws 0) 3 rfl 6 occur⟩,fun missing => (missing rfl).elim⟩

/-- Both external inputs act through the same exercised rule. -/
theorem hit : ∀ x : Nat, x = 4 ∨ x = 10 → contact d.event account d.date 0 3 x 6 := by
  have p := profileOf 0 6 ((eventIff 0 6).mpr rfl)
  have both := joint (setting 0) 3 6 p
  obtain ⟨occur,_,req,rule,member,_,acts⟩ := p
  obtain ⟨_,_,four,ten⟩ := both req rule
  rintro _ (rfl|rfl)
  · exact ⟨occur,by decide,req,rule,member,four,acts⟩
  · exact ⟨occur,by decide,req,rule,member,ten,acts⟩

theorem gone (n : Nat) (pos : 0 < n) (x : Nat) (old : x = 4 ∨ x = 10) :
    ¬ frame.holds (d.date n) x := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ n => rcases old with rfl|rfl <;> simp [d,setting,frame,date,live,state,internal,output]

end Ethica.Proofs.II.ImageTrials
