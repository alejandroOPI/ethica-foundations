import Ethica.Proofs.Imitation
import Ethica.Proofs.CapacityTests

namespace Ethica.Proofs.III.ImitationTests

open I I.Witness V PartIII Affect CapacityTests

noncomputable section

open Classical in
/-- The mark opens one movement in one constitution and closes
it in the other. Neither mental scale enters the rule. -/
def body (rise : Bool) : Disposition Unit where
  State := Bool
  a := scales
  state signal := if signal () then rise else !rise
  fixed x y := by cases x <;> cases y <;> rfl

theorem matchesBody (rise : Bool) : (body rise).similar (body rise) :=
  fun _ => ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,⟨id,fun _ h => h,fun _ _ _ _ h => h⟩⟩

def exhibit (mine theirs block : Bool) : Display where
  Cue := Unit
  own := body mine
  depicted := body theirs
  viewer := observer
  sameBody s := by change Bool at s; cases s <;> rfl
  other := (3 : Nat)
  external := by change (3 : Nat) ≠ 1; decide
  event := (2 : Nat)
  occurs := rfl
  affects b x e := frame.cause b e ∧ frame.cause x e
  physical := by rintro _ _ _ h _ (rfl|rfl); exact h.1; exact h.2
  contact := ⟨Or.inr ⟨by decide,Or.inr (Or.inl rfl)⟩, Or.inr ⟨by decide,Or.inl rfl⟩⟩
  record := II.Tests.brief
  excluded _ _ := False
  time := 0
  entry := ⟨rfl,rfl⟩
  clear := id
  mark _ := .inl (3 : Nat)
  inhibited _ := block = true

theorem shown (m t b : Bool) (u : Unit) : (exhibit m t b).shown u :=
  Involves.self _

theorem specific (m t b : Bool) : (exhibit m t b).specific :=
  fun u _ => shown m t b u

theorem openView (m t : Bool) : (exhibit m t false).neutral :=
  fun _ => Bool.false_ne_true

def sample (rise : Bool) : Rehearsal where
  toDisplay := exhibit rise rise false
  alike := matchesBody rise
  accurate := specific _ _ _
  openMarks c _ := openView _ _ c

def value (rise : Bool) := if rise then positive 1 else negative 1

theorem changeAt (rise : Bool) (signal : Unit → Prop) (on : signal ()) :
    (body rise).change signal = value rise := by
  simp only [Disposition.change,body,on,ite_true,ite_false]
  cases rise <;> rfl

theorem original (m t b : Bool) : (exhibit m t b).observed = value t :=
  changeAt t _ (shown m t b ())

theorem received (m t : Bool) : (exhibit m t false).response = value m := by
  have eq := ((exhibit m t false).intact (specific _ _ _)).mpr (fun c _ => openView m t c)
  rw [Display.response,eq]
  exact changeAt m _ (shown m t false ())

theorem sampleObserved (rise : Bool) : (sample rise).observed = value rise :=
  original rise rise false

theorem sampleResponse (rise : Bool) : (sample rise).response = value rise :=
  received rise rise

/-- Different calibrations of mental power leave all bodily
responses fixed. The imitated joy is twice the depicted one. -/
def louder : Disposition Unit := { body true with
  a := { scales with
    mental := fun n => 2*n + 1
    mindScale := by intros; omega } }

def unequal : Display := { exhibit true true false with own := louder }

theorem differentSizes :
    unequal.own.similar unequal.depicted ∧ unequal.specific ∧ unequal.neutral ∧
    seeks unequal.observed ∧ seeks unequal.response ∧
    unequal.observed.joy = 1 ∧ unequal.response.joy = 2 := by
  have alike : unequal.own.similar unequal.depicted := matchesBody true
  have right : unequal.specific := specific true true false
  have ready : unequal.neutral := openView true true
  have clear : ∀ c, unequal.shown c → ¬ unequal.inhibited c := fun c _ => ready c
  have first : unequal.observed = positive 1 := original true true false
  have joy : seeks unequal.observed := by rw [first]; exact Nat.zero_lt_one
  refine ⟨alike,right,ready,joy,(imitationDisplay unequal alike right clear).1.mpr joy,
    by rw [first]; rfl,?_⟩
  rw [Display.response,(unequal.intact right).mpr clear]
  have yes : unequal.shown () := shown true true false ()
  change (louder.change unequal.shown).joy = 2
  simp only [Disposition.change,louder,body,yes,ite_true,ite_false]
  rfl

theorem blocked (m t : Bool) : (exhibit m t true).response = ⟨0,0⟩ := by
  have eq : (exhibit m t true).received = fun _ => False := by
    funext c
    exact propext ⟨fun h => h.2.2 rfl,False.elim⟩
  rw [Display.response,eq]
  simp [Disposition.change]

/-- Same physical encounter, same image of the other's loss and
no inhibition. The viewer gains a movement instead of losing one. -/
theorem opposite :
    let d := exhibit true false false
    d.specific ∧ d.neutral ∧ II.Appears d.viewer d.record d.excluded d.time d.other ∧
    d.received = d.shown ∧ avoids d.observed ∧ seeks d.response ∧
    ¬ d.own.similar d.depicted := by
  intro d
  have loss : avoids d.observed := by rw [original]; exact Nat.zero_lt_one
  have gain : seeks d.response := by rw [received]; exact Nat.zero_lt_one
  have ready : ∀ c, d.shown c → ¬ d.inhibited c := fun c _ => openView _ _ c
  refine ⟨specific _ _ _,openView _ _,d.presentation.1,
    (d.intact (specific _ _ _)).mpr ready,loss,gain,fun alike => ?_⟩
  exact Nat.lt_asymm gain ((imitationDisplay d alike (specific _ _ _) ready).2.1.mpr loss)

end
end Ethica.Proofs.III.ImitationTests
