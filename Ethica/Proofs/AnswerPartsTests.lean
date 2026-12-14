import Ethica.Proofs.AnswerParts
import Ethica.Proofs.PerceptualRangeTests

namespace Ethica.Proofs.II.AnswerPartsTests
open I Acting Determination EssenceProduction Contribution ConstitutiveActs ConstituentBody
  OtherObjects III.EssentialInputs AnswerOrder InTheObject AnswerParts PerceptualRangeTests
open I.ContributionTests.Paired (pair rules)
open ConstituentBodyTests (partner)

/-- Reuse the frame, production rules, dates and individual of II.14.
Body 3 has inputs 5 and 13 over background 4. Both draw on 15 and 18.
The same dependencies recur at the next order of ideas. -/
def link (z y : Nat) := y ≠ 0 ∧ (z = partner y ∨
  (y%20 = 7 ∧ (z = y/20*20+3 ∨ z = y/20*20+5)) ∨
  (y%20 = 3 ∧ (z = y/20*20+5 ∨ z = y/20*20+13)) ∨
  ((y%20 = 5 ∨ y%20 = 13) ∧ (z = y/20*20+15 ∨ z = y/20*20+18)))

/-- At 23 the variant consults 21 when the source supplies an
affirmative answer. Higher ideas repeat this test twenty places
later. Neither the physical formation nor the dates change. -/
def extra (b : Bool) (y : Nat) := b = true ∧ 23 ≤ y ∧ y%20 = 3

def mech (b : Bool) : Mechanism frame Unit Unit Prop where
  test _ _ := True
  enabled _ _ := True
  uses z y := link z.1 y.1 ∨ (extra b y.1 ∧ (z.1 = y.1-23 ∨ z.1 = y.1-2))
  causal := by
    rintro z y (hit|⟨⟨_,lo,_⟩,_⟩)
    · exact .inr hit.1
    exact .inr (by omega)
  answer _ y _ u := (∀ z, link z y → u z () True) ∧
    (extra b y → u (y-23) () True → u (y-2) () True)
  localAnswer := by
    intro g y k u v agree
    apply propext
    have same : (∀ z, link z y → u z () True) ↔ (∀ z, link z y → v z () True) :=
      ⟨fun h z hz => (agree z () (.inl hz) True).mp (h z hz),
       fun h z hz => (agree z () (.inl hz) True).mpr (h z hz)⟩
    apply and_congr same
    by_cases yes : extra b y
    · rw [agree _ () (.inr ⟨yes,.inl rfl⟩) True,agree _ () (.inr ⟨yes,.inr rfl⟩) True]
    simp [yes]

variable {b : Bool}

theorem active {z y} (hit : link z y) : sensitive (mech b) (z,()) (y,()) := by
  obtain ⟨g,r⟩ := I.root ground
  refine ⟨g,r,fun _ _ _ => True,fun x _ _ => x ≠ z,?_,?_⟩
  · intro x j ne
    funext d
    exact propext ⟨fun _ eq => ne (Prod.ext eq rfl),fun _ => trivial⟩
  exact fun eq => (eq.mp ⟨fun _ _ => trivial,fun _ _ => trivial⟩).1 z hit rfl

theorem reads (b) : Reads book (mech b) := by
  intro a y mode u v _ _ same
  have ny : y ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  have direct (left right : Nat → Prop)
      (agree : ∀ z, (Substance frame z ∨ ∃ j k, sensitive (mech b) (z,j) (y,k)) →
        (left z ↔ right z)) : step rules a y left → step rules a y right := by
    rintro ⟨_,⟨hy,z,hz,rfl⟩,hit⟩
    refine ⟨_,⟨hy,z,hz,rfl⟩,?_⟩
    intro i heq
    change i = z at heq
    subst i
    apply (agree z _).mp (hit _ rfl)
    rcases hz with zero|⟨member,ne⟩
    · exact .inl (zero.symm ▸ Witness.sub)
    exact .inr ⟨_,_,active ⟨ny,.inl (ConstituentBodyTests.paired member hy ne)⟩⟩
  exact ⟨direct _ _ same,direct _ _ (fun z e => (same z e).symm)⟩

set_option maxHeartbeats 1500000 in
theorem shift {x} (ne : x ≠ 0) (z) : link z (x+20) ↔ ∃ y, link y x ∧ z = y+20 := by
  have eq : partner (x+20) = partner x + 20 := by unfold partner; split <;> split <;> omega
  unfold link
  rw [eq]
  constructor
  · intro h
    exact ⟨z-20,by omega,by omega⟩
  rintro ⟨y,hit,rfl⟩
  omega


theorem translated {x} (ne : x ≠ 0) (u v : Table Nat Unit Prop)
    (back : ∀ z, u (z+20) = v z) (base : b = false ∨ ¬ u 0 () True) :
    (mech b).answer 0 (x+20) () u = (mech b).answer 0 x () v := by
  apply propext
  apply and_congr
  · constructor
    · intro all z hit
      simpa only [back] using all (z+20) ((shift ne _).mpr ⟨_,hit,rfl⟩)
    intro all z hit
    obtain ⟨y,edge,rfl⟩ := (shift ne z).mp hit
    rw [back]
    exact all _ edge
  have mod : (x+20)%20 = x%20 := by simp
  by_cases gate : extra b x
  · have lo := gate.2.1
    have next : extra b (x+20) := ⟨gate.1,by omega,mod.trans gate.2.2⟩
    rw [show x+20-23 = x-23+20 by omega,show x+20-2 = x-2+20 by omega,back,back]
    simp [gate,next]
  have safe : extra b (x+20) → ¬ u (x+20-23) () True := by
    intro raised
    have lo := raised.2.1
    have rem := mod.symm.trans raised.2.2
    have small : x < 23 := Nat.lt_of_not_ge (fun h => gate ⟨raised.1,h,rem⟩)
    have eq : x = 3 := by omega
    subst x
    exact base.resolve_left (by simp [raised.1])
  exact iff_of_true (fun h yes => (safe h yes).elim) (fun h => (gate h).elim)

theorem reflects (b) : IdeaInputs.Reflects ideas (mech b) := by
  intro g r x k u v diff
  have ne : x ≠ 0 := by rintro rfl; simp [mech,link,extra] at diff
  have zero := Witness.only r.1.1.1
  subst g
  have same (s : Table Nat Unit Prop) :
      (mech b).answer 0 (x+20) k (setSource 0 (fun _ _ => False)
        (push ideas.idea ideas.object s)) = (mech b).answer 0 x k s :=
    translated ne _ _ (by intro; simp [setSource,push,ideas]) (.inr (by simp [setSource]))
  exact ⟨fun _ _ => False,fun eq => diff ((same u).symm.trans (eq.trans (same v)))⟩

theorem copies (x : Nat) (ne : x ≠ 0) : Copies ideas (mech false) x := by
  intro g r k v w same row
  have zero := Witness.only r.1.1.1
  subst g
  have exactCopy (u : Table Nat Unit Prop) :
      (mech false).answer 0 (x+20) k (setSource 0 row u) =
        (mech false).answer 0 x k (pull ideas.idea u) :=
    translated ne _ _ (by intro; simp [pull,setSource,ideas]) (.inl rfl)
  exact (exactCopy v).trans (same.trans (exactCopy w).symm)

theorem supplied {x z w} (yes : present w x) (hit : link z x) : present w z := by
  rcases hit with ⟨ne,rfl|ext⟩
  · exact (pairedDate ne w).mpr yes
  exact .inr ⟨(yes.resolve_left ne).1,by omega,by omega⟩

theorem other {x w} (yes : present w x) (gate : extra b x) :
    present w (x-23) ∧ present w (x-2) := by
  have alive := (yes.resolve_left (by have := gate.2.1; omega)).1
  unfold extra at gate
  exact ⟨.inr ⟨alive,by omega,by omega⟩,.inr ⟨alive,by omega,by omega⟩⟩

theorem exercises (b) : Exercises ideas q history (mech b) where
  law := by
    intro w x a
    simp [history,I.Fits,Readout,mech]
    constructor
    · exact fun h => ⟨fun _ used => supplied h used,fun gate _ => (other h gate).2⟩
    intro h
    by_cases zero : x = 0
    · exact .inl zero
    exact (pairedDate zero _).mp (h.1 _ ⟨zero,.inl rfl⟩)
  dates := by simp [history,q,Dates]
  positive := by
    rintro v y _ yes _ z _ (edge|⟨gate,rfl|rfl⟩)
    · exact ⟨(),supplied yes edge⟩
    · exact ⟨(),(other yes gate).1⟩
    exact ⟨(),(other yes gate).2⟩
  reflects := reflects b
  somewhere := PerceptualRangeTests.exercises.somewhere

theorem sensation (b) : Sensation clock (mech b) 17 3 := by
  intro w live
  have yes : w ≠ none := by simpa [frame] using live
  exact ⟨7,23,rfl,⟨.inr ⟨yes,by simp [ideas],by simp [ideas]⟩,(),(),active ⟨by decide,.inr
    (.inl ⟨rfl,.inl rfl⟩)⟩⟩,(),(),active ⟨by decide,.inr (.inl ⟨rfl,.inl rfl⟩)⟩⟩

theorem kinds (b) : TwoKinds clock 17 (mech b) := by
  intro x _ e _ _ _ _
  simp [Allowed,ideas]
  omega

def family (a b : Nat) (j : Bool) := if j then a else b

theorem physical (variant : Bool) {x a b : Nat} (low : x < 20) (ext : a < 20 ∧ b < 20)
    (different : a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ a ≠ partner x ∧ b ≠ partner x)
    (inputs : ∀ z, link z x ↔ z = partner x ∨ z = a ∨ z = b) :
    Physical ideas (mech variant) x (family a b) (· = partner x) where
  many := ⟨true,false,by decide⟩
  distinct := by intro j k; cases j <;> cases k <;> simp [family] <;> omega
  separate := by intro j; cases j <;> simp [family] <;> omega
  extended := by intro j; cases j <;> simp [family,ideas] <;> omega
  proper := by intro j; cases j <;> simp [family] <;> omega
  joint := by
    apply fromList
    intro z j k edge
    have hit : link z x := edge.resolve_right (fun h => by have := h.1.2.1; omega)
    rcases (inputs _).mp hit with pa|left|right
    · exact .inl pa
    · exact .inr ⟨true,left.symm⟩
    exact .inr ⟨false,right.symm⟩
  needed := by
    intro stock ok j
    obtain ⟨g,r⟩ := root ground
    apply Classical.byContradiction
    intro missing
    have eq := ok g r () (fun _ _ _ => True) (fun z _ _ => z ≠ family a b j)
      (by intro z hit; funext k d; exact propext ⟨fun _ same => missing (same ▸ hit),fun _ => trivial⟩)
    have use : link (family a b j) x := (inputs _).mpr (by cases j <;> simp [family])
    exact (eq.mp ⟨fun _ _ => trivial,fun _ _ => trivial⟩).1 _ use rfl

theorem top (b) : Physical ideas (mech b) 3 (family 5 13) (· = 4) :=
  physical b (by decide) (by decide) (by decide) (by intro z; simp [link])

theorem children (b j) :
    Physical ideas (mech b) (family 5 13 j) (family 15 18) (· = partner (family 5 13 j)) := by
  cases j <;> exact physical b (by decide) (by decide) (by decide) (by intro z; simp [family,link])

theorem twoLayers :
    Components ideas q (mech false) now () 3 (family 5 13) (· = 4) ∧
    ∀ j, (∀ v, frame.holds v 17 → clock.occurs v (ideas.idea (family 5 13 j))) ∧
      ¬ (ideas.idea (family 5 13 j) = 23) ∧
      Components ideas q (mech false) now () (family 5 13 j) (family 15 18)
        (· = partner (family 5 13 j)) := by
  obtain ⟨_,computed,g,_,_,each⟩ := II.p15 ground book minimal (reads false) (exercises false)
    life typed eligible rfl (sensation false) (kinds false) free (top false)
    (children := fun _ => family 15 18) (subBg := fun j => (· = partner (family 5 13 j)))
    (children false) (copies _ (by decide)) (by intro j; cases j <;> exact copies _ (by decide))
  exact ⟨computed now life.live,fun j =>
    ⟨(each j).2.1,(each j).2.2.1,(each j).2.2.2.1 now life.live⟩⟩

theorem exactStock (stock : Nat → Prop) (bg : stock 24) :
    Relative (mech false) 23 stock ↔ stock 25 ∧ stock 33 := by
  have eq := twoLayers.1.full stock (by rintro _ rfl; exact bg)
  exact eq.trans ⟨fun all => ⟨all true,all false⟩,fun both j => by cases j; exact both.2; exact both.1⟩

/-- At the same affirmative source setting, vary just 21. The
physical inputs to 3 and the ideas of all of them are unchanged. -/
theorem extraNeeded {stock : Nat → Prop} (ok : Relative (mech true) 23 stock) : stock 21 := by
  obtain ⟨g,r⟩ := root ground
  have zero := Witness.only r.1.1.1
  subst g
  apply Classical.byContradiction
  intro no
  have eq := ok 0 r () (fun _ _ _ => True) (fun y _ _ => y ≠ 21)
    (by funext k d; exact propext (by simp))
    (by intro z hit; funext k d; exact propext ⟨fun _ same => no (same ▸ hit),fun _ => trivial⟩)
  exact (eq.mp ⟨fun _ _ => trivial,fun _ _ => trivial⟩).2 ⟨rfl,by decide,rfl⟩ (by decide) rfl

/-- II.13, both physical layers and the impossibility of one
idea over the background survive the change. Joint sufficiency fails. -/
theorem obstruction :
    (∀ x, Object clock 17 x ↔ x = 3) ∧
    Physical ideas (mech true) 3 (family 5 13) (· = 4) ∧
    (∀ j, Physical ideas (mech true) (family 5 13 j) (family 15 18)
      (· = partner (family 5 13 j))) ∧
    (∀ y, ¬ Relative (mech true) 23 (fun z => z = y ∨ z = 24)) ∧
    Relative (mech false) 23 (· ≠ 21) ∧ ¬ Relative (mech true) 23 (· ≠ 21) ∧
    ¬ Copies ideas (mech true) 3 ∧
    ¬ Components ideas q (mech true) now () 3 (family 5 13) (· = 4) := by
  have obj := (II.p13 ground book minimal (reads true) (exercises true) life typed eligible
    rfl (sensation true) (kinds true) free).1
  have bad : ¬ Relative (mech true) 23 (· ≠ 21) := fun h => extraNeeded h rfl
  have bg : ∀ z, z = 4 → ideas.idea z ≠ 21 := by rintro _ rfl; decide
  have all : ∀ j, ideas.idea (family 5 13 j) ≠ 21 := by intro j; cases j <;> decide
  refine ⟨obj,top true,children true,?_,(exactStock _ (by decide)).mpr (by decide),bad,
    fun copy => bad ((explains (reflects true) copy (top true).toFormation
      (stock := (· ≠ 21)) bg).mpr all),
    fun c => bad ((c.full _ bg).mpr all)⟩
  intro y one
  apply multiple (reflects true) (top true).toFormation y
  intro g r k u v same agree
  refine one g r k u v same ?_
  rintro z (yes|yes)
  · exact agree z (.inl yes)
  exact agree z (.inr ⟨4,rfl,yes.symm⟩)

end Ethica.Proofs.II.AnswerPartsTests
