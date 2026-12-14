import Ethica.Proofs.Order

namespace Ethica.Proofs

variable {T P Q X : Type}

namespace V

/-- T indexes parts of an episode, P accompanying thoughts and X
external things. Different thoughts can name the same cause. -/
structure Context (T P X : Type) where
  joy : T → Prop
  sadness : T → Prop
  withIdea : T → P → Prop
  presents : P → X → Prop

namespace Context

variable (c : Context T P X) (x : X)

def cause (a : T) := ∃ p, c.withIdea a p ∧ c.presents p x

/-- Part III, definitions of the affects VI and VII. -/
def love (a : T) := c.joy a ∧ c.cause x a
def hate (a : T) := c.sadness a ∧ c.cause x a

def feeling (positive : Bool) := if positive then c.joy else c.sadness
def attachment (positive : Bool) := if positive then c.love x else c.hate x

theorem attachmentIff (positive : Bool) (t : T) :
    c.attachment x positive t ↔ c.feeling positive t ∧ c.cause x t := by
  cases positive <;> exact Iff.rfl

end Context
end V

namespace III

open V

/-- Compare the parts of a fixed feeling. No cardinality or
numerical intensity is needed to distinguish a strict loss. -/
def properPart (later earlier : T → Prop) :=
  (∀ t, later t → earlier t) ∧ ∃ t, earlier t ∧ ¬ later t

open Classical in
noncomputable def amount (weight : T → Nat) (part : T → Prop) : List T → Nat
  | [] => 0
  | t :: ts => (if part t then weight t else 0) + amount weight part ts

theorem amountPositive (weight : T → Nat) (part : T → Prop) (ts : List T) :
    0 < amount weight part ts ↔ ∃ t ∈ ts, part t ∧ 0 < weight t := by
  induction ts with
  | nil => simp [amount]
  | cons t ts ih =>
    rw [amount,Nat.add_pos_iff_pos_or_pos,ih]
    simp only [List.mem_cons]
    by_cases here : part t
    · rw [ite_eq_left here]
      exact ⟨fun choice => choice.elim (fun pos => ⟨t,Or.inl rfl,here,pos⟩)
        (fun ⟨a,mem,both⟩ => ⟨a,Or.inr mem,both⟩),
        by rintro ⟨a,rfl|mem,both⟩; exact Or.inl both.2; exact Or.inr ⟨a,mem,both⟩⟩
    · rw [ite_eq_right here]
      refine ⟨fun choice => ?_,?_⟩
      · obtain ⟨a,mem,both⟩ := choice.resolve_left (Nat.lt_irrefl _)
        exact ⟨a,Or.inr mem,both⟩
      · rintro ⟨a,rfl|mem,both⟩
        · exact (here both.1).elim
        · exact Or.inr ⟨a,mem,both⟩

/-- III.48. Read "wholly or in part taken away" in the proof
as withdrawing the causal idea from the indicated part of the same
joy or sadness. No exclusivity of the remaining causes is required. -/
theorem withdrawal (c : Context T P X) (d : Context T Q X) (x : X) (positive : Bool)
    (same : ∀ a, d.feeling positive a ↔ c.feeling positive a)
    (removed : T → Prop)
    (transfer : ∀ a, c.feeling positive a →
      (d.cause x a ↔ c.cause x a ∧ ¬ removed a)) :
    let before := c.attachment x positive
    let after := d.attachment x positive
    let lost := fun t => before t ∧ removed t
    (∀ t, after t ↔ before t ∧ ¬ removed t) ∧
    ((¬ ∃ t, after t) ↔ ∀ t, before t → removed t) ∧
    (properPart after before ↔ ∃ t, lost t) ∧
    ∀ weight : T → Nat, ∀ ts : List T,
      amount weight before ts = amount weight after ts + amount weight lost ts ∧
      (amount weight after ts < amount weight before ts ↔
        ∃ t ∈ ts, lost t ∧ 0 < weight t) := by
  intro before after lost
  have keep (a) : after a ↔ before a ∧ ¬ removed a := by
    unfold after before
    rw [Context.attachmentIff,Context.attachmentIff,same]
    exact ⟨fun ⟨felt,credit⟩ =>
      let h := (transfer _ felt).mp credit
      ⟨⟨felt,h.1⟩,h.2⟩, fun ⟨⟨felt,credit⟩,out⟩ =>
        ⟨felt,(transfer _ felt).mpr ⟨credit,out⟩⟩⟩
  have debit (a) (was : before a) (gone : ¬ after a) : removed a :=
    Classical.byContradiction fun no => gone ((keep a).mpr ⟨was,no⟩)
  refine ⟨keep,⟨fun none a was => debit a was (fun now => none ⟨a,now⟩),?_⟩,⟨?_,?_⟩,?_⟩
  · rintro all ⟨a,now⟩
    obtain ⟨was,kept⟩ := (keep a).mp now
    exact kept (all a was)
  · rintro ⟨_,a,was,gone⟩
    exact ⟨a,was,debit a was gone⟩
  · rintro ⟨a,was,out⟩
    exact ⟨fun t now => ((keep t).mp now).1,a,was,fun now => ((keep a).mp now).2 out⟩
  · intro weight ts
    have balance : amount weight before ts = amount weight after ts + amount weight lost ts := by
      induction ts with
      | nil => rfl
      | cons a ts ih =>
        have retained := keep a
        have gone : lost a ↔ before a ∧ removed a := Iff.rfl
        simp only [amount]
        split <;> split <;> split <;> first | omega | grind
    exact ⟨balance,by rw [balance,← amountPositive]; omega⟩

/-- III.48 for every change of causal ideas, with the feeling held
fixed. Adding a second cause can leave the first in place. Compare
lost and gained parts before inferring even the direction of change. -/
theorem p48 (c : Context T P X) (d : Context T Q X) (x : X) (positive : Bool)
    (same : ∀ a, d.feeling positive a ↔ c.feeling positive a) :
    let before := c.attachment x positive
    let after := d.attachment x positive
    let lost := fun t => c.feeling positive t ∧ c.cause x t ∧ ¬ d.cause x t
    let gained := fun t => c.feeling positive t ∧ d.cause x t ∧ ¬ c.cause x t
    ((¬ ∃ t, after t) ↔ ∀ t, c.feeling positive t → ¬ d.cause x t) ∧
    (properPart after before ↔ (∃ t, lost t) ∧ ¬ ∃ t, gained t) ∧
    (∀ weight ts, amount weight before ts + amount weight gained ts =
      amount weight after ts + amount weight lost ts) ∧
    ∀ removed : T → Prop, (∀ t, c.feeling positive t →
      (d.cause x t ↔ c.cause x t ∧ ¬ removed t)) →
      (∀ t, after t ↔ before t ∧ ¬ removed t) ∧
      ((¬ ∃ t, after t) ↔ ∀ t, before t → removed t) ∧
      (properPart after before ↔ ∃ t, before t ∧ removed t) ∧
      ∀ weight ts,
        amount weight before ts = amount weight after ts +
          amount weight (fun t => before t ∧ removed t) ts ∧
        (amount weight after ts < amount weight before ts ↔
          ∃ t ∈ ts, (before t ∧ removed t) ∧ 0 < weight t) := by
  intro before after lost gained
  have now (t) : after t ↔ c.feeling positive t ∧ d.cause x t := by
    unfold after
    rw [Context.attachmentIff,same]
  have was (t) : before t ↔ c.feeling positive t ∧ c.cause x t := c.attachmentIff _ _ _
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,withdrawal c d x positive same⟩
  · exact fun none t felt active => none ⟨t,(now t).mpr ⟨felt,active⟩⟩
  · rintro gone ⟨t,live⟩
    exact (now t).mp live |>.elim (gone t)
  · rintro ⟨sub,t,old,no⟩
    obtain ⟨felt,credit⟩ := (was t).mp old
    exact ⟨⟨t,felt,credit,fun fresh => no ((now t).mpr ⟨felt,fresh⟩)⟩,
      fun ⟨u,present,fresh,absent⟩ => absent ((was u).mp (sub u ((now u).mpr ⟨present,fresh⟩))).2⟩
  · rintro ⟨⟨t,felt,credit,no⟩,none⟩
    refine ⟨?_,t,(was t).mpr ⟨felt,credit⟩,fun fresh => no ((now t).mp fresh).2⟩
    intro u fresh
    obtain ⟨present,active⟩ := (now u).mp fresh
    exact (was u).mpr ⟨present,Classical.byContradiction fun absent => none ⟨u,present,active,absent⟩⟩
  · intro weight ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have old := was t
      have newCredit := now t
      have out : lost t ↔ c.feeling positive t ∧ c.cause x t ∧ ¬ d.cause x t := Iff.rfl
      have added : gained t ↔ c.feeling positive t ∧ d.cause x t ∧ ¬ c.cause x t := Iff.rfl
      simp only [amount]
      split <;> split <;> split <;> split <;> first | omega | grind

/-- A complete reassignment to another cause. The new idea need
not be unique, but all the accompanying descriptions can name
only the replacement. Both loss and the new attachment follow. -/
theorem replaced (c : Context T P X) (d : Context T Q X) (x y : X) (other : y ≠ x)
    (positive : Bool) (same : ∀ a, d.feeling positive a ↔ c.feeling positive a)
    (newIdea : ∀ t, c.feeling positive t → d.cause y t)
    (only : ∀ t, c.feeling positive t → ∀ p, d.withIdea t p → ∀ z, d.presents p z → z = y) :
    (¬ ∃ t, d.attachment x positive t) ∧
    ∀ t, d.attachment y positive t ↔ c.feeling positive t := by
  refine ⟨(p48 c d x positive same).1.mpr ?_,?_⟩
  · rintro t felt ⟨p,here,named⟩
    exact other (only t felt p here x named).symm
  · intro t
    rw [Context.attachmentIff,same]
    exact ⟨And.left,fun felt => ⟨felt,newIdea t felt⟩⟩

/-- The observer's picture of what the agent depends on for existence
and what determines the act. It need not agree with the actual history. -/
structure ActImage (X : Type) where
  existence : X → Prop
  action : X → Prop

namespace ActImage

variable (r : ActImage X) (x : X)

def free := (∀ y, r.existence y → y = x) ∧ ∀ y, r.action y → y = x
def compelled := ∃ y, y ≠ x ∧ r.action y

/-- The action clause of I.D7 in a particular history. No assumption
that a human agent actually satisfies the antecedent is needed. -/
def atAction {A W H Act : Type} {f : I.Frame X A W}
    (t : I.History f H Act) (w : H) (a : Act) : ActImage X where
  existence y := f.cause y x
  action y := I.Determines t w y x a

theorem necessaryImage {A W H Act : Type} {f : I.Frame X A W}
    {t : I.History f H Act} {x y : X} (under : I.ConstrainedBy t x y) (w : H) :
    ∃ a, t.acts w x a ∧ (atAction x t w a).compelled x := by
  obtain ⟨a,determined,_⟩ := (under.2.2 w).2
  exact ⟨a,determined.1,y,under.1,determined⟩

variable (c : Context T P X) (positive : Bool)

/-- Every portion has a perceived cause. A thing is credited on
some portion exactly when it is the agent or a perceived determinant.
Several things can be credited on the same portion. -/
structure Represents : Prop where
  covered : ∀ t, c.feeling positive t → ∃ y, c.cause y t
  names : ∀ y, (∃ t, c.feeling positive t ∧ c.cause y t) ↔ y = x ∨ r.action y

def exclusive (c : Context T P X) (positive : Bool) :=
  ∀ t, c.feeling positive t → ∀ y z, c.cause y t → c.cause z t → y = z

theorem allParts (shown : r.Represents x c positive) (alone : r.free x) :
    ∀ t, c.feeling positive t → c.cause x t := by
  intro t felt
  obtain ⟨y,credit⟩ := shown.covered _ felt
  have eq := ((shown.names y).mp ⟨t,felt,credit⟩).elim id (alone.2 y)
  exact eq ▸ credit

end ActImage

/-- III.49. For the same joy or sadness a free image yields the
whole attachment. A necessary image yields a proper part exactly
when some portion credited to another no longer credits the agent.
Exclusive allocation suffices but is not required. -/
theorem dividedAgency (c : Context T P X) (d : Context T Q X) (x : X) (positive : Bool)
    (same : ∀ a, d.feeling positive a ↔ c.feeling positive a)
    (simple necessary : ActImage X)
    (first : simple.Represents x c positive) (second : necessary.Represents x d positive)
    (free : simple.free x) (forced : necessary.compelled x) :
    let before := c.attachment x positive
    let after := d.attachment x positive
    (∀ t, before t ↔ c.feeling positive t) ∧
    (∀ t, after t → before t) ∧
    (properPart after before ↔ ∃ y t, y ≠ x ∧ necessary.action y ∧
      d.feeling positive t ∧ d.cause y t ∧ ¬ d.cause x t) ∧
    (ActImage.exclusive d positive → properPart after before) := by
  intro before after
  have full := simple.allParts x c positive first free
  have whole (t) : before t ↔ c.feeling positive t :=
    (c.attachmentIff x positive t).trans ⟨And.left,fun felt => ⟨felt,full t felt⟩⟩
  let removed := fun t => ¬ d.cause x t
  have change (t) (felt : c.feeling positive t) :
      d.cause x t ↔ c.cause x t ∧ ¬ removed t :=
    ⟨fun yes => ⟨full _ felt,fun no => no yes⟩,fun h => Classical.byContradiction h.2⟩
  obtain ⟨keep,_,strict,_⟩ := (p48 c d x positive same).2.2.2 removed change
  refine ⟨whole,fun t now => ((keep t).mp now).1,⟨?_,?_⟩,?_⟩
  · intro smaller
    obtain ⟨t,was,out⟩ := strict.mp smaller
    have felt := (same t).mpr ((whole t).mp was)
    obtain ⟨y,here⟩ := second.covered _ felt
    have ne : y ≠ x := fun eq => out (eq ▸ here)
    exact ⟨y,t,ne,((second.names y).mp ⟨t,felt,here⟩).resolve_left ne,felt,here,out⟩
  · rintro ⟨_,t,_,_,felt,_,out⟩
    exact strict.mpr ⟨t,(whole t).mpr ((same t).mp felt),out⟩
  · intro exclusive
    obtain ⟨y,diff,drives⟩ := forced
    obtain ⟨t,felt,other⟩ := (second.names y).mpr (Or.inr drives)
    exact strict.mpr ⟨t,(whole t).mpr ((same t).mp felt),
      fun also => diff (exclusive _ felt y x other also)⟩

end III
end Ethica.Proofs
