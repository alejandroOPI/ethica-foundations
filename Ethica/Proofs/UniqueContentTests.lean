import Ethica.Proofs.IdeaFormationTests
import Ethica.Proofs.UniqueContent

namespace Ethica.Proofs.II.UniquenessTests
open I EssenceProduction Conception Formation ProductiveNames FormationTests Uniqueness

def pair (y : Nat) := object y / 2

theorem paired : FormationLaw book (asks true) mental pair := by
  have all (x : Nat) :
      Available book.constitution (asks true) (book.constitution.essence 0) mental pair x := by
    obtain ⟨y,member,rep,can⟩ := simple true (x := 2*x) (by omega) (fun _ => rfl)
    exact ⟨y,member,by unfold pair; rw [rep]; omega,can⟩
  constructor
  · intro s sub
    rw [Witness.only sub]
    exact ⟨3,all 3⟩
  · intro s sub
    rw [Witness.only sub]
    rintro a x _ _ ⟨_,rfl⟩ _ _
    exact ⟨input x,rfl,all _⟩
  intro s sub
  rw [Witness.only sub]
  rintro a x _ mode ⟨_,rfl⟩ _ i represented
  obtain ⟨mem,eq⟩ := represents (2*x)
  have ne : idea (2*x) ≠ 2 := by unfold idea; split <;> omega
  refine ⟨idea (2*x),mem,by unfold pair; rw [eq]; omega,fun _ _ => ⟨mem,fun _ => rfl⟩,?_⟩
  intro g name ks offers _
  exact ⟨False,fun k _ => by simp [asks,ne]⟩

def starts (y : Nat) :=
  mental y ∧ pair y = 0 ∧ Necessary frame y ∧ (∀ w, Acting live w y) ∧
  (∀ x, ∃ z, Unfolds book (asks true) (book.constitution.essence 0) mental pair y x z) ∧
  ManyWays (Content system mental pair y) (frame.has 0)

theorem double :
    starts 2 ∧ starts 3 ∧ (2 : Nat) ≠ 3 ∧ Discernible frame := by
  obtain ⟨g,a,i,r,_,_,each,many⟩ := II.p3 ground system book concepts access.presentations
    access.inherits thoughts coherent (separates growth) pair paired calendar enacts closed
  have zero := Witness.only r.1.1.1
  subst g
  have both (y) (mem : mental y) (eq : pair y = 0)
      (can : Proof book.constitution (asks true) (book.constitution.essence 0) y) : starts y := by
    obtain ⟨necessary,acts⟩ := Formation.live ground system book calendar enacts closed r can
    refine ⟨mem,eq,necessary,acts,?_,?_⟩
    · intro x
      obtain ⟨b,der⟩ := (coverageIff ground).mp book.coverage x
      exact generate mem can (eq.symm ▸ r) (paired.product _ Witness.sub) der
    have same : Content system mental pair y = Content system mental pair (i 0) := by
      funext z b
      simp only [Formation.Content,eq,(each 0).2.1]
    rw [same]
    exact many actualGrowth
  obtain ⟨j,hj⟩ := select ground canForm r
  have unique (y) (mem : mental y) (k) (eq : object y = k) : y = idea k := by
    unfold mental at mem
    unfold object at eq
    unfold idea
    split at eq <;> split <;> omega
  have can (k) : Proof book.constitution (asks true) (book.constitution.essence 0) (idea k) :=
    unique _ (hj k).1 k (hj k).2.1 ▸ (hj k).2.2.1
  exact ⟨both 2 (.inr rfl) rfl (can 1),both 3 (.inl rfl) rfl (can 0),by decide,
    Witness.labelTests rfl⟩

def claims (o : Nat → Nat) (y : Nat) := frame.has (o y)

theorem appears (u) : book.constitution.components u = I.Appears Eq u := by
  change u = I.Appears Eq u
  exact funext fun a => propext ⟨fun h => ⟨a,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩

theorem truthful (o : Nat → Nat) (y) (_ : mental y) (_ : Substance frame (o y)) :
    Intellect.Account Eq Whole (book.constitution.essence (o y)) (claims o y) :=
  ⟨fun _ => id,fun _ _ => id⟩

theorem original :
    Separates mental object (claims object) ∧
    ∃ b, Full frame mental object b ∧ Necessary frame b ∧
      (∀ y, Full frame mental object y → y = b) ∧
      ManyWays (Formation.Content system mental object b) (frame.has 0) := by
  have separate : Separates mental object (claims object) := by
    intro y z left right eq _
    unfold mental at left right
    unfold object at eq
    repeat' split at eq
    all_goals omega
  obtain ⟨g,b,r,full,nec,_,_,_,_,many,num⟩ := II.p4 ground system book concepts access.presentations
    access.inherits thoughts coherent (separates growth) object canForm calendar enacts closed
    Eq appears (claims object) (truthful object) separate
  have zero := Witness.only r.1.1.1
  rw [zero] at many
  exact ⟨separate,b,full,nec,num,many actualGrowth⟩

/-- The same I.25 account, the same mechanism, the same claims about
the source, and two distinct ideas from which every derivation starts. -/
theorem twoIdeas :
    Full frame mental pair 2 ∧ Full frame mental pair 3 ∧
    claims pair 2 = claims pair 3 ∧ Intellect.Expressed Eq Whole (frame.has 0) (claims pair 2) ∧
    Formation.Content system mental pair 2 = Formation.Content system mental pair 3 ∧
    starts 2 ∧ starts 3 ∧ Discernible frame ∧ ¬ Separates mental pair (claims pair) := by
  obtain ⟨g,b,r,_,_,_,all⟩ := sameAccount ground system book concepts access.presentations
    access.inherits thoughts coherent (separates growth) pair paired calendar enacts closed
    Eq appears (claims pair) (truthful pair)
  have zero := Witness.only r.1.1.1
  subst g
  obtain ⟨left,right,ne,disc⟩ := double
  have one : Full frame mental pair 2 := ⟨left.1,fun _ => .inl rfl⟩
  have two : Full frame mental pair 3 := ⟨right.1,fun _ => .inl rfl⟩
  obtain ⟨_,_,l,expressed,_,lc,_⟩ := all _ one
  obtain ⟨_,_,r,_,_,rc,_⟩ := all _ two
  exact ⟨one,two,l.trans r.symm,expressed,lc.trans rc.symm,left,right,disc,
    fun sep => ne (sep 2 3 one.1 two.1 rfl (l.trans r.symm))⟩

/-- In the original account even a thought of a mode has infinitely
many distinct consequences with new attributes. It misses substance. -/
theorem manyOnly :
    mental 2 ∧ ManyWays (Formation.Content system mental object 2) (frame.has 0) ∧
      ¬ Full frame mental object 2 := by
  refine ⟨.inr rfl,?_,fun all => ?_⟩
  · refine ⟨fun j => j+1,fun j => idea (3*j+1),fun _ _ eq => Nat.succ.inj eq,?_,?_,?_⟩
    · intro j k eq
      have same := congrArg object eq
      rw [(represents _).2,(represents _).2] at same
      omega
    · intro j
      refine ⟨.inl rfl,?_,(represents _).1,?_⟩
      · rw [(represents _).2]
        exact .inr (by omega)
      rw [(represents _).2]
      exact .inr (show V.channel (3*j+1) = j+1 by unfold V.channel; split <;> omega)
    intro i j earlier hit
    have eq := hit.2.2
    rw [(represents _).2] at eq
    change 3*j+1 = 0 ∨ V.channel (3*j+1) = i+1 at eq
    unfold V.channel at eq
    split at eq <;> omega
  have eq := Witness.sub.2 _ (all.2 0)
  exact (by decide : object 2 ≠ 0) eq

end Ethica.Proofs.II.UniquenessTests
