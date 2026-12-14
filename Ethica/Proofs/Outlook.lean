import Ethica.Proofs.Loss

namespace Ethica.Proofs.III

open PartIII Affect
variable {X F : Type}

/-- A question at level k asks whether the pictured body still
admits k distinct modifications. By II.14 these are tests of power.
The list indexes separately counted occasions for picturing it. -/
def crosses (tests : List Nat) (lo hi : Nat) :=
  ∃ k ∈ tests, lo < k ∧ k ≤ hi

theorem crossed (tests : List Nat) (lo hi : Nat) (h : crosses tests lo hi) : lo < hi := by
  obtain ⟨_,_,lt,le⟩ := h
  exact Nat.lt_of_lt_of_le lt le

theorem fitsIffCount {A : Type} {items : A → Prop} {n : Nat}
    (count : Capacity items n) (k : Nat) : Fits items k ↔ k ≤ n := by
  refine ⟨count.2 k,fun le => ?_⟩
  obtain ⟨f,present,distinct⟩ := count.1
  exact ⟨fun i => f (Fin.castLE le i),fun i => present _,fun {_ _} eq =>
    Fin.ext (congrArg (fun j : Fin n => j.val) (distinct eq))⟩

/-- No numerical oracle is needed for a mark. A witness consists
of k distinct available modifications of the pictured body. -/
theorem Disposition.test (d : Disposition F) (s : F → Prop) (k : Nat) :
    Fits (d.available s) k ↔ k ≤ d.number s :=
  fitsIffCount (d.a.countBody _) k

theorem Disposition.newTest (d : Disposition F) (s t : F → Prop) (tests : List Nat) :
    crosses tests (d.number s) (d.number t) ↔
      ∃ k ∈ tests, ¬ Fits (d.available s) k ∧ Fits (d.available t) k := by
  simp only [crosses,d.test,Nat.not_le]

/-- A change in the represented body's repertoire is also a change
in what the represented mind can register. -/
theorem Disposition.newIdeas (d : Disposition F) (s t : F → Prop) (tests : List Nat) :
    crosses tests (d.number s) (d.number t) ↔
      ∃ k ∈ tests, ¬ Fits (d.a.observer (d.state s)).sees k ∧
        Fits (d.a.observer (d.state t)).sees k := by
  have paired (input : F → Prop) (k : Nat) :
      Fits (d.available input) k ↔ Fits (d.a.observer (d.state input)).sees k :=
    reflectedCapacity d.a.ground _ (d.a.reports _) k
  rw [d.newTest]
  simp only [paired]

/-- Each occasion contributes the viewer's repertoire for the
present or excluded image. We assume disjoint repertoires across
occasions. The observer's mental scale can be nonlinear. -/
def slots (off on n : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (if k ≤ n then on else off) + slots off on n ks

theorem slotOrder {off on : Nat} (up : off < on) (a b : Nat) (tests : List Nat) :
    slots off on a tests < slots off on b tests ↔ crosses tests a b := by
  induction tests generalizing a b with
  | nil => simp [slots,crosses]
  | cons k ks ih =>
    have split : crosses (k :: ks) a b ↔ (a < k ∧ k ≤ b) ∨ crosses ks a b := by
      simp only [crosses,List.mem_cons]
      constructor
      · rintro ⟨j,rfl|mem,ok⟩
        · exact Or.inl ok
        · exact Or.inr ⟨j,mem,ok⟩
      · rintro (ok|⟨j,mem,ok⟩)
        · exact ⟨k,Or.inl rfl,ok⟩
        · exact ⟨j,Or.inr mem,ok⟩
    rw [split,← ih a b,slots,slots]
    have forward := fun h => crossed ks a b ((ih a b).mp h)
    have backward := fun h => crossed ks b a ((ih b a).mp h)
    split <;> split <;> omega

theorem pairedSlots (x y n : Nat) (tests : List Nat) :
    slots x y n tests + slots y x n tests = tests.length * (x+y) := by
  induction tests with
  | nil => simp [slots]
  | cons k ks ih =>
    rw [slots,slots,List.length_cons,Nat.succ_mul]
    split <;> omega

theorem reverseSlots {off on : Nat} (down : on < off) (a b : Nat) (tests : List Nat) :
    slots off on b tests < slots off on a tests ↔ crosses tests a b := by
  rw [← slotOrder down]
  have := pairedSlots off on a tests
  have := pairedSlots off on b tests
  omega

/-- Enumeration without counting the same modification twice. -/
def ListsAll {A : Type} (p : A → Prop) (n : Nat) :=
  ∃ f : Fin n → A, Function.Injective f ∧ ∀ x, p x ↔ ∃ i, f i = x

theorem listCapacity {A : Type} (p : A → Prop) (n : Nat) : ListsAll p n ↔ Capacity p n := by
  constructor
  · rintro ⟨f,inj,all⟩
    refine ⟨⟨f,fun i => (all _).mpr ⟨i,rfl⟩,inj⟩,?_⟩
    rintro k ⟨g,ok,unique⟩
    have distinct : ((List.finRange k).map g).Nodup :=
      List.Pairwise.map _ (fun _ _ ne eq => ne (unique eq)) (List.nodup_finRange k)
    have sub : (List.finRange k).map g ⊆ (List.finRange n).map f := by
      intro x h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,eq⟩ := (all _).mp (ok i)
      exact List.mem_map.mpr ⟨j,List.mem_finRange j,eq⟩
    simpa using distinct.length_le_of_subset sub
  · rintro ⟨⟨f,ok,unique⟩,bound⟩
    refine ⟨f,unique,fun x => ⟨fun yes => ?_,?_⟩⟩
    · apply Classical.byContradiction
      intro absent
      let more : Fin (n+1) → A := Fin.cases x f
      refine Nat.not_succ_le_self n (bound _ ⟨more,?_,?_⟩)
      · intro i
        cases i using Fin.cases
        · exact yes
        · exact ok _
      · intro i j eq
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [more] at eq ⊢
        · exact (absent ⟨_,eq.symm⟩).elim
        · exact (absent ⟨_,eq⟩).elim
        · exact unique eq
    · rintro ⟨_,rfl⟩
      exact ok _

/-- The test index distinguishes two separate occasions even when
the same movement is available on each occasion. -/
def occasions (c : Scene X) (n : Nat) : List Nat → Nat × c.a.Entity → Prop
  | [], _ => False
  | k :: _, (0,u) => c.activity (c.option (decide (k ≤ n))) u
  | _ :: ks, (i+1,u) => occasions c n ks (i,u)

theorem countOccasions (c : Scene X) (n : Nat) (qs : List Nat) :
    Capacity (occasions c n qs)
      (slots (c.a.events (c.option false)) (c.a.events (c.option true)) n qs) := by
  rw [← listCapacity]
  induction qs with
  | nil =>
    refine ⟨Fin.elim0,fun {i} => Fin.elim0 i,fun _ => ⟨False.elim,?_⟩⟩
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  | cons k ks ih =>
    let a := c.option (decide (k ≤ n))
    let m := c.a.events a
    let t := slots (c.a.events (c.option false)) (c.a.events (c.option true)) n ks
    have eq : (if k ≤ n then c.a.events (c.option true) else c.a.events (c.option false)) = m := by
      by_cases h : k ≤ n <;> simp [h,m,a]
    rw [slots,eq]
    obtain ⟨f,one,head⟩ := (listCapacity (c.activity a) m).mpr (c.a.countBody a)
    obtain ⟨g,two,tail⟩ := ih
    let shift (p : Nat × c.a.Entity) := (p.1+1,p.2)
    let both : Fin (m+t) → Nat × c.a.Entity :=
      Fin.addCases (fun i => (0,f i)) (fun j => shift (g j))
    change ListsAll _ (m+t)
    refine ⟨both,?_,?_⟩
    · intro i j h
      cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [both,shift] at h ⊢
      · exact congrArg (Fin.castAdd t) (one h)
      · exact congrArg (Fin.natAdd m) (two (Prod.ext h.1 h.2))
    · rintro ⟨(_|i),u⟩
      · constructor
        · intro has
          obtain ⟨j,hit⟩ := (head u).mp has
          exact ⟨Fin.castAdd t j,by simp [both,hit]⟩
        · rintro ⟨j,h⟩
          cases j using Fin.addCases <;> simp [both,shift] at h
          exact (head u).mpr ⟨_,h⟩
      · constructor
        · intro has
          obtain ⟨j,hit⟩ := (tail (i,u)).mp has
          exact ⟨Fin.natAdd m j,by simp [both,hit,shift]⟩
        · rintro ⟨j,h⟩
          cases j using Fin.addCases <;> simp [both,shift] at h
          exact (tail (i,u)).mpr ⟨_,Prod.ext h.1 h.2⟩

/-- A finite set of questions can miss a real increase, including
one occurring entirely above its highest threshold. -/
structure Outlook (X : Type) where
  c : Scene X
  tests : List Nat

namespace Outlook

variable (v : Outlook X)

def present := v.c.a.events (v.c.option true)
def absent := v.c.a.events (v.c.option false)
def power (n : Nat) := v.c.a.mental (slots v.absent v.present n v.tests)
def prior (love : Bool) :=
  (v.c.attitude (v.c.option true)).attachment v.c.object love ()

def resolves (d : Disposition F) :=
  ∀ s t, d.number s < d.number t →
    ∃ k ∈ v.tests, ¬ Fits (d.available s) k ∧ Fits (d.available t) k

def reaction (d : Disposition F) (s : F → Prop) : Affect :=
  let start := v.power (d.number (fun _ => False))
  let finish := v.power (d.number s)
  ⟨finish - start,start - finish⟩

theorem loves (love : v.prior true) (fixed : v.c.noReplacement) :
    v.c.affirms ∧ v.absent < v.present := by
  have news := lovedOption v.c _ love (v.c.sameActivity _)
  have pain := (news.2.2.2.2 fixed false).2.mpr rfl
  have drop := (v.c.transitionIff _ _).2.mp pain
  exact ⟨news.1,(scaleComparison v.c.a.bodyScale _ _).mp drop⟩

theorem hates (hate : v.prior false) (restored : v.c.restores) :
    v.c.denies ∧ v.present < v.absent := by
  have news := hatedOption v.c _ hate (v.c.sameActivity _) restored
  have relief := (news.2.2 false).mpr news.1.2.2
  have gain := (v.c.transitionIff _ _).1.mp relief
  exact ⟨news.1,(scaleComparison v.c.a.bodyScale _ _).mp gain⟩

/-- Recover the score of a condition from any exact enumeration
of the viewer's available responses across the questions. -/
theorem measured (n k : Nat) (count : Capacity (occasions v.c n v.tests) k) :
    v.power n = v.c.a.mental k := by
  have total := countOccasions v.c n v.tests
  have eq := Nat.le_antisymm (count.2 _ total.1) (total.2 _ count.1)
  exact congrArg _ eq

def expands (a b : Nat) :=
  ∃ k, ¬ Fits (occasions v.c a v.tests) k ∧ Fits (occasions v.c b v.tests) k

theorem extra (a b : Nat) : v.power a < v.power b ↔ v.expands a b := by
  have test (x k : Nat) : Fits (occasions v.c x v.tests) k ↔
      k ≤ slots v.absent v.present x v.tests :=
    fitsIffCount (countOccasions v.c x v.tests) k
  unfold power expands
  rw [scaleComparison v.c.a.mindScale]
  simp only [test,Nat.not_le]
  exact ⟨fun lt => ⟨_,lt,Nat.le_refl _⟩,by rintro ⟨_,lt,le⟩; exact Nat.lt_of_lt_of_le lt le⟩

theorem increasing (up : v.absent < v.present) (a b : Nat) :
    v.power a < v.power b ↔ crosses v.tests a b :=
  (scaleComparison v.c.a.mindScale _ _).trans (slotOrder up a b _)

theorem decreasing (down : v.present < v.absent) (a b : Nat) :
    v.power b < v.power a ↔ crosses v.tests a b :=
  (scaleComparison v.c.a.mindScale _ _).trans (reverseSlots down a b _)

/-- Both positive and negative components compare changes from
the same starting state. -/
def follows (d : Disposition F) (love : Bool) :=
  (∀ s, (0 < (toward love (v.reaction d s)).joy ↔ 0 < (d.change s).joy) ∧
        (0 < (toward love (v.reaction d s)).pain ↔ 0 < (d.change s).pain)) ∧
  ∀ s t,
    ((toward love (v.reaction d s)).joy < (toward love (v.reaction d t)).joy ↔
      (d.change s).joy < (d.change t).joy) ∧
    ((toward love (v.reaction d s)).pain < (toward love (v.reaction d t)).pain ↔
      (d.change s).pain < (d.change t).pain)

theorem direction (d : Disposition F) (s t : F → Prop) :
    d.a.mind (d.state s) < d.a.mind (d.state t) ↔ d.number s < d.number t :=
  (parallelScales d.a _ _).1.symm.trans (scaleComparison d.a.bodyScale _ _)

def compares (d : Disposition F) (love : Bool) :=
  ∀ s t, (if love then v.power (d.number s) < v.power (d.number t)
          else v.power (d.number t) < v.power (d.number s)) ↔
    d.a.mind (d.state s) < d.a.mind (d.state t)

theorem fullIff (d : Disposition F) (love : Bool) :
    v.follows d love ↔ v.compares d love := by
  let base := fun _ : F => False
  constructor
  · rintro ⟨_,order⟩ s t
    have a := order s t
    have b := order t s
    cases love <;>
      simp only [reaction,Disposition.change,toward,reverse,ite_true,Bool.false_eq_true,
        ite_false] at a b ⊢ <;> omega
  · intro order
    constructor
    · intro s
      have a := order base s
      have b := order s base
      cases love <;>
        simp only [base,reaction,Disposition.change,toward,reverse,ite_true,Bool.false_eq_true,
          ite_false] at a b ⊢ <;> omega
    · intro s t
      have a := order base t
      have b := order t base
      have f := order s t
      have g := order t s
      cases love <;>
        simp only [base,reaction,Disposition.change,toward,reverse,ite_true,Bool.false_eq_true,
          ite_false] at a b f g ⊢ <;> omega

theorem resolution (d : Disposition F) (love : Bool)
    (order : ∀ a b, (if love then v.power a < v.power b else v.power b < v.power a) ↔
      crosses v.tests a b) :
    v.follows d love ↔ v.resolves d := by
  rw [v.fullIff]
  unfold compares resolves
  simp only [order,direction,← d.newTest]
  exact ⟨fun all s t => (all s t).mpr,fun all s t => ⟨crossed _ _ _,all s t⟩⟩

end Outlook

theorem outlookLove (v : Outlook X) (love : v.prior true) (fixed : v.c.noReplacement)
    (d : Disposition F) :
    v.c.affirms ∧
    (∀ a b, v.power a < v.power b ↔ crosses v.tests a b) ∧
    (∀ s t, v.expands (d.number s) (d.number t) ↔
      ∃ k ∈ v.tests, ¬ Fits (d.available s) k ∧ Fits (d.available t) k) ∧
    (v.follows d true ↔ v.resolves d) := by
  obtain ⟨effort,up⟩ := v.loves love fixed
  refine ⟨effort,v.increasing up,fun s t => ?_,v.resolution d true (v.increasing up)⟩
  rw [← v.extra,v.increasing up,d.newTest]

theorem outlookHate (v : Outlook X) (hate : v.prior false) (restored : v.c.restores)
    (d : Disposition F) :
    v.c.denies ∧
    (∀ a b, v.power b < v.power a ↔ crosses v.tests a b) ∧
    (∀ s t, v.expands (d.number t) (d.number s) ↔
      ∃ k ∈ v.tests, ¬ Fits (d.available s) k ∧ Fits (d.available t) k) ∧
    (v.follows d false ↔ v.resolves d) := by
  obtain ⟨effort,down⟩ := v.hates hate restored
  refine ⟨effort,v.decreasing down,fun s t => ?_,v.resolution d false (v.decreasing down)⟩
  rw [← v.extra,v.decreasing down,d.newTest]

end Ethica.Proofs.III
