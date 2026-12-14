import Ethica.Proofs.Attributes
import Ethica.Proofs.Growth
import Ethica.Proofs.AspectTests

namespace Ethica.Proofs.I.AttributeTests
open Witness

/-- Each inventory contains the chosen attribute and all but finitely
many aids. Dropping one aid at a time will never produce the singleton. -/
def cofinite (a : Nat) (u : Nat → Prop) := u a ∧ ∃ xs : List Nat, ∀ c, c ∉ xs → u c

theorem cofiniteTest :
    Exchangeable frame id cofinite ∧ Omission frame id cofinite ∧
    (∀ a, Combine (cofinite a)) ∧
    (∀ a (u v : Nat → Prop), (∀ c, u c → v c) → cofinite a u → cofinite a v) ∧
    (∀ a c, Indispensable (cofinite a) c → c = a) ∧
    (∀ a, ¬ cofinite a (fun c => c = a)) := by
  have exchange : Exchangeable frame id cofinite := by
    rintro s a _ _ _ perm inv fixed u ⟨yes,xs,cof⟩
    change perm a = a at fixed
    refine ⟨by simpa [fixed] using yes,xs.map perm,?_⟩
    intro c free
    exact cof _ (fun mem => free (List.mem_map.mpr ⟨perm c,mem,inv c⟩))
  have omits : Omission frame id cofinite := by
    intro s a _ _
    refine ⟨fun c => c ≠ a+1,⟨by omega,[a+1],by simp⟩,a+1,Nat.succ_ne_self _,fun h => h rfl⟩
  refine ⟨exchange,omits,?_,?_,fun a => (p10 frame id cofinite exchange omits sub
    (show frame.has 0 a from Or.inl rfl)).1,?_⟩
  · rintro a u v ⟨h,xs,yes⟩ ⟨k,ys,ok⟩
    exact ⟨⟨h,k⟩,xs ++ ys,fun c free =>
      ⟨yes c (fun mem => free (List.mem_append.mpr (Or.inl mem))),
       ok c (fun mem => free (List.mem_append.mpr (Or.inr mem)))⟩⟩
  · rintro a u v keep ⟨yes,xs,cof⟩
    exact ⟨keep _ yes,xs,fun _ h => keep _ (cof _ h)⟩
  · rintro a ⟨_,xs,cof⟩
    have bound (c : Nat) (h : c ∈ xs) : c ≤ xs.sum := by
      clear cof
      induction xs with
      | nil => simp at h
      | cons b rest ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | mem
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)
    have eq := cof (xs.sum+a+1) (fun h => by have := bound _ h; omega)
    omega

/-- Distinct concepts of a single substance may still depend on
one another. D3 by itself concerns a distinct *thing*. -/
def linked (a : Nat) (u : Nat → Prop) := u a ∧ u (a+1)

theorem sameBearer :
    Ground frame ∧ Omission frame id linked ∧ ¬ Exchangeable frame id linked ∧
    frame.has 0 0 ∧ frame.has 0 1 ∧ Indispensable (linked 0) 1 ∧
    ¬ ∃ y, y ≠ 0 ∧ AttributeNeeds frame 0 y := by
  have omits : Omission frame id linked := fun _ a _ _ =>
    ⟨fun c => c ≤ a+1,⟨by omega,by omega⟩,a+2,by simp,by simp⟩
  refine ⟨ground,omits,?_,Or.inl rfl,Or.inl rfl,fun _ h => h.2,
    noOtherConcept frame sub (Or.inl rfl)⟩
  intro exchange
  exact Nat.one_ne_zero ((p10 frame id linked exchange omits sub
    (show frame.has 0 0 from Or.inl rfl)).1 1 (fun _ h => h.2))

end Ethica.Proofs.I.AttributeTests

namespace Ethica.Proofs.II.Tests
open I I.Witness V

/-- The attribute needs its own concept and some other aid. The mode
must choose between an unnamed concept and a reference to thing 1. -/
def flexible : Concepts frame products.express (Option Nat) where
  name := some
  conceive a u := u (.inl (some a)) ∧ ∃ c, c ≠ .inl (some a) ∧ u c
  form x u := u (.inl (some (channel x))) ∧ (u (.inl none) ∨ u (.inr (.inl 1)))

theorem flexiblePass : Passage flexible := by
  refine ⟨⟨flexible.conceive,fun _ _ => id,?_,?_⟩,?_,fun _ _ _ _ _ h => Option.some.inj h⟩
  · rintro s a _ _ _ perm inv fixed u ⟨yes,c,ne,used⟩
    change perm (.inl (some a)) = .inl (some a) at fixed
    refine ⟨by simpa only [fixed] using yes,perm c,?_,by simpa only [inv] using used⟩
    intro eq
    exact ne ((inv c).symm.trans ((congrArg perm eq).trans fixed))
  · intro _ a _ _
    exact ⟨fun c => c = key flexible a ∨ c = .inl none,
      ⟨Or.inl rfl,.inl none,by simp,Or.inr rfl⟩,.inr (.inl 1),by simp [key],by simp [key]⟩
  · intro x a _ expr c need u formed
    change channel x = a at expr
    subst a
    have left := need (fun b => b = key flexible (channel x) ∨ b = .inl none)
      ⟨Or.inl rfl,Or.inl (Or.inr rfl)⟩
    have right := need (fun b => b = key flexible (channel x) ∨ b = .inr (.inl 1))
      ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩
    rcases left with rfl | rfl
    · exact formed.1
    · simp [key,flexible] at right

def flexCause : ExplanationBy flexible where
  via role x := role = .inl (channel x)
  coverage _ _ _ _ _ := ⟨_,rfl⟩
  a4 _ _ eq := by subst_vars; exact fun _ h => h.1

theorem noSingleton :
    Passage flexible ∧ ¬ Transfer flexible ∧
    (∀ a, ¬ flexible.conceive a (fun c => c = key flexible a)) ∧
    (∀ x, ¬ flexible.form x (fun c => c = key flexible (channel x))) := by
  refine ⟨flexiblePass,?_,?_,?_⟩
  · intro law
    have mode : ¬ Substance frame 1 := fun s => Nat.one_ne_zero (only s)
    have impossible := law 1 1 mode rfl (fun c => c = key flexible 1 ∨ c = .inr (.inl 2))
      ⟨Or.inl rfl,.inr (.inl 2),by simp,Or.inr rfl⟩
    simp [key,flexible] at impossible
  · rintro _ ⟨_,_,ne,eq⟩
    exact ne eq
  · simp [key,flexible]

theorem flexibleModel :
    (∃ g a b, Root frame g ∧
      AttributeOf flexible g (fun x => ∃ obj, x = encode obj) (some 0) a ∧
      AttributeOf flexible g (fun x => x = observer.body) (some 1) b ∧ a ≠ b) ∧
    (∀ obj, flexCause.via (.inl 0) (encode obj) ∧ ¬ flexCause.via (.inr obj) (encode obj)) ∧
    ¬ III.AspectCause presentation flexCause.toRoles observer.body observer.mind ∧
    ¬ III.AspectCause presentation flexCause.toRoles observer.mind observer.body := by
  have mental (y obj) (eq : y = encode obj) :
      ¬ Substance frame y ∧ Requires flexible y (.inl (some 0)) := by
    subst y
    exact ⟨(ideaMode obj).1,fun u h => (ideaMode obj).2 u h.1⟩
  refine ⟨II.twoByRecognition ground products.articulate flexible flexiblePass
    ⟨⟨_,.inl 0,rfl⟩,fun _ ⟨obj,eq⟩ => mental _ obj eq⟩
    ⟨⟨_,rfl⟩,?_⟩ (by decide),?_,
    III.viaAspect observer ground flexCause.toRoles flexiblePass (fun x => (ideaMode (.inl x)).1)
      (fun _ _ => rfl)⟩
  · rintro _ rfl
    exact ⟨fun s => Nat.one_ne_zero (only s),fun _ h => h.1⟩
  · obtain ⟨_,a,_,_,eq,result⟩ := II.fromRepresentations ground products.articulate products.efficacy flexible flexiblePass flexCause
      (fun y obj => y = encode obj) (some 0) (fun _ => ⟨_,rfl⟩) mental
    have zero : a = 0 := Option.some.inj eq
    subst a
    intro obj
    obtain ⟨_,via,no⟩ := result _ obj rfl
    exact ⟨(via _).mpr rfl,no⟩

theorem mixedCost : ¬ Inherits mixed := by
  intro yes
  have h := yes 1 1 (fun s => Nat.one_ne_zero (only s)) rfl (.inl none)
    (fun _ hit => hit.2.1) (fun c => c = key mixed 1) rfl
  cases h

/-- Two different expressed attributes can have the same name.
Even complete transfer of inventories then fails to identify one
attribute for all members of a family. -/
def collapsed : Concepts frame products.express Unit where
  name _ := ()
  conceive _ u := u (.inl ())
  form _ u := u (.inl ())

theorem ambiguous :
    Transfer collapsed ∧ Presentations collapsed ∧ ¬ Recognizes collapsed ∧
    Particulars collapsed (fun x => x = 1 ∨ x = 3) () ∧
    ¬ ∃ g a, AttributeOf collapsed g (fun x => x = 1 ∨ x = 3) () a := by
  refine ⟨fun _ _ _ _ _ h => h,⟨collapsed.conceive,fun _ _ => id,?_,?_⟩,?_,
    ⟨⟨1,Or.inl rfl⟩,?_⟩,?_⟩
  · intro _ _ _ _ _ perm _ fixed u h
    change u (perm (.inl ()))
    exact (show perm (.inl ()) = .inl () from fixed).symm ▸ h
  · exact fun _ a _ _ => ⟨fun c => c = .inl (),rfl,.inr (.inr a),by simp [key],by simp⟩
  · exact fun h => Nat.zero_ne_one (h 1 1 (fun s => Nat.one_ne_zero (only s)) rfl 0 rfl)
  · intro x member
    exact ⟨fun s => by have := only s; omega,fun _ h => h⟩
  · rintro ⟨g,a,_,_,_,_,all⟩
    have one : 1 = a := ((all 1 (Or.inl rfl)).2 1).mp rfl
    have zero : 0 = a := ((all 3 (Or.inr rfl)).2 0).mp rfl
    exact Nat.zero_ne_one (zero.trans one.symm)

/-- A profile may use only one channel. Two unused attributes then
share a name without ambiguity about the channel in use. -/
def monochrome : Production frame where
  express _ a := a = 0
  articulate _ _ _ _ := ⟨0,rfl⟩
  efficacy _ _ _ s _ _ := Or.inl (only s)

def sharedName : Concepts frame monochrome.express Nat where
  name a := if a = 0 then 0 else 1
  conceive a u := u (.inl (if a = 0 then 0 else 1))
  form _ u := u (.inl 0)

theorem unusedNames :
    Passage sharedName ∧ ¬ Function.Injective sharedName.name ∧
    ∃ g a, Root frame g ∧ AttributeOf sharedName g (fun x => x = 1) 0 a := by
  have pass : Passage sharedName := by
    refine ⟨⟨sharedName.conceive,fun _ _ => id,?_,?_⟩,inheritsOfTransfer _ ?_,?_⟩
    · intro _ a _ _ _ perm _ fixed u h
      change u (perm (key sharedName a))
      rw [fixed]
      exact h
    · exact fun _ a _ _ => ⟨fun c => c = key sharedName a,rfl,.inr (.inr a),
        by simp [key],by simp [key]⟩
    · intro x a _ eq u h
      change a = 0 at eq
      subst a
      exact h
    · intro x a _ eq b same
      change a = 0 at eq
      subst a
      by_cases zero : b = 0
      · exact zero
      · simp [sharedName,zero] at same
  refine ⟨pass,fun inj => (by decide : (1 : Nat) ≠ 2) (inj rfl),byRecognition ground monochrome.articulate sharedName pass ?_⟩
  refine ⟨⟨1,rfl⟩,?_⟩
  rintro _ rfl
  exact ⟨fun s => Nat.one_ne_zero (only s),fun _ h => h⟩

/-- Give one role to the body but none to the mind, even though both
are produced. The exclusion used by III.2 still applies. -/
def incomplete : Roles basis where
  via role x := x = observer.body ∧ role = .inl (channel x)
  a4 role x used := explanation.a4 role x used.2

theorem missingRole :
    incomplete.via (.inl 1) observer.body ∧ frame.cause 0 observer.mind ∧
    (¬ ∃ e : ExplanationBy basis, e.toRoles = incomplete) ∧
    ¬ III.AspectCause presentation incomplete observer.body observer.mind ∧
    ¬ III.AspectCause presentation incomplete observer.mind observer.body := by
  refine ⟨⟨rfl,rfl⟩,Or.inl rfl,?_,III.viaAspect observer ground incomplete passage
    (fun x => (ideaMode (.inl x)).1) (fun _ _ => rfl)⟩
  rintro ⟨e,same⟩
  obtain ⟨role,via⟩ := e.coverage 0 observer.mind sub (Or.inl rfl) (ideaMode (.inl 1)).1
  rw [same] at via
  exact (by decide : (6 : Nat) ≠ 1) via.1

open I.GrowthTests

/-- Preserve the expression channels but change the causal order.
Every object causes only itself. Both attributes can still be identified. -/
def separate : Concepts reflexive products.express Nat where
  name := id
  conceive a u := u (.inl a)
  form x u := u (.inl (channel x))

theorem separateCauses :
    Ground reflexive ∧ Articulate reflexive products.express ∧ Passage separate ∧
    (∃ g a b, Root reflexive g ∧ AttributeOf separate g (· = 3) 0 a ∧
        AttributeOf separate g (· = 1) 1 b ∧ a ≠ b) ∧
    ¬ Efficacy reflexive products.express ∧
    ¬ ∃ g, Root reflexive g ∧ ∀ x a, ¬ Substance reflexive x →
      products.express x a → reflexive.cause g x := by
  have h := withoutEfficacy.1
  have art : Articulate reflexive products.express := fun x _ _ _ => ⟨channel x,rfl⟩
  have pass : Passage separate := by
    apply formerPassage separate _ (fun _ _ _ _ _ => rfl) (fun _ _ eq => eq)
    intro x a _ via u ok
    change channel x = a at via
    subst a
    exact ok
  have mode : ¬ Substance reflexive 1 := fun s => Nat.one_ne_zero (only s)
  refine ⟨h,art,pass,II.twoByRecognition h art separate pass ⟨⟨_,rfl⟩,?_⟩ ⟨⟨_,rfl⟩,?_⟩
    Nat.zero_ne_one,?_,?_⟩
  · rintro _ rfl
    exact ⟨fun s => (by decide : (3 : Nat) ≠ 0) (only s), fun _ ok => ok⟩
  · rintro _ rfl
    exact ⟨mode,fun _ ok => ok⟩
  · intro law
    exact Nat.zero_ne_one (law 0 1 1 sub (Or.inl rfl) rfl)
  · rintro ⟨g,r,all⟩
    exact Nat.zero_ne_one ((only r.1.1.1).symm.trans (all 1 1 mode rfl))

end Ethica.Proofs.II.Tests
