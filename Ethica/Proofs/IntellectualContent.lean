import Ethica.Proofs.Attributes

namespace Ethica.Proofs.I

/-! I.30. D4 concerns what is perceived as constituting an essence.
An intellectual description can require several constituents. We
compare partial accounts of a fixed essence, never rival substances. -/
namespace Intellect

variable {A K : Type}

def Includes (u v : K → Prop) := ∀ k, v k → u k

/-- Each attribute in the inquirer's field still appears if it did
before. The comparison stock is drawn from the same essence. -/
def Preserves (see : A → K → Prop) (field : A → Prop) (e u : K → Prop) :=
  ∀ a, field a → Appears see e a → Appears see u a

/-- A claim about what constitutes the essence survives all analyses
which retain what this intellect perceives. The full stock itself
is among the comparisons, so the claim must in particular be true. -/
def Warranted (see : A → K → Prop) (field : A → Prop) (e claim : K → Prop) :=
  ∀ u, Includes e u → Preserves see field e u → Includes u claim

/-- Can the entire claim be stated as a conjunction of accessible
attributes? Test this on every partial account, including the empty
one. A common truth value on the actual bearer would say too little. -/
def Expressed (see : A → K → Prop) (field : A → Prop) (e claim : K → Prop) :=
  ∃ attrs : A → Prop, (∀ a, attrs a → field a ∧ Appears see e a) ∧
    ∀ u, Includes e u → (Includes u claim ↔ Includes (Appears see u) attrs)

variable {see : A → K → Prop} {field : A → Prop} {e claim : K → Prop}

/-- A partial account of the actual constitution that explains all
the appearances in question. -/
def Account (see : A → K → Prop) (field : A → Prop) (e u : K → Prop) :=
  Includes e u ∧ Preserves see field e u

/-- Nothing in the offered explanation can be discarded. Distinct
minimal explanations need not agree, even on a single component. -/
def Minimal (see : A → K → Prop) (field : A → Prop) (e claim : K → Prop) :=
  ∀ u, Includes claim u → Account see field e u → Includes u claim

/-- Can two explanations always be refined to their common part? -/
def Common (see : A → K → Prop) (field : A → Prop) (e : K → Prop) :=
  ∀ u v, Account see field e u → Account see field e v →
    Account see field e (fun k => u k ∧ v k)

theorem correct (ok : Warranted see field e claim) : Includes e claim :=
  ok e (fun _ => id) (fun _ _ => id)

/-- Removing a claimed constituent must remove an accessible aspect.
This tests just one deletion at a time, even for infinite descriptions. -/
theorem deletionIff :
    Warranted see field e claim ↔ ∀ k, claim k →
      ∃ a, field a ∧ Appears see e a ∧ ¬ Appears see (fun j => e j ∧ j ≠ k) a := by
  constructor
  · intro ok k required
    apply Classical.byContradiction
    intro none
    have keep : Preserves see field e (fun j => e j ∧ j ≠ k) :=
      fun a visible before => Classical.byContradiction fun lost => none ⟨a,visible,before,lost⟩
    exact (ok _ (fun _ => And.left) keep k required).2 rfl
  · intro lost u sub keep k required
    obtain ⟨a,visible,before,no⟩ := lost k required
    obtain ⟨j,present,via⟩ := keep a visible before
    have eq : j = k := Classical.byContradiction fun ne => no ⟨j,⟨sub _ present,ne⟩,via⟩
    exact eq ▸ present

theorem expressionIff : Expressed see field e claim ↔ Warranted see field e claim := by
  constructor
  · rintro ⟨attrs,scope,agrees⟩ u sub keep
    exact (agrees u sub).mpr fun a used => keep a (scope a used).1 (scope a used).2
  intro ok
  let attrs := fun a => field a ∧ Appears see e a ∧
    ∃ k, claim k ∧ ¬ Appears see (fun j => e j ∧ j ≠ k) a
  refine ⟨attrs,fun _ h => ⟨h.1,h.2.1⟩,fun u sub => ⟨?_,?_⟩⟩
  · rintro all a ⟨_,⟨j,here,via⟩,k,required,lost⟩
    have eq : j = k := Classical.byContradiction fun ne => lost ⟨j,⟨here,ne⟩,via⟩
    exact ⟨j,all _ (eq.symm ▸ required),via⟩
  · intro all k required
    obtain ⟨a,visible,before,lost⟩ := deletionIff.mp ok k required
    obtain ⟨j,here,via⟩ := all a ⟨visible,before,k,required,lost⟩
    have eq : j = k := Classical.byContradiction fun ne => lost ⟨j,⟨sub _ here,ne⟩,via⟩
    exact eq ▸ here

/-- Local indispensability uses deletion from the offered account,
not deletion from the entire essence. -/
theorem visible (given : Account see field e claim) (least : Minimal see field e claim)
    {k : K} (part : claim k) :
    ∃ a, field a ∧ Appears see e a ∧ see a k ∧
      ∀ j, claim j → see a j → j = k := by
  let u := fun j => claim j ∧ j ≠ k
  have loss : ∃ a, field a ∧ Appears see e a ∧ ¬ Appears see u a := by
    apply Classical.byContradiction
    intro none
    have keep : Preserves see field e u :=
      fun a access before => Classical.byContradiction fun lost => none ⟨a,access,before,lost⟩
    exact (least u (fun _ => And.left) ⟨fun j hj => given.1 j hj.1,keep⟩ k part).2 rfl
  obtain ⟨a,access,before,lost⟩ := loss
  have only : ∀ j, claim j → see a j → j = k :=
    fun j here via => Classical.byContradiction fun ne => lost ⟨j,⟨here,ne⟩,via⟩
  obtain ⟨j,here,via⟩ := given.2 a access before
  exact ⟨a,access,before,only j here via ▸ via,only⟩

theorem commonIff (given : Account see field e claim) (least : Minimal see field e claim) :
    Common see field e ↔ Expressed see field e claim := by
  rw [expressionIff]
  constructor
  · intro common u sub keep k required
    exact (least _ (fun _ => And.left) (common claim u given ⟨sub,keep⟩) k required).2
  · intro all u v hu hv
    refine ⟨fun k both => hu.1 k both.1,?_⟩
    intro a access before
    obtain ⟨k,part,via⟩ := given.2 _ access before
    exact ⟨k,⟨all u hu.1 hu.2 k part,all v hv.1 hv.2 k part⟩,via⟩

/-- When the constituents themselves are attributes, the positive
account is just what is perceived in the given field. -/
theorem directAccount (e field : K → Prop) :
    Account Eq field e (fun k => field k ∧ e k) ∧
    Minimal Eq field e (fun k => field k ∧ e k) ∧ Common Eq field e := by
  have actual : Account Eq field e (fun k => field k ∧ e k) := by
    refine ⟨fun _ => And.right,?_⟩
    rintro a access ⟨_,here,rfl⟩
    exact ⟨a,⟨access,here⟩,rfl⟩
  have all : Warranted Eq field e (fun k => field k ∧ e k) := by
    rintro u _ keep k ⟨access,here⟩
    obtain ⟨j,yes,same⟩ := keep k access ⟨k,here,rfl⟩
    exact same.symm ▸ yes
  have least : Minimal Eq field e (fun k => field k ∧ e k) :=
    fun u _ hu => all u hu.1 hu.2
  exact ⟨actual,least,(commonIff actual least).mpr (expressionIff.mpr all)⟩

/-- A finite list of appearances can always be covered by finitely
many constituents from the account supplied. -/
theorem selectFinite (given : Account see field e claim) (xs : List A) :
    ∃ u, Includes claim u ∧ (∃ entries : List K, ∀ k, u k → k ∈ entries) ∧
      Preserves see (fun a => field a ∧ a ∈ xs) e u := by
  induction xs with
  | nil => exact ⟨fun _ => False,fun _ h => h.elim,⟨[],fun _ h => h.elim⟩,
      fun _ h => (List.not_mem_nil h.2).elim⟩
  | cons a xs ih =>
    obtain ⟨u,sub,⟨entries,few⟩,keep⟩ := ih
    by_cases hit : field a ∧ Appears see e a
    · obtain ⟨k,here,via⟩ := given.2 a hit.1 hit.2
      refine ⟨fun j => j = k ∨ u j,?_,⟨k :: entries,?_⟩,?_⟩
      · rintro j (rfl|part)
        · exact here
        · exact sub j part
      · exact fun j part => List.mem_cons.mpr (part.imp_right (few j))
      · rintro b ⟨access,member⟩ before
        rcases List.mem_cons.mp member with rfl | mem
        · exact ⟨k,Or.inl rfl,via⟩
        · obtain ⟨j,h,seen⟩ := keep b ⟨access,mem⟩ before
          exact ⟨j,Or.inr h,seen⟩
    · refine ⟨u,sub,⟨entries,few⟩,?_⟩
      rintro b ⟨access,member⟩ before
      exact keep b ⟨access,(List.mem_cons.mp member).resolve_left
        (fun eq => hit (eq ▸ (show field b ∧ Appears see e b from ⟨access,before⟩)))⟩ before

/-- Try removing each listed component. A component needed now
will still be needed after further removals. -/
theorem prune (given : Account see field e claim) (xs : List K) :
    ∃ u, Includes claim u ∧ Account see field e u ∧
      ∀ v, Includes u v → Account see field e v → ∀ k, k ∈ xs → u k → v k := by
  induction xs generalizing claim with
  | nil => exact ⟨claim,fun _ => id,given,fun _ _ _ _ mem => (List.not_mem_nil mem).elim⟩
  | cons k xs ih =>
    by_cases can : ∃ v, Includes claim v ∧ Account see field e v ∧ ¬ v k
    · obtain ⟨v,sub,hv,no⟩ := can
      obtain ⟨u,smaller,hu,needed⟩ := ih hv
      refine ⟨u,fun j h => sub j (smaller j h),hu,?_⟩
      intro t inside ht j mem part
      exact needed t inside ht j ((List.mem_cons.mp mem).resolve_left
        (fun eq => no (eq ▸ smaller _ part))) part
    · obtain ⟨u,sub,hu,needed⟩ := ih given
      refine ⟨u,sub,hu,?_⟩
      intro t inside ht j mem part
      rcases List.mem_cons.mp mem with rfl | old
      · exact Classical.byContradiction fun no => can ⟨t,fun i h => sub i (inside i h),ht,no⟩
      · exact needed t inside ht j old part

theorem finiteField (given : Account see field e claim)
    (few : ∃ xs : List A, ∀ a, field a → a ∈ xs) :
    ∃ u, Includes claim u ∧ Account see field e u ∧ Minimal see field e u ∧
      (∀ k, u k → ∃ a, field a ∧ Appears see e a ∧ see a k ∧ ∀ j, u j → see a j → j = k) ∧
      (Common see field e ↔ Expressed see field e u) := by
  obtain ⟨xs,listed⟩ := few
  obtain ⟨v,sub,⟨entries,all⟩,keep⟩ := selectFinite given xs
  have hv : Account see field e v :=
    ⟨fun j h => given.1 j (sub j h),fun a access => keep a ⟨access,listed _ access⟩⟩
  obtain ⟨u,smaller,hu,needed⟩ := prune hv entries
  have least : Minimal see field e u :=
    fun t ht ok k part => needed t ht ok k (all k (smaller k part)) part
  exact ⟨u,fun j h => sub j (smaller j h),hu,least,
    fun _ part => visible hu least part,commonIff hu least⟩

/-- I.9's unrestricted growth suffices for full access. It can do
more than is needed for a particular finite or infinite intellect. -/
theorem fromGrowth (specific : Distinctive see)
    (trueOf : Includes e claim) : Warranted see (fun _ => True) e claim := by
  apply deletionIff.mpr
  intro k demanded
  obtain ⟨_,a,now,old⟩ := (perceptionCost see).mpr specific (fun j => e j ∧ j ≠ k) e
    ⟨fun _ => And.left,k,trueOf _ demanded,fun h => h.2 rfl⟩
  exact ⟨a,trivial,now,old⟩

end Intellect

open Intellect

variable {X A W K : Type} {f : Frame X A W}

/-- I.30, one act of an arbitrary finite or infinite intellect.
A6 supplies the ideatum and accuracy of its description. On the
substantial side we require that an empty account would not suffice.
We can always drop unperceived claims. Whether the entire original
description is expressed in attributes is a separate equivalence. -/
theorem p30 (h : Ground f) (essence : X → K → Prop) (see : A → K → Prop)
    (d4 : ∀ s, Substance f s → ∀ a, f.has s a ↔ Appears see (essence s) a)
    (field : A → Prop) (claim : K → Prop) {x : X} {w : W} (actual : f.holds w x)
    (positive : Substance f x → ¬ Account see field (essence x) (fun _ => False))
    (agrees : Substance f x → Account see field (essence x) claim) :
    ∃ g, Root f g ∧ f.holds w g ∧
      ((x = g ∧ (∃ u, Includes claim u ∧ Account see field (essence g) u ∧
          (∃ k, u k) ∧ (∀ k, u k → ∃ a, field a ∧ f.has g a ∧ see a k) ∧
          (∀ a, field a → f.has g a ∧ Appears see u a)) ∧
          (Expressed see field (essence g) claim ↔
            Minimal see field (essence g) claim ∧ Common see field (essence g))) ∨
        (ModeOf f x g ∧ (∀ v, f.holds v x → f.holds v g) ∧
          ∀ v stock, Admissible f v stock x → stock g)) := by
  obtain ⟨g,r⟩ := root h
  refine ⟨g,r,(r.2 x).2.2 w actual,?_⟩
  rcases h.classification x with sub | ⟨s,mode⟩
  · have eq := r.1.2 x sub
    subst x
    have given := agrees sub
    let u := fun k => claim k ∧ ∃ a, field a ∧ see a k
    have covers (a) (access : field a) : Appears see u a := by
      obtain ⟨k,part,via⟩ := given.2 a access ((d4 g sub a).mp (r.1.1.2.1 a))
      exact ⟨k,⟨part,a,access,via⟩,via⟩
    have enough : Account see field (essence g) u :=
      ⟨fun k part => given.1 k part.1,fun a access _ => covers a access⟩
    refine Or.inl ⟨rfl,⟨u,fun _ => And.left,enough,?_,?_,
      fun a access => ⟨r.1.1.2.1 a,covers a access⟩⟩,?_⟩
    · apply Classical.byContradiction
      intro empty
      apply positive sub
      refine ⟨fun _ impossible => impossible.elim,fun a access _ => ?_⟩
      obtain ⟨k,part,_⟩ := covers a access
      exact (empty ⟨k,part⟩).elim
    · rintro k ⟨part,a,access,via⟩
      exact ⟨a,access,(d4 g sub a).mpr ⟨k,given.1 k part,via⟩,via⟩
    · constructor
      · intro exactClaim
        have least : Minimal see field (essence g) claim :=
          fun v _ hv => expressionIff.mp exactClaim v hv.1 hv.2
        exact ⟨least,(commonIff given least).mpr exactClaim⟩
      · exact fun ⟨least,common⟩ => (commonIff given least).mp common
  · have belongs : ModeOf f x g := r.1.2 s mode.1 ▸ mode
    exact Or.inr ⟨belongs,(r.2 x).2.2,fun _ _ conceived => conceived.2 g belongs.2.2.2⟩

namespace Intellect

/-- D4 read directly. For every intellectual act the field may be
different, even when two acts concern the same object. Neither
minimality nor agreement between alternative analyses is assumed. -/
theorem directRange (h : Ground f) {Idea : Type} (object : Idea → X)
    (field : Idea → A → Prop) (understands : Idea → Prop)
    (a6 : ∀ i, understands i → ∃ w, f.holds w (object i))
    (positive : ∀ i, understands i → Substance f (object i) → ∃ a, field i a) :
    ∃ g, Root f g ∧ ∀ i, understands i →
      (∃ w, f.holds w (object i) ∧ f.holds w g) ∧
      ((object i = g ∧ (∃ a, field i a) ∧ (∀ a, field i a → f.has g a) ∧
        Expressed Eq (field i) (f.has g) (field i)) ∨
        (ModeOf f (object i) g ∧ (∀ v, f.holds v (object i) → f.holds v g) ∧
          ∀ v stock, Admissible f v stock (object i) → stock g)) := by
  obtain ⟨g,r⟩ := root h
  refine ⟨g,r,fun i known => ?_⟩
  obtain ⟨w,here⟩ := a6 i known
  have enough (sub : Substance f (object i)) : (fun k => field i k ∧ f.has (object i) k) = field i := by
    rw [r.1.2 _ sub]
    exact funext fun k => propext ⟨And.left,fun yes => ⟨yes,r.1.1.2.1 k⟩⟩
  have account (sub : Substance f (object i)) := enough sub ▸
    (directAccount (f.has (object i)) (field i)).1
  have least (sub : Substance f (object i)) := enough sub ▸
    (directAccount (f.has (object i)) (field i)).2.1
  have nonempty (sub : Substance f (object i)) :
      ¬ Account Eq (field i) (f.has (object i)) (fun _ => False) := by
    obtain ⟨a,access⟩ := positive i known sub
    intro empty
    exact least sub _ (fun _ impossible => impossible.elim) empty a access
  obtain ⟨s,rs,present,scope⟩ := p30 h f.has Eq
    (fun s _ => directPerception f.has (fun _ _ => Iff.rfl) s) (field i) (field i)
    here nonempty account
  have same := r.1.2 s rs.1.1.1
  subst s
  refine ⟨⟨w,here,present⟩,scope.imp_left ?_⟩
  rintro ⟨eq,⟨_,_,_,_,_,covers⟩,condition⟩
  have sub : Substance f (object i) := eq.symm ▸ r.1.1.1
  have minimum := least sub
  rw [eq] at minimum
  exact ⟨eq,positive i known sub,fun _ access => (covers _ access).1,
    condition.mpr ⟨minimum,(directAccount _ _).2.2⟩⟩

end Intellect

end Ethica.Proofs.I
