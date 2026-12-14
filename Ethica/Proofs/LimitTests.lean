import Ethica.Proofs.DerivationTests

namespace Ethica.Proofs.I.LimitTests

open Witness

/-- Only the boundary relation changes between these two frames.
In the first, a positive mode can be bounded by a smaller one.
In the second, we also allow mode 2 to bound the direct mode 1. -/
def model (extra : Bool) : Frame Nat Nat Bool := { frame with
  holds := fun w x => x ≤ 1 ∨ w = true
  cause := fun y x => y = 0 ∨ (0 < x ∧ x ≤ y)
  limitedBy := fun x y => (0 < y ∧ y < x) ∨ (extra = true ∧ x = 1 ∧ y = 2) }

theorem foundation (extra : Bool) : Ground (model extra) where
  classification := ground.classification
  cognition _ _ cause := cause.imp_right fun h => Nat.ne_of_gt h.1
  existing := ⟨true,2,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  reasons := ⟨(sourceAccount _ 0 (fun w x => x = 1 ∨ w = true)
    (fun _ => Or.inl rfl) (fun w x => by cases w <;> simp [model] <;> omega)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := ground.unity
  fixed := ground.fixed
  abundant := ground.abundant
  joint := ground.joint
  endowed := ground.endowed

def track (extra : Bool) : Scope (model extra) Bool where
  present x w t := x ≤ 1 ∨ (w = true ∧ t = true)
  direct a x := a = 0 ∧ x = 1
  via y x := 2 ≤ x ∧ y = x+1

theorem date (extra : Bool) : DatedLaws (track extra) where
  absolute _ _ _ _ raw _ _ _ _ := Or.inl (Nat.le_of_eq raw.2)
  transmits := by
    rintro y x ⟨big,eq⟩ w t (small | yes)
    · omega
    · exact Or.inr yes

def kind (x a : Nat) := 0 < x ∧ a = 0

theorem sameKind : SameKind (track false) kind := by
  rintro y x a link ⟨pos,zero⟩
  have eq : y = x+1 := link.2.2.1.2
  exact ⟨by omega,zero⟩

theorem separates : SeparatesLimits (track false) kind := by
  rintro a x y ne hx hy (⟨pos,lt⟩ | ⟨bad,_⟩)
  · refine ⟨(· ≤ y),⟨fun z raw => ?_,?_⟩,Nat.le_refl _,Nat.not_le_of_gt lt⟩
    · rw [show z = 1 from raw.2]
      exact pos
    · intro z u link small
      have eq : z = u+1 := link.2.2.1.2
      omega
  · cases bad

theorem adjacent (x : Nat) (big : 2 ≤ x) : Link (track false) (x+1) x :=
  ⟨Nat.succ_ne_self _,fun sub => Nat.succ_ne_zero _ (only sub),⟨big,rfl⟩,
    Or.inr ⟨by omega,by omega⟩⟩

theorem records : RecordsLimits (track false) kind := by
  rintro _ x y ne ⟨pos,rfl⟩ ⟨high,_⟩ set ok yes no
  refine Or.inl ⟨high,?_⟩
  apply Nat.lt_of_not_ge
  intro le
  apply no
  by_cases one : x = 1
  · exact ok.1 _ ⟨rfl,one⟩
  have big : 2 ≤ x := by omega
  clear high ne
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases eq : x = y+1
    · exact eq.symm ▸ yes
    exact ih (ok.2 _ _ (adjacent _ (by omega)) yes) (by omega)

theorem badBoundary :
    Ground (model true) ∧ DatedLaws (track true) ∧
    FromAttribute (track true) 0 1 ∧ Unbounded (track true) 1 ∧
    Limited (model true) kind 0 1 ∧ ¬ SeparatesLimits (track true) kind := by
  have full := p21 (foundation true) (track true) (a := 0) (x := 1) ⟨rfl,rfl⟩
  have limited : Limited (model true) kind 0 1 :=
    ⟨2,by decide,⟨by decide,rfl⟩,⟨by decide,rfl⟩,Or.inr ⟨rfl,rfl,rfl⟩⟩
  exact ⟨foundation true,date true,full.1,full.2.2 (date true),limited,
    fun sep => full.2.1 kind sep limited⟩

def product : Production (model false) where
  express x a := x = 0 ∨ kind x a
  articulate x _ _ _ := ⟨0,by unfold kind; omega⟩
  efficacy _ _ _ s _ _ := Or.inl (only s)

def result (x : Nat) := if 2 ≤ x then x-1 else x

def actions : Order (model false) Bool Nat where
  initial := true
  source _ := 0
  divine _ := by
    obtain ⟨g,r⟩ := root (foundation false)
    exact only r.1.1.1 ▸ r.1.1
  law _ x := result x
  acts _ x a := a = result x
  enabled _ _ := True
  rule _ _ _ := ⟨fun h => ⟨trivial,h⟩,And.right⟩
  event _ a := a

theorem effective : ActCauses actions.history where
  effective := by
    intro w x a h
    change a = result x at h
    subst a
    simp only [Order.history,actions,model,result]
    split <;> omega
  transitive := by
    intro z y x first second
    simp only [model] at first second ⊢
    omega

theorem live : LiveAt (track false) true true := by
  intro x notSub _
  have pos : x ≠ 0 := fun eq => notSub (eq.symm ▸ sub)
  by_cases one : x = 1
  · exact Or.inl ⟨0,rfl,one⟩
  exact Or.inr ⟨x+1,adjacent x (by omega),Or.inr ⟨rfl,rfl⟩⟩

/-- One and the same nonconstant model witnesses the D2, date,
existence and action clauses. The action at n+2 has event n+1. -/
theorem fullRegress :
    let f := model false
    let q := track false
    Ground f ∧ SeparatesLimits q kind ∧ RecordsLimits q kind ∧
    (∀ w x, f.holds w x ↔ ∃ t, q.present x w t) ∧
    (∀ n, Limited f kind 0 (n+2) ∧ q.present (n+2) true true ∧ ¬ q.present (n+2) true false ∧
      Link q (n+3) (n+2) ∧ f.cause (n+3) (n+2) ∧
      ∀ w, Determines actions.history w (n+3) (n+2) (n+1) ∧ Determines actions.history w 0 (n+2) (n+1)) := by
  intro f q
  have gap : ModeWithGap q 2 :=
    ⟨fun s => (by decide : 2 ≠ 0) (only s),fun all => by
      have bad := all true false
      simp [q,track] at bad⟩
  obtain ⟨seq,start,here,step,limits,dates,acts⟩ :=
    regressFromOrigin (foundation false) _ (date false) live gap (Or.inr ⟨rfl,rfl⟩)
  have atZero : Limited f kind 0 (seq 0) := by
    rw [start]
    exact ⟨1,by decide,⟨by decide,rfl⟩,⟨by decide,rfl⟩,Or.inl ⟨by decide,by decide⟩⟩
  have absent : ¬ q.present (seq 0) true false := by rw [start]; simp [q,track]
  obtain ⟨g,r,active⟩ := acts product actions.history effective
  rw [only r.1.1.1] at active
  have eq (n) : seq n = n+2 := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have next : seq (n+1) = seq n + 1 := (step n).2.2.2.1.2
      omega
  refine ⟨foundation false,separates,records,?_,fun n => ?_⟩
  · intro w x
    simp [f,q,model,track]
  · rw [← eq (n+1),← eq n]
    refine ⟨limits _ _ sameKind separates records atZero n,here n,dates _ _ absent n,
      (step n).2,(step n).2.2.2.2,fun w => active n w (n+1) ?_⟩
    change n+1 = result (seq n)
    rw [eq]
    simp [result]

theorem actionGap :
    Ground frame ∧ DatedLaws scope ∧ Origin scope ∧
    (∀ w x a, order.acts w x a → frame.cause x (order.event x a)) ∧
    Link scope 3 2 ∧ order.acts true 2 3 ∧ ¬ Determines order.history true 3 2 3 := by
  refine ⟨ground,calendar,origin,consistent.2.2.2.2.1,
    ⟨by decide,fun s => (by decide : 3 ≠ 0) (only s),⟨by decide,rfl⟩,
      ScopeTests.neighbor (by decide) (Or.inl rfl)⟩,rfl,?_⟩
  exact fun det => (by simp [frame] : ¬ frame.cause 3 3) det.2

/-- Keep the same reality, supply a direct mode and let each
other mode mediate only its own presence. Universal divine
causation alone does not yield a different finite predecessor. -/
def repeated : Scope (model false) Bool := { track false with via := Eq }

theorem needsOrigin :
    Ground (model false) ∧ DatedLaws repeated ∧
    (∀ x, (model false).cause 0 x ∧ (model false).inside x 0) ∧
    (∀ x, ¬ Substance (model false) x →
      ∃ y, repeated.via y x ∧ (model false).cause y x) ∧
    ModeWithGap repeated 2 ∧ Limited (model false) kind 0 2 ∧
    repeated.present 2 true true ∧ ¬ LiveAt repeated true true ∧
    ¬ ∃ y, Link repeated y 2 := by
  obtain ⟨g,r,all⟩ := p18 (foundation false) product
  rw [only r.1.1.1] at all
  have nonSub : ¬ Substance (model false) 2 := fun s => (by decide : 2 ≠ 0) (only s)
  have no : ¬ ∃ y, Link repeated y 2 := fun ⟨_,edge⟩ => edge.1 edge.2.2.1
  have laws : DatedLaws repeated :=
    ⟨(date false).absolute,by rintro _ _ rfl _ _; exact id⟩
  have here : repeated.present 2 true true := Or.inr ⟨rfl,rfl⟩
  refine ⟨foundation false,laws,all,?_,⟨nonSub,?_⟩,
    ⟨1,by decide,⟨by decide,rfl⟩,⟨by decide,rfl⟩,Or.inl ⟨by decide,by decide⟩⟩,
    here,?_,no⟩
  · intro x mode
    have pos : x ≠ 0 := fun eq => mode (eq.symm ▸ sub)
    exact ⟨x,rfl,Or.inr ⟨Nat.pos_of_ne_zero pos,Nat.le_refl _⟩⟩
  · intro always
    have impossible := always true false
    simp [repeated,track] at impossible
  · intro now
    rcases now 2 nonSub here with ⟨_,direct⟩ | ⟨y,edge,_⟩
    · exact (by decide : 2 ≠ 1) direct.2
    · exact no ⟨y,edge⟩

end Ethica.Proofs.I.LimitTests
