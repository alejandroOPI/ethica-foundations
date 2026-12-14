import Ethica.Proofs.Histories

namespace Ethica.Proofs.I

variable {X A W H Act K V : Type} {f : Frame X A W}
  {t : History f H Act} {m : Mechanism f Act K V}
  (h : Ground f) (p : Production f)

/-- A structural test for whether the selected observations suffice.
Every indefinite regress from a question at x passes an observed test.
Different paths can reach their first observations at different depths. -/
def Covers (uses : X × K → X × K → Prop) (seen : X × K → Prop) (x : X) :=
  ∀ c : Nat → X × K, (c 0).1 = x → (∀ n, uses (c (n+1)) (c n)) → ∃ n, seen (c n)

/-- Only the selected tests are reported. The record need not
reconstruct a whole action at any contributing actor. -/
def record (t : History f H Act) (m : Mechanism f Act K V)
    (seen : X × K → Prop) (w : H) (x : X) (k : K) (a : V) :=
  seen (x,k) ∧ Readout t m w x k a

theorem noticed {seen : X × K → Prop} {w v : H} {i : X × K}
    (hit : seen i) (diff : Varies t m w v i) :
    record t m seen w i.1 ≠ record t m seen v i.1 := by
  intro eq
  apply diff
  intro a
  have same := Iff.of_eq (congrFun (congrFun eq i.2) a)
  exact ⟨fun yes => (same.mp ⟨hit,yes⟩).2,fun yes => (same.mpr ⟨hit,yes⟩).2⟩

include h p in
/-- A disagreement on the act supplies a whole regress of disagreements. -/
theorem traceActs (op : Operation p t m) {w v : H} {x : X} {a b : Act}
    (left : t.acts w x a) (right : t.acts v x b) (diff : a ≠ b) :
    ∃ c : Nat → X × K, (c 0).1 = x ∧
      ∀ n, m.uses (c (n+1)) (c n) ∧ Varies t m w v (c n) := by
  obtain ⟨g,r,all⟩ := totalOperation h p op
  have test : ∃ k, Varies t m w v (x,k) := by
    apply Classical.byContradiction
    intro none
    apply diff
    apply op.separate
    intro k
    have same : ∀ z, Readout t m w x k z ↔ Readout t m v x k z :=
      Classical.byContradiction fun bad => none ⟨k,bad⟩
    obtain ⟨d,act,eq⟩ := (same _).mp ⟨a,left,rfl⟩
    obtain ⟨u,_,only⟩ := (all v x).2
    rw [(only _ act).trans (only _ right).symm] at eq
    exact eq.symm
  obtain ⟨k,varies⟩ := test
  have same := (r.1.2 _ (t.divine w).1).trans (r.1.2 _ (t.divine v).1).symm
  obtain ⟨c,start,chain⟩ := traceFrom op.law same all varies
  exact ⟨c,congrArg Prod.fst start,chain⟩

include h p in
theorem fromRecord (op : Operation p t m) {seen : X × K → Prop} {x : X}
    (cover : Covers m.uses seen x) {w v : H} (same : record t m seen w = record t m seen v)
    {a b : Act} (left : t.acts w x a) (right : t.acts v x b) : a = b := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨c,start,chain⟩ := traceActs h p op left right diff
  obtain ⟨n,hit⟩ := cover c start fun n => (chain n).1
  exact noticed hit (chain n).2 (congrFun same _)

namespace Unobserved

variable (uses : X × K → X × K → Prop) (seen : X × K → Prop)

def escapes (i : X × K) :=
  ∃ c : Nat → X × K, c 0 = i ∧ ∀ n, uses (c (n+1)) (c n) ∧ ¬ seen (c n)

theorem hidden {i : X × K} (free : escapes uses seen i) : ¬ seen i := by
  obtain ⟨c,rfl,chain⟩ := free
  exact (chain 0).2

theorem earlierEscape {i : X × K} (free : escapes uses seen i) :
    ∃ j, uses j i ∧ escapes uses seen j := by
  obtain ⟨c,rfl,chain⟩ := free
  exact ⟨c 1,(chain 0).1,fun n => c (n+1),rfl,fun n => chain (n+1)⟩

variable (causal : ∀ i j, uses i j → f.cause i.1 j.1)

/-- At an unobserved test, take the disjunction of the answers
on incoming edges. All observed tests give the constant false. -/
def propagate (edges : ∀ i j, uses i j → f.cause i.1 j.1) :
    Mechanism f (K → Prop) K Prop where
  test a k := a k
  enabled _ _ := True
  uses := uses
  causal := edges
  answer _ x k u := ¬ seen (x,k) ∧ ∃ j, uses j (x,k) ∧ u j.1 j.2 True
  localAnswer := by
    intro _ x k u v eq
    apply propext
    apply and_congr Iff.rfl
    constructor <;> rintro ⟨j,edge,yes⟩
    · exact ⟨j,edge,(eq _ _ edge True).mp yes⟩
    · exact ⟨j,edge,(eq _ _ edge True).mpr yes⟩

def bit (w : Bool) (x : X) (k : K) := w = true ∧ escapes uses seen (x,k)

variable {g : X} (root : Root f g)

def histories {d : X} (r : Root f d) : History f Bool (K → Prop) where
  initial := false
  source _ := d
  divine _ := r.1.1
  present _ _ := True
  acts w x a := a = bit uses seen w x
  event x _ := x
  precedes w := EventOrder f (fun x _ => x) (fun x a => a = bit uses seen w x)

theorem read (w : Bool) (i : X × K) :
    Readout (histories uses seen root) (propagate uses seen causal) w i.1 i.2 True ↔
      bit uses seen w i.1 i.2 := by
  change (∃ a : K → Prop, a = bit uses seen w i.1 ∧ a i.2 = True) ↔ _
  simp

theorem fits (w : Bool) (x : X) :
    Fits (histories uses seen root) (propagate uses seen causal) w x (bit uses seen w x) := by
  intro k
  change bit uses seen w x k = (¬ seen (x,k) ∧ ∃ j, uses j (x,k) ∧
    Readout (histories uses seen root) (propagate uses seen causal) w j.1 j.2 True)
  apply propext
  constructor
  · rintro ⟨on,free⟩
    obtain ⟨j,edge,next⟩ := earlierEscape uses seen free
    exact ⟨hidden uses seen free,j,edge,(read uses seen causal root w j).mpr ⟨on,next⟩⟩
  · rintro ⟨miss,j,edge,yes⟩
    obtain ⟨on,c,start,chain⟩ := (read uses seen causal root w j).mp yes
    change c 0 = j at start
    subst j
    refine ⟨on,fun n => Nat.casesOn n (x,k) c,rfl,?_⟩
    intro n
    cases n with
    | zero => exact ⟨edge,miss⟩
    | succ n => exact chain n

theorem operation :
    Operation p (histories uses seen root) (propagate uses seen causal) where
  law := by
    intro w x a
    have works := fits uses seen causal root w x
    exact ⟨fun eq => ⟨trivial,(show a = bit uses seen w x from eq).symm ▸ works⟩,
      fun ok => funext fun k => (ok.2 k).trans (works k).symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => (propagate uses seen causal).answer g x k u,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

theorem agree :
    record (histories uses seen root) (propagate uses seen causal) seen false =
    record (histories uses seen root) (propagate uses seen causal) seen true := by
  funext x k a
  change (seen (x,k) ∧ ∃ b : K → Prop, b = bit uses seen false x ∧ b k = a) =
    (seen (x,k) ∧ ∃ b : K → Prop, b = bit uses seen true x ∧ b k = a)
  by_cases hit : seen (x,k)
  · have no : ¬ escapes uses seen (x,k) := fun free => hidden uses seen free hit
    simp [bit,no]
  · simp [hit]

end Unobserved

open Unobserved

include h in
/-- A necessary and sufficient condition for all local laws on a
fixed graph of permitted dependencies, allowing arbitrary action types. -/
theorem coverageIff (uses : X × K → X × K → Prop)
    (causal : ∀ i j, uses i j → f.cause i.1 j.1) (seen : X × K → Prop) (x : X) :
    Covers uses seen x ↔
      ∀ {S B D : Type} (u : History f S B) (l : Mechanism f B K D),
        l.uses = uses → Operation p u l → ∀ w v, record u l seen w = record u l seen v →
        ∀ a b, u.acts w x a → u.acts v x b → a = b := by
  constructor
  · rintro cover S B D u l rfl op _ _ same _ _ left right
    exact fromRecord h p op cover same left right
  · intro all c start chain
    apply Classical.byContradiction
    intro none
    obtain ⟨g,r⟩ := root h
    have eq := all _ _ rfl (operation p uses seen causal r) _ _ (agree uses seen causal r)
      _ _ (by rfl) (by rfl)
    have free : escapes uses seen (x,(c 0).2) :=
      ⟨c,Prod.ext start rfl,fun n => ⟨chain n,fun yes => none ⟨n,yes⟩⟩⟩
    exact Bool.false_ne_true ((Iff.of_eq (congrFun eq (c 0).2)).mpr ⟨rfl,free⟩).1

include h in
/-- With no observations the same criterion characterizes the
pointwise stability of I.33, uniformly over the permitted laws. -/
theorem groundedIff (m : Mechanism f Act K V) (x : X) :
    GroundedAt m x ↔
      ∀ {S B D : Type} (u : History f S B) (l : Mechanism f B K D),
        l.uses = m.uses → Operation p u l → ∃ g, Root f g ∧ Stable u g x := by
  constructor
  · intro base S B D u l eq valid
    obtain ⟨g,r,point,_⟩ := stableHistories h p valid
    exact ⟨g,r,point x (by unfold GroundedAt; rw [eq]; exact base)⟩
  · intro uniform
    have cover : Covers m.uses (fun _ => False) x := by
      apply (coverageIff h p m.uses m.causal _ x).mpr
      intro S B D u l eq valid w v _ a b left right
      obtain ⟨g,_,d,always⟩ := uniform u l eq valid
      exact ((always w).2 _ left).trans ((always v).2 _ right).symm
    rintro ⟨c,start,path⟩
    exact (cover c start path).elim fun _ bad => bad

namespace Cancellation

include h p in
/-- Exact criterion for preservation across *all* rules on the
given dependencies. For necessity make the outside tests constant
and propagate freely varying answers along the internal regress. -/
theorem uniformIff (uses : X × K → X × K → Prop)
    (causal : ∀ i j, uses i j → f.cause i.1 j.1) (x : X) :
    Terminates uses x ↔
      ∀ {S B D : Type} (u : History f S B) (l : Mechanism f B K D),
        l.uses = uses → Governed u l → ∀ g w v a, Determines u w g x a →
        u.source w = u.source v → Outside u l w v x → Ready u l w x →
        Determines u v g x a := by
  constructor
  · rintro stop S B D u l rfl law g w v a given same outside ready
    exact p27 law given same outside ready stop
  rintro all ⟨c,steps⟩
  obtain ⟨g,r,causes⟩ := p18 h p
  let seen := fun i : X × K => i.1 ≠ x
  let u := histories uses seen r
  let l := propagate uses seen causal
  have op := operation p uses seen causal r
  have outside : Outside u l false true x := by
    intro _ y j _ different z
    have eq := congrFun (congrFun (congrFun (agree uses seen causal r) y) j) z
    exact ⟨fun a => ((Iff.of_eq eq).mp ⟨different,a⟩).2,
           fun a => ((Iff.of_eq eq).mpr ⟨different,a⟩).2⟩
  have persists := all u l rfl op.law g false true (bit uses seen false x)
    ⟨rfl,(causes x).1⟩ rfl outside (op.represent _ _ trivial _)
  have eq : bit uses seen false x = bit uses seen true x := persists.1
  have free : escapes uses seen (x,c 0) :=
    ⟨fun n => (x,c n),rfl,fun n => ⟨steps n,fun diff => diff rfl⟩⟩
  exact Bool.false_ne_true ((Iff.of_eq (congrFun eq (c 0))).mpr ⟨rfl,free⟩).1

end Cancellation

end Ethica.Proofs.I
