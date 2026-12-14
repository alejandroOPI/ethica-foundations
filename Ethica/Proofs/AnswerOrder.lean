import Ethica.Proofs.EssentialInputs
import Ethica.Proofs.Ideas

namespace Ethica.Proofs.II.AnswerOrder
open I III.EssentialInputs PartII
variable {X A W K Act D : Type} {f : Frame X A W} {m : Mechanism f Act K D}
  {i o : X → X} {g : X}

abbrev Table (X K D : Type) := X → K → D → Prop

def pull (i : X → X) (v : Table X K D) : Table X K D := fun z => v (i z)

open Classical in
noncomputable def setSource (g : X) (row : K → D → Prop) (v : Table X K D) :
    Table X K D := fun z => if z = g then row else v z

/-- Compare two assignments of inputs to ideas. Do the responses at
the corresponding thing agree? Ask the same question at its idea,
varying the common source in tandem. An individual setting of the
source can obscure a difference. No edge relation occurs in the test. -/
def SameTests (i : X → X) (m : Mechanism f Act K D) :=
  ∀ g, Root f g → ∀ x k v w,
    m.answer g x k (pull i v) = m.answer g x k (pull i w) ↔
    ∀ row, m.answer g (i x) k (setSource g row v) = m.answer g (i x) k (setSource g row w)

/-- The same response test as in the study of indispensable inputs,
now required to witness each causal edge at some pair of questions. -/
def Effective (m : Mechanism f Act K D) :=
  ∀ x y, f.cause x y → ∃ j k, sensitive m (x,j) (y,k)

theorem exposed :
    Effective m ↔ ∀ x y, f.cause x y → ∃ j k, ∀ links, supports m links → links (x,j) (y,k) := by
  simp only [Effective,indispensable]

theorem asGiven (g : X) (v : Table X K D) : setSource g (v g) v = v := by
  funext z
  by_cases eq : z = g <;> simp [setSource,eq]

open Classical in
noncomputable def push (i o : X → X) (v : Table X K D) : Table X K D :=
  fun y => if i (o y) = y then v (o y) else fun _ _ => False

theorem cancel (back : ∀ x, o (i x) = x) (v : Table X K D) :
    pull i (push i o v) = v := by
  funext y
  simp [pull,push,back]

theorem inputs (back : ∀ x, o (i x) = x) (r : Root f g)
    (law : SameTests i m) (u x : X) (j k : K) (other : u ≠ g) :
    sensitive m (u,j) (i x,k) ↔ ∃ z, i z = u ∧ sensitive m (z,j) (x,k) := by
  constructor
  · rintro ⟨s,rs,v,w,same,diff⟩
    have eq := r.1.2 s rs.1.1.1
    subst s
    have ne : m.answer g x k (pull i v) ≠ m.answer g x k (pull i w) := by
      intro agree
      have row : v g = w g := funext fun h => same _ _ fun e => other (congrArg Prod.fst e).symm
      have yes := (law g r x k v w).mp agree (v g)
      rw [asGiven,row,asGiven] at yes
      exact diff yes
    have hit : i (o u) = u := by
      apply Classical.byContradiction
      intro outside
      apply ne
      have agree : pull i v = pull i w := by
        funext z h
        apply same
        intro e
        have atU : i z = u := congrArg Prod.fst e
        exact outside (by rw [← atU,back])
      rw [agree]
    refine ⟨o u,hit,g,r,pull i v,pull i w,?_,ne⟩
    intro z h no
    exact same _ _ fun eq => no (Prod.ext
      ((back z).symm.trans (congrArg o (congrArg Prod.fst eq))) (Prod.mk.inj eq).2)
  rintro ⟨z,rfl,s,rs,v,w,same,diff⟩
  have eq := r.1.2 s rs.1.1.1
  subst s
  have miss : ¬ ∀ row, m.answer g (i x) k (setSource g row (push i o v)) =
      m.answer g (i x) k (setSource g row (push i o w)) := by
    intro agree
    have yes := (law g r x k _ _).mpr agree
    rw [cancel back,cancel back] at yes
    exact diff yes
  obtain ⟨row,no⟩ := Classical.not_forall.mp miss
  refine ⟨g,r,setSource g row (push i o v),setSource g row (push i o w),?_,no⟩
  intro y h apart
  unfold setSource push
  split
  · rfl
  split
  · rename_i hit
    exact same _ _ fun e => apart (Prod.ext
      (hit.symm.trans (congrArg i (congrArg Prod.fst e))) (Prod.mk.inj e).2)
  rfl

theorem incoming (back : ∀ x, o (i x) = x) (r : Root f g)
    (law : SameTests i m) (effective : Effective m) {u x : X} (other : u ≠ g) :
    f.cause u (i x) ↔ ∃ z, i z = u ∧ f.cause z x := by
  constructor
  · intro edge
    obtain ⟨j,k,hit⟩ := effective _ _ edge
    obtain ⟨z,eq,used⟩ := (inputs back r law u x j k other).mp hit
    exact ⟨z,eq,m.causal _ _ (necessary used)⟩
  rintro ⟨z,eq,edge⟩
  obtain ⟨j,k,hit⟩ := effective _ _ edge
  exact m.causal _ _ (necessary ((inputs back r law u x j k other).mpr ⟨z,eq,hit⟩))

/-- By I.6 a path starting at a mode cannot pass back through
substance. Other intermediate causes need not be designated ideas
in advance. -/
theorem stays (a4 : A4 f) {z y : X} (path : Path f.cause z y) (mode : ¬ Substance f z) :
    ¬ Substance f y := by
  induction path with
  | @edge a b e =>
    intro sub
    exact I.p6 f a4 sub (fun (eq : a = b) => mode (eq.symm ▸ sub)) e
  | @step a b c e _ ih =>
    apply ih
    intro sub
    exact I.p6 f a4 sub (fun (eq : a = b) => mode (eq.symm ▸ sub)) e

theorem formal (h : Ground f) (back : ∀ x, o (i x) = x)
    (modal : ∀ x, ¬ Substance f (i x)) (law : SameTests i m) (effective : Effective m) :
    (∀ x y, f.cause x y ↔ f.cause (i x) (i y)) ∧
    ∀ x y, Path f.cause x y ↔ Path f.cause (i x) (i y) := by
  obtain ⟨g,r⟩ := I.root h
  have other (x) : i x ≠ g := fun eq => modal x (eq.symm ▸ r.1.1.1)
  have edges (x y) : f.cause x y ↔ f.cause (i x) (i y) := by
    rw [incoming back r law effective (other x)]
    refine ⟨fun edge => ⟨x,rfl,edge⟩,?_⟩
    rintro ⟨z,eq,edge⟩
    have same : z = x := (back z).symm.trans ((congrArg o eq).trans (back x))
    exact same ▸ edge
  have reverse {u v} (path : Path f.cause u v) (mode : ¬ Substance f u) :
      ∀ y, i y = v → ∃ x, i x = u ∧ Path f.cause x y := by
    induction path with
    | @edge a b edge =>
      rintro y rfl
      obtain ⟨x,eq,e⟩ := (incoming back r law effective
        (fun (eq : a = g) => mode (eq.symm ▸ r.1.1.1))).mp edge
      exact ⟨x,eq,.edge e⟩
    | @step a b c edge _ ih =>
      intro y ey
      obtain ⟨z,rfl,rest⟩ := ih (stays h.cognition (.edge edge) mode) y ey
      obtain ⟨x,eq,e⟩ := (incoming back r law effective
        (fun (eq : a = g) => mode (eq.symm ▸ r.1.1.1))).mp edge
      exact ⟨x,eq,.step e rest⟩
  refine ⟨edges,fun x y => ⟨map_path i _ _ (fun a b => (edges a b).mp),?_⟩⟩
  intro path
  obtain ⟨z,eq,route⟩ := reverse path (modal x) y rfl
  have same : z = x := (back z).symm.trans ((congrArg o eq).trans (back x))
  exact same ▸ route

/-- Every non-substantial cause of a chosen idea must itself be
chosen. In particular a faithful copy of just the internal edges
does not suffice. -/
def ClosedCopy (f : Frame X A W) (i : X → X) :=
  ∀ u x, ¬ Substance f u → (f.cause u (i x) ↔ ∃ z, i z = u ∧ f.cause z x)

theorem closedCopy (h : Ground f) (back : ∀ x, o (i x) = x)
    (law : SameTests i m) (effective : Effective m) : ClosedCopy f i := by
  obtain ⟨g,r⟩ := I.root h
  intro u x mode
  exact incoming back r law effective fun (e : u = g) => mode (e.symm ▸ r.1.1.1)

/-- A diagnostic mechanism. The answer records whether any immediate
cause gives a positive answer. It need not be the law governing
actual acts. -/
def anyCause (f : Frame X A W) (on : X → Prop) : Mechanism f Prop Unit Prop where
  enabled _ := on
  test d _ := d
  uses a b := f.cause a.1 b.1
  causal _ _ := id
  answer _ x _ v := ∃ z, f.cause z x ∧ v z () True
  localAnswer := by
    intro g x k u v same
    exact propext ⟨fun ⟨z,edge,yes⟩ => ⟨z,edge,(same z () edge _).mp yes⟩,
      fun ⟨z,edge,yes⟩ => ⟨z,edge,(same z () edge _).mpr yes⟩⟩

theorem active (h : Ground f) (on : X → Prop) : Effective (anyCause f on) := by
  obtain ⟨g,r⟩ := I.root h
  intro x y edge
  refine ⟨(),(),g,r,(fun z _ _ => z = x),(fun _ _ _ => False),?_,?_⟩
  · rintro z ⟨⟩ other
    have ne : z ≠ x := fun e => other (by rw [e])
    simp [ne]
  intro same
  obtain ⟨_,_,no⟩ := same.mp ⟨x,edge,rfl⟩
  exact no

theorem probe (modal : ∀ x, ¬ Substance f (i x)) (on : X → Prop)
    (copy : ClosedCopy f i) : SameTests i (anyCause f on) := by
  intro g r x k v w
  let ans (u : Table X Unit Prop) := ∃ z, f.cause z x ∧ u (i z) () True
  have atIdea (row) (u : Table X Unit Prop) :
      (anyCause f on).answer g (i x) k (setSource g row u) =
      ((f.cause g (i x) ∧ row () True) ∨ ans u) := by
    apply propext
    constructor
    · rintro ⟨y,edge,yes⟩
      by_cases eq : y = g
      · subst y
        exact .inl ⟨edge,by simpa [setSource] using yes⟩
      have mode : ¬ Substance f y := fun s => eq (r.1.2 _ s)
      obtain ⟨z,rep,cause⟩ := (copy y x mode).mp edge
      exact .inr ⟨z,cause,by rw [rep]; simpa [setSource,eq] using yes⟩
    rintro (⟨edge,yes⟩|⟨z,cause,yes⟩)
    · exact ⟨g,edge,by simpa [setSource]⟩
    have ne : i z ≠ g := fun e => modal z (e.symm ▸ r.1.1.1)
    exact ⟨i z,(copy _ _ (modal z)).mpr ⟨z,rfl,cause⟩,by simpa [setSource,ne]⟩
  change ans v = ans w ↔ _
  constructor
  · intro eq row
    rw [atIdea,atIdea,eq]
  intro all
  have eq := all (fun _ _ => False)
  rw [atIdea,atIdea] at eq
  simpa using eq

/-- Merely choosing a response law afterwards has exactly the cost
of copying the incoming edges, including the restriction on outsiders. -/
theorem cost (h : Ground f) (back : ∀ x, o (i x) = x)
    (modal : ∀ x, ¬ Substance f (i x)) :
    (∃ m : Mechanism f Prop Unit Prop, Effective m ∧ SameTests i m) ↔ ClosedCopy f i :=
  ⟨fun ⟨_,effective,law⟩ => closedCopy h back law effective,
    fun copy => ⟨_,active h (fun _ => True),probe modal _ copy⟩⟩

/-- A comparison that ignores a separate source input is untenable
for an effective mechanism under I.18. -/
theorem sourceMatters (h : Ground f) (p : Production f)
    (modal : ∀ x, ¬ Substance f (i x)) (effective : Effective m) :
    ∃ g x k v w, Root f g ∧ pull i v = pull i w ∧
      m.answer g (i x) k v ≠ m.answer g (i x) k w := by
  obtain ⟨g,r,all⟩ := I.p18 h p
  obtain ⟨j,k,s,rs,v,w,same,diff⟩ := effective _ _ (all (i g)).1
  have eq := r.1.2 s rs.1.1.1
  subst s
  refine ⟨g,g,k,v,w,r,?_,diff⟩
  funext z l
  exact same _ _ fun e => modal z ((show i z = g from congrArg Prod.fst e).symm ▸ r.1.1.1)

end Ethica.Proofs.II.AnswerOrder

namespace Ethica.Proofs.II
open I PartII AnswerOrder
variable {X A W K Act D : Type} {f : Frame X A W}

/-- II.7. Compare the causal order on things to the very same
relation on ideas. A4 also supplies the forward order on contents.
Reversing this last implication has a separate cost. -/
theorem p7 (h : Ground f) (i : Ideas f) (modal : ∀ x, ¬ Substance f (i.idea x))
    (m : Mechanism f Act K D) (effective : Effective m) (law : SameTests i.idea m) :
    (∀ x y, f.cause x y ↔ f.cause (i.idea x) (i.idea y)) ∧
    (∀ x y, Path f.cause x y ↔ Path f.cause (i.idea x) (i.idea y)) ∧
    ∀ x y, Path f.cause x y → Path (IdeaOrder f i) (i.idea x) (i.idea y) := by
  obtain ⟨edges,paths⟩ := formal h i.faithful modal law effective
  exact ⟨edges,paths,fun _ _ => p7Forward h.cognition i⟩

theorem contentCost (h : Ground f) (i : Ideas f) (modal : ∀ x, ¬ Substance f (i.idea x))
    (m : Mechanism f Act K D) (effective : Effective m) (law : SameTests i.idea m) :
    (∀ x y, Path (IdeaOrder f i) (i.idea x) (i.idea y) →
      Path f.cause (i.idea x) (i.idea y)) ↔ FiniteAnalysis f (fun _ => True) := by
  have paths := (p7 h i modal m effective law).2.1
  rw [← parallelCost h.cognition i]
  exact ⟨fun back x y => ⟨p7Forward h.cognition i,fun p => (paths x y).mpr (back x y p)⟩,
    fun all x y p => (paths x y).mp ((all x y).mpr p)⟩

end Ethica.Proofs.II
