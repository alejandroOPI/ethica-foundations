import Ethica.Proofs.LimitTests

namespace Ethica.Proofs.I.HistoryTests

open LimitTests

/-- Use exactly the causal line of fullRegress. Each action answers
a sequence of questions. The switch changes which question is
copied from the preceding actor. -/
abbrev Report := Nat → Prop

def input (lower : Bool) (x k : Nat) := 2 ≤ x ∧ (lower = false ∨ 0 < k)

def index (lower : Bool) (k : Nat) := if lower then k-1 else k

def copy (lower : Bool) : Mechanism (model false) Report Nat Prop where
  test a k := a k
  enabled _ _ := True
  uses i j := input lower j.1 j.2 ∧ i.1 = j.1+1 ∧ i.2 = index lower j.2
  causal := by
    rintro ⟨y,l⟩ ⟨x,k⟩ ⟨⟨big,_⟩,next,_⟩
    change 2 ≤ x at big
    change y = x+1 at next
    exact Or.inr ⟨by omega,by omega⟩
  answer _ x k u := (input lower x k ∧ u (x+1) (index lower k) True) ∨
    (¬ input lower x k ∧ 2 ≤ x ∧ x % 2 = 0)
  localAnswer := by
    intro _ x k u v agree
    apply propext
    apply or_congr _ Iff.rfl
    exact ⟨fun ⟨on,yes⟩ => ⟨on,(agree _ _ ⟨on,rfl,rfl⟩ True).mp yes⟩,
      fun ⟨on,yes⟩ => ⟨on,(agree _ _ ⟨on,rfl,rfl⟩ True).mpr yes⟩⟩

def report (lower w : Bool) (x : Nat) : Report :=
  fun k => 2 ≤ x ∧ (if lower then (x+k) % 2 = 0 else w = true)

def line (lower : Bool) : History (model false) Bool Report where
  initial := false
  source _ := 0
  divine := actions.divine
  present _ _ := True
  acts w x a := a = report lower w x
  event x _ := result x
  precedes w := EventOrder (model false) (fun x _ => result x) (fun x a => a = report lower w x)

theorem read (lower w : Bool) (x k : Nat) :
    Readout (line lower) (copy lower) w x k True ↔ report lower w x k := by
  change (∃ a : Report, a = report lower w x ∧ a k = True) ↔ _
  simp

theorem fits (lower w : Bool) (x : Nat) :
    Fits (line lower) (copy lower) w x (report lower w x) := by
  intro k
  change report lower w x k =
    ((input lower x k ∧ Readout (line lower) (copy lower) w (x+1) (index lower k) True) ∨
    (¬ input lower x k ∧ 2 ≤ x ∧ x % 2 = 0))
  rw [read]
  apply propext
  cases lower <;> cases w <;> cases k <;> simp [report,input,index] <;> omega

theorem operation (lower : Bool) : Operation product (line lower) (copy lower) where
  law := by
    intro w x a
    change a = report lower w x ↔ True ∧ Fits (line lower) (copy lower) w x a
    refine ⟨fun eq => eq.symm ▸ (show True ∧ Fits (line lower) (copy lower) w x
      (report lower w x) from ⟨trivial,fits lower w x⟩),?_⟩
    exact fun ⟨_,ok⟩ => funext fun k => (ok k).trans (fits lower w x k).symm
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => (copy lower).answer g x k u,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

theorem actionCauses (lower : Bool) : ActCauses (line lower) where
  effective w x _ _ := effective.effective w x (result x) rfl
  transitive := effective.transitive

theorem descends : GroundedTests (copy true) := by
  rintro ⟨chain,steps⟩
  have bound (n : Nat) : (chain n).2 + n ≤ (chain 0).2 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have step := steps n
      simp [copy,input,index] at step
      omega
  have bad := bound ((chain 0).2+1)
  omega

/-- The line is infinite even in the example satisfying I.33.
At any particular output test only finitely many earlier answers matter. -/
theorem infiniteLine :
    Ground (model false) ∧ Operation product (line true) (copy true) ∧
    ActCauses (line true) ∧
    (∀ n, Link (track false) (n+3) (n+2) ∧ (copy true).uses (n+3,0) (n+2,1)) ∧
    GroundedTests (copy true) ∧ Invariable (line true) 0 := by
  obtain ⟨g,r,inv⟩ := globalOrder (foundation false) product (operation true) descends (fun _ => rfl)
  exact ⟨foundation false,operation true,actionCauses true,fun n =>
    ⟨adjacent _ (by omega),⟨by simp [input],rfl,rfl⟩⟩,descends,Witness.only r.1.1.1 ▸ inv⟩

theorem changed : Varies (line false) (copy false) false true (2,0) := by
  intro same
  have eq := same True
  simp only [read,report] at eq
  simp at eq

/-- The very same subjects and divine source support two histories.
Every action has an external cause and the rule is locally deterministic.
Even the indices of the actors never repeat in the varying chain. -/
theorem alternatives :
    Ground (model false) ∧ Operation product (line false) (copy false) ∧
    TracksOrder (line false) ∧ ActCauses (line false) ∧
    (∀ w x, Settled (line false) 0 w x) ∧
    (∀ n, Link (track false) (n+3) (n+2) ∧ (copy false).uses (n+3,0) (n+2,0)) ∧
    Descent (line false) (copy false) false true ∧ ¬ GroundedTests (copy false) ∧
    ¬ SameInputs (line false) (copy false) false true 2 ∧
    Determines (line false) false 0 2 (report false false 2) ∧
    ¬ Determines (line false) true 0 2 (report false false 2) ∧
    ¬ ∃ g, Invariable (line false) g := by
  obtain ⟨g,r,all⟩ := totalOperation (foundation false) product (operation false)
  rw [Witness.only r.1.1.1] at all
  have drift := traceVariation (w := false) (v := true) (operation false).law rfl all changed
  have old : Determines (line false) false 0 2 (report false false 2) := ⟨rfl,Or.inl rfl⟩
  have lost : ¬ Determines (line false) true 0 2 (report false false 2) := by
    intro wrong
    have eq := congrFun (show report false false 2 = report false true 2 from wrong.1) 0
    simp [report] at eq
  refine ⟨foundation false,operation false,fun _ => rfl,actionCauses false,all,
    fun n => ⟨adjacent _ (by omega),⟨by simp [input],rfl,rfl⟩⟩,
    drift,fun base => noDrift base _ _ drift,
    fun same => lost (completeCause (operation false).law old true rfl same),old,lost,?_⟩
  rintro ⟨s,fixed⟩
  obtain ⟨a,unique⟩ := fixed.1 2
  have eq := (unique false).2 _ old.1
  exact lost ⟨eq.symm ▸ (unique true).1.1,old.2⟩

/-- With the action record held fixed, a separate relation of
precedence can still vary unless linked to the events. -/
def shifted : History (model false) Bool Report :=
  { line true with precedes := fun w x y => w = true ∧ x = 3 ∧ y = 2 }

theorem precedenceGap :
    Operation product shifted (copy true) ∧ GroundedTests (copy true) ∧
    (∀ w v, shifted.acts w = shifted.acts v) ∧
    (∀ w x y, shifted.precedes w x y → (model false).cause x y) ∧
    ¬ TracksOrder shifted ∧ ¬ ∃ g, Invariable shifted g := by
  have op : Operation product shifted (copy true) := by
    have old := operation true
    exact ⟨old.law,old.realizes,old.represent,old.separate,old.manifest⟩
  have no : ¬ ∃ g, Invariable shifted g := by
    rintro ⟨_,inv⟩
    have eq := congrFun (congrFun (inv.2.2 false true) 3) 2
    simp [shifted] at eq
  refine ⟨op,descends,fun _ _ => rfl,?_,?_,no⟩
  · rintro _ _ _ ⟨_,rfl,rfl⟩
    exact Or.inr ⟨by decide,by decide⟩
  · intro ordered
    obtain ⟨g,_,inv⟩ := globalOrder (foundation false) product op descends ordered
    exact no ⟨g,inv⟩

/-- Membership in a history by itself cannot certify a unique act.
Two acts may pass exactly the same tests. -/
def blind : Mechanism (model false) Bool Unit Bool where
  test _ _ := true
  enabled _ _ := True
  uses _ _ := False
  causal _ _ edge := edge.elim
  answer _ _ _ _ := true
  localAnswer _ _ _ _ _ _ := rfl

def both : History (model false) Bool Bool where
  initial := false
  source _ := 0
  divine := actions.divine
  present _ _ := True
  acts _ _ _ := True
  event x _ := result x
  precedes _ := EventOrder (model false) (fun x (_ : Bool) => result x) (fun _ _ => True)

theorem indistinct :
    Governed both blind ∧ GroundedTests blind ∧ TracksOrder both ∧
    (∀ g x, Follows product g x → blind.enabled g x) ∧
    (∀ g x u, ∃ a, ∀ k, blind.test a k = blind.answer g x k u) ∧
    (∀ w x, both.present w x) ∧
    Determines both true 0 2 true ∧ Determines both true 0 2 false ∧
    ¬ Settled both 0 true 2 := by
  refine ⟨fun _ _ _ => ⟨fun _ => ⟨trivial,fun _ => rfl⟩,fun _ => trivial⟩,
    fun ⟨_,edges⟩ => edges 0,fun _ => rfl,fun _ _ _ => trivial,
    fun _ _ _ => ⟨false,fun _ => rfl⟩,fun _ _ => trivial,
    ⟨trivial,Or.inl rfl⟩,⟨trivial,Or.inl rfl⟩,?_⟩
  rintro ⟨_,_,_,one⟩
  exact Bool.false_ne_true ((one false trivial).trans (one true trivial).symm)

/-- Separate feasibility of the answers. Both tests measure the same
bit of an action, yet the law asks for opposite answers. -/
def incompatible : Mechanism (model false) Bool Bool Bool where
  test a _ := a
  enabled _ _ := True
  uses _ _ := False
  causal _ _ edge := edge.elim
  answer _ _ k _ := k
  localAnswer _ _ _ _ _ _ := rfl

def empty : History (model false) Bool Bool :=
  { both with acts := fun _ _ _ => False, present := fun _ _ => False,
              precedes := fun _ => EventOrder (model false) both.event (fun _ _ => False) }

theorem impossibleAnswers :
    Governed empty incompatible ∧ GroundedTests incompatible ∧ TracksOrder empty ∧
    (∀ g x, Follows product g x → incompatible.enabled g x) ∧
    (∀ a b, (∀ k, incompatible.test a k = incompatible.test b k) → a = b) ∧
    (∀ g x k u, ∃ a, incompatible.test a k = incompatible.answer g x k u) ∧
    (∀ w x, (∃ a, empty.acts w x a) → empty.present w x) ∧
    ¬ ∃ a, empty.acts true 2 a := by
  refine ⟨?_,fun ⟨_,edges⟩ => edges 0,fun _ => rfl,fun _ _ _ => trivial,
    fun _ _ same => same false,fun _ _ k _ => ⟨k,rfl⟩,fun _ _ ⟨_,bad⟩ => bad,
    fun ⟨_,bad⟩ => bad⟩
  intro w x a
  exact ⟨fun bad => False.elim bad,fun ⟨_,fit⟩ =>
    Bool.false_ne_true ((fit false).symm.trans (fit true))⟩

theorem functionalGap :
    PartI.Determinate (line false).acts ∧ ¬ PartI.Invariant (line false).acts ∧
    ¬ ∃ o : Order (model false) Bool Report,
      Realizes product o ∧ o.source = (line false).source ∧ o.acts = (line false).acts := by
  have no : ¬ PartI.Invariant (line false).acts := by
    intro inv
    have eq : report false false 2 = report false true 2 := inv false true 2 _ rfl
    have bad := congrFun eq 0
    simp [report] at bad
  exact ⟨fun w x => ⟨report false w x,rfl,fun _ act => act⟩,no,
    fun order => no (((functionalIff (foundation false) product _).mp order).2)⟩

/-- Finite volitions on the varying line have a distinct determiner
in every history even though their actions can vary. -/
theorem constrainedVariation :
    ¬ FreeCause (line false) 2 ∧
    (∃ seq : Nat → Nat, seq 0 = 2 ∧ ∀ n, ModeWithGap (track false) (seq n) ∧
      Link (track false) (seq (n+1)) (seq n) ∧
      ConstrainedBy (line false) (seq n) (seq (n+1))) ∧
    ¬ PartI.Invariant (line false).acts := by
  obtain ⟨_,_,_,no,_,routes⟩ :=
    willInHistories (Point := Bool) (foundation false) product (operation false) (will := 2)
      ⟨0,by decide,Or.inl rfl⟩
  have origin : Origin (track false) := by
    intro x non
    exact (live x non (Or.inr ⟨rfl,rfl⟩)).imp_right fun ⟨y,edge,_⟩ => ⟨y,edge⟩
  have gap : ¬ Unbounded (track false) 2 := by
    intro all
    have bad := all false false
    simp [track] at bad
  exact ⟨no,(routes _).unrestricted (date false) origin (actionCauses false) gap,functionalGap.2.1⟩

def thought : Thought ScopeTests.multiple 0 where
  thinking x := 0 < x
  prior := by
    intro y x link _high
    have edge := link.2.2.1
    simp only [ScopeTests.multiple] at edge
    omega
  first _ _ rule _ := rule.1

theorem throughThought :
    ¬ FreeCause Witness.order.history 3 ∧
    EternalAspect Witness.frame 0 0 ∧ Consequence ScopeTests.multiple 0 3 ∧
    ∃ y, thought.thinking y ∧ Link ScopeTests.multiple y 3 ∧
      Consequence ScopeTests.multiple 0 y := by
  obtain ⟨g,r,_,no,_,routes⟩ :=
    willInHistories (Point := Bool) Witness.ground Witness.production
      (Order.operation Witness.consistent.2.1) (will := 3) ⟨0,by decide,Or.inl rfl⟩
  rw [Witness.only r.1.1.1] at routes
  obtain ⟨_,_,_,fromWhole,indirect,_⟩ := ScopeTests.mediated
  obtain ⟨aspect,all,either⟩ := (routes ScopeTests.multiple).2 fromWhole 0 thought (by change 0 < 3; decide)
  exact ⟨no,aspect,all,either.resolve_left (indirect 0)⟩

/-- Merely recording histories in which every link copies false
does not remove the infinite dependence of the questions. -/
def oneBranch : History (model false) Bool Report :=
  { line false with acts := fun _ => (line false).acts false,
                    precedes := fun _ => (line false).precedes false }

theorem sufficientOnly :
    Operation product oneBranch (copy false) ∧ Invariable oneBranch 0 ∧
      ¬ GroundedAt (copy false) 2 := by
  have op := operation false
  refine ⟨⟨fun _ => op.law false,op.realizes,op.represent,op.separate,fun _ _ _ => trivial⟩,
    ⟨fun x => ⟨report false false x,fun _ => ⟨⟨rfl,Or.inl rfl⟩,fun _ eq => eq⟩⟩,
      fun _ _ => trivial,fun _ _ => rfl⟩,?_⟩
  exact fun no => no ⟨fun n => (n+2,0),rfl,fun n => ⟨by simp [input],rfl,rfl⟩⟩

/-- The same reports and actions can be kept while denying the
bridge from exercise to presence. -/
def absent : History (model false) Bool Report :=
  { line true with present := fun w x => (model false).holds w x }

theorem absentActor :
    Governed absent (copy true) ∧ (∀ w x, absent.acts w x = (line true).acts w x) ∧
    Determines absent false 0 2 (report true false 2) ∧ ¬ absent.present false 2 ∧
    ¬ Operation product absent (copy true) := by
  have gap : ¬ absent.present false 2 := by simp [absent,model]
  exact ⟨(operation true).law,fun _ _ => rfl,⟨rfl,Or.inl rfl⟩,gap,
    fun op => gap (op.manifest false 2 ⟨report true false 2,rfl⟩)⟩

/-- Even a recorded action with a distinct cause fails the positive
conclusion of I.32 if the actor is absent at one of the histories. -/
theorem absentWill :
    (∃ y, y ≠ 2 ∧ (model false).needs 2 y) ∧ ¬ FreeCause absent 2 ∧
      ¬ ∃ y, ConstrainedBy absent 2 y := by
  have cause : (model false).cause 0 2 := .inl rfl
  have cog := (foundation false).cognition
  exact ⟨⟨0,by decide,cog 0 2 cause⟩,
    fun free => directProduct24 false cog cause (by decide) free.1,
    fun ⟨_,under⟩ => absentActor.2.2.2.1 (under.2.2 false).1⟩

end Ethica.Proofs.I.HistoryTests
