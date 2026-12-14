import Ethica.Proofs.ThinkingActs
import Ethica.Proofs.AttributeTests

namespace Ethica.Proofs.I.ThoughtFormTests

open Witness II.Tests ThoughtForm V

abbrev R := Option Nat ⊕ II.Referent Nat Nat

def key (a : Nat) : R := .inl (some a)

/-- Keep the production, attribute presentations and modal concepts
from II.1. Let a presentation of any attribute present the bearer. -/
def expanded : II.Concepts frame products.express (Option Nat) := { basis with
  form := fun x u => (x = 0 ∧ ∃ a, u (key a)) ∨ basis.form x u }

abbrev d := expanded.formation

theorem exchange : Exchangeable frame d.key d.conceive := by
  intro _ a _ _ _ perm _ fixed u success
  change u (perm (d.key a))
  rw [fixed]
  exact success

theorem omits : Omission frame d.key d.conceive :=
  fun _ a _ _ => ⟨fun c => c = key a,rfl,.inl none,by simp [d,expanded,II.Concepts.formation,
    II.key,basis],by simp [key]⟩

theorem access : Bearer frame d :=
  fromPresentations fun _ sub a _ _ yes => Or.inl ⟨only sub,a,yes⟩

theorem pass : II.Passage expanded := by
  refine ⟨⟨d.conceive,fun _ _ => id,exchange,omits⟩,?_,passage.recognizes⟩
  exact II.inheritsOfTransfer _ fun x a mode via u h =>
    Or.inr (transfer x a mode via u h)

/-- Keep the existing ideas 3n+3. Assign three types of other act
to the remaining positive indices in the thought channel. The index
specifies a role. No laws of desire or love follow from its name. -/
inductive Act where
  | understand | will | desire | love | external

def kind (x : Nat) : Act :=
  if x % 3 = 0 then .understand else if x % 3 = 1 then .external
  else if x % 9 = 2 then .will else if x % 9 = 5 then .desire else .love

def focus (x : Nat) := if x % 3 = 0 then presentation.object x else x / 9

/-- Consider all effects of one source. For source 0 the range is
universal. For source 1 the range consists of just effect 2. -/
def objects (x : Nat) : Nat → Prop := frame.cause (focus x)

def acts : Operations Nat R Act (Act ⊕ Prop) where
  kind := kind
  report x j := if j = key 0 then .inl (kind x) else
    match j with
    | .inr (.inl y) => .inr (objects x y)
    | _ => .inr False

theorem sameReports (x y : Nat) (j : R) (other : j ≠ key 0)
    (same : objects x = objects y) : acts.report x j = acts.report y j := by
  simp only [acts,other,ite_false,same]

theorem recognizes (x : Nat) (mental : channel x = 0) : Discerns (basis.form x) acts x := by
  intro u success y agree
  change u (key (channel x)) at success
  rw [mental] at success
  have eq := agree _ success
  simp only [acts,ite_true] at eq
  exact Sum.inl.inj eq

theorem distinguishes (x : Nat) (pos : x ≠ 0) (mental : channel x = 0) :
    Discerns (d.form x) acts x :=
  fun u h => recognizes x mental u (h.resolve_left fun both => pos both.1)

theorem four (n : Nat) :
    kind (presentation.idea n) = .understand ∧ kind (9*n+2) = .will ∧
    kind (9*n+5) = .desire ∧ kind (9*n+8) = .love ∧
    ∀ x ∈ [presentation.idea n,9*n+2,9*n+5,9*n+8],
      frame.holds true x ∧ x ≠ 0 ∧ channel x = 0 ∧ objects x = frame.cause n := by
  have ranges (x : Nat) (same : focus x = n) : objects x = frame.cause n := by
    rw [objects,same]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [kind,presentation]
  · unfold kind
    split <;> try omega
    split <;> try omega
    split <;> first | rfl | omega
  · simp [kind,show (9*n+5)%3 = 2 by omega,show (9*n+5)%9 = 5 by omega]
  · simp [kind,show (9*n+8)%3 = 2 by omega,show (9*n+8)%9 = 8 by omega]
  · intro x mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,presentation] at mem
    refine ⟨Or.inr rfl,by omega,?_,ranges _ ?_⟩
    · unfold channel
      split <;> omega
    · simp only [focus,presentation]
      split <;> omega

def family (x : Nat) := ∃ n, x ∈ [presentation.idea n,9*n+2,9*n+5,9*n+8]

theorem contrasts (x : Nat) (member : family x) : Contrast acts x (key 0) := by
  obtain ⟨n,hx⟩ := member
  obtain ⟨under,will,_,_,all⟩ := four n
  have hit := (all x hx).2.2.2
  by_cases yes : kind x = .understand
  · exact sameObjects objects acts (sameReports x)
      (hit.trans (all (9*n+2) (by simp)).2.2.2.symm)
      (show kind x ≠ kind (9*n+2) by simp [yes,will])
  · exact sameObjects objects acts (sameReports x)
      (hit.trans (all (presentation.idea n) (by simp)).2.2.2.symm)
      (show kind x ≠ kind (presentation.idea n) by simpa only [under] using yes)

theorem discerns (x : Nat) (member : family x) : Discerns (d.form x) acts x := by
  obtain ⟨n,hx⟩ := member
  obtain ⟨_,pos,mental,_⟩ := (four n).2.2.2.2 x hx
  exact distinguishes x pos mental

theorem different : ∃ b, d.key b ≠ key 0 := ⟨1,by decide⟩

theorem everyAct (x : Nat) (member : family x) :
    ModeOf frame x 0 ∧ ¬ Intrinsic frame x ∧
    (∀ j, Indispensable (d.form x) j ↔ j = key 0) ∧ products.express x 0 := by
  obtain ⟨g,r,mode,_,_,_,non,_,_,_,required,⟨a,name,via,_⟩,_⟩ :=
    p31 ground products d exchange omits access pass.inherits acts
      (discerns x member) (contrasts x member) different
  have zero : a = 0 := Option.some.inj (Sum.inl.inj name)
  exact ⟨only r.1.1.1 ▸ mode,non,required,zero ▸ via⟩

theorem bothRanges :
    (∀ x, objects (presentation.idea 0) x) ∧
    (∀ x, objects (presentation.idea 1) x ↔ x = 2) ∧
    ModeOf frame (presentation.idea 0) 0 ∧ ModeOf frame (presentation.idea 1) 0 := by
  refine ⟨fun _ => Or.inl rfl,?_,(everyAct _ ⟨0,by simp⟩).1,(everyAct _ ⟨1,by simp⟩).1⟩
  intro x
  change frame.cause 1 x ↔ x = 2
  simp only [frame]
  omega

theorem identified :
    ∃ g a, Root frame g ∧ II.AttributeOf expanded g family (some 0) a :=
  II.thoughtFromActs ground products.articulate expanded pass access acts
    ⟨presentation.idea 0,0,by simp⟩ ⟨1,by decide⟩ discerns contrasts

theorem will (n : Nat) :
    ∃ g, Root frame g ∧ ConstrainedBy order.history (9*n+2) g ∧
      ¬ FreeCause order.history (9*n+2) := by
  have member : family (9*n+2) := ⟨n,by simp⟩
  have realized : Realizes products order := fun _ _ _ => trivial
  obtain ⟨g,_,r,_,_,_,driven,forced,_⟩ := willUnder (Point := Bool)
    ground products (Order.operation realized) d exchange omits access pass.inherits acts
    (discerns _ member) (contrasts _ member) different
  exact ⟨g,r,driven,forced⟩

/-- The unmodified II.1 concepts preserve every modal explanation.
Even the same contrast with will now holds for the substance itself.
Changing just how the bearer is conceived changes the verdict. -/
theorem failedAccess :
    II.Passage basis ∧ Discerns (basis.form 0) acts 0 ∧ Contrast acts 0 (key 0) ∧
    Substance frame 0 ∧ ¬ Bearer frame basis.formation ∧
    ¬ Discerns (d.form 0) acts 0 := by
  have contrast : Contrast acts 0 (key 0) :=
    sameObjects objects acts (sameReports 0) (y := 2) rfl (by intro h; contradiction)
  have need := requires (recognizes 0 rfl) contrast
  refine ⟨passage,recognizes 0 rfl,contrast,sub,?_,?_⟩
  · intro law
    have eq : key 0 = key 1 :=
      bearerIff.mp law 0 sub 1 (Or.inl rfl) _ need (· = key 1) rfl
    contradiction
  · intro disc
    exact excludes ground exchange omits access different (requires disc contrast) sub

/-- Let every aid disclose the kind of operation, leaving both the
objects of attention and the distinction between the acts intact. -/
def duplicate : Operations Nat R Act Act := ⟨kind,fun x _ => kind x⟩

theorem leaked :
    objects 0 = objects 2 ∧ duplicate.kind 0 ≠ duplicate.kind 2 ∧
    Discerns (d.form 0) duplicate 0 ∧ ¬ Contrast duplicate 0 (key 0) ∧
    Substance frame 0 := by
  refine ⟨rfl,by intro eq; contradiction,?_,?_,sub⟩
  · rintro u (⟨_,a,access⟩ | access) y same
    · exact same (key a) access
    · exact same (key 0) access
  · rintro ⟨y,different,agree⟩
    exact different (agree (key 1) (by decide))

/-- Keep all the reports, but give each of the infinitely many
attributes the very same basic concept. No other name is left. -/
def oneName : Formation Nat Nat R :=
  ⟨fun _ => key 0,fun _ u => u (key 0),fun _ u => u (key 0)⟩

theorem merged :
    Exchangeable frame oneName.key oneName.conceive ∧ Omission frame oneName.key oneName.conceive ∧
    Bearer frame oneName ∧ Modal frame products.express oneName ∧
    Discerns (oneName.form 0) acts 0 ∧ Contrast acts 0 (key 0) ∧
    (∀ b, oneName.key b = key 0) ∧ Substance frame 0 := by
  refine ⟨?_,?_,fromPresentations (fun _ _ _ _ _ => id),fun _ _ _ _ _ => id,
    recognizes 0 rfl,failedAccess.2.2.1,fun _ => rfl,sub⟩
  · intro _ a _ _ _ perm _ fixed u ok
    change u (perm (oneName.key a))
    rw [fixed]
    exact ok
  · exact fun _ _ _ _ => ⟨(· = key 0),rfl,key 1,(by decide : key 1 ≠ key 0),by decide⟩

/-- Replace only the expression relation with the earlier production
on this very frame. The idea still needs thought, yet now expresses
a different attribute. Access to the bearer alone cannot identify
the attribute of a mode. -/
theorem changedExpression :
    Bearer frame d ∧ Discerns (d.form 3) acts 3 ∧ Contrast acts 3 (key 0) ∧
    ModeOf frame 3 0 ∧ production.express 3 2 ∧
    ¬ (∃ a, production.express 3 a ∧ d.key a = key 0) ∧
    ¬ Modal frame production.express d := by
  have member : family 3 := ⟨0,List.mem_cons_self⟩
  have via : production.express 3 2 := Or.inr rfl
  refine ⟨access,discerns _ member,contrasts _ member,(everyAct 3 member).1,via,?_,?_⟩
  · rintro ⟨a,expr,same⟩
    have zero : a = 0 := Option.some.inj (Sum.inl.inj same)
    subst a
    exact expr.elim (by decide) (by decide)
  · intro law
    have need := requires (discerns _ member) (contrasts _ member)
    have eq : key 0 = key 2 :=
      law 3 2 (fun s => (by decide : 3 ≠ 0) (only s)) via _ need (· = key 2) rfl
    contradiction

/-- Keep the thought channel and the attribute presentations, but
use the alternative aids from the II.1 tests for forming modes. -/
def assisted : Formation Nat Nat R := { d with
  form := fun x u => (x = 0 ∧ ∃ a, u (key a)) ∨ flexible.form x u }

theorem assistedAccess : Bearer frame assisted :=
  fromPresentations fun _ sub a _ _ yes => Or.inl ⟨only sub,a,yes⟩

theorem assistedModal : Modal frame products.express assisted := by
  intro x a mode via j need u formed
  have req : II.Requires flexible x j := fun v ok => need v (Or.inr ok)
  have matchKey := II.requiredKey ground flexible flexiblePass mode via req
  rw [matchKey]
  exact formed

/-- No gap in existence and no missing object. There is exactly one
indispensable conceptual aid, but that aid alone never suffices. -/
theorem permanent :
    Ground constantFrame ∧ Necessary constantFrame 3 ∧ (∀ x, objects 3 x) ∧
    ModeOf constantFrame 3 0 ∧ ¬ Intrinsic constantFrame 3 ∧
    (∃ u, assisted.form 3 u ∧ u (key 0)) ∧
    (∀ j, Indispensable (assisted.form 3) j ↔ j = key 0) ∧
    ¬ assisted.form 3 (· = key 0) := by
  let p : Production constantFrame := ⟨products.express,products.articulate,products.efficacy⟩
  have swap : Exchangeable constantFrame assisted.key assisted.conceive :=
    fun s a sub has _ => exchange s a sub has (fun _ => involvesSelf frame sub)
  have ok : Discerns (assisted.form 3) acts 3 := by
    intro u success
    have plenty := success.resolve_left fun h => (by decide : 3 ≠ 0) h.1
    exact recognizes 3 rfl u plenty.1
  have variation : Contrast acts 3 (key 0) := contrasts 3 ⟨0,List.mem_cons_self⟩
  obtain ⟨g,r,mode,_,_,_,non,_,_,formed,required,_⟩ :=
    p31 constantGround p assisted swap omits assistedAccess assistedModal acts ok
      variation different
  exact ⟨constantGround,fun _ => trivial,fun _ => Or.inl rfl,only r.1.1.1 ▸ mode,
    non,formed,required,fun singleton => noSingleton.2.2.2 3
      (singleton.resolve_left fun h => (by decide : 3 ≠ 0) h.1)⟩

end Ethica.Proofs.I.ThoughtFormTests
