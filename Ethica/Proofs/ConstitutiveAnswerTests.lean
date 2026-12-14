import Ethica.Proofs.ConstitutiveAnswer
import Ethica.Proofs.DurationKnowledgeTests

namespace Ethica.Proofs.II.ConstitutiveAnswerTests

open I PartII DurationKnowledgeTests EncounterJudgment ConstitutiveAnswer

abbrev World := Bool × Nat
abbrev Act := Bool → Prop

def observer := viewer (fun _ => 0) 0

/-- Two independent questions about a single act. The second
answer changes between two cases the observer cannot separate. -/
def question (w : World) (k : Bool) := if k then w.2 = 0 else w.1 = true

def active (x : Nat) := 0 < x ∧ x % 3 = 0

def value (w : World) (x : Nat) (k : Bool) := active x ∧ question w k

noncomputable def rootName := Classical.choose (I.root ground)

private theorem rooted : Root frame rootName := Classical.choose_spec (I.root ground)

noncomputable def history : History frame World Act where
  initial := (true,0)
  source _ := rootName
  divine _ := rooted.1.1
  present _ _ := True
  acts w x a := a = value w x
  event x _ := x
  precedes w := EventOrder frame (fun x _ => x) (fun x a => a = value w x)

/-- At each positive multiple of three the answer comes from
the same key three places further back. Both regresses are live. -/
def mechanism : Mechanism frame Act Bool Prop where
  test a k := a k
  enabled _ _ := True
  uses fromNode toNode := active toNode.1 ∧ fromNode = (toNode.1+3,toNode.2)
  causal := by
    rintro _ _ ⟨active,rfl⟩
    exact Or.inr ⟨Nat.ne_of_gt active.1,Or.inr (Or.inr ⟨active.2,rfl⟩)⟩
  answer _ x k states := active x ∧ states (x+3) k True
  localAnswer _ _ _ _ _ agree :=
    propext (and_congr_right fun act => agree _ _ ⟨act,rfl⟩ _)

theorem operation : Operation powers history mechanism where
  law := by
    intro w x a
    have read (k) : Readout history mechanism w (x+3) k True ↔ value w (x+3) k := by
      change (∃ b : Act, b = value w (x+3) ∧ b k = True) ↔ _
      simp
    have fixed (k) : value w x k =
        mechanism.answer (history.source w) x k (Readout history mechanism w) := by
      change _ = (active x ∧ Readout history mechanism w (x+3) k True)
      rw [read]
      exact propext ⟨fun h => ⟨h.1,⟨by omega,by have := h.1.2; omega⟩,h.2⟩,
        fun h => ⟨h.1,h.2.2⟩⟩
    exact ⟨fun eq => ⟨trivial,fun k => (congrFun (show a = value w x from eq) k).trans (fixed k)⟩,
      fun fit => funext fun k => (fit.2 k).trans (fixed k).symm⟩
  realizes _ _ _ := trivial
  represent _ x _ state := ⟨fun k => active x ∧ state (x+3) k True,fun _ => rfl⟩
  separate _ _ same := funext same
  manifest _ _ _ := trivial

def visible (k : Bool) := k = false

theorem reads : readable observer history mechanism visible := by
  intro z _ v same k available answer
  have on : true = v.1 := congrArg Prod.fst same
  have matchKey : value observer.now z k = value v z k := by
    change k = false at available
    subst k
    change (active z ∧ true = true) = (active z ∧ v.1 = true)
    rw [← on]
  change (∃ a : Act, a = value observer.now z ∧ a k = answer) ↔
    ∃ a : Act, a = value v z ∧ a k = answer
  simp [matchKey]

theorem path (k : Bool) :
    ∃ c : Nat → Nat × Bool, c 0 = (12,k) ∧
      (∀ n, mechanism.uses (c (n+1)) (c n)) ∧ ∀ n, (c n).2 = k := by
  refine ⟨fun n => (12 + 3*n,k),rfl,fun n => ?_,fun _ => rfl⟩
  change active (12 + 3*n) ∧ (12 + 3*(n+1),k) = (12 + 3*n + 3,k)
  unfold active
  exact ⟨⟨by omega,by omega⟩,Prod.ext (by dsimp; omega) rfl⟩

theorem selected :
    covered observer mechanism visible 12 false ∧
    ¬ covered observer mechanism visible 12 true ∧
    ¬ Profiles.Settled (observer.view 15) (fun v => question v true) observer.now := by
  refine ⟨?_,?_,?_⟩
  · intro c start all
    have step := (all 0).2
    rw [start] at step
    exact ⟨0,by rw [step]; rfl,by rw [step]; rfl⟩
  · intro cover
    obtain ⟨c,start,links,same⟩ := path true
    obtain ⟨n,_,hit⟩ := cover c start links
    exact Bool.false_ne_true ((show (c (n+1)).2 = false from hit).symm.trans (same _))
  · intro known
    exact (by decide : (1 : Nat) ≠ 0) (Eq.mp (known (true,1) rfl) rfl)

/-- The first entry identifies the first test locally. It does not
do so everywhere. The second entry varies even at fixed first entry. -/
def entries (v : World) (k : Bool) :=
  if k then (if v.2 = 0 then 6 else 7) else (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8)

def book : EvidenceBook ideas World Bool :=
  ⟨fun v k => ideas.idea (entries v k),entries⟩

def target (w : World) := question w false

theorem fit : FullAccount.Fit book (alone false) observer.now :=
  FullAccount.coded book _ _ ((fullAnalysis (f := frame)).mpr III.EndeavourTests.back) (fun _ => rfl)

theorem incomplete :
    ¬ book.isolates (alone false) observer.now ∧ ¬ PartII.Determines book.about target := by
  constructor
  · rintro ⟨stock,use,fix⟩
    have same : book.agrees observer.now (true,1) stock := by
      intro k mem
      rw [use k mem]
      rfl
    exact (by decide : (6 : Nat) ≠ 7) (congrFun (fix _ same) true)
  · intro complete
    have all : book.about (true,2) = book.about (false,2) := by
      funext k
      cases k <;> rfl
    exact Bool.false_ne_true (Eq.mp (complete _ _ all) rfl)

/-- The stock reads a test at 15. The question is at 12. The
selected chain reaches 15 before continuing indefinitely. -/
theorem integrated :
    First observer.toActivity 15 ∧
    Profiles.Settled (observer.view 15) target observer.now ∧
    decisive book (alone false) observer.now target ∧
    (∃ p : Prop, ¬ book.excluded (alone false) (fun w => target w = p) observer.now) ∧
    ∀ p : Prop, ¬ book.excluded (alone false) (fun w => target w = p) observer.now → p = True := by
  have readView (v : World) (agree : book.agrees observer.now v (· = false)) :
      observer.view 15 observer.now = observer.view 15 v := by
    have matchEntry := agree false rfl
    change 3 = (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8) at matchEntry
    split at matchEntry
    · rename_i yes
      exact Prod.ext yes.1.symm rfl
    · contradiction
  have expressed : expresses history mechanism (ideas.idea 3) false target := by
    refine ⟨id,fun w a act => ?_⟩
    change a = value w 12 at act
    subst a
    exact propext ⟨fun yes => ⟨by unfold active; decide,yes⟩,And.right⟩
  have applyHere (p : Prop) (openP : ¬ book.excluded (alone false)
      (fun w => target w = p) observer.now) :=
    II.byAvailableAnswers observer ground operation book _ fit (stock := (· = false)) (fun _ eq => eq)
      readView expressed reads selected.1 openP
  have possible : ¬ book.excluded (alone false) (fun w => target w = True) observer.now := by
    rintro ⟨stock,use,deny⟩
    exact deny observer.now (FullAccount.consulted book _ _ ground fit stock use) (eq_true rfl)
  obtain ⟨first,settled,decision,_⟩ := applyHere True possible
  exact ⟨first,settled,decision,⟨True,possible⟩,
    fun p yes => (applyHere p yes).2.2.2.trans (eq_true rfl)⟩

end Ethica.Proofs.II.ConstitutiveAnswerTests
