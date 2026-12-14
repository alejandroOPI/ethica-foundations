import Ethica.Proofs.SelfAccess
import Ethica.Proofs.BodilyKnowledgeTests

namespace Ethica.Proofs.II.SelfAccessTests

open I PartII SelfAccess BodilyKnowledge IdeaPartTests RegenerationTests

/-- Double each world of II.19. The first bit still determines
presence and causal exercise. The second gates reception of the
joint effect as a bodily affection. Both trials have a live body. -/
def scene : Frame Nat Nat (Bool × Bool) :=
  { paired with holds := fun v => world.holds v.1 }

def names : Ideas scene where
  thought := ideas.thought
  extension := ideas.extension
  distinct := ideas.distinct
  idea := ideas.idea
  object := ideas.object
  faithful := ideas.faithful
  aspect := ideas.aspect
  thinking := ideas.thinking

def rules : CausalAccount scene where
  rule := account.rule
  exerts v := account.exerts v.1
  produces := account.produces
  external := account.external
  present v := account.present v.1
  covers v := account.covers v.1
  sufficient x req rule v := account.sufficient x req rule v.1

private theorem ground : Ground scene where
  classification := foundation.classification
  cognition := foundation.cognition
  existing := ⟨(true,true),2,Or.inr rfl,fun _ _ => Or.inr rfl⟩
  reasons := ⟨rules.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := foundation.unity
  fixed := foundation.fixed
  abundant := foundation.abundant
  joint := foundation.joint
  endowed := foundation.endowed

def powers : Production scene where
  express := production.express
  articulate := production.articulate
  efficacy := production.efficacy

def direct (v : Bool × Bool) := v.1 && v.2

def viewer : Observer names Bool where
  act y := y = names.idea 2
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := (true,true)
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  subject := 2
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+10 = 2+10 at eq; omega
  absent := ⟨(false,false),fun h => h.elim (by decide) Bool.false_ne_true⟩
  object := (· = 2)
  includes := rfl
  view _ := direct

private theorem registered : Registration viewer rules (OtherObjectTests.occurs true) where
  dated x e mem hit v := CompositeMindTests.registered.dated x e mem hit v.1
  active := CompositeMindTests.registered.active
  stable := by
    intro _ _ _ _ _ _ v eq
    exact (Bool.and_eq_true _ _ |>.mp eq.symm).1

def evidence : BodyEvidence viewer powers rules 2 Unit where
  event := OtherObjectTests.occurs true
  domain := OtherObjectTests.candidates
  q := OtherObjectTests.probe true
  reg := registered
  locality := CompositeMindTests.evidence.locality
  readable := by
    intro _ _ u v left right equal a _
    obtain ⟨z,rooted⟩ := root (OtherObjectTests.foundation true)
    exact OtherObjectTests.reads true z rooted u v left right equal a
      (fun x _ => Or.inl (OtherObjectTests.onlyRoot rooted.1.1.1))
  covered := CompositeMindTests.evidence.covered
  realized := CompositeMindTests.evidence.realized
  extended := rfl
  felt := ⟨3,BodilyKnowledgeTests.touch.1,
    II.p12 viewer ground registered 2 rfl 3 BodilyKnowledgeTests.touch.1⟩
  vary no := (no rfl).elim
  a5 := by
    rintro e ne ⟨⟨x,mem,live,now,path⟩,_⟩
    apply CompositeMindTests.evidence.a5 e ne
    refine ⟨⟨x,mem,live,now,?_⟩,_,(firstIdea _ CompositeMindTests.observer.a3
      CompositeMindTests.observer.focus _).mpr rfl,fun _ same => Or.inr (Eq.symm same)⟩
    exact path
  add := CompositeMindTests.evidence.add
  channels := CompositeMindTests.evidence.channels
  identify := CompositeMindTests.evidence.identify

def trials : Trials viewer Nat where
  date n := (true,decide (n = 0))
  actual _ _ _ := Or.inr rfl
  fidelity _ _ _ := Or.inr rfl
  event := BodilyKnowledgeTests.trials.event

private theorem registration : trials.Registered rules 2 where
  laws := by
    intro n
    cases n with
    | zero => exact registered
    | succ k =>
      exact ⟨fun _ _ _ bad => False.elim bad,fun _ _ _ bad => False.elim bad,
        fun _ _ _ bad => False.elim bad⟩
  felt := ⟨0,evidence.felt⟩
  vary no := (no rfl).elim

def access (n : Nat) : Access trials rules 2 (fun _ => ()) n where
  signal v z := z = 3 ∧ v.2 = true ∧ IdeaEvents.input rules v 2 z
  physical _ _ hit := hit.2.2
  joint := by
    rintro _ ⟨rfl,on,_⟩
    have eq : n = 0 := of_decide_eq_true on
    subst n
    exact ⟨4,BodilyKnowledgeTests.touch⟩
  localView := by
    intro v _ same
    have test (u) : direct u = true ↔
        3 = 3 ∧ u.2 = true ∧ IdeaEvents.input rules u 2 3 := by
      rw [direct,Bool.and_eq_true]
      constructor
      · rintro ⟨first,second⟩
        obtain ⟨req,rule,need,_⟩ := registered.active 2 3 rfl BodilyKnowledgeTests.touch.1
        exact ⟨rfl,second,req,rule,need,fun _ _ => first⟩
      · rintro ⟨_,second,_,_,need,active⟩
        exact ⟨active 2 need,second⟩
    exact Bool.eq_iff_iff.mpr ((test _).trans ((same 3).trans (test v).symm))

/-- Both the active and the silent trial meet II.19, including the
access restriction. Neither gives unaided knowledge of the mind. -/
theorem mediated (n : Nat) :
    IdeaEvents.agrees names 2 ∧ ¬ knowsSelf names 2 (fun _ => ()) (trials.date n) ∧
    (knowsBody trials 2 n ↔ through trials 2 n) := by
  have dates : IdeaEvents.agrees names 2 := fun v => agreement.1 v.1
  have postulate : Regeneration.Postulate rules names 2 outside := post
  have loss' : Regeneration.Interrupt rules 2 outside (fun _ => ()) (trials.date n) :=
    ⟨(false,false),rfl,fun _ _ _ _ h => (Bool.false_ne_true h).elim⟩
  obtain ⟨_,_,_,gap,iff⟩ := II.byBodilySignals trials ground powers evidence registration
    postulate (fun _ => ()) loss' (access n)
  exact ⟨dates,unaided names 2 (fun _ => ()) _ dates gap,iff⟩

/-- Reporting the gate alone loses the distinction between contact
and an open gate with no body present. At this active trial the
reflected channel makes no new distinctions among the alternatives
left open by the direct view. -/
theorem lost :
    let w := trials.date 0
    (∀ v, direct w = direct v → w.2 = v.2) ∧
    knowsBody trials 2 0 ∧ through trials 2 0 ∧ ¬ knowsSelf names 2 Prod.snd w := by
  intro w
  have known : knowsBody trials 2 0 :=
    byEvent trials registration (body := 2) rfl BodilyKnowledgeTests.touch.1
  refine ⟨fun _ eq => ((Bool.and_eq_true _ _).mp eq.symm).2.symm,
    known,(mediated 0).2.2.mp known,?_⟩
  intro knows
  exact (knows (false,true) rfl).elim (by decide) Bool.false_ne_true

/-- A reflected channel also reporting the first bit distinguishes
a live silent body from an absent one. At this trial no affection
is perceived, yet the enriched channel settles the self-claim. -/
theorem gained :
    let w := trials.date 1
    let extra := fun u => (direct u,u.1)
    (∀ v, extra w = extra v → direct w = direct v) ∧
    (¬ knowsBody trials 2 1) ∧ ¬ through trials 2 1 ∧ knowsSelf names 2 extra w := by
  intro w extra
  have no : ¬ through trials 2 1 := fun ⟨_,hit,_⟩ => hit
  exact ⟨fun _ eq => congrArg Prod.fst eq,fun known => no ((mediated 1).2.2.mp known),
    no,fun _ same => Or.inr (congrArg Prod.snd same).symm⟩

end Ethica.Proofs.II.SelfAccessTests
