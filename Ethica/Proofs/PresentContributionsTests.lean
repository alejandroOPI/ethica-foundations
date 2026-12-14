import Ethica.Proofs.PresentContributions
import Ethica.Proofs.CombinedHistories
import Ethica.Proofs.DurationCalendars
import Ethica.Proofs.ExternalDurationTests

namespace Ethica.Proofs.II.PresentContributionsTests

open I DurationKnowledge DurationKnowledgeTests PresentContributions
open SecondOrderTests (inputs event)
open ExternalDurationTests (history mechanism operation actIff)

abbrev World := Bool × Nat

/-- The two possible outside contributors to event 3 are 6 and 2.
The body 4 contributes in either case. The choice reads a present
circumstance of the world, independently of any calendar. -/
def partner (n : Nat) := if n % 2 = 0 then 6 else 2

def pair (y z : Nat) := z = 4 ∨ z = y

def alternatives : CausalAccount frame where
  rule e req := if e = 3 then req = pair 6 ∨ req = pair 2 else req = inputs e
  exerts v z e := v.1 = true ∧ (e = 3 → pair (partner v.2) z)
  produces := by
    intro e req law z member
    split at law
    · subst e
      rcases law with rfl|rfl <;> rcases member with rfl|rfl <;>
        change Witness.frame.cause _ _ <;> unfold Witness.frame <;> decide
    · subst req
      exact account.produces _ _ rfl _ member
  external := by
    intro e req law z member
    split at law
    · subst e
      rcases law with rfl|rfl <;> rcases member with rfl|rfl <;> decide
    · subst req
      exact account.external _ _ rfl _ member
  present _ _ _ yes := Or.inr yes.1
  covers := by
    intro v e here
    by_cases eq : e = 3
    · subst e
      refine ⟨pair (partner v.2),?_,fun z yes => ⟨here.resolve_left (by decide),fun _ => yes⟩⟩
      simp [partner]
      split <;> simp
    · exact ⟨inputs e,by simp [eq],fun z yes =>
        ⟨here.resolve_left yes.1,fun bad => (eq bad).elim⟩⟩
  sufficient := by
    intro e req law v acts
    split at law
    · rcases law with rfl|rfl <;> exact Or.inr (acts 4 (.inl rfl)).1
    · subst req
      by_cases zero : e = 0
      · exact Or.inl zero
      exact Or.inr (acts (e+1) ⟨zero,.inl rfl⟩).1

def mind := viewer partner 0

theorem registered : Registration mind alternatives event where
  dated x e mem hit v := SecondOrderTests.registered.dated x e mem hit v.1
  active := by
    rintro _ _ _ ⟨rfl,rfl⟩
    exact ⟨pair 6,by simp [alternatives],.inl rfl,fun _ yes => ⟨rfl,fun _ => yes⟩⟩
  stable := by
    intro _ _ _ _ z yes v same
    have eq : partner 0 = partner v.2 := congrArg Prod.snd same
    exact ⟨(congrArg Prod.fst same).symm,fun atThree => eq ▸
      (show pair (partner 0) z from yes.2 atThree)⟩

/-- Recheck the full II.13 evidence after changing the sufficient
rules and the report. The felt event is perceived by II.12. -/
def body : BodyEvidence mind powers alternatives 4 Unit where
  event := event
  domain := (evidence partner 0).domain
  q := (evidence partner 0).q
  reg := registered
  locality := (evidence partner 0).locality
  readable := (evidence partner 0).readable
  covered := (evidence partner 0).covered
  realized := (evidence partner 0).realized
  extended := rfl
  felt := ⟨3,⟨rfl,rfl⟩,p12 _ ground registered 4 rfl 3 ⟨rfl,rfl⟩⟩
  vary := (evidence partner 0).vary
  a5 := (evidence partner 0).a5
  add := (evidence partner 0).add
  channels := (evidence partner 0).channels
  identify := (evidence partner 0).identify

theorem exactly (v : World) :
    repeats mind alternatives event v ↔ mind.view 15 mind.now = mind.view 15 v := by
  refine ⟨fun again => ?_,preserves registered⟩
  have six := again 3 ⟨rfl,rfl⟩ (pair 6) (by simp [alternatives]) (.inl rfl)
    (fun _ yes => ⟨rfl,fun _ => yes⟩) 6 (.inr rfl)
  exact Prod.ext six.1.symm ((six.2 rfl).resolve_left (by decide))

theorem change :
    snapshot clock 0 mind.now = snapshot clock 0 (true,1) ∧
    replacement mind alternatives event (true,1) ∧
    ¬ required mind alternatives event := by
  have swap := (replacementIff ground registered (v := (true,1)) (fun _ => id)).mpr
    (fun again => (by decide : partner 0 ≠ partner 1) (congrArg Prod.snd ((exactly _).mp again)))
  exact ⟨by funext x; simp [snapshot,clock,mind,viewer],swap,
    fun fixed => noReplacement fixed _ swap⟩

/-- Change the interpretation of the second coordinate, preserving
the inventory and every dated entry at zero in each world. -/
def pick (last : Nat → Nat) (v : World) (n : Nat) : World :=
  if n = 0 then v else (v.1,last v.2)

def calendar (last : Nat → Nat) : Completion dates 0 :=
  resample ground laws live dates (fun v n => (pick last v n,n)) (by
    intro v n le
    have : n = 0 := by omega
    simp [this,pick])

variable (last : Nat → Nat)

theorem lifetime (x : Nat) (v : World) (n : Nat) :
    (calendar last).scope.present x v n ↔ x = 0 ∨ v.1 = true ∧ n ≤ last v.2 := by
  change clock.present x (pick last v n) n ↔ _
  by_cases eq : n = 0 <;> simp [pick,eq,clock]

theorem start (v : World) (z : Nat) :
    (calendar last).scope.present z v 0 ↔ frame.holds v z := by
  simp [lifetime,frame,Witness.frame]

/-- Every immediate supplier on this calendar actually participates
at the initial date in a rule for its effect. In particular the
supplier of event 3 is 4 in both joint rules. -/
theorem participates (v : World) (y x : Nat)
    (edge : (calendar last).scope.via y x) (here : (calendar last).scope.present x v 0) :
    IdeaEvents.input alternatives v y x := by
  obtain ⟨req,law,acts⟩ := alternatives.covers v x ((start last v x).mp here)
  refine ⟨req,law,?_,acts⟩
  change x ≠ 0 ∧ y = x+1 at edge
  change (if x = 3 then req = pair 6 ∨ req = pair 2 else req = inputs x) at law
  split at law
  · subst x
    rcases law with rfl|rfl <;> exact .inl edge.2
  · subst req
    exact ⟨edge.1,.inl edge.2⟩

theorem runs :
    Operation powers (columns history mechanism (pick last)) mechanism ∧
    ∀ x, reads (columns history mechanism (pick last)) (calendar last).scope x := by
  have ok := syncCompatible ground operation (fun _ _ edge => edge.2.2) (pick last)
  refine ⟨(assemble ground operation ok).1,fun x => ⟨id,fun v a act => ?_⟩⟩
  funext n
  obtain ⟨b,used,eq⟩ := act n
  have ident := (actIff _ _ _).mp used
  subst b
  exact eq

/-- Every finite endpoint is possible. This gives the one-step
extension of each supplier and actual exhaustion together. -/
theorem lifelines (all : ∀ n, ∃ j, last j = n) (x : Nat) (ne : x ≠ 0) :
    ModeWithGap (calendar last).scope x ∧ (calendar last).scope.present x mind.now 0 ∧
    renewal (calendar last).scope x mind.now 0 ∧
    canExpire (calendar last).scope x mind.now 0 := by
  refine ⟨⟨fun sub => ne (Witness.only sub),fun always => ?_⟩,
    (start _ _ _).mpr (Or.inr rfl),?_,mind.now,rfl,last 0+1,?_⟩
  · simpa [lifetime,ne] using always (false,0) 0
  · intro y _ _ v n _ _
    obtain ⟨j,eq⟩ := all (n+1)
    refine ⟨(true,j),?_,by simp [lifetime,eq]⟩
    funext z
    simp [snapshot,lifetime,mind,viewer]
  intro n late y edge on
  have point : y = x+1 := edge.2.2.1.2
  have le := ((lifetime last _ _ _).mp on).resolve_left (by omega)
  have upper : n ≤ last 0 := le.2
  omega

theorem forecastIff (x : Nat) (ne : x ≠ 0) :
    KnowsDuration (calendar last).scope (mind.view 15) x mind.now ↔
      ∀ j, partner j = 6 → last j = last 0 := by
  have cutoff (j n) : (calendar last).scope.present x (true,j) n ↔ n ≤ last j := by
    simp [lifetime,ne]
  constructor
  · intro knows j eq
    have cmp (n) := (cutoff 0 n).symm.trans
      ((knows (true,j) (Prod.ext rfl eq.symm) n).trans (cutoff j n))
    exact Nat.le_antisymm ((cmp _).mpr (Nat.le_refl _)) ((cmp _).mp (Nat.le_refl _))
  intro fixed v same n
  have on : v.1 = true := (congrArg Prod.fst same).symm
  have eq : partner v.2 = 6 := (congrArg Prod.snd same).symm
  rw [lifetime,lifetime,fixed v.2 eq,on]
  rfl

/-- With partner 6 every life has the actual last date. With
partner 2 every finite endpoint occurs. -/
def fixed (a j : Nat) := if j % 2 = 0 then a else j/2

/-- Same actual life and same endpoints for partner 2. Every
finite endpoint now occurs with partner 6 as well. -/
def varied (a j : Nat) := if j = 0 then a else (j-1)/2

theorem forecast (a x : Nat) (ne : x ≠ 0) :
    let c := calendar (fixed a)
    KnowsDuration c.scope (mind.view 15) x mind.now ∧
      ∃ b, 0 < b ∧ ∀ n, b ≤ n →
        ∃ v, snapshot c.scope 0 mind.now = snapshot c.scope 0 v ∧
          c.scope.present x mind.now n ≠ c.scope.present x v n ∧
          replacement mind alternatives event v := by
  intro c
  have known := (forecastIff (fixed a) x ne).mpr (by
    intro j eq
    simp [partner] at eq
    simp [fixed,eq])
  have all (n) : ∃ j, fixed a j = n := by
    refine ⟨2*n+1,?_⟩
    unfold fixed
    split <;> omega
  obtain ⟨mode,here,again,stop⟩ := lifelines (fixed a) all x ne
  obtain ⟨b,late,cost⟩ := price ground registered c.laws c.live c.dates (start _)
    mode here again stop
  refine ⟨known,b,late,fun n after => ?_⟩
  obtain ⟨v,same,diff,why⟩ := cost n after (fun v eq => propext (known v eq n))
  exact ⟨v,same,diff,why.resolve_right fun more => more.2 ((exactly _).mp more.1)⟩

theorem openDates (a x : Nat) (ne : x ≠ 0) :
    let c := calendar (varied a)
    renewal c.scope x mind.now 0 ∧ canExpire c.scope x mind.now 0 ∧
      ∀ n, 0 < n → diverge c.dates (mind.view 15) x mind.now 0 n := by
  intro c
  have every (k) : varied a (2*k+2) = k := by unfold varied; split <;> omega
  obtain ⟨mode,_,again,stop⟩ := lifelines (varied a) (fun k => ⟨_,every k⟩) x ne
  have liveAt (k n) : c.scope.present x (true,2*k+2) n ↔ n ≤ k := by
    simp [c,lifetime,ne,every]
  have eq (k) : mind.view 15 mind.now = mind.view 15 (true,2*k+2) := by
    have parity : (2*k+2) % 2 = 0 := by omega
    exact Prod.ext rfl (show 6 = partner (2*k+2) by simp [partner,parity])
  refine ⟨again,stop,fun n late =>
    (divergeIff ground c.laws c.live c.dates mode).mpr ?_⟩
  exact ⟨⟨_,eq 0,(liveAt 0 0).mpr (Nat.zero_le _),fun live => Nat.not_le_of_gt late
    ((liveAt 0 n).mp live)⟩,_,eq n,(liveAt n 0).mpr (Nat.zero_le _),
    (liveAt n n).mpr (Nat.le_refl _)⟩

theorem comparison (a : Nat) :
    mind.subject = 4 ∧ ¬ mind.object 5 ∧
    ∀ x : Nat, x ≠ 0 →
      (∀ n, (calendar (fixed a)).scope.present x mind.now n ↔ n ≤ a) ∧
      (∀ n, (calendar (varied a)).scope.present x mind.now n ↔ n ≤ a) ∧
      KnowsDuration (calendar (fixed a)).scope (mind.view 15) x mind.now ∧
      ¬ KnowsDuration (calendar (varied a)).scope (mind.view 15) x mind.now := by
  obtain ⟨objects,eq,_⟩ := byResponseProfiles mind ground body.reg powers body.locality body.readable
    body.covered body.realized 4 body.extended body.felt body.vary body.a5 body.add
    body.channels body.identify
  refine ⟨eq,fun hit => (by decide : 5 ≠ 4) ((objects _).mp hit),fun x ne =>
    ⟨?_,?_,(forecast a x ne).1,?_⟩⟩
  · simp [lifetime,ne,mind,viewer,fixed]
  · simp [lifetime,ne,mind,viewer,varied]
  intro known
  let c := calendar (varied a)
  have mode : ModeWithGap c.scope x := ⟨fun s => ne (Witness.only s),fun all => by
    simpa [c,lifetime,ne] using all (false,0) 0⟩
  have both := (divergeIff ground c.laws c.live c.dates mode).mp
    ((openDates a x ne).2.2 1 (by decide))
  exact both.unsettled (fun v same => propext (known v same 1))

end Ethica.Proofs.II.PresentContributionsTests
