import Ethica.Proofs.Possibilities
import Ethica.Proofs.DispositionTests

namespace Ethica.Proofs.II.PossibilityTests

open III BodilyDispositions DispositionTests

/-- The constitutive act is 21, the idea of body 1. Its information
distinguishes all dates. The trial selection below does not change
the acts, the object, the information function or the causal rule. -/
def observer : Observer ideas (Option Trial) where
  act y := y = ideas.idea body
  before _ _ := False
  asymmetric _ _ h := h.elim
  thinking := ⟨_,rfl⟩
  now := date (trials false)
  actual := by
    rintro y rfl
    exact (here _ _).mpr (alive _)
  fidelity x := (here _ x).mp
  subject := body
  a3 := by
    rintro y rfl ne
    exact (ne rfl).elim
  focus := by
    intro z eq
    change z+20 = body+20 at eq
    exact Nat.add_right_cancel eq
  absent := ⟨none,absent⟩
  object := (· = body)
  includes := rfl
  view _ w := w

variable {S : Type} (choose : S → Trial)

def sample : Trials observer S where
  date s := date (choose s)
  actual := by
    rintro s y member
    change y = ideas.idea body at member
    subst y
    exact (here _ _).mpr (alive _)
  fidelity s x := (here (choose s) x).mp
  event s := event (choose s)

theorem registered (first : S) : (sample choose).Registered account body := by
  have reg (s) : Registration ((sample choose).during s) account ((sample choose).event s) := by
    constructor
    · rintro x e eq hit
      change x = 1 at eq
      subst x
      have pos := (inputIff (choose s) e).mp hit
      exact agrees e (by unfold internal at pos; omega)
    · rintro x e eq hit
      change x = 1 at eq
      subst x
      exact uses _ _ hit
    · intro x e _ _ u active v same
      have eq : date (choose s) = v := same
      exact eq ▸ active
  have input : event (choose first) body (internal (choose first).1) := Or.inl ⟨rfl,rfl⟩
  exact ⟨reg,⟨first,_,input,II.p12 _ ground (reg first) _ rfl _ input⟩,
    fun omitted => (omitted rfl).elim⟩

abbrev both := sample trials
abbrev single := sample (fun _ : Unit => trials false)
abbrev changedTarget := sample outside

def order (j : Fin 2) := decide (j.val = 1)

theorem responseBound :
    both.receives account body 2 ∧ Fits both.able 2 := by
  apply Trials.byResponse both ground (registered trials false) order
    (fun e => response e false)
  · exact fun j => law (trials j)
  · intro j k ne
    apply distinct (order j) (order k)
    intro eq
    apply ne
    apply Fin.ext
    simp only [order,decide_eq_decide] at eq
    omega

/-- Postulates III and VI provide the lower bound under the same
external conditions. II.14 takes the union of the possible trials.
Even the two selected ideas never occur together in one trial. -/
theorem possibleApart :
    Fits both.able 2 ∧ both.able 24 ∧ both.able 25 ∧
    ¬ (∃ s, both.event s body 4 ∧ both.event s body 5) ∧
    ¬ (∃ s, (both.during s).sees 24 ∧ (both.during s).sees 25) := by
  obtain ⟨fits,able,_⟩ := II.byRegisteredTrials both ground (registered trials false) responseBound.1
  refine ⟨fits,able 4 ⟨false,Or.inl ⟨rfl,rfl⟩⟩,able 5 ⟨true,Or.inl ⟨rfl,rfl⟩⟩,?_,?_⟩
  · rintro ⟨s,left,right⟩
    exact (by decide : 4 ≠ 5) (((inputIff (trials s) _).mp left).trans
      ((inputIff (trials s) _).mp right).symm)
  · rintro ⟨s,⟨_,_,_,left⟩,⟨_,_,_,right⟩⟩
    have first : frame.holds (date (trials s)) 24 := left _ rfl
    have second : frame.holds (date (trials s)) 25 := right _ rfl
    cases s <;> simp [frame,date,trials,live,state,internal,output] at first second

theorem oneOnly {T : Type} (pick : T → Trial) (constant : ∀ t, (pick t).1 = false) :
    ¬ Fits (repertoire (sample pick).event body) 2 := by
  rintro ⟨es,hit,inj⟩
  have eq (j) : es j = 4 := by
    obtain ⟨t,event⟩ := hit j
    rw [(inputIff (pick t) _).mp event,constant]
    rfl
  exact (by decide : (0 : Fin 2) ≠ 1) (inj ((eq 0).trans (eq 1).symm))

theorem bodilyGain :
    moreWays (repertoire single.event body) (repertoire both.event body) ∧
    moreWays (single.bodily body) (both.bodily body) := by
  have gain : moreWays (repertoire single.event body) (repertoire both.event body) := by
    obtain ⟨es,hit,inj⟩ := responseBound.1
    refine ⟨2,⟨es,?_,inj⟩,oneOnly _ (fun _ => rfl)⟩
    intro j
    obtain ⟨s,_,contact⟩ := hit j
    exact ⟨s,contact.1⟩
  exact ⟨gain,(Trials.moreIff single both ground (registered _ ()) (registered _ false)).mp gain⟩

/-- Two different external outcomes do not guarantee two perceived
bodily affections when only the recipient's condition has changed. -/
theorem targetOnly :
    Distinguishes profile outside ∧ ¬ Fits (changedTarget.bodily body) 2 :=
  ⟨externalOnly.1,fun two => oneOnly outside (fun _ => rfl)
    ((Trials.threshold changedTarget ground (registered _ false) 2).mpr two)⟩

end Ethica.Proofs.II.PossibilityTests
