import Ethica.Proofs.UniversalKnowledge
import Ethica.Proofs.ConsequentIdeasTests
import Ethica.Proofs.Merchants

namespace Ethica.Proofs.II.UniversalKnowledgeTests

open I PartII UniversalKnowledge EssentialKnowledge

section Human
open DurationKnowledgeTests ConsequentIdeasTests ConsequentIdeas
open ConstitutiveAnswerTests (observer)

def display : Form.Display observer where
  write value _ := value.1 = true
  read := by
    intro s t eq
    have same := congrFun eq 0
    change (s.1 = true) = (t.1 = true) at same
    exact Prod.ext (show s.1 = t.1 by simpa using same) rfl

/-- The ground 0 is read from the order of the perceived idea 12,
although the idea 3 of the ground is neither a constitutive act
nor an independent bodily perception. There is reflection on the
event and a derivation of the attribute claim. -/
theorem source :
    observer.sees 12 ∧ understood observer 0 1 ∧ ¬ understood observer 4 1 ∧
    recover (A := Nat) (graph ideas 12) = understood observer ∧
    ¬ observer.act 3 ∧ ¬ observer.sees 3 ∧
    Form.witness d display 4 0 ∧ SelfAccess.knowsSelf ideas 4 (display.atLevel 1) observer.now ∧
    BodilyKnowledge.knowsBody d 4 0 ∧ ExternalPresence.knows d 0 2 ∧
    Reason observer (fun _ => understood observer 0 1) := by
  have path : Path frame.cause (ideas.idea 4) (ideas.idea 3) :=
    .edge (.inr ⟨by decide,.inr (.inr ⟨rfl,rfl⟩)⟩)
  have dates : ReflectiveOrder.CompleteAt (d.during 0) 3 :=
    fun _ same _ => Or.inr (congrArg Prod.fst same).symm
  have own : IdeaEvents.agrees ideas 4 := by
    intro v
    change 15 = 0 ∨ v.1 = true ↔ 4 = 0 ∨ v.1 = true
    simp
  obtain ⟨witness,self,body,_,other,_,_,derive⟩ :=
    throughEncounter d display ground powers ev registered hit rfl rfl path dates own
  obtain ⟨g,rt,_,_,_,all⟩ := p47 ground powers ideas
  have zero : g = 0 := (rt.1.2 0 Witness.sub).symm
  subst g
  have seen : observer.sees 12 := d.represented ground registered _ _ hit.1
  obtain ⟨_,_,basic,decode,_,absent,unseen⟩ := all ev
  exact ⟨seen,(basic 0 1).mpr ⟨rfl,rt.1.1.2.1 _⟩,
    fun no => (by decide : (4 : Nat) ≠ 0) ((basic _ _).mp no).1,
    decode _ seen,absent,unseen,witness,self,body,other,derive (fun value => value 0 1)⟩

/-- Observers may vary the extent of their access to time while
reading the same basic content of the encountered idea. -/
theorem varied :
    let mind := fun read : Nat → Nat => viewer read 0
    ∃ j : Judgment (Nat → Nat) (Nat → Nat → Prop) (Nat → Nat → Prop),
      j.signal = (fun _ => graph ideas 12) ∧
      j.reality = (fun read => understood (mind read)) ∧ j.interpret = recover ∧
      Adequate j ∧ ∀ s, Accurate j s := by
  intro mind
  apply acrossMinds (frames := fun _ => frame) (fun _ => ground) (fun _ => powers)
    (fun _ => ideas) mind (account := fun _ => account) (body := fun _ => 4)
    (fun read => evidence read 0) (fun _ => 12)
  intro read
  obtain ⟨e,⟨_,eq⟩,seen⟩ := (evidence read 0).felt
  subst e
  exact seen

end Human

section Merchant
open Merchants Tests PrivationTests

/-- The common content alone does not determine the multiplier's
nature. The merchant's intuition in II.40S2 also uses the observed
action of the particular ratio on a unit. -/
theorem particular :
    Provenance sheet allTerms groups .intuition fourth ∧
    ¬ PartII.Determines (fun s => profile sight (sight.idea (factor s))) fourth ∧
    ¬ PartII.Determines (fun s => profile sight (sight.idea (factor s)))
      (fun s => scales.essence (factor s)) := by
  have law {D : Type} (v : Case → D) := fromProfileIff (soundWorld higher) production sight
    (fun s => sight.idea (factor s)) v
  refine ⟨glance,fun fix => (by decide : fourth exampleCase ≠ fourth other)
    ((law fourth).mp fix _ _),fun fix => ?_⟩
  exact (by decide : fourth exampleCase ≠ fourth other)
    (congrFun ((law _).mp fix exampleCase other) 3)

private theorem fit (s : Case) : FullAccount.Fit sheet together s :=
  FullAccount.coded _ _ _ ((fullAnalysis (f := world higher)).mpr (explains higher))
    (fun _ => rfl)

/-- The number calculated mentally for one exercise is correct.
Putting down the number for the other exercise produces a report
the same grounds exclude. -/
theorem paper :
    6 = fourth exampleCase ∧ calculate (terms other) = 9 ∧
    sheet.excluded together (fun s => fourth s = calculate (terms other)) exampleCase := by
  have accepted : ¬ sheet.excluded together (fun s => fourth s = 6) exampleCase :=
    fun ⟨ks,_,no⟩ => no _ (fun k _ => sight.faithful (terms exampleCase k)) rfl
  obtain ⟨right,wrong⟩ := misread (soundWorld _) (fit exampleCase)
    (.prior _ demonstration) trivial (by intro eq; cases eq) accepted (calculate (terms other))
  exact ⟨right,(solves other).symm,wrong.mpr (by rw [← solves]; decide)⟩

/-- Even perfect mental arithmetic cannot make one undifferentiated
sign distinguish both answers for a reader. -/
theorem oneSign (name : Fin 1 → Nat) (read : Nat → Nat) :
    ∃ j : Fin 2, sheet.excluded together
      (fun s => fourth s = read (name 0)) (0,j.val+1) := by
  let examples := fun j : Fin 2 => ((0,j.val+1) : Case)
  refine homonyms (soundWorld _) (can := together) trivial
    (kind := Kind.reason) (by intro eq; cases eq) examples
    (fun j => fit _) (fun _ => .prior _ demonstration) ?_ (fun _ => 0) name read
  intro j k eq
  change (j.val+1+1)*3 = (k.val+1+1)*3 at eq
  exact Fin.ext (by omega)

end Merchant
end Ethica.Proofs.II.UniversalKnowledgeTests
