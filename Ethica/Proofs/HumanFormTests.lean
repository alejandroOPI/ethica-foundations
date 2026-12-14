import Ethica.Proofs.HumanForm
import Ethica.Proofs.FormalEssencesTests

namespace Ethica.Proofs.II.NatureOfManTests
open I FormalEssences ProductiveNames FormalEssenceTests AnswerOrderTests NatureOfMan

/-- Keep the profile map injective on modes. Only 1 now shares
a formal essence with the source. -/
def shared (x : Nat) := if x = 1 then 0 else x

theorem reciprocalShared : Reciprocal (revised shared rfl) concepts := by
  refine ⟨fun n u => ∃ y, y ≠ 0 ∧ frame.has (shared y) = n ∧ concepts.form y u,?_⟩
  intro x mode u
  have xp : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  refine ⟨fun ok => ⟨x,xp,rfl,ok⟩,?_⟩
  rintro ⟨y,yp,eq,ok⟩
  have same : shared y = shared x := distinctLabels eq
  have ident : y = x := by unfold shared at same; split at same <;> split at same <;> omega
  exact ident ▸ ok

theorem collision :
    (revised shared rfl).constitution.essence 0 = (revised shared rfl).constitution.essence 1 ∧
    ¬ HumanEssence.Constitutes frame 0 1 ∧
    ¬ Extends (revised shared rfl) concepts ∧
    Comprehended (revised shared rfl) concepts model mental object (idea 0) (idea 1) (stock 1) := by
  obtain ⟨g,i,r,each,_,all⟩ := II.p8 ground system (revised shared rfl) concepts
    transfer a2 need consistent growth reciprocalShared thoughts object form calendar enacts closed
  have same : i = idea := by
    funext x
    exact (unique (each x).1).symm.trans (congrArg idea (each x).2.1)
  subst i
  rw [Witness.only r.1.1.1] at all
  obtain ⟨reasons⟩ := ground.reasons
  refine ⟨rfl,II.p10 ground.cognition reasons ⟨true,.inr (.inr rfl)⟩ ⟨false,gap⟩ 0 Witness.sub,
    fun law => ((NatureOfMan.price ground access.presentations need consistent (separates growth)).mp law).2
      0 Witness.sub 1 (mode 1 (by decide)) rfl,?_⟩
  exact ((all 1 false gap).2 _).mp (underIff.mpr ⟨1,mode 1 (by decide),rfl,forced 1⟩)

theorem extendsLabel : Extends (revised label rfl) concepts := by
  apply extend reciprocal
  intro g sub x m eq
  have labels : label g = label x := distinctLabels eq
  have pos : x ≠ 0 := fun e => m (e.symm ▸ Witness.sub)
  simp [Witness.only sub,label,pos] at labels

/-- Coexistence of the two modes witnesses the existence clause
alone. The conception of 1 differs from the conception of 3. -/
theorem separation :
    HumanEssence.Constitutes frame 1 3 ∧
    ModeOf frame 1 0 ∧ frame.cause 0 1 ∧ ¬ HumanEssence.Constitutes frame 0 1 ∧
    (revised label rfl).constitution.essence 0 ≠ (revised label rfl).constitution.essence 1 := by
  have form : HumanEssence.Constitutes frame 1 3 := by
    intro w
    simp [frame,mental]
  have miss : ¬ frame.holds false 3 := mt (form false).mpr gap
  obtain ⟨g,r,each⟩ := constituent ground access.presentations need consistent
    (separates growth) extendsLabel ⟨true,.inr (.inr rfl)⟩ ⟨false,miss⟩
  rw [Witness.only r.1.1.1] at each
  obtain ⟨m,c,n,d⟩ := each 1 form
  exact ⟨form,m,c,n,d 0 Witness.sub⟩

end Ethica.Proofs.II.NatureOfManTests
