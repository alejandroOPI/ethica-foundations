import Ethica.Proofs.BodilyClaims
import Ethica.Proofs.BodilyKnowledgeTests
import Ethica.Proofs.PossibilityTests

namespace Ethica.Proofs.II.BodilyClaimTests

open I PartII BodilyKnowledge
section
open IdeaPartTests RegenerationTests CompositeMindTests BodilyKnowledgeTests

theorem specific :
    evidence trials 2 access (fun v => IdeaEvents.input account v 2 3) := by
  have rule := registered.active 2 3 rfl touch.1
  have requires : ∀ v, IdeaEvents.input account v 2 3 → world.holds v 2 := by
    rintro v ⟨_,_,need,active⟩
    exact account.present _ _ _ (active _ need)
  obtain ⟨_,_,iff⟩ := bodilyClaim trials foundation production CompositeMindTests.evidence
    registration post loss access _ requires (by
      intro v same
      change true = v at same
      exact same ▸ rule)
  exact iff.mpr (fun _ _ more => (more 3 ⟨rfl,rule⟩).2)
end

open DispositionTests PossibilityTests
abbrev d := sample (fun _ : Nat => (false,false))
def signal (v : Option Trial) (z : Nat) :=
  (z = 4 ∧ frame.holds v 4) ∨ (z = 7 ∧ frame.holds v 7)

def readout : Access d account 1 (fun _ => ()) 0 where
  signal := signal
  physical := by
    rintro w z (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨_,rfl,by unfold inputs; decide,required w 4 h⟩
    · exact ⟨_,rfl,by unfold inputs; decide,required w 7 h⟩
  joint := by
    rintro z (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨2,.inl ⟨rfl,rfl⟩,by decide,_,rfl,by unfold inputs; decide,by unfold inputs; decide,required _ _ h⟩
    · simp [d,sample,date,frame,live,state,internal,output] at h
  localView := by
    intro v _ same
    have four := same 4
    have seven := same 7
    change some (false,false) = v
    rcases v with _|⟨(_|_),(_|_)⟩ <;>
      simp [d,sample,date,signal,frame,live,state,internal,output] at four seven ⊢

/-- A further effect can be absent while the familiar affection 4
remains. Its absence is informative. The view is fixed by the full
profile, yet the positive signals alone do not settle the claim. -/
theorem silenceMatters :
    let P := fun v => frame.holds v 1 ∧ ¬ frame.holds v 7
    Knows (fun s t => observer.view (ideas.idea 1) s = observer.view (ideas.idea 1) t)
      P (d.date 0) ∧
    evidence d 1 readout (fun v => frame.holds v 1) ∧ ¬ evidence d 1 readout P := by
  intro P
  have reg : d.Registered account 1 := registered _ 0
  have current : readout.signal (d.date 0) 4 :=
    .inl ⟨rfl,.inr ⟨(false,false),rfl,.inr (.inl rfl)⟩⟩
  refine ⟨?_,(evidenceIff d ground reg readout _).mpr ⟨⟨4,current⟩,?_⟩,?_⟩
  · intro v same
    change d.date 0 = v at same
    subst v
    exact ⟨alive _,by simp [d,sample,date,frame,live,state,internal,output]⟩
  · intro v _ more
    obtain ⟨_,_,need,active⟩ := readout.physical v 4 (more 4 current)
    exact account.present _ _ _ (active _ need)
  · intro yes
    have enough := ((evidenceIff d ground reg readout P).mp yes).2
    have bad := enough (some (false,true)) rfl (by
      intro z
      simp [readout,d,sample,date,signal,frame,live,state,internal,output]
      exact Or.inl)
    exact bad.2 (.inr ⟨(false,true),rfl,.inr (.inr (.inl rfl))⟩)

end Ethica.Proofs.II.BodilyClaimTests
