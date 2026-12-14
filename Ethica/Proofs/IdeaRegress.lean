import Ethica.Proofs.ConstitutiveDates

namespace Ethica.Proofs.II

open I SecondOrder

variable {X A W T C : Type} {f : Frame X A W} {q : Scope f T} {i : Ideas f}
  {x : X} {w v : W} {t u : T} {p : Production f} {concepts : Concepts f p.express C}

/-- At the comparison instant a calendar entry for the selected
cause must signify an occurrence. No test is made on rival causes. -/
def ActiveSources (d : Dating i q) (w : W) (t : T) (v : W) (u : T) :=
  ∀ z, q.present z w t → ¬ q.present z v u →
    (∃ y, Link q y (i.idea z) ∧ q.present y w t) →
    ∃ y, Link q y (i.idea z) ∧ q.present y w t ∧
      i.idea (i.object y) = y ∧ (d.dated y v u → q.present y v u)

/-- A live source of the idea cannot occur on the missing date.
The test on its entry therefore excludes an object present then.
Conversely realization for a singular object supplies the test. -/
theorem activeSourcesIff (d : Dating i q) (laws : DatedLaws q)
    (source : ∀ g, Substance f g → q.present g v u) :
    ActiveSources d w t v u ↔ SourceChoice i q w t v u := by
  constructor
  · intro active z finite now absent available
    obtain ⟨y,link,here,canon,real⟩ := active z now absent available
    refine ⟨y,link,here,canon,Apart.limited ⟨v,u,fun occurs => absent ?_,source⟩⟩
    apply (d.agreement finite v u).mpr
    apply laws.transmits _ _ link.2.2.1 v u
    apply real
    have entry := d.complete _ _ _ occurs
    rwa [canon] at entry
  · intro choose z now absent available
    obtain ⟨y,link,here,canon,finite⟩ :=
      choose z (Apart.limited ⟨v,u,absent,source⟩) now absent available
    have eq := d.realized _ finite v u
    rw [canon] at eq
    exact ⟨y,link,here,canon,eq.mpr⟩

/-- One comparison suffices for all the causal links. II.8 puts
the idea in the divine order without giving it a date in the
absence of its object. The same absence propagates by I.28. -/
theorem regressAt (h : Ground f) (laws : DatedLaws q)
    (d : Dating i q) (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ z, q.present z w t → ¬ q.present z v u → p.express (i.idea z) i.thought)
    (active : ActiveSources d w t v u) (live : LiveAt q w t)
    (source : ∀ g, Substance f g → q.present g v u)
    (absent : ¬ q.present x v u) (now : q.present x w t) :
    ∃ g s, Root f g ∧ Chain d e g w t (i.idea x) s ∧
      ∀ n, ¬ q.present (s n) v u ∧ ¬ q.present (i.object (s n)) v u := by
  have gap : Apart q x := ⟨v,u,absent,source⟩
  have mind := (gap.next h p d).2.limited
  obtain ⟨g,s,rt,start,steps⟩ := byChoice (p := p) h q laws i d e pass
    (fun z _ => mental z) ((activeSourcesIff d laws source).mp active)
    live gap.limited.1 mind.1 absent now
  refine ⟨g,s,rt,⟨start,fun n => ?_⟩,fun n => (steps n).2.2.2.2.2.2 v u absent⟩
  obtain ⟨actual,ne,via,cause,role,_⟩ := steps n
  exact ⟨actual,ne,via,cause,role⟩

/-- Cost of the selection premise. For this pair of dates, with
live causes and the indicated expression law, selection is equivalent
to the regress for every object present now and missing then. Only
the first step of each such regress is needed for the converse. -/
theorem selectionIff (h : Ground f) (laws : DatedLaws q)
    (d : Dating i q) (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ z, q.present z w t → ¬ q.present z v u → p.express (i.idea z) i.thought)
    (live : LiveAt q w t) (source : ∀ g, Substance f g → q.present g v u) :
    SourceChoice i q w t v u ↔
      ∀ x, q.present x w t → ¬ q.present x v u →
        ∃ g s, Root f g ∧ Chain d e g w t (i.idea x) s := by
  constructor
  · intro choose x now absent
    obtain ⟨g,s,rt,path,_⟩ := regressAt h laws d e pass mental
      ((activeSourcesIff d laws source).mpr choose) live source absent now
    exact ⟨g,s,rt,path⟩
  · intro chains x _ now absent _
    obtain ⟨_,s,_,start,steps⟩ := chains x now absent
    obtain ⟨_,ne,via,cause,_⟩ := steps 0
    obtain ⟨⟨mode,obj,canon,_,dated,_⟩,_⟩ := steps 1
    have eq := d.realized _ obj w t
    rw [canon] at eq
    rw [← start]
    exact ⟨s 1,⟨ne,mode.1,via,cause⟩,eq.mpr dated,canon,obj⟩

/-- The weaker path reading keeps actual singular ideas at the
endpoints. Intermediates need not be ideas or occur at this date. -/
def Mediated (d : Dating i q) (e : ExplanationBy concepts)
    (g : X) (w : W) (t : T) (x : X) (s : Nat → X) :=
  s 0 = i.idea x ∧ ∀ n,
    ActualIdea i q d g w t (s n) ∧ s (n+1) ≠ s n ∧
    PartII.Path f.cause (s (n+1)) (s n) ∧
    (∀ role, e.via role (s n) ↔ role = .inl i.thought)

/-- Apply I.28 to the objects. II.7 in the forward direction orders
their ideas. A requirement in that objective order must pass to
the formal order of thought for the return direction of II.7 to
recover a causal path. This argument never selects a mental input. -/
theorem throughObjects (h : Ground f) (laws : DatedLaws q)
    (d : Dating i q) (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ z, q.present z w t → ¬ q.present z v u → p.express (i.idea z) i.thought)
    (analysis : ∀ z, q.present z w t → ¬ q.present z v u →
      FiniteAnalysis f (· = i.idea z))
    (formal : ∀ z y, Link q y z → IdeaOrder f i (i.idea y) (i.idea z) →
      f.needs (i.idea z) (i.idea y))
    (live : LiveAt q w t) (source : ∀ g, Substance f g → q.present g v u)
    (absent : ¬ q.present x v u) (now : q.present x w t) :
    ∃ g s, Root f g ∧ Mediated d e g w t x s ∧
      ∀ n, Link q (i.object (s (n+1))) (i.object (s n)) := by
  have gap : Apart q x := ⟨v,u,absent,source⟩
  obtain ⟨s,start,here,steps,trace⟩ := regressFromOrigin h q laws live gap.limited now
  have missing := trace.2.1 v u (start.symm ▸ absent)
  obtain ⟨g,rt,roles⟩ := fromRoles h p.articulate p.efficacy concepts pass e
  refine ⟨g,fun n => i.idea (s n),rt,⟨congrArg i.idea start,fun n => ?_⟩,fun n => ?_⟩
  · obtain ⟨obj,link⟩ := steps n
    have away : Apart q (s n) := ⟨v,u,missing n,source⟩
    have mode := (away.next h p d).2.limited
    obtain ⟨divine,only⟩ := roles _ _ mode.1 (mental _ (here n) (missing n))
    have need := formal _ _ link (p7Edge h.cognition i link.2.2.2)
    have path := (byAnalysis h.cognition i (analysis _ (here n) (missing n))
      (i.idea (s (n+1))) (i.idea (s n)) rfl).mpr
      (.edge (by simpa only [IdeaOrder,i.faithful] using need))
    refine ⟨?_,fun same => link.1 (by simpa only [i.faithful] using congrArg i.object same),
      path,only⟩
    unfold ActualIdea
    rw [i.faithful]
    exact ⟨mode,obj,rfl,here n,d.complete _ _ _ (here n),i.thinking _,divine,
      fun _ direct => mode.2 ((I.p21 h q direct).2.2 laws)⟩
  · rw [i.faithful,i.faithful]
    exact (steps n).2

/-- A comparison where substance occurs discharges the mode
conditions of II.20 for both the thought and the higher thought. -/
theorem SecondOrder.pairedAt (h : Ground f) (laws : DatedLaws q)
    (d : Dating i q) (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ z, q.present z w t → ¬ q.present z v u → p.express (i.idea z) i.thought)
    (active : ActiveSources d w t v u)
    (analysis : FiniteAnalysis f (fun z => z = x ∨ z = i.idea x))
    (live : LiveAt q w t) (source : ∀ g, Substance f g → q.present g v u)
    (absent : ¬ q.present x v u) (now : q.present x w t) :
    ∃ g, Root f g ∧ Paired d e g w t x := by
  have classify (z) (no : ¬ q.present z v u) : Apart q z := ⟨v,u,no,source⟩
  exact paired (p := p) h laws d e pass
    (fun z _ here gone => ⟨((classify z gone).next h p d).2.limited.1,mental z here gone⟩)
    ((activeSourcesIff d laws source).mp active) analysis live
    (classify x absent).limited.1 absent now

end Ethica.Proofs.II
