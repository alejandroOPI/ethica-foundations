import Ethica.Proofs.PositiveTruth
import Ethica.Proofs.EncounterJudgment

namespace Ethica.Proofs.II

open I Referral

variable {X A W S K : Type} {f : Frame X A W} {i : Ideas f}

namespace FullAccount

/-- The first clause takes the referent supplied by the idea.
For a separately designated object, test the content against every
thinking candidate covering the causes of that object. -/
def About (i : Ideas f) (y x : X) :=
  i.object y = x ∨ (Referral.Covers i y x ∧ Minimal i y x)

end FullAccount

open FullAccount

/-- II.32. Read truth as full agreement in explanatory content.
Every idea qualifies at its decoded object. In the independent test
of reference, agreement is exactly what coverage and minimality cost.
The result about other truth predicates is separate. -/
theorem p32 (h : Ground f) (i : Ideas f) (analysis : FiniteAnalysis f (fun _ => True)) :
    ∃ g, Root f g ∧ ∀ y, f.inside y g ∧ Agreement i y (i.object y) ∧
      ∀ x, About i y x ↔ Agreement i y x := by
  obtain ⟨g,rooted⟩ := root h
  refine ⟨g,rooted,fun y => ⟨(rooted.2 y).1,?_,?_⟩⟩
  · exact agreementIff.mpr (decodedPast i h analysis y trivial)
  intro x
  have level := minimalIff (i := i) (x := x) (y := y) h analysis trivial
  exact ⟨fun test => test.elim
    (fun eq => eq ▸ agreementIff.mpr (decodedPast i h analysis y trivial)) level.mp,
    fun same => .inr (level.mpr same)⟩

/-- II.33. For every positive mode of thinking exhibit its own
true account. The mode is in God, requires God and survives in the
account. Nothing has to be assumed about a human judgment. -/
theorem p33 (h : Ground f) (i : Ideas f) (analysis : FiniteAnalysis f (fun _ => True)) :
    ∃ g, Root f g ∧ ∀ z, i.aspect z = i.thought → ¬ Substance f z →
      f.inside z g ∧ f.needs z g ∧ Agreement i z (i.object z) ∧
      ∀ x, i.object z = x ∨ PartII.Path f.cause (i.object z) x →
        Exhibits i (i.idea x) z ∧ Agreement i (i.idea x) x ∧
        ¬ ForcesError i (fun y u => y = i.idea u) (Agreement i) z x := by
  obtain ⟨g,rt,all⟩ := p32 h i analysis
  refine ⟨g,rt,?_⟩
  intro z thought mode
  obtain ⟨inside,eq|need,_⟩ := rt.2 z
  · exact (mode (eq.symm ▸ rt.1.1.1)).elim
  refine ⟨inside,need,(all z).2.1,?_⟩
  intro x link
  have correct := ((all (i.idea x)).2.2 x).mp (.inl (i.faithful x))
  have showMode := retainedAt h.cognition (show Positive i z x from ⟨thought,mode,link⟩)
  exact ⟨showMode,correct,fun force =>
    force g rt inside need _ rfl (all _).1 showMode correct⟩

namespace FullAccount

variable (b : EvidenceBook i S K) (can : (K → Prop) → Prop) (s : S)

/-- An effect test names some direct effects of a candidate. We
can leave the panel empty when the causal past already suffices.
A path to an effect would lose the distinction made here. -/
def produces (f : Frame X A W) (panel : X → Prop) (x : X) :=
  ∀ e, panel e → Power f x e

def isolates (f : Frame X A W) (panel : X → Prop) (x : X) :=
  ∀ z, formal f z = formal f x → produces f panel z → z = x

/-- The panel is fixed before considering rival names. II.32
supplies precisely the comparison of pasts. If a rival survives
both tests, its canonical idea defeats identification. -/
theorem isolatesIff (h : Ground f) (i : Ideas f) (analysis : FiniteAnalysis f (fun _ => True))
    (panel : X → Prop) (x : X) :
    isolates f panel x ↔
      ∀ y, About i y x → produces f panel (i.object y) → i.object y = x := by
  obtain ⟨_,_,all⟩ := p32 h i analysis
  constructor
  · intro unique y about hit
    have agree := (all y).2
    exact unique _ (agree.1.symm.trans ((agree.2 x).mp about)) hit
  · intro correct z same hit
    have agree := (all (i.idea z)).2
    have about := (agree.2 x).mpr (agree.1.trans (by rw [i.faithful]; exact same))
    simpa only [i.faithful] using correct (i.idea z) about (by rwa [i.faithful])

theorem emptyPanel (x : X) :
    isolates f (fun _ => False) x ↔ ∀ z, formal f z = formal f x → z = x :=
  ⟨fun unique z same => unique z same (fun _ bad => bad.elim),fun unique z same _ => unique z same⟩

/-- Only consulted entries are tested. For an independently named
object require a common set of direct effects which separates that
object from every rival with its causal past. -/
structure Fit : Prop where
  analysis : FiniteAnalysis f (fun _ => True)
  entry : ∀ stock, can stock → ∀ k, stock k →
    b.idea s k = i.idea (b.about s k) ∨
    (Referral.Covers i (b.idea s k) (b.about s k) ∧ Minimal i (b.idea s k) (b.about s k) ∧
      ∃ panel, produces f panel (b.about s k) ∧ produces f panel (i.object (b.idea s k)) ∧
        isolates f panel (b.about s k))

theorem coded (analysis : FiniteAnalysis f (fun _ => True))
    (code : ∀ k, b.idea s k = i.idea (b.about s k)) : Fit b can s :=
  ⟨analysis,fun _ _ k _ => .inl (code k)⟩

theorem consulted (h : Ground f) (fit : Fit b can s) : EncounterJudgment.sound b can s := by
  intro stock use k mem
  rcases fit.entry stock use k mem with eq|⟨cover,least,panel,_,hit,unique⟩
  · unfold EvidenceBook.correct
    rw [eq,i.faithful]
  · exact (isolatesIff h i fit.analysis panel _).mp unique _ (.inr ⟨cover,least⟩) hit

/-- The full demand in II.32 recovers the entire reverse direction
of II.7 even if agreement is tested only at thinking modes. -/
theorem cost (h : Ground f) (i : Ideas f) :
    (∀ y, i.aspect y = i.thought → Agreement i y (i.object y)) ↔
      FiniteAnalysis f (fun _ => True) := by
  constructor
  · intro same
    apply (parallelCost h.cognition i).mp
    intro x y
    have canonical := same _ (i.thinking y)
    rw [i.faithful] at canonical
    exact (agreementIff.mp canonical x).symm
  · intro analysis
    obtain ⟨_,_,all⟩ := p32 h i analysis
    exact fun y _ => (all y).2.1

end FullAccount

end Ethica.Proofs.II
