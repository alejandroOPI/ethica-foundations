import Ethica.Proofs.Participation

namespace Ethica.Proofs.II

open I

variable {X A W S K : Type} {f : Frame X A W} {i : Ideas f}

/-- Each entry names a positive idea and, independently, the object
it is about. The external judgment suggested by an image is a separate
question. A stock specifies which entries can be consulted together. -/
structure EvidenceBook (i : Ideas f) (S K : Type) where
  idea : S → K → X
  about : S → K → X

namespace EvidenceBook

variable (b : EvidenceBook i S K) (h : Ground f)

def positive (y x : X) := ∃ s k, b.idea s k = y ∧ b.about s k = x

structure Parallel (b : EvidenceBook i S K) : Prop where
  separate : DistinctPasts f
  analyzed : FiniteAnalysis f (decodedTargets i b.positive)
  matchPast : ∀ s k, ParallelContent i (b.idea s k) (b.about s k)

variable (law : b.Parallel)

theorem parallelEntry (law : b.Parallel) :
    ∀ y x, b.positive y x → ParallelContent i y x := by
  rintro _ _ ⟨s,k,rfl,rfl⟩
  exact law.matchPast s k

/-- What the positive idea says about the affection, for example,
is distinct from a conjecture about the distance of its cause. -/
def correct (s : S) (k : K) := i.object (b.idea s k) = b.about s k

include h law in
theorem positiveTruth (s : S) (k : K) : b.correct s k := by
  obtain ⟨_,_,all⟩ := identityReport i h law.separate b.positive law.analyzed (b.parallelEntry law)
  exact (all _ _ ⟨s,k,rfl,rfl⟩).2

/-- A result is licensed by the readings of a set of ideas if it
holds in every case realizing what those ideas say. -/
def licenses (s : S) (stock : K → Prop) (q : S → Prop) :=
  ∀ t, (∀ k, stock k → i.object (b.idea s k) = b.about t k) → q t

def agrees (s t : S) (stock : K → Prop) :=
  ∀ k, stock k → b.about s k = b.about t k

include h law in
/-- II.34 for a conclusion read from positive grounds. The
interpretation need not have been right in a case supplied up front. -/
theorem justified {s : S} {stock : K → Prop} {q : S → Prop}
    (reason : b.licenses s stock q) : q s :=
  reason s fun k _ => b.positiveTruth h law s k

include h law in
theorem licenseIff (s : S) (stock : K → Prop) (q : S → Prop) :
    b.licenses s stock q ↔ ∀ t, b.agrees s t stock → q t := by
  constructor
  · intro ok t same
    exact ok t fun k use => (b.positiveTruth h law s k).trans (same _ use)
  · intro ok t same
    exact ok t fun k use => (b.positiveTruth h law s k).symm.trans (same _ use)

variable (can : (K → Prop) → Prop) (prompt : X → Prop) (image : K) (q : S → Prop)

/-- II.17 scholium. The image presents a claim. A separate
available idea or combination of ideas can exclude it. -/
def excluded (s : S) := ∃ stock, can stock ∧ b.licenses s stock (fun t => ¬ q t)

def assents (s : S) := prompt (b.idea s image) ∧ ¬ b.excluded can q s

def mistaken (s : S) := b.assents can prompt image q s ∧ ¬ q s

/-- No admissible collection of objective contents separates
this case from all the cases where the claim holds. -/
def missing (s : S) :=
  ∀ stock, can stock → ∃ t, b.agrees s t stock ∧ q t

def unresolved (s : S) := ∃ t, b.about s = b.about t ∧ q t

include h law in
theorem noExclusion (s : S) :
    ¬ b.excluded can q s ↔ b.missing can q s := by
  constructor
  · intro no stock use
    apply Classical.byContradiction
    intro none
    exact no ⟨stock,use,(b.licenseIff h law _ _ _).mpr fun t agrees yes => none ⟨t,agrees,yes⟩⟩
  · rintro gap ⟨stock,use,proof⟩
    obtain ⟨t,agree,yes⟩ := gap stock use
    exact (b.licenseIff h law _ _ _).mp proof t agree yes

/-- Fix the intended objects, allowing different names for their ideas.
Adequacy with the entire record may exceed what is available at once. -/
def isolates (s : S) :=
  ∃ stock, can stock ∧ ∀ t, b.agrees s t stock → b.about s = b.about t

theorem unresolvedMissing {s : S} (possible : b.unresolved q s) : b.missing can q s := by
  obtain ⟨t,eq,yes⟩ := possible
  exact fun _ _ => ⟨t,fun k _ => congrFun eq k,yes⟩

/-- Exact cost of replacing a possibly different alternative for
each stock by one alternative agreeing everywhere, for every query. -/
theorem isolationIff (s : S) :
    b.isolates can s ↔ ∀ test, b.missing can test s → b.unresolved test s := by
  constructor
  · rintro ⟨stock,use,all⟩ test gap
    obtain ⟨t,eq,yes⟩ := gap stock use
    exact ⟨t,all t eq,yes⟩
  · intro restore
    apply Classical.byContradiction
    intro none
    suffices b.missing can (fun t => b.about s ≠ b.about t) s by
      obtain ⟨_,eq,ne⟩ := restore _ this
      exact ne eq
    intro stock use
    apply Classical.byContradiction
    intro fail
    exact none ⟨stock,use,fun t eq => Classical.byContradiction fun ne => fail ⟨t,eq,ne⟩⟩

theorem fullStock (all : can (fun _ => True)) (s : S) : b.isolates can s :=
  ⟨_,all,fun _ eq => funext fun k => eq k trivial⟩

/-- Gaining access to additional grounds removes a mistaken
affirmation exactly when a newly available stock excludes it.
The presentation is held fixed throughout. -/
theorem correction (more : (K → Prop) → Prop) {s : S}
    (err : b.mistaken can prompt image q s) :
    ¬ b.mistaken more prompt image q s ↔
      ∃ stock, more stock ∧ ¬ can stock ∧ b.licenses s stock (fun t => ¬ q t) := by
  constructor
  · intro corrected
    have ex : b.excluded more q s :=
      Classical.byContradiction fun no => corrected ⟨⟨err.1.1,no⟩,err.2⟩
    obtain ⟨stock,use,proof⟩ := ex
    exact ⟨stock,use,fun old => err.1.2 ⟨stock,old,proof⟩,proof⟩
  · rintro ⟨stock,use,_,proof⟩ wrong
    exact wrong.1.2 ⟨stock,use,proof⟩

include h law in
theorem correctAppearance {s : S} (yes : q s) (shown : prompt (b.idea s image)) :
    b.assents can prompt image q s := by
  refine ⟨shown,?_⟩
  rintro ⟨_,_,proof⟩
  exact b.justified h law proof yes

variable {V : Type}

/-- A proposed answer can be challenged by any available stock.
The judgment is a function of the entire record of objects. -/
def unopposed (actual : S → V) (answer : (K → X) → V) :=
  ∀ s, ¬ b.excluded can (fun t => actual t = answer (b.about s)) s

include h law in
/-- The support field used in the report reading of II.34 has
independent grounds here. When some available stock fixes the record,
the absence of a refutation is exactly support. -/
theorem supportIff (complete : ∀ s, b.isolates can s)
    (actual : S → V) (answer : (K → X) → V) :
    b.unopposed can actual answer ↔
      ∀ s, ∃ t, b.about s = b.about t ∧ answer (b.about s) = actual t := by
  constructor
  · intro none s
    have missing := (b.noExclusion h law can _ s).mp (none s)
    obtain ⟨t,eq,fits⟩ := (b.isolationIff can s).mp (complete s) _ missing
    exact ⟨t,eq,fits.symm⟩
  · intro fits s
    obtain ⟨t,eq,yes⟩ := fits s
    exact (b.noExclusion h law can _ s).mpr (b.unresolvedMissing can _ ⟨t,eq,yes.symm⟩)

include h law in
theorem adequateAnswer (complete : ∀ s, b.isolates can s)
    (actual : S → V) (answer : (K → X) → V) (accepted : b.unopposed can actual answer)
    (clear : PartII.Determines b.about actual) :
    ∀ s, answer (b.about s) = actual s := by
  have fits := (b.supportIff h law can complete actual answer).mp accepted
  exact supportedTruth ⟨b.about,actual,answer,fits⟩ clear

include h law in
/-- Requiring every unopposed prediction of every recoverable
proposition to be true costs exactly isolation of every record.
Test the claim that the record differs from the chosen one. -/
theorem answerCost :
    (∀ s, b.isolates can s) ↔
    ∀ (test : S → Prop) (answer : (K → X) → Prop), b.unopposed can test answer →
      PartII.Determines b.about test → ∀ s, answer (b.about s) = test s := by
  refine ⟨fun full => b.adequateAnswer h law can full,?_⟩
  intro all s
  apply Classical.byContradiction
  intro none
  let test := fun t => b.about s ≠ b.about t
  have clear : PartII.Determines b.about test := by
    intro u v same
    unfold test
    rw [same]
  have stands : b.unopposed can test (fun _ => True) := by
    intro u
    apply (b.noExclusion h law can _ u).mpr
    intro stock use
    by_cases eq : b.about s = b.about u
    · apply Classical.byContradiction
      intro no
      apply none
      refine ⟨stock,use,fun t agree => ?_⟩
      apply Classical.byContradiction
      intro ne
      exact no ⟨t,fun k hit => (congrFun eq k).symm.trans (agree k hit),eq_true ne⟩
    · exact ⟨u,fun _ _ => rfl,eq_true eq⟩
  exact (Eq.mp (all test _ stands clear s) trivial) rfl

end EvidenceBook

variable (b : EvidenceBook i S K) (h : Ground f) (law : b.Parallel)
  (can : (K → Prop) → Prop) (prompt : X → Prop) (image : K) (q : S → Prop)

include h law in
/-- II.34. The constitutive idea supplies sufficient evidence by
the argument of II.11 corollary. Derive support for the answer
from II.32 and the availability of a decisive collection of grounds.
No judgment with its own correctness witness is supplied. -/
theorem completeReport {Act L D V : Type} {t : History f S Act} {l : Mechanism f Act L D}
    {p : Production f} (op : Operation p t l) (m : Mind i) (seen : X × L → Prop)
    {e : X} (actual : S → V) (answer : (K → X) → V)
    (complete : ∀ s, b.isolates can s) (accepted : b.unopposed can actual answer)
    (own : ∀ z, First m.toActivity z →
      PartII.Determines b.about (fun w => record t l seen w z))
    (meaning : ExpressedAt t (i.idea e) actual)
    (cover : Covers l.uses (fun k => k.1 = m.mind ∧ seen k) (i.idea e)) :
    PartII.Determines b.about actual ∧ ∀ s, answer (b.about s) = actual s := by
  have fits := (b.supportIff h law can complete actual answer).mp accepted
  exact privateAccount h op m ⟨b.about,actual,answer,fits⟩ seen own meaning cover

include h law in
/-- II.35. The image must actually be presented. No positive
entry is false of its own object. The mistake is in an unopposed
affirmation beyond that object. The final clause compares the
available grounds with a complete record at this case. -/
theorem exclusionReport (s : S) :
    (∀ k, b.correct s k) ∧
    (b.mistaken can prompt image q s ↔
      prompt (b.idea s image) ∧ ¬ q s ∧ b.missing can q s) ∧
    (b.isolates can s → b.mistaken can prompt image q s →
      ¬ PartII.Determines b.about q) := by
  have ok : ∀ k, b.correct s k := by
    intro k
    exact Classical.byContradiction fun bad =>
      positiveReport i h law.separate b.positive law.analyzed (b.parallelEntry law)
        ⟨_,_,⟨s,k,rfl,rfl⟩,bad⟩
  have gap := b.noExclusion h law can q s
  refine ⟨ok,⟨fun err => ⟨err.1.1,err.2,gap.mp err.1.2⟩,
    fun lack => ⟨⟨lack.1,gap.mpr lack.2.2⟩,lack.2.1⟩⟩,?_⟩
  intro complete err adequate
  obtain ⟨t,eq,yes⟩ := (b.isolationIff can s).mp complete q (gap.mp err.1.2)
  exact err.2 (Eq.mpr (adequate s t eq) yes)

end Ethica.Proofs.II
