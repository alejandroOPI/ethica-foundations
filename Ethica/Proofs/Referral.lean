import Ethica.Proofs.Knowledge

namespace Ethica.Proofs.II

open I PartII

variable {X A W : Type} {f : Frame X A W} {i : Ideas f}
  {about truth : X → X → Prop} {y x z : X}

namespace Referral

/-- Test every object as a potential explanatory predecessor.
Equality of answers is an interpretation of complete agreement.
The names of the two objects are a further question. -/
def objective (i : Ideas f) (y z : X) :=
  Path (IdeaOrder f i) (i.idea z) y

def formal (f : Frame X A W) (x z : X) := Path f.cause z x

def Agreement (i : Ideas f) (y x : X) := objective i y = formal f x

theorem agreementIff : Agreement i y x ↔ ParallelContent i y x :=
  ⟨fun eq z => (congrFun eq z).to_iff,fun all => funext fun z => propext (all z)⟩

/-- The literal direction of I.A6. -/
def A6 (i : Ideas f) (truth : X → X → Prop) :=
  ∀ y x, truth y x → Agreement i y x

/-- The direction used in II.32, restricted to the accounts at issue.
It is automatic if truth means agreement. -/
def Sufficient (i : Ideas f) (about truth : X → X → Prop) :=
  ∀ y x, about y x → Agreement i y x → truth y x

def targets (about : X → X → Prop) (x : X) := ∃ y, about y x

/-- Forward transfer, as in the corollary of II.7. -/
def Covers (i : Ideas f) (y x : X) :=
  ∀ z, formal f x z → objective i y z

/-- There is no thinking candidate covering the same object with
strictly fewer objective requirements. This condition concerns
the intended object even for a noncanonical account of it. -/
def Minimal (i : Ideas f) (y x : X) :=
  ∀ u, i.aspect u = i.thought → Covers i u x →
    (∀ z, objective i u z → objective i y z) →
    ∀ z, objective i y z → objective i u z

/-- II.7 gives a comparison candidate, the canonical idea. Its
reverse path law needs analysis only at the intended object. -/
theorem minimalIff {domain : X → Prop} (h : Ground f)
    (analysis : FiniteAnalysis f domain) (mem : domain x) :
    Covers i y x ∧ Minimal i y x ↔ Agreement i y x := by
  rw [agreementIff]
  constructor
  · rintro ⟨cover,least⟩
    have canonical (z) := byAnalysis h.cognition i analysis z x mem
    have back := least _ (i.thinking x) (fun z => (canonical z).mp)
      (fun z hit => cover z ((canonical z).mpr hit))
    exact fun z => ⟨fun hit => (canonical z).mpr (back z hit),cover z⟩
  · intro all
    exact ⟨fun z => (all z).mpr,fun _ _ cover _ z hit => cover z ((all z).mp hit)⟩

/-- These are hypotheses on representations as referred to God.
An incomplete judgment made from an image need not satisfy them. -/
structure Accounts (i : Ideas f) (about : X → X → Prop) : Prop where
  analysis : FiniteAnalysis f (targets about)
  thought : ∀ y x, about y x → i.aspect y = i.thought
  covers : ∀ y x, about y x → Covers i y x
  minimal : ∀ y x, about y x → Minimal i y x

theorem canonical (h : Ground f) (analysis : FiniteAnalysis f (fun _ => True)) (i : Ideas f) :
    Accounts i (fun y x => y = i.idea x) := by
  refine ⟨narrowAnalysis analysis (fun _ _ => trivial),?_,?_,?_⟩
  · rintro _ x rfl
    exact i.thinking x
  · rintro _ x rfl z
    exact p7Forward h.cognition i
  · rintro _ x rfl
    exact ((minimalIff h analysis (x := x) trivial).mpr
      (agreementIff.mpr fun z => (byAnalysis h.cognition i analysis z x trivial).symm)).2

/-- If names must agree as well, the earlier distinction between
causal twins still applies. Only the decoded target needs analysis. -/
theorem identifies (h : Ground f) (same : Agreement i y x)
    (analysis : FiniteAnalysis f (· = i.object y)) (separate : DistinctPasts f) :
    i.object y = x :=
  separate _ _ (fun z => (decodedPast i h analysis y rfl z).symm.trans (agreementIff.mp same z))

end Referral

open Referral

/-- II.32. Agreement is obtained before any appeal to a truth
predicate. Applying the converse of I.A6 is a separate step. -/
theorem trueInGod (h : Ground f) (law : Accounts i about)
    (sufficesForTruth : Sufficient i about truth) :
    ∃ g, Root f g ∧ ∀ y x, about y x → f.inside y g ∧ i.aspect y = i.thought ∧
      Agreement i y x ∧ truth y x := by
  obtain ⟨g,rooted⟩ := root h
  refine ⟨g,rooted,?_⟩
  intro y x account
  have same : Agreement i y x := (minimalIff h law.analysis ⟨y,account⟩).mp
    ⟨law.covers y x account,law.minimal y x account⟩
  exact ⟨(rooted.2 y).1,law.thought y x account,same,sufficesForTruth y x account same⟩

namespace Referral

/-- A proposed positive mode of thinking has an object. To carry
it over to a full account of x we require the mode to concern x
itself or one of its genuine causes. No truth condition occurs here. -/
def Positive (i : Ideas f) (z x : X) :=
  i.aspect z = i.thought ∧ ¬ Substance f z ∧
    (i.object z = x ∨ Path f.cause (i.object z) x)

/-- The mode's objective content is that of the account itself
or it occurs as a predecessor in that account. -/
def Exhibits (i : Ideas f) (y z : X) :=
  objective i y = objective i z ∨ Path (IdeaOrder f i) z y

theorem transfer (h : Ground f) (law : Accounts i about) (account : about y x)
    (same : Agreement i y x) (pos : Positive i z x) : Exhibits i y z := by
  rcases pos.2.2 with eq|path
  · have actual := decodedPast i h law.analysis z (show targets about (i.object z) from
      ⟨y,by rwa [eq]⟩)
    rw [eq] at actual
    exact .inl (same.trans (agreementIff.mpr actual).symm)
  · have chain := law.covers y x account _ path
    have replace {a b : X} (p : Path (IdeaOrder f i) a b) (eq : i.object a = i.object z) :
        Path (IdeaOrder f i) z b := by
      cases p with
      | edge e => exact .edge (by unfold IdeaOrder at *; rwa [← eq])
      | step e later => exact .step (by unfold IdeaOrder at *; rwa [← eq]) later
    exact .inr (replace chain (i.faithful _))

/-- With distinguishable pasts and analysis of the feature's
referent, the proposed test for transfer is also necessary.
An unrelated thought need not occur in this particular account. -/
theorem exhibitsIff (h : Ground f) (law : Accounts i about) (account : about y x)
    (same : Agreement i y x) (thinking : i.aspect z = i.thought) (mode : ¬ Substance f z)
    (analysis : FiniteAnalysis f (· = i.object z)) (separate : DistinctPasts f) :
    Exhibits i y z ↔ Positive i z x := by
  refine ⟨fun seen => ⟨thinking,mode,?_⟩,transfer h law account same⟩
  rcases seen with eq|path
  · exact Or.inl (identifies h (show Agreement i z x from eq.symm.trans same) analysis separate)
  · apply Or.inr
    apply (agreementIff.mp same (i.object z)).mp
    cases path with
    | edge e => exact .edge (by unfold IdeaOrder at *; rwa [i.faithful])
    | step e rest => exact .step (by unfold IdeaOrder at *; rwa [i.faithful]) rest

/-- To constitute the form of error, the presence of the positive
mode would have to suffice for falsity even in a complete account.
A feature merely accompanying a mistaken judgment need not do this. -/
def ForcesError (i : Ideas f) (about truth : X → X → Prop) (z x : X) :=
  ∀ g, Root f g → f.inside z g → f.needs z g →
    ∀ y, about y x → f.inside y g → Exhibits i y z → ¬ truth y x

end Referral

/-- II.33. I.15 supplies both existence in God and dependence for
the proposed mode. II.32 gives a true account still exhibiting it. -/
theorem noPositiveError (h : Ground f) (law : Accounts i about)
    (sufficesForTruth : Sufficient i about truth) :
    ¬ ∃ z x, Positive i z x ∧ targets about x ∧ ForcesError i about truth z x := by
  obtain ⟨g,rooted,all⟩ := trueInGod h law sufficesForTruth
  rintro ⟨z,x,pos,⟨y,account⟩,forces⟩
  obtain ⟨inside,eq|need,_⟩ := rooted.2 z
  · exact pos.2.1 (eq.symm ▸ rooted.1.1.1)
  obtain ⟨here,_,same,correct⟩ := all y x account
  exact forces g rooted inside need y account here (transfer h law account same pos) correct

/-- For every positive mode of thought there is a true account
exhibiting its content. No restriction to canonical names of modes
is needed. The account supplied here is the idea of its object. -/
theorem Referral.everyMode (h : Ground f) (i : Ideas f)
    (analysis : FiniteAnalysis f (fun _ => True))
    (sufficesForTruth : Sufficient i (fun y x => y = i.idea x) truth)
    (z : X) (thinking : i.aspect z = i.thought) (mode : ¬ Substance f z) :
    ∃ g, Root f g ∧ f.inside z g ∧ f.needs z g ∧
      Exhibits i (i.idea (i.object z)) z ∧ truth (i.idea (i.object z)) (i.object z) ∧
      ¬ ∀ x, ForcesError i (fun y u => y = i.idea u) truth z x := by
  have law := Referral.canonical h analysis i
  have pos : Positive i z (i.object z) := ⟨thinking,mode,.inl rfl⟩
  obtain ⟨g,rt,all⟩ := trueInGod h law sufficesForTruth
  obtain ⟨_,_,same,right⟩ := all _ (i.object z) rfl
  have need := (rt.2 z).2.1.resolve_left (fun eq => mode (eq.symm ▸ rt.1.1.1))
  exact ⟨g,rt,(rt.2 z).1,need,Referral.transfer h law rfl same pos,right,
    fun force => noPositiveError h law sufficesForTruth ⟨z,_,pos,⟨_,rfl⟩,force _⟩⟩

end Ethica.Proofs.II
