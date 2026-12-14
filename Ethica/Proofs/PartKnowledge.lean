import Ethica.Proofs.CompositeMind
import Ethica.Proofs.LocalKnowledge

namespace Ethica.Proofs.II

open I PartII Profiles IdeaParts

variable {X A W J L V K U M R B : Type} {f : Frame X A W} {i : Ideas f}
  {r : CausalAccount f} {body : X} {pieces : J → X} {children : J → L → X}

namespace PartKnowledge

def Missing (signal : W → V) (part : J → W → M) (w : W) :=
  ∀ j, ¬ Settled signal (part j) w

/-- A test for II.28. Equality of the proposed content must recover
the individual profile on the alternatives left by the observer. -/
theorem ofRecovery {signal : W → V} {part : J → W → M} {w : W}
    (gap : Missing signal part w) (j : J) {truth : W → R}
    (recover : ∀ v, signal w = signal v → truth w = truth v → part j w = part j v) :
    ¬ Settled signal truth w :=
  fun known => gap j (fun v eq => recover v eq (known v eq))

/-- An assembly fixes causal positions. Their mobile occupants can
change. The role of an occupant describes how it communicates a
given motion to its neighbors. -/
structure Profile (W X U M R : Type) where
  occupant : W → X → U
  motion : W → U → M
  role : U → M → R

namespace Profile

variable (a : Profile W X U M R) (children : J → L → X)

/-- Follow the original individuals even after they leave. -/
def individual (w : W) (j : J) (v : W) (k : L) :=
  a.motion v (a.occupant w (children j k))

/-- By contrast the communication pattern registers current occupants. -/
def form (w : W) (j : J) (k : L) :=
  let u := a.occupant w (children j k)
  a.role u (a.motion w u)

/-- A simultaneous one-for-one substitution. Incoming bodies have
the same disposition at each interface and receive the old motion.
No condition here on the subsequent motion of detached individuals. -/
structure Exchange (w v : W) : Prop where
  before : Function.Injective (a.occupant w)
  after : Function.Injective (a.occupant v)
  kind : ∀ j k, a.role (a.occupant w (children j k)) = a.role (a.occupant v (children j k))
  transmitted : ∀ j k, a.motion w (a.occupant w (children j k)) =
    a.motion v (a.occupant v (children j k))

variable {a children} {w v : W}

/-- Lemma IV for a form determined by transmission at the interfaces. -/
theorem retained (swap : Exchange a children w v) :
    a.form children w = a.form children v := by
  funext j k
  simp only [form,swap.kind j k,swap.transmitted j k]

/-- One of the old occupants is now detached and communicates a
different motion elsewhere. -/
def Leaves (a : Profile W X U M R) (x : X) (w v : W) :=
  (∀ y, a.occupant w x ≠ a.occupant v y) ∧
    a.motion w (a.occupant w x) ≠ a.motion v (a.occupant w x)

end Profile

/-- Holding the surroundings fixed, replacement can change the
career of a constituent of each part while the whole survives. -/
def Replaceable (f : Frame X A W) (body : X) (a : Profile W X U M R)
    (children : J → L → X) (context : W → B) (w : W) :=
  ∀ j, ∃ k v, f.holds v body ∧ context w = context v ∧
    a.Exchange children w v ∧ a.Leaves (children j k) w v

/-- A restriction on the information available to the mind. At a
living body it is supplied by the pattern and the surroundings. -/
def ByForm (f : Frame X A W) (body : X) (a : Profile W X U M R)
    (children : J → L → X) (context : W → B) (signal : W → V) (w : W) :=
  ∀ v, f.holds v body → context w = context v →
    a.form children w = a.form children v → signal w = signal v

variable {a : Profile W X U M R} {context : W → B} {signal : W → V} {w : W}

theorem hiddenMotion (swap : Replaceable f body a children context w)
    (read : ByForm f body a children context signal w) :
    Missing signal (a.individual children w) w := by
  intro j
  obtain ⟨k,v,alive,same,exchange,_,changed⟩ := swap j
  exact missing.mpr ⟨v,k,read v alive same (Profile.retained exchange),changed⟩

/-- The idea of every source enters the account of the part, by
the II.9 corollary applied to its actual exercise. A stock displaying
at most one such idea cannot display a whole rule. -/
theorem joint (h : Ground f) (i : Ideas f) (build : Formation r body pieces)
    (here : f.holds w body) :
    (∀ j, IdeaEvents.contributes i w (pieces j) body) ∧
    ∀ stock, (∀ j k, stock (i.idea (pieces j)) → stock (i.idea (pieces k)) → j = k) →
      ¬ explains r i (i.idea body) stock := by
  obtain ⟨req,law,active⟩ := r.covers w body here
  constructor
  · intro j
    obtain ⟨_,_,_,_,_,contact⟩ := IdeaEvents.exercised r i h (show IdeaEvents.input r w (pieces j) body from
      ⟨req,law,build.needed req law j,active⟩)
    exact contact
  intro stock few enough
  unfold explains at enough
  rw [i.faithful] at enough
  obtain ⟨other,rule,shows⟩ := enough
  obtain ⟨j,k,ne⟩ := build.many
  exact ne (few j k (shows _ (build.needed other rule j)) (shows _ (build.needed other rule k)))

/-- In a failing alternative, the differing motion belongs to an
actual contributor. Distinguish a path from strict priority. -/
def Loss (i : Ideas f) (mind piece : X) (slots : L → X) (a : Profile W X U M R)
    (signal : W → V) (w : W) (relation : X → X → Prop := Strict i) :=
  ∃ k v, signal w = signal v ∧ relation (i.idea (slots k)) mind ∧
    IdeaEvents.contributes i w (slots k) piece ∧ a.Leaves (slots k) w v

theorem lossMissing {mind : X} {rel : X → X → Prop}
    (loss : ∀ j, PartKnowledge.Loss i mind (pieces j) (children j) a signal w rel) :
    Missing signal (a.individual children w) w := by
  intro j
  obtain ⟨k,v,same,_,_,_,change⟩ := loss j
  exact missing.mpr ⟨v,k,same,change⟩

end PartKnowledge

open PartKnowledge

/-- II.24. Nested causal constitution and explanatory insufficiency
are distinct from local ignorance of a constituent's own motion.
The latter uses replacement and a restriction on the full view. -/
theorem p24 (o : Observer i V) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (build : Formation r body pieces)
    (sub : ∀ j, Formation r (pieces j) (children j))
    {a : Profile W X U M R} {context : W → B}
    (swap : Replaceable f body a children context o.now)
    (read : ByForm f body a children context (o.view (i.idea o.subject)) o.now) :
    First o.toActivity (i.idea o.subject) ∧
    (∀ j, Composed r i o.now (i.idea (pieces j)) (children j) (sub j).background ∧
      ¬ explains r i (i.idea (pieces j)) (· = i.idea o.subject)) ∧
    (∀ j, PartKnowledge.Loss i (i.idea o.subject) (pieces j) (children j) a (o.view (i.idea o.subject)) o.now
      (Path (IdeaOrder f i))) ∧
    Missing (o.view (i.idea o.subject)) (a.individual children o.now) o.now := by
  obtain ⟨first,_,here,_,_,_,_,nested⟩ := byFormationRules o h p ev build sub
  have prior (j) := PartKnowledge.joint h i (sub j) (build.present here j)
  have loss (j) : PartKnowledge.Loss i (i.idea o.subject) (pieces j) (children j) a
      (o.view (i.idea o.subject)) o.now (Path (IdeaOrder f i)) := by
    obtain ⟨k,v,alive,equal,exchange,leaves⟩ := swap j
    exact ⟨k,v,read v alive equal (Profile.retained exchange),((nested j).2.2 k).2,
      (prior j).1 k,leaves⟩
  refine ⟨first,fun j => ⟨(nested j).2.1,(prior j).2 _ ?_⟩,loss,lossMissing loss⟩
  intro k l left right
  exact (nested j).2.1.distinct (left.trans right.symm)

/-- Retain the stronger reading with strict content and dated ideas. -/
theorem p24Strict (o : Observer i V) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (build : Assembly r body pieces)
    (same : Agreement i body pieces) (sub : ∀ j, Assembly r (pieces j) (children j))
    (agree : ∀ j k, IdeaEvents.agrees i (children j k)) (analysis : atWhole f body)
    {a : Profile W X U M R} {context : W → B}
    (swap : Replaceable f body a children context o.now)
    (read : ByForm f body a children context (o.view (i.idea o.subject)) o.now) :
    First o.toActivity (i.idea o.subject) ∧
    (∀ j, Composite p i o.now (i.idea (pieces j)) (children j) ∧
      ¬ explains r i (i.idea (pieces j)) (· = i.idea o.subject)) ∧
    (∀ j, PartKnowledge.Loss i (i.idea o.subject) (pieces j) (children j) a (o.view (i.idea o.subject)) o.now) ∧
    Missing (o.view (i.idea o.subject)) (a.individual children o.now) o.now := by
  obtain ⟨first,piecesHere,loss,missing⟩ := p24 o h p ev build.toFormation
    (fun j => (sub j).toFormation) swap read
  obtain ⟨_,_,nested,_⟩ := p15Strict o h p ev build same sub agree analysis
  refine ⟨first,fun j => ⟨(nested j).1,(piecesHere j).2⟩,?_,missing⟩
  intro j
  obtain ⟨k,v,eq,_,active,leaves⟩ := loss j
  exact ⟨k,v,eq,(nested j).2 k,active,leaves⟩

end Ethica.Proofs.II
