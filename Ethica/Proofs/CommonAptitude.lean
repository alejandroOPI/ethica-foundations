import Ethica.Proofs.SharedKnowledge

namespace Ethica.Proofs.II.CommonAptitude

open I III Profiles CommonFeatures BodilyDispositions

variable {X A W V K F : Type} {f : Frame X A W} {i : Ideas f}
  {r : CausalAccount f} {body : X} {o : Observer i V} {d : Trials o Nat}

/-- Compare information on a fixed range of histories. Two values
related by an injective recoding make exactly the same distinctions. -/
def question (range : W → Prop) (value : W → F) (u v : W) :=
  range u ∧ range v ∧ value u = value v

theorem recode {T : Type} (range : W → Prop) (value : W → F) (label : F → T)
    (faithful : Function.Injective label) :
    question range (fun w => label (value w)) = question range value := by
  funext u v
  exact propext ⟨fun h => ⟨h.1,h.2.1,faithful h.2.2⟩,
    fun h => ⟨h.1,h.2.1,congrArg label h.2.2⟩⟩

/-- One bodily opportunity. Specify the shared property, group and
contact independently of the mental success of this observation. -/
structure Occasion (d : Trials o Nat) (r : CausalAccount f) (body : X) (F : Type) where
  n : Nat
  x : X
  e : X
  hit : contact d.event r d.date n body x e
  part : X → X → Prop
  group : W → X → Prop
  feature : W → X → F
  common : Common f part group feature
  membership : ∀ w, Joint r body x e w → group w body ∧ group w x

variable (range : W → Prop) (pool : Occasion d r body F → Prop)

def Occasion.ask (c : Occasion d r body F) :=
  question range (fun w => c.feature w body)

/-- Count different questions even when a single affection carries
several marks. Repeated encounters need not add a question. -/
def shared (q : W → W → Prop) :=
  ∃ c, pool c ∧ c.ask range = q

/-- Adequacy here is local to a possible encounter. One trial can
suffice for each question, and they need not all be the same trial. -/
def apt (q : W → W → Prop) :=
  ∃ c, pool c ∧ c.ask range = q ∧ (d.during c.n).sees (i.idea c.e) ∧
    Settled (o.view (i.idea o.subject)) (fun w => c.feature w body) (d.date c.n)

def Occasion.marked (c : Occasion d r body F) :=
  ∃ (T : Type) (law : Response r body c.x c.e c.part c.feature T), diagonal law.mix

/-- One usable mark per distinct question is enough. Neither every
exposure nor every physical contribution must distinguish values. -/
def coverage :=
  ∀ q, shared range pool q → ∃ c, pool c ∧ c.ask range = q ∧ c.marked

theorem exactOf (read : ∀ c, pool c → c.marked → Perceived d r body c.n c.x c.e c.feature)
    (enough : coverage range pool) : apt range pool = shared range pool := by
  funext q
  apply propext
  constructor
  · rintro ⟨c,here,eq,_⟩
    exact ⟨c,here,eq⟩
  · intro offered
    obtain ⟨c,here,eq,mark⟩ := enough _ offered
    have known := read c here mark
    exact ⟨c,here,eq,known.encounter.seen,known.internal⟩

/-- II.39 corollary, after identifying the body by II.13. This
counts adequate questions from the selected encounters only. -/
theorem transfer (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (enough : coverage range pool) :
    apt range pool = shared range pool := by
  apply exactOf range pool _ enough
  rintro c _ ⟨_,law,sep⟩
  have key : identifies law := fun _ _ left right => sep (left.trans right.symm)
  exact (II.p39 d h p ev reg c.hit c.common c.membership law key).1

theorem atBody (h : Ground f) (member : o.object body) (eq : o.subject = body)
    (reg : d.Registered r body) (enough : coverage range pool) :
    apt range pool = shared range pool := by
  apply exactOf range pool _ enough
  rintro c _ ⟨_,law,sep⟩
  exact atObject d h member eq reg c.hit c.common c.membership law sep

/-- II.14 counts the events themselves when these too are distinct.
The question comparison does not impose this restriction. -/
theorem distinctEvents (h : Ground f) (reg : d.Registered r body) {k : Nat}
    (family : Fin k → Occasion d r body F)
    (different : Function.Injective (fun j => (family j).e)) : Fits d.able k :=
  (byRegisteredTrials d h reg (n := k) ⟨fun j => (family j).e,
    fun j => ⟨_,_,(family j).hit⟩,different⟩).1

variable {pool} {next : Occasion d r body F → Prop}

/-- Comparing distinct questions directly allows replacements as well
as additions, without requiring the identities of the old questions. -/
theorem corollary (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (old : coverage range pool) (new : coverage range next) :
    moreWays (shared range pool) (shared range next) ↔
      moreWays (apt range pool) (apt range next) := by
  rw [transfer range pool h p ev reg old,transfer range next h p ev reg new]

/-- Different bodies or trial sets can be compared on the same
histories. To cross a threshold, coverage in the second setting
alone suffices. The earlier adequate questions form a subset of
the earlier shared ones. -/
theorem across {V' F' : Type} {other : Observer i V'} {later : Trials other Nat}
    {newBody : X} {more : Occasion later r newBody F' → Prop}
    (h : Ground f) (p : Production f) (ev : BodyEvidence other p r newBody K)
    (reg : later.Registered r newBody) (enough : coverage range more)
    (increase : moreWays (shared range pool) (shared range more)) :
    moreWays (apt range pool) (apt range more) := by
  rw [transfer range more h p ev reg enough]
  obtain ⟨k,yes,no⟩ := increase
  refine ⟨k,yes,?_⟩
  rintro ⟨family,known,distinct⟩
  apply no
  refine ⟨family,fun j => ?_,distinct⟩
  obtain ⟨c,here,eq,_⟩ := known j
  exact ⟨c,here,eq⟩

/-- It suffices to preserve the questions actually accessible before.
No assumption about previously missed opportunities is needed. -/
theorem gain {k : Nat} (old : Capacity (apt range pool) k)
    (kept : ∀ q, apt range pool q → shared range next q)
    (fresh : ∃ q, shared range next q ∧ ¬ apt range pool q)
    (read : apt range next = shared range next) :
    moreWays (apt range pool) (apt range next) := by
  obtain ⟨q,add,novel⟩ := fresh
  obtain ⟨family,here,inj⟩ := old.1
  rw [read]
  refine ⟨k+1,⟨Fin.cases q family,?_,?_⟩,fun big => Nat.not_succ_le_self k (old.2 _ big)⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact add
    | succ j => exact kept _ (here j)
  · intro j l eq
    cases j using Fin.cases <;> cases l using Fin.cases <;> simp at eq ⊢
    · exact (novel (eq.symm ▸ here _)).elim
    · exact (novel (eq ▸ here _)).elim
    · exact inj eq

end Ethica.Proofs.II.CommonAptitude
