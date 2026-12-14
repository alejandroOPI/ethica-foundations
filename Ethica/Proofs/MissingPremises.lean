import Ethica.Proofs.ResponseProfiles
import Ethica.Proofs.PartKnowledge
import Ethica.Proofs.KnowingIdeas

namespace Ethica.Proofs.II

open I PartII Profiles IdeaParts IdeaEvents PartKnowledge BodilyDispositions

variable {X A W J L V K U M R B D C T O H : Type} {f : Frame X A W} {i : Ideas f}
  {r : CausalAccount f} {body x e : X} {pieces : J → X} {children : J → L → X}
  {o : Observer i V} {n : Nat} {signal : W → O} {context : W → D} {c : C}

namespace Profiles

/-- A consequence can be present to the observer while neither
the particular sensation nor any re-expression of it suffices to
recover a full account of its premises. Distinguish information
missing from the entire view from information missing at one act. -/
structure Confused (i : Ideas f) (a : Panel r x body C T) (pieces : J → X)
    (part : J → W → L → M) (full : W → V) (signal : W → O) (w : W) (c : C) (e : X) : Prop where
  perceived : settles i full w e
  recipient : IncludesNature f e body
  other : Partial a i signal w c e
  constituents : ∀ j, contributes i w (pieces j) e ∧
    ∀ z, Content f (pieces j) z → Content f e z
  absent : Missing full part w
  limited : Missing signal part w
  premises : ¬ Settled full (fun v => (a.profile v, fun j => part j v)) w

/-- II.28 scholium. Recoding a single report cannot restore its
lost distinctions. This says nothing about adding a second report. -/
theorem recode {a : Panel r x body C T} {part : J → W → L → M} {full : W → V} {w : W}
    (gap : Confused i a pieces part full signal w c e) (encode : O → H) :
    ¬ Settled (encode ∘ signal) a.profile w ∧ Missing (encode ∘ signal) part w ∧
    ¬ Settled (encode ∘ signal) (fun v => (a.profile v, fun j => part j v)) w := by
  have loss : ¬ Settled (encode ∘ signal) a.profile w :=
    fun knows => gap.other.incomplete (knows.refine fun _ eq => congrArg encode eq)
  exact ⟨loss,fun j knows => gap.limited j (knows.refine fun _ eq => congrArg encode eq),
    fun knows => loss (knows.map Prod.fst)⟩

/-- Postulate III can be used more narrowly at a part directly
affected on this occasion. Its own exercised rule suffices. -/
theorem direct {w : W} (h : Ground f) (i : Ideas f) {j : J}
    (act : input r w (pieces j) e) :
    IncludesNature f e (pieces j) ∧ contributes i w (pieces j) e := by
  obtain ⟨_,_,_,_,_,link⟩ := exercised r i h act
  obtain ⟨_,law,key,_⟩ := act
  exact ⟨natureOfCause h.cognition (r.produces _ _ law _ key),
    link⟩

end Profiles

variable (d : Trials o Nat)

/-- II.28. The path from each part passes through the whole.
The two omissions need not have the same witness. -/
theorem byMissingProfiles (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (date : d.date n = o.now)
    (build : Formation r body pieces)
    (sub : ∀ j, Formation r (pieces j) (children j))
    {b : Profile W X U M R} {env : W → B}
    (swap : Replaceable f body b children env o.now)
    (read : ByForm f body b children env (o.view (i.idea o.subject)) o.now)
    (a : Panel r x body C T) (tested : a.profile (d.date n) c = e)
    (change : Variation a context (d.date n) c)
    (locality : a.localizes context signal (d.date n) c)
    (extract : Settled (o.view (i.idea o.subject)) signal (d.date n)) :
    Confused i a pieces (b.individual children o.now) (o.view (i.idea o.subject))
      signal (d.date n) c e := by
  obtain ⟨seen,ext⟩ := p25 d h reg hit a tested change locality
  have miss := (p24 o h p ev build sub swap read).2.2.2
  have loss : Missing (o.view (i.idea o.subject)) (b.individual children o.now) (d.date n) :=
    by rw [date]; exact miss
  have inc := (p16 h.cognition (physical d.event r d.date n) hit).1
  obtain ⟨alive,_,now⟩ := actual d.event r d.date hit
  obtain ⟨j,_,_⟩ := build.many
  refine ⟨ReflectiveOrder.firstSettlement _ seen,inc,ext,?_,loss,
    fun k known => loss k (known.refine extract),fun known =>
      loss j (known.map (fun pair => pair.2 j))⟩
  intro k
  have cause := r.produces _ _ build.joint _ (build.needed _ build.joint k)
  have present := ((PartKnowledge.joint h i build alive).1 k).1
  have last := physical d.event r d.date n _ _ _ hit body (.inl rfl)
  obtain ⟨_,_,_,_,link⟩ := IdeaEvents.corollary h i present now (.step cause (.edge last))
  exact ⟨link,fun z input => inc.2 z ((natureOfCause h.cognition cause).2 z input)⟩

namespace Profiles

def ideasOf (i : Ideas f) (a : Panel r body x C T) (v : W) (k : C) :=
  i.idea (a.profile v k)

/-- A faithful representation and an unchanged partition of the
possibilities give an exact test, even for a non-injective signal. -/
theorem agreementIff (i : Ideas f) (a : Panel r body x C T) {w : W} {again : W → H}
    (same : ∀ v, again w = again v ↔ signal w = signal v) :
    Settled again (ideasOf i a) w ↔ Settled signal a.profile w := by
  constructor
  · intro known v equal
    funext k
    have eq := congrArg i.object (congrFun (known v ((same v).mpr equal)) k)
    simpa only [ideasOf,i.faithful] using eq
  · intro known v equal
    exact funext fun k => congrArg i.idea (congrFun (known v ((same v).mp equal)) k)

/-- Every candidate response has an idea ordered after the mind,
by the actual exercise of the corresponding joint rule in its test. -/
theorem orderedTests (h : Ground f) (i : Ideas f) (a : Panel r body x C T)
    {w : W} (alive : f.holds w body) (present : f.holds w x) (k : C) :
    contributes i (a.test w k) body (a.profile w k) := by
  obtain ⟨req,law,key,_,acts⟩ := a.possible w alive present k
  obtain ⟨_,_,_,_,_,link⟩ := exercised r i h (show input r (a.test w k) body (a.profile w k) from
    ⟨req,law,key,acts⟩)
  exact link

end Profiles

/-- II.29. The mind is the idea of this very body. A representation
of its dispositions by the corresponding ideas has the same limit
of discrimination. The second act preserves the first act's form. -/
theorem byRepeatedProfiles (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (a : Panel r body x C T) (tested : a.profile (d.date n) c = e)
    (change : Variation a context (d.date n) c)
    (locality : a.localizes context signal (d.date n) c) {again : W → H}
    (same : ∀ v, again (d.date n) = again v ↔ signal (d.date n) = signal v) :
    First o.toActivity (i.idea body) ∧ Represents i (i.idea (i.idea body)) (i.idea body) ∧
    (d.during n).sees (i.idea e) ∧ Partial a i signal (d.date n) c e ∧
    (∀ k, contributes i (a.test (d.date n) k) body (a.profile (d.date n) k)) ∧
    ¬ Settled again (ideasOf i a) (d.date n) := by
  obtain ⟨eq,first,_,stands,_⟩ := p21 o h p ev
  obtain ⟨seen,partialData⟩ := p27 d h reg hit a tested change locality
  obtain ⟨alive,present,_⟩ := actual d.event r d.date hit
  subst body
  exact ⟨first,stands,seen,partialData,orderedTests h i a alive present,
    fun known => partialData.incomplete ((agreementIff i a same).mp known)⟩

/-- I.A6 as agreement on every situation consistent with the report.
For any proposed uniform interpretation, a specific question will
have a wrong answer somewhere in that class. -/
theorem Profiles.disagreement {w : W} {truth : W → C → X}
    (loss : ¬ Settled signal truth w) (decode : O → C → X) :
    ∃ v k, signal w = signal v ∧ decode (signal v) k ≠ truth v k := by
  obtain ⟨v,k,eq,diff⟩ := missing.mp loss
  by_cases right : decode (signal w) k = truth w k
  · exact ⟨v,k,eq,by rw [← eq,right]; exact diff⟩
  · exact ⟨w,k,rfl,right⟩

end Ethica.Proofs.II
