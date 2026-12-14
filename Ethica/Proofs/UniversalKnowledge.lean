import Ethica.Proofs.EssentialKnowledge
import Ethica.Proofs.LocalKinds
import Ethica.Proofs.KnowingIdeas

namespace Ethica.Proofs.II

open I PartII Form ConsequentIdeas EssentialKnowledge

variable {X A W S V K U D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {body x e g : X} {n : Nat}

namespace UniversalKnowledge

/-- A conceptual path *to* the idea of a substance can have
only that substance as its source referent. -/
private theorem backwards {y z : X} (sub : Substance f g)
    (chain : Path (IdeaOrder f i) y z) (last : i.object z = g) :
    i.object y = g := by
  induction chain with
  | edge edge =>
    unfold IdeaOrder at edge
    rw [last] at edge
    exact sub.2 _ edge
  | step edge _ ih =>
    unfold IdeaOrder at edge
    rw [ih last] at edge
    exact sub.2 _ edge

/-- Distinguish the content of the mind's ideas from constituting
this human mind and from being an object of its bodily perception.
The direction of the II.9 contribution is decisive. -/
theorem notAnObject (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (sub : Substance f g) :
    ¬ o.act (i.idea g) ∧ ¬ o.sees (i.idea g) := by
  obtain ⟨only,eq,_,_,mode,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered
    ev.realized body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  constructor
  · intro act
    exact mode ((o.focus _ act).trans eq ▸ sub)
  · rintro ⟨⟨u,mem,_,_,chain⟩,_⟩
    rw [i.faithful] at chain
    have same := backwards sub chain (i.faithful _)
    rw [i.faithful,(only _).mp mem] at same
    exact mode (same.symm ▸ sub)

/-- The scholium on arithmetic. When the intended answer is reached
by a higher route and survives examination, a different answer
attributed to the speaker is excluded. The discrepancy concerns
what was expressed or understood, without locating which party
made the substitution. -/
theorem misread {b : EvidenceBook i S K} {can : (K → Prop) → Prop}
    {domains : U → S → Prop} {stock : K → Prop} {s : S} {kind : Kind}
    {target : S → D} {intended : D} (h : Ground f) (fit : FullAccount.Fit b can s)
    (route : LocalKinds.Origin b stock domains s kind target)
    (use : can stock) (high : kind ≠ .imagination)
    (accepted : ¬ b.excluded can (fun t => target t = intended) s)
    (attributed : D) :
    intended = target s ∧
    (b.excluded can (fun t => target t = attributed) s ↔ attributed ≠ intended) := by
  have right := route.unrefuted h fit use high accepted
  refine ⟨right,fun denied eq => accepted (eq ▸ denied),fun diff => ?_⟩
  exact Classical.byContradiction fun no =>
    diff ((route.unrefuted h fit use high no).trans right.symm)

/-- A name can be used unambiguously for the particular question
exactly when there is a uniform reading of it. Two presentations
which collapse under the same name obstruct every such reading. -/
theorem naming {N : Type} (name : S → N) (meaning : S → D) (sample : S) :
    (∃ read : N → D, ∀ s, read (name s) = meaning s) ↔
    PartII.Determines name meaning := by
  classical
  refine ⟨fun ⟨read,correct⟩ s t eq =>
    (correct s).symm.trans ((congrArg read eq).trans (correct t)),fun well => ?_⟩
  refine ⟨fun word => if yes : ∃ s, name s = word then meaning (Classical.choose yes)
    else meaning sample,fun s => ?_⟩
  have yes : ∃ t, name t = name s := ⟨s,rfl⟩
  simp only [dite_eq_left yes]
  exact well _ _ (Classical.choose_spec yes)

/-- II.40S1 applied to II.47S. Where the answers to n+1 distinct
questions are all different, attaching names to only n images
forces a misattribution somewhere, whatever the reader's dictionary.
The conclusion does not ascribe any false answer to the speaker. -/
theorem homonyms {b : EvidenceBook i S K} {can : (K → Prop) → Prop}
    {domains : U → S → Prop} {stock : K → Prop} {kind : Kind} {target : S → D}
    (h : Ground f) (use : can stock) (high : kind ≠ .imagination)
    (cases : Fin (n+1) → S) (fit : ∀ j, FullAccount.Fit b can (cases j))
    (route : ∀ j, LocalKinds.Origin b stock domains (cases j) kind target)
    (different : Function.Injective (target ∘ cases))
    (image : Fin (n+1) → Fin n) (name : Fin n → V) (read : V → D) :
    ∃ j, b.excluded can (fun t => target t = read (name (image j))) (cases j) := by
  obtain ⟨j,k,ne,_,equal⟩ := overload image name
  apply Classical.byContradiction
  intro none
  have right (l) := (route l).unrefuted h (fit l) use high
    (a := read (name (image l))) (fun no => none ⟨l,no⟩)
  exact ne (different ((right j).symm.trans ((congrArg read equal).trans (right k))))

/-- The positive part of II.47's chain. A current joint event
suffices for the existence claims. Its reflection needs a path
of causes among thoughts and local persistence of the higher idea.
No negative claim about what could be known unaided is needed. -/
theorem presence (d : Trials o Nat) (a : Display o) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (reg : d.Registered r body)
    (hit : BodilyDispositions.contact d.event r d.date n body x e)
    (path : Path f.cause (i.idea body) (i.idea e))
    (dates : ReflectiveOrder.CompleteAt (d.during n) e)
    (own : IdeaEvents.agrees i body) :
    (d.during n).sees (i.idea e) ∧ aware a (d.date n) (i.idea (i.idea e)) ∧
    SelfAccess.knowsSelf i body (a.atLevel 1) (d.date n) ∧
    BodilyKnowledge.knowsBody d body n ∧ BodilyKnowledge.through d body n ∧
    ExternalPresence.knows d n x ∧ ExternalPresence.Origin d r body n x e := by
  have member : o.object body := (p21 o h p ev).1 ▸ o.includes
  have known := BodilyKnowledge.byEvent d reg member hit.1
  obtain ⟨seen,higher⟩ := p22 d a h p ev reg hit.1 path dates
  exact ⟨seen,higher,(SelfAccess.transfer i body _ _ _ own (a.same 1 _)).mpr known,
    known,BodilyKnowledge.ownImage d h reg hit,ExternalPresence.byContact d reg member hit,
    ExternalPresence.origin d h reg hit⟩

/-- Collect only the basic content of ideas actually perceived by
the observer. Neither an arbitrary stock of ideas nor direct sight
of a divine object figures in this definition. -/
def understood (o : Observer i V) (z : X) (a : A) :=
  ∃ y, o.sees y ∧ profile i y z a

/-- On the implicit reading of possession the extra cost is exactly
one perceived idea. Empty perception fails even for a fixed point.
The witness used in the human case below is the felt affection. -/
theorem possessionIff (r : ModeIdentity.Reading f) {g : X} (rt : Root f g)
    (basic : ∀ y z a, sourceProfile r y z a ↔ z = g ∧ f.has g a)
    (sees : X → Prop) (y : X) :
    (recover (A := A) (sourceGraph r y) =
      fun z a => ∃ u, sees u ∧ sourceProfile r u z a) ↔ ∃ u, sees u := by
  have shared := sharedSource r rt basic y
  constructor
  · intro eq
    have source := (basic y g r.thought).mpr ⟨rfl,rt.1.1.2.1 _⟩
    rw [← shared y,eq] at source
    obtain ⟨u,yes,_⟩ := source
    exact ⟨u,yes⟩
  · rintro ⟨u,yes⟩
    funext z a
    apply propext
    refine ⟨fun hit => ⟨u,yes,?_⟩,?_⟩
    · rwa [← shared u]
    rintro ⟨v,_,hit⟩
    rwa [shared v]

end UniversalKnowledge

open UniversalKnowledge

/-- II.47 and its scholium. The same basic content is recovered
by every such human mind. The actual first idea and at least one
felt affection carry it. Equality here is equality of explanatory
content, without an assertion about one's use of the name 'God'. -/
theorem p47 (h : Ground f) (p : Production f) (i : Ideas f) :
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧
      (∀ a, EternalAspect f g a) ∧
      ∀ {V K : Type} {o : Observer i V} {r : CausalAccount f} {body : X}
        (ev : BodyEvidence o p r body K),
      First o.toActivity (i.idea body) ∧
      (∃ e, ev.event body e ∧ o.sees (i.idea e) ∧
        profile i (i.idea e) = understood o) ∧
      (∀ z a, understood o z a ↔ z = g ∧ f.has g a) ∧
      (∀ y, o.sees y → recover (graph i y) = understood o) ∧
      profile i (i.idea body) = understood o ∧
      ¬ o.act (i.idea g) ∧ ¬ o.sees (i.idea g) := by
  obtain ⟨g,rooted,need,inf,eternal,basic,decode,_,_⟩ := p46 h p i
  refine ⟨g,rooted,need,inf,eternal,?_⟩
  intro V K o r body ev
  obtain ⟨e,event,seen⟩ := ev.felt
  obtain ⟨eq,first,_⟩ := p21 o h p ev
  have read (y) : recover (graph i y) = understood o :=
    (possessionIff (ModeIdentity.named i) rooted basic o.sees y).mpr ⟨_,seen⟩
  have all (y) : profile i y = understood o := (decode y).symm.trans (read y)
  refine ⟨eq ▸ first,⟨_,event,seen,all _⟩,?_,fun y _ => read y,all _,
    notAnObject h p ev rooted.1.1.1⟩
  intro z a
  rw [← all (i.idea e)]
  exact basic _ _ _

namespace UniversalKnowledge

/-- Across observers and interpretations, read the same two levels
of conceptual prerequisites from *any* idea each actually perceives.
The same decoder works even if the identity of the ground varies.
This models access to that structure, not to a bare verbal label. -/
theorem acrossMinds {frames : S → Frame X A W} (h : ∀ s, Ground (frames s))
    (p : ∀ s, Production (frames s)) (ideas : ∀ s, Ideas (frames s))
    (mind : ∀ s, Observer (ideas s) V) {account : ∀ s, CausalAccount (frames s)}
    {body : S → X} (ev : ∀ s, BodyEvidence (mind s) (p s) (account s) (body s) K)
    (y : S → X) (seen : ∀ s, (mind s).sees (y s)) :
    ∃ j : Judgment S (X → X → Prop) (X → A → Prop),
      j.signal = (fun s => graph (ideas s) (y s)) ∧
      j.reality = (fun s => understood (mind s)) ∧ j.interpret = recover ∧
      Adequate j ∧ ∀ s, Accurate j s := by
  obtain ⟨j,sig,real,decode,adequate,correct⟩ := across h p ideas y
  refine ⟨j,sig,?_,decode,adequate,correct⟩
  rw [real]
  funext s
  obtain ⟨_,_,_,_,_,all⟩ := p47 (h s) (p s) (ideas s)
  exact (recovered (h s) (p s) (ideas s) _).symm.trans
    ((all (ev s)).2.2.2.1 _ (seen s))

/-- The fuller route of the demonstration. One encounter gives
actual perception of self, body and external body. The common
feature of II.46 is read through that encounter as in II.38.
By II.40 any fixed consequence of this content has a derivation
from a common notion at the same observer and occasion. -/
theorem throughEncounter (d : Trials o Nat) (a : Display o) (h : Ground f) (p : Production f)
    (ev : BodyEvidence o p r body K) (reg : d.Registered r body)
    (hit : BodilyDispositions.contact d.event r d.date n body x e)
    (now : d.date n = o.now) (extended : i.aspect x = i.extension)
    (path : Path f.cause (i.idea body) (i.idea e))
    (dates : ReflectiveOrder.CompleteAt (d.during n) e)
    (own : IdeaEvents.agrees i body) :
    Form.witness d a body n ∧ SelfAccess.knowsSelf i body (a.atLevel 1) (d.date n) ∧
    BodilyKnowledge.knowsBody d body n ∧ BodilyKnowledge.through d body n ∧
    ExternalPresence.knows d n x ∧ ExternalPresence.Origin d r body n x e ∧
    CommonFeatures.Perceived d r body n x e (feature i) ∧
    ∀ {D : Type} (inferFrom : (X → A → Prop) → D),
      Reason o (fun _ => inferFrom (understood o)) := by
  obtain ⟨seen,higher,self,here,through,other,source⟩ :=
    presence d a h p ev reg hit path dates own
  have view := CommonFeatures.universal d h p ev reg hit extended (common h p i Eq)
    (response h p i Eq body x e r) (fun {_ _} eq => eq)
  have basic : Reason o (fun v => feature i v body) := .internal d now view
  have link : IdeaOrder f i (i.idea body) (i.idea e) := by
    unfold IdeaOrder
    rw [i.faithful,i.faithful]
    exact h.cognition _ _ (BodilyDispositions.physical d.event r d.date n _ _ _ hit _ (.inl rfl))
  refine ⟨⟨_,hit.1,seen,link,higher⟩,self,here,through,other,source,view,?_⟩
  intro D inferFrom
  obtain ⟨_,_,_,_,_,every⟩ := p47 h p i
  rw [← (every ev).2.2.2.2.1]
  exact .infer (fun _ : Unit => fun v => feature i v body)
    (fun values => inferFrom (values ())) (fun _ => basic)

/-- II.47S. The divine content considered alone is invariant.
Consequences depending on which singular thing is given require
more than this reading of the shared profile. -/
theorem fromProfileIff (h : Ground f) (p : Production f) (i : Ideas f)
    (presentation : S → X) (target : S → D) :
    PartII.Determines (fun s => profile i (presentation s)) target ↔
    ∀ s t, target s = target t :=
  ⟨fun fix s t => fix s t (uniform h p i _ _),fun all s t _ => all s t⟩

end UniversalKnowledge
end Ethica.Proofs.II
