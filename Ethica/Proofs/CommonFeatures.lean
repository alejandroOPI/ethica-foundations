import Ethica.Proofs.ExternalPresence
import Ethica.Proofs.HumanEssence

namespace Ethica.Proofs.II.CommonFeatures

open I PartII IdeaParts HumanEssence Profiles BodilyDispositions ExternalPresence

variable {X A W J V K F T : Type} {f : Frame X A W} {i : Ideas f}
  {r : CausalAccount f} {body x e a : X} {pieces : J → X} {o : Observer i V} {n : Nat}

/-- II.37. A single bearer conceivable without the proposed individual
suffices. II.D2 would make the common content require that individual. -/
theorem independent (shared : Involves f x a) (apart : ¬ Involves f x body) :
    ¬ Reciprocal f a body := by
  intro form
  apply apart
  have chain {u v z} (first : Involves f u v) (last : Involves f v z) :
      Involves f u z := by
    induction first with
    | self => exact last
    | via edge _ ih => exact .via edge (ih last)
  exact chain shared form.2.2

/-- For the composite body of II.15 even one proper constituent
supplies this witness. No separate existence of a detached part
is needed. The level condition excludes conceptual cycles back up. -/
theorem notEssence (build : Assembly r body pieces) (j : J)
    (shared : Involves f (pieces j) a) : ¬ Reciprocal f a body := by
  apply independent shared
  have le {u v} (p : Involves f u v) : build.level v ≤ build.level u := by
    induction p with
    | self => exact Nat.le_refl _
    | via h _ ih => exact Nat.le_trans ih (build.ordered _ _ h)
  exact fun back => Nat.not_le_of_gt (build.lower j) (le back)

/-- II.38–39. Compare bearers at one world, including their parts.
There is no requirement of constancy between worlds. -/
structure Common (f : Frame X A W) (part : X → X → Prop)
    (region : W → X → Prop) (feature : W → X → F) : Prop where
  across : ∀ w b c, f.holds w b → region w b → f.holds w c → region w c →
    feature w b = feature w c
  within : ∀ w b y, f.holds w b → region w b → part b y → feature w y = feature w b

/-- One physical rule for the event has both participants active. -/
def Joint (r : CausalAccount f) (body x e : X) (w : W) :=
  ∃ req, r.rule e req ∧ req body ∧ req x ∧ ∀ z, req z → r.exerts w z e

/-- A reading of being affected *through* a feature. A physical mark
of the event results from combining two contributions, each sampled
either from the whole or from a part. A constant mark is allowed. -/
structure Response (r : CausalAccount f) (body x e : X)
    (part : X → X → Prop) (feature : W → X → F) (T : Type) where
  left : X
  right : X
  first : left = body ∨ part body left
  second : right = x ∨ part x right
  mix : F → F → T
  mark : X → T
  law : ∀ w, Joint r body x e w → mark e = mix (feature w left) (feature w right)

variable {part : X → X → Prop} {feature : W → X → F} {region : W → X → Prop}

def diagonal (mix : F → F → T) := Function.Injective (fun k => mix k k)

/-- A mark retaining either input suffices even if the other input
cannot be recovered. No test of unequal pairs is required. -/
theorem conservative {mix : F → F → F} (keeps : ∀ a b, mix a b = a ∨ mix a b = b) :
    diagonal mix := by
  have fixed (a) : mix a a = a := (keeps a a).elim id id
  exact fun {a b} eq => (fixed a).symm.trans (eq.trans (fixed b))

/-- At any joint exercise in this region the mark lies on the
diagonal. The faithful referent of the idea supplies this mark. -/
theorem onDiagonal (response : Response r body x e part feature T)
    (common : Common f part region feature) (w : W) (joint : Joint r body x e w)
    (members : region w body ∧ region w x) :
    feature w body = feature w x ∧
    response.mark (i.object (i.idea e)) = response.mix (feature w body) (feature w body) := by
  obtain ⟨req,rule,hb,hx,acts⟩ := joint
  have b := r.present w body e (acts _ hb)
  have c := r.present w x e (acts _ hx)
  have eq := common.across w body x b members.1 c members.2
  have left := response.first.elim (congrArg (feature w)) (common.within w body _ b members.1)
  have right := response.second.elim (congrArg (feature w)) (common.within w x _ c members.2)
  refine ⟨eq,?_⟩
  rw [i.faithful,response.law w ⟨req,rule,hb,hx,acts⟩,left,right,eq]

variable (d : Trials o Nat)

/-- The informational result for each actual affection concerns just
the common feature. Individual response profiles may remain hidden. -/
structure Perceived (r : CausalAccount f) (body : X) (n : Nat) (x e : X)
    (feature : W → X → F) : Prop where
  subject : o.subject = body
  encounter : Origin d r body n x e
  own : IncludesNature f e body
  same : feature (d.date n) body = feature (d.date n) x
  internal : Settled (o.view (i.idea o.subject)) (fun v => feature v body) (d.date n)
  external : Settled (o.view (i.idea o.subject)) (fun v => feature v x) (d.date n)

/-- The local step after identification of the object. The physical
law does not have to be injective on different pairs of values. -/
theorem atObject (h : Ground f) (member : o.object body) (eq : o.subject = body)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (common : Common f part region feature)
    (members : ∀ w, Joint r body x e w → region w body ∧ region w x)
    (response : Response r body x e part feature T) (sep : diagonal response.mix) :
    Perceived d r body n x e feature := by
  have reading (v) (same : o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v) :
      feature v body = feature v x ∧
      response.mark (i.object (i.idea e)) = response.mix (feature v body) (feature v body) := by
    obtain ⟨event,_,req,law,b,c,active⟩ := hit
    have joint : Joint r body x e v := ⟨req,law,b,c,fun z input =>
      (reg.laws n).stable body e member event z (active z input) v same⟩
    exact onDiagonal response common v joint (members _ joint)
  have here := reading _ rfl
  have own : Settled (o.view (i.idea o.subject)) (fun v => feature v body) (d.date n) :=
    fun v same => sep (here.2.symm.trans (reading v same).2)
  exact ⟨eq,origin d h reg hit,(p16 h.cognition (physical d.event r d.date n) hit).1,
    here.1,own,fun v same => here.1.symm.trans ((own v same).trans (reading v same).1)⟩

/-- II.39. Region membership need only persist under joint exercise
of this rule. Registration supplies that exercise at the same view.
How often the parties meet plays no role in this local inference. -/
theorem regional (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (common : Common f part region feature)
    (members : ∀ w, Joint r body x e w → region w body ∧ region w x)
    (response : Response r body x e part feature T) (sep : diagonal response.mix) :
    Perceived d r body n x e feature := by
  obtain ⟨only,eq,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have member := (only _).mpr rfl
  exact atObject d h member eq reg hit common members response sep

/-- II.38. For all extended bodies membership follows from the
identification in II.13 and the bodily nature of the other source. -/
theorem universal (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (extended : i.aspect x = i.extension)
    (common : Common f part (fun _ y => i.aspect y = i.extension) feature)
    (response : Response r body x e part feature T) (sep : diagonal response.mix) :
    Perceived d r body n x e feature :=
  regional d h p ev reg hit common (fun _ _ => ⟨ev.extended,extended⟩) response sep

end Ethica.Proofs.II.CommonFeatures
