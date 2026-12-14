import Ethica.Proofs.CommonFeatures
import Ethica.Proofs.ModeIdentity

namespace Ethica.Proofs.II

open I CommonFeatures Profiles ExternalPresence BodilyDispositions

variable {X A W V K F T : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {body x e : X} {n : Nat}
  {part : X → X → Prop} {region : W → X → Prop} {feature : W → X → F}
  (d : Trials o Nat)

namespace CommonFeatures

/-- The mark can be read locally. Its behavior on other unattainable
values need not be injective. -/
def uniqueAt (response : Response r body x e part feature T) (w : W) :=
  ∀ v, Joint r body x e v →
    response.mix (feature v body) (feature v body) = response.mark e →
    feature w body = feature v body

/-- A test on the mixing law alone. It need only distinguish
the preimages of this mark among equal pairs of values. -/
def identifies (response : Response r body x e part feature T) :=
  ∀ a b, response.mix a a = response.mark e → response.mix b b = response.mark e → a = b

/-- Exactly the information contained in the mere exercise of this
joint rule when membership is stable. -/
theorem markIff (response : Response r body x e part feature T)
    (common : Common f part region feature)
    (members : ∀ v, Joint r body x e v → region v body ∧ region v x)
    {w : W} (here : Joint r body x e w) :
    uniqueAt response w ↔ Settled (Joint r body x e) (fun v => feature v body) w := by
  constructor
  · intro exactMark v eq
    have joint : Joint r body x e v := Eq.mp eq here
    have copy := joint
    obtain ⟨req,_,b,c,acts⟩ := copy
    have left := r.present v _ _ (acts _ b)
    have right := r.present v _ _ (acts _ c)
    obtain ⟨l,r'⟩ := members v joint
    have same := common.across v _ _ left l right r'
    have first := response.first.elim (congrArg (feature v)) (common.within v body _ left l)
    have second := response.second.elim (congrArg (feature v)) (common.within v x _ right r')
    exact exactMark v joint (by rw [response.law v joint,first,second,same])
  · exact fun known v joint _ => known v (propext (iff_of_true here joint))

/-- If this property is settled at one contributor it is settled
at every bearer whose regional membership and presence are known,
including each of its parts. -/
theorem atMembers (common : Common f part region feature)
    (here : ∀ v, o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v →
      f.holds v body ∧ region v body)
    (known : Settled (o.view (i.idea o.subject)) (fun v => feature v body) (d.date n))
    (y : X) (present : knows d n y)
    (member : ∀ v, o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v → region v y)
    (z : X) (sample : z = y ∨ part y z) :
    Settled (o.view (i.idea o.subject)) (fun v => feature v z) (d.date n) := by
  have eq (v) (same : o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v) :
      feature v z = feature v body := by
    have active := present v same
    have inGroup := member v same
    exact (sample.elim (congrArg (feature v)) (common.within v _ _ active inGroup)).trans
      (common.across v _ _ active inGroup (here v same).1 (here v same).2)
  exact fun v same => (eq _ rfl).trans ((known v same).trans (eq v same).symm)

/-- The inference from the actual mark needs only faithful decoding.
Membership need persist only over the cases compatible with this view.
The event can be identical with its idea. -/
theorem atView (reading : ModeIdentity.Reading f) (view : W → V) (w : W)
    (active : ∀ v, view w = view v → Joint r body x e v)
    (common : Common f part region feature)
    (members : ∀ v, view w = view v → region v body ∧ region v x)
    (response : Response r body x e part feature T) (key : identifies response) :
    response.mark (reading.object (reading.idea e)) =
      response.mix (feature w body) (feature w body) ∧
    Settled view (fun v => feature v body) w ∧ Settled view (fun v => feature v x) w := by
  have test (v) (same : view w = view v) :
      feature v body = feature v x ∧
      response.mix (feature v body) (feature v body) = response.mark e := by
    have joint := active v same
    obtain ⟨_,_,left,right,acts⟩ := joint
    obtain ⟨b,c⟩ := members v same
    have first := r.present v _ _ (acts _ left)
    have second := r.present v _ _ (acts _ right)
    have eq := common.across _ _ _ first b second c
    have l := response.first.elim (congrArg (feature v)) (common.within v body _ first b)
    have h := response.second.elim (congrArg (feature v)) (common.within v x _ second c)
    exact ⟨eq,by rw [response.law v (active v same),l,h,eq]⟩
  have fixed : Settled view (fun v => feature v body) w :=
    fun v same => key _ _ (test w rfl).2 (test v same).2
  exact ⟨by rw [reading.faithful]; exact (test w rfl).2.symm,fixed,fun v same =>
    (test w rfl).1.symm.trans ((fixed v same).trans (test v same).1)⟩

theorem registeredAt (h : Ground f) (member : o.object body) (eq : o.subject = body)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (common : Common f part region feature)
    (members : ∀ v, o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v →
      region v body ∧ region v x)
    (response : Response r body x e part feature T) (key : identifies response) :
    Perceived d r body n x e feature := by
  have active (v) (same : o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v) :
      Joint r body x e v := by
    obtain ⟨event,_,req,law,b,c,acts⟩ := hit
    exact ⟨req,law,b,c,fun z input => (reg.laws n).stable body e member event z (acts z input) v same⟩
  obtain ⟨_,own,other⟩ := atView (ModeIdentity.named i) _ _ active common members response key
  exact ⟨eq,origin d h reg hit,(p16 h.cognition (physical d.event r d.date n) hit).1,
    (onDiagonal (i := i) response common _ (active _ rfl) (members _ rfl)).1,own,other⟩

/-- One revealing encounter suffices even when other mediators
erase this feature. The sampled bearer can be a different body. -/
theorem oneMediator (h : Ground f) (eq : o.subject = body) (ext : i.aspect body = i.extension)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (extended : i.aspect x = i.extension)
    (common : Common f part (fun _ y => i.aspect y = i.extension) feature)
    (response : Response r body x e part feature T) (key : identifies response) :
    Perceived d r body n x e feature ∧
    ∀ y, knows d n y → i.aspect y = i.extension → ∀ z, z = y ∨ part y z →
      Settled (o.view (i.idea o.subject)) (fun v => feature v z) (d.date n) := by
  have member : o.object body := eq ▸ o.includes
  have result := registeredAt d h member eq reg hit common (fun _ _ => ⟨ext,extended⟩) response key
  refine ⟨result,fun y present atExt => atMembers d common ?_ result.internal y present (fun _ _ => atExt)⟩
  intro v same
  obtain ⟨event,_,_,_,left,_,acts⟩ := hit
  exact ⟨r.present _ _ _ ((reg.laws n).stable body e member event body (acts body left) v same),ext⟩

end CommonFeatures

/-- II.38. Start with the perception of an external body as present.
II.26 locates a mediating affection under its removal test. If every
possible mediator carries a distinguishing mark, this establishes
the feature at the observer, in reflection and at each known body. -/
theorem p38 (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (ne : body ≠ x) (test : Test d r body n x)
    (known : knows d n x) (extended : i.aspect x = i.extension)
    (common : Common f part (fun _ y => i.aspect y = i.extension) feature)
    (marks : ∀ e, contact d.event r d.date n body x e →
      ∃ response : Response r body x e part feature T, diagonal response.mix) :
    (∃ e, Perceived d r body n x e feature) ∧
    (∀ (a : Form.Display o) depth,
      Settled (a.atLevel depth) (fun v => feature v body) (d.date n)) ∧
    ∀ y, knows d n y → i.aspect y = i.extension → ∀ z, z = y ∨ part y z →
      Settled (o.view (i.idea o.subject)) (fun v => feature v z) (d.date n) := by
  obtain ⟨eq,_,iff⟩ := p26 d h p ev reg ne test
  obtain ⟨e,hit⟩ := iff.mp known
  obtain ⟨response,sep⟩ := marks e hit
  obtain ⟨view,all⟩ := oneMediator d h eq ev.extended reg hit extended common response
    (fun _ _ left right => sep (left.trans right.symm))
  exact ⟨⟨_,view⟩,fun a depth => view.internal.refine (fun v same =>
    (a.same depth _ v).mp same),all⟩

/-- II.39. Only one regional occasion is needed. Allow a physical
response with collisions elsewhere, provided this mark singles out
the shared value at this encounter. -/
theorem CommonFeatures.localKnowledge (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (common : Common f part region feature)
    (members : ∀ v, Joint r body x e v → region v body ∧ region v x)
    (response : Response r body x e part feature T) (key : uniqueAt response (d.date n)) :
    Perceived d r body n x e feature ∧
    ∀ y, knows d n y →
      (∀ v, o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v → region v y) →
      ∀ z, z = y ∨ part y z → Settled (o.view (i.idea o.subject)) (fun v => feature v z) (d.date n) := by
  obtain ⟨only,eq,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have member := (only _).mpr rfl
  have copy := hit
  obtain ⟨event,_,req,law,b,c,acts⟩ := copy
  have together (v) (same : o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v) :
      Joint r body x e v :=
    ⟨req,law,b,c,fun z input => (reg.laws n).stable body e member event z (acts z input) v same⟩
  have own : Settled (o.view (i.idea o.subject)) (fun v => feature v body) (d.date n) :=
    ((markIff response common members (together _ rfl)).mp key).refine
      (fun v same => propext (iff_of_true (together _ rfl) (together v same)))
  have here := (onDiagonal (i := i) response common _ (together _ rfl) (members _ (together _ rfl))).1
  have all := atMembers d common (body := body) (fun v same =>
    ⟨r.present _ _ _ ((reg.laws n).stable body e member event body (acts body b) v same),
      (members _ (together v same)).1⟩) own
  exact ⟨⟨eq,origin d h reg hit,(p16 h.cognition (physical d.event r d.date n) hit).1,here,own,
    all x (byContact d reg member hit) (fun v same => (members _ (together v same)).2) x (.inl rfl)⟩,all⟩

/-- II.39 with a physical criterion independent of the observer
and of which alternative histories are possible. -/
theorem p39 (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (reg : d.Registered r body) (hit : contact d.event r d.date n body x e)
    (common : Common f part region feature)
    (members : ∀ v, Joint r body x e v → region v body ∧ region v x)
    (response : Response r body x e part feature T) (key : identifies response) :
    Perceived d r body n x e feature ∧
    ∀ y, knows d n y →
      (∀ v, o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v → region v y) →
      ∀ z, z = y ∨ part y z → Settled (o.view (i.idea o.subject)) (fun v => feature v z) (d.date n) := by
  obtain ⟨only,eq,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have member := (only _).mpr rfl
  have stable (v) (same : o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v) :
      f.holds v body ∧ region v body ∧ region v x := by
    obtain ⟨event,_,req,law,b,c,acts⟩ := hit
    have supply (z) (use : req z) := (reg.laws n).stable body e member event z (acts z use) v same
    exact ⟨r.present _ _ _ (supply _ b),members _ ⟨req,law,b,c,supply⟩⟩
  have view := registeredAt d h member eq reg hit common (fun v same => (stable v same).2) response key
  exact ⟨view,atMembers d common (fun v same => ⟨(stable v same).1,(stable v same).2.1⟩) view.internal⟩

end Ethica.Proofs.II
