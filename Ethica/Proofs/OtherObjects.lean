import Ethica.Proofs.Ideas

namespace Ethica.Proofs.II.OtherObjects

open I

variable {X A W K : Type} {f : Frame X A W}
  (i : Ideas f) (object : X → Prop) (event : X → X → Prop) (sees : X → Prop)

/-- The plural version of the conclusion of II.12. The objects of
the mind are a predicate. No uniqueness of the referent is built in. -/
def Perceives :=
  ∀ x, object x → ∀ e, event x e → sees (i.idea e)

def Allowed (e : X) := i.aspect e = i.extension ∨ i.aspect e = i.thought

/-- II.A5 restricts perceived singular things to bodies and modes
of thinking. Apply it to the thing perceived, not to its idea,
whose aspect is already thought. -/
def A5 :=
  ∀ e, ¬ Substance f e → sees (i.idea e) → Allowed i e

/-- I.36 (observations) gives causal outputs. Their counting as singular happenings
in the object for purposes of II.12 is a further premise. -/
def Realized (q : Probe X K) :=
  ∀ x e, object x → DifferentOutput q x e → event x e ∧ ¬ Substance f e

variable (body : X) (h : Ground f) (p : Production f)
  {domain : X → Prop} {q : Probe X K}
  (locality : LocalProbe f q) (readable : ReadsPower p domain q)
  (covered : ∀ x, object x → domain x)
  (realized : Realized (f := f) object event q)
  (perceived : Perceives i object event sees) (a5 : A5 i sees)

include realized perceived a5 in
theorem allowedOutput {x e : X} (member : object x) (diff : DifferentOutput q x e) :
    Allowed i e := by
  obtain ⟨occurs,singular⟩ := realized x e member diff
  exact a5 e singular (perceived x member e occurs)

include h locality readable covered realized perceived a5 in
/-- The positive conclusion licensed by the cited propositions.
It accommodates two contributors to the very same perceived event. -/
theorem perceivedEffect :
    ∀ x, object x → ∃ e, DifferentOutput q x e ∧ f.cause x e ∧ f.needs e x ∧
      event x e ∧ sees (i.idea e) ∧ Allowed i e := by
  intro x member
  obtain ⟨e,diff,cause,need⟩ := I.probeEffect h p locality readable x (covered x member)
  obtain ⟨occurs,singular⟩ := realized x e member diff
  have seen := perceived x member e occurs
  exact ⟨e,diff,cause,need,occurs,seen,a5 e singular seen⟩

include h locality readable covered realized perceived a5 in
/-- A single source per admissible effect suffices. This trace
condition goes beyond the two categories listed in II.A5. -/
theorem only (traced : ∀ x e, DifferentOutput q x e → Allowed i e → x = body) :
    ∀ x, object x → x = body := by
  intro x member
  obtain ⟨e,diff,_,_,_,_,allowed⟩ :=
    perceivedEffect i object event sees h p locality readable covered realized perceived a5 x member
  exact traced x e diff allowed

/-- A criterion in terms of whole profiles, allowing sharing of
individual outputs. The probe records positive responses to a union
of contributions as the union of the individual responses. -/
def Additive (q : Probe X K) :=
  ∀ u e k, q u e k ↔ ∃ x, u x ∧ q (· = x) e k

theorem detected {q : Probe X K} (add : Additive q) {x e : X} {k : K}
    (on : q (· = x) e k) : DifferentOutput q x e :=
  ⟨k,fun same => by
    obtain ⟨_,impossible,_⟩ := (add _ _ _).mp (same.mp on)
    exact impossible⟩

include h readable in
/-- If adding x changes no response from the body alone, x cannot
express an attribute absent from the body's profile. -/
theorem absorbed (x : X) (live : domain x) (actual : domain body)
    (add : Additive q)
    (subset : ∀ e k, q (· = x) e k → q (· = body) e k) :
    ∀ a, p.express x a → p.express body a := by
  have eq (e k) : q (fun z => z = x ∨ z = body) e k ↔ q (· = body) e k := by
    rw [add _ e k]
    constructor
    · rintro ⟨z,rfl | rfl,on⟩
      · exact subset e k on
      · exact on
    · exact fun on => ⟨body,Or.inr rfl,on⟩
  intro a expr
  obtain ⟨g,root,_,attrs,_⟩ := p34 h p
  have power : PowersOf p g a := by rw [attrs]; exact root.1.1.2.1 a
  have same := readable g root (fun z => z = x ∨ z = body) (· = body)
    (fun z hz => hz.elim (fun e => e.symm ▸ live) (fun e => e.symm ▸ actual))
    (fun _ e => e.symm ▸ actual) eq a power
  obtain ⟨z,rfl,hit⟩ := same.mp ⟨x,Or.inl rfl,expr⟩
  exact hit

include h locality readable covered realized perceived a5 in
/-- Alternative repair. For eligible contributors the body covers
the signal channels in the two admissible kinds. It may share
individual effects with other sources. Only contributors sharing a
detected output need be distinguishable by their expressed powers. -/
theorem byProfile (actual : domain body) (add : Additive q)
    (channels : ∀ x, domain x → ∀ e k, Allowed i e →
      q (· = x) e k → q (· = body) e k)
    (identify : ∀ x, domain x →
      (∃ e, DifferentOutput q x e ∧ DifferentOutput q body e) →
      (∀ a, p.express x a → p.express body a) → x = body) :
    ∀ x, object x → x = body := by
  intro x member
  have live := covered x member
  have subset : ∀ e k, q (· = x) e k → q (· = body) e k :=
    fun e k on => channels x live e k
      (allowedOutput i object event sees realized perceived a5 member (detected add on)) on
  obtain ⟨e,diff,_,_,_,_,_⟩ :=
    perceivedEffect i object event sees h p locality readable covered realized perceived a5 x member
  refine identify x live ⟨e,diff,?_⟩ (absorbed body h p readable x live actual add subset)
  obtain ⟨k,ne⟩ := diff
  apply detected add (k := k)
  apply subset
  exact Classical.byContradiction fun no => ne ⟨fun on => (no on).elim,
    fun off => by
      obtain ⟨_,impossible,_⟩ := (add _ _ _).mp off
      exact impossible.elim⟩

end Ethica.Proofs.II.OtherObjects
