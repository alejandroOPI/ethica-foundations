import Ethica.Proofs.IdeaParts
import Ethica.PartII.Knowledge

namespace Ethica.Proofs.II.Regeneration

open I IdeaEvents PartII

variable {X A W V : Type} {f : Frame X A W}

def supply (i : Ideas f) (outside : X → Prop) (x : X) :=
  outside x ∧ i.aspect x = i.extension ∧ ¬ Substance f x

/-- Postulate IV. At every occasion a sufficient rule for the body's
continued existence must draw on at least two other bodies. The
sources need not be the same for all possible rules. -/
def Postulate (r : CausalAccount f) (i : Ideas f) (body : X) (outside : X → Prop) :=
  ∀ req, r.rule body req → ∃ x y, x ≠ y ∧ supply i outside x ∧ supply i outside y ∧
    req x ∧ req y

/-- The unaided report can remain unchanged when at most one
external contribution is active. No absence of the body is stipulated. -/
def Interrupt (r : CausalAccount f) (body : X) (outside : X → Prop)
    (view : W → V) (w : W) :=
  ∃ v, view w = view v ∧ ∀ x y, outside x → outside y →
    r.exerts v x body → r.exerts v y body → x = y

/-- The inputs belong to one and the same exercised rule. The ideas
are distinct, located in the common bearer, and conceptually prior.
Dated presence of a thought is a separate question. -/
def ManyIdeas (r : CausalAccount f) (i : Ideas f) (w : W) (body : X) (outside : X → Prop) :=
  ∃ g, Root f g ∧ f.inside (i.idea body) g ∧
    ∃ req, r.rule body req ∧ (∀ z, req z → r.exerts w z body) ∧
      ∃ x y, i.idea x ≠ i.idea y ∧
        ∀ z, z = x ∨ z = y → req z ∧ supply i outside z ∧ i.idea z ≠ i.idea body ∧
          f.inside (i.idea z) g ∧ contributes i w z body

variable {r : CausalAccount f} {i : Ideas f} {w : W} {body : X} {outside : X → Prop}

private theorem different {x y : X} (ne : x ≠ y) : i.idea x ≠ i.idea y :=
  fun eq => ne (by simpa only [i.faithful] using congrArg i.object eq)

/-- II.9 corollary applies separately to each actual contributor. -/
theorem contributors (h : Ground f) (post : Postulate r i body outside)
    (live : f.holds w body) : ManyIdeas r i w body outside := by
  obtain ⟨g,rt⟩ := root h
  obtain ⟨req,rule,acts⟩ := r.covers w body live
  obtain ⟨x,y,ne,hx,hy,rx,ry⟩ := post req rule
  refine ⟨g,rt,(rt.2 _).1,req,rule,acts,x,y,different ne,fun z pair => ?_⟩
  have need : req z ∧ supply i outside z := by
    rcases pair with rfl|rfl
    · exact ⟨rx,hx⟩
    · exact ⟨ry,hy⟩
  obtain ⟨apart,_,_,_,_,link⟩ := exercised r i h
    (show input r w z body from ⟨req,rule,need.1,acts⟩)
  exact ⟨need.1,need.2,different apart,(rt.2 _).1,link⟩

/-- No stock displaying at most one of the outside ideas can
account for the body's idea by a complete rule. -/
theorem insufficient (post : Postulate r i body outside) (stock : X → Prop)
    (few : ∀ x y, outside x → outside y → stock (i.idea x) → stock (i.idea y) → x = y) :
    ¬ IdeaParts.explains r i (i.idea body) stock := by
  unfold IdeaParts.explains
  rw [i.faithful]
  rintro ⟨req,rule,showing⟩
  obtain ⟨x,y,ne,hx,hy,rx,ry⟩ := post req rule
  exact ne (few x y hx.1 hy.1 (showing _ rx) (showing _ ry))

theorem notAlone (post : Postulate r i body outside) :
    ¬ IdeaParts.explains r i (i.idea body) (· = i.idea body) := by
  apply insufficient post
  exact fun _ _ _ _ hx hy => by
    simpa only [i.faithful] using congrArg i.object (hx.trans hy.symm)

/-- The extra variation in the inputs, rather than a count of ideas
alone, defeats knowledge of existence from this particular report. -/
theorem negative (h : Ground f) (post : Postulate r i body outside)
    (live : f.holds w body) (view : W → V) (loss : Interrupt r body outside view w) :
    ManyIdeas r i w body outside ∧
      ¬ Knows (fun s t => view s = view t) (fun s => f.holds s body) w := by
  refine ⟨contributors h post live,fun known => ?_⟩
  obtain ⟨v,same,atMostOne⟩ := loss
  obtain ⟨req,rule,active⟩ := r.covers v body (known v same)
  obtain ⟨x,y,ne,hx,hy,rx,ry⟩ := post req rule
  exact ne (atMostOne x y hx.1 hy.1 (active x rx) (active y ry))

/-- A local condition for the converse. Any two outside suppliers
can complete some rule with inputs guaranteed by the current report. -/
def anyPair (r : CausalAccount f) (body : X) (outside : X → Prop) (view : W → V) (w : W) :=
  ∀ x y, outside x → outside y → x ≠ y → ∃ req, r.rule body req ∧
    ∀ z, req z → z = x ∨ z = y ∨ ∀ v, view w = view v → r.exerts v z body

theorem interruptIff (h : Ground f) (post : Postulate r i body outside)
    (live : f.holds w body) (view : W → V) (enough : anyPair r body outside view w) :
    Interrupt r body outside view w ↔
      ¬ Knows (fun s t => view s = view t) (fun s => f.holds s body) w := by
  refine ⟨fun loss => (negative h post live view loss).2,fun unknown => ?_⟩
  apply Classical.byContradiction
  intro no
  apply unknown
  intro v same
  apply Classical.byContradiction
  intro absent
  apply no
  refine ⟨v,same,fun x y ox oy ax ay => ?_⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨req,rule,complete⟩ := enough x y ox oy ne
  apply absent
  apply r.sufficient _ _ rule
  intro z need
  rcases complete z need with rfl|rfl|steady
  · exact ax
  · exact ay
  · exact steady v same

/-- II.11 corollary, specialized to existence. The mind's private
information fixes the internal contributions. Other ideas record
which outside contributions are active, indexed by their referents. -/
def internal (r : CausalAccount f) (body : X) (outside : X → Prop) (view : W → V) :=
  ∀ s t, view s = view t → ∀ x, ¬ outside x → r.exerts s x body → r.exerts t x body

def record (r : CausalAccount f) (i : Ideas f) (body : X) (outside : X → Prop)
    (v : W) (z : X) := outside (i.object z) ∧ r.exerts v (i.object z) body

private theorem transport (i : Ideas f) {view : W → V} (own : internal r body outside view)
    {s t : W} (same : view s = view t)
    (others : ∀ z, z ≠ i.idea body → record r i body outside s z = record r i body outside t z)
    (live : f.holds s body) : f.holds t body := by
  obtain ⟨req,rule,active⟩ := r.covers s body live
  apply r.sufficient _ _ rule
  intro x member
  by_cases ext : outside x
  · have eq := others (i.idea x) (different (r.external _ _ rule _ member))
    simp only [record,i.faithful] at eq
    exact (Eq.mp eq ⟨ext,active _ member⟩).2
  · exact own s t same x ext (active x member)

/-- Joint determination of presence. No particular source or rule
needs to be common to the two states. -/
theorem joint (i : Ideas f) {view : W → V} (own : internal r body outside view)
    (s t : W) (same : view s = view t)
    (others : ∀ z, z ≠ i.idea body → record r i body outside s z = record r i body outside t z) :
    f.holds s body = f.holds t body :=
  propext ⟨transport i own same others,
    transport i own same.symm (fun z ne => (others z ne).symm)⟩

/-- When private knowledge fails, find a specific lost contribution
to the actual rule. The differing idea lies along an explanatory path
to the body's idea. This identifies a witness even if no particular
input is indispensable across all alternative rules. -/
theorem partialIff (h : Ground f) (i : Ideas f) {view : W → V}
    (own : internal r body outside view) (live : f.holds w body) :
    (¬ Knows (fun s t => view s = view t) (fun s => f.holds s body) w) ↔
      ∃ v x, view w = view v ∧ ¬ f.holds v body ∧ outside x ∧ input r w x body ∧
        i.idea x ≠ i.idea body ∧ contributes i w x body ∧
        record r i body outside w (i.idea x) ≠ record r i body outside v (i.idea x) := by
  refine ⟨fun unclear => ?_,fun ⟨v,_,same,no,_⟩ known => no (known v same)⟩
  apply Classical.byContradiction
  intro none
  apply unclear
  intro v same
  obtain ⟨req,rule,active⟩ := r.covers w body live
  apply Classical.byContradiction
  intro absent
  apply absent
  apply r.sufficient _ _ rule
  intro x member
  by_cases ext : outside x
  · have hit : input r w x body := ⟨req,rule,member,active⟩
    obtain ⟨ne,_,_,_,_,link⟩ := exercised r i h hit
    apply Classical.byContradiction
    intro lost
    refine none ⟨v,x,same,absent,ext,hit,different ne,link,fun eq => ?_⟩
    simp only [record,i.faithful] at eq
    exact lost (Eq.mp eq ⟨ext,active _ member⟩).2
  · exact own w v same x ext (active _ member)

end Ethica.Proofs.II.Regeneration
