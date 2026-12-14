import Ethica.Proofs.MissingPremiseTests
import Ethica.Proofs.PresenceProfileTests

namespace Ethica.Proofs.II.MotionSource

open I Profiles IdeaEvents

variable {W X A C M D S : Type} {f : Frame X A W} {r : CausalAccount f}
  {x y : X} {a : Panel r x y C M} {w : W} {c k : C} {env : W → D}

/-- A physical state at each potential contributor. When the fixed
rule for x is exercised, its inputs determine the motion in each
setting. The rule need not mention the proposed source in advance. -/
structure Drive (a : Panel r x y C M) (S : Type) where
  req : X → Prop
  rule : r.rule x req
  state : W → X → S
  response : C → (X → S) → M
  uses : ∀ j u v, (∀ z, req z → u z = v z) → response j u = response j v
  law : ∀ v, (∀ z, req z → r.exerts v z x) →
    ∀ j, a.motion v j = response j (state v)

variable (d : Drive a S)

def Drive.running (w : W) := ∀ z, d.req z → r.exerts w z x

/-- Vary just the source's physical state. Keep the other inputs,
the rule's exercise and the setting of the encounter fixed. No
claim about the resulting motion or signal enters this test. -/
def adjustable (env : W → D) (w : W) :=
  ∀ s, ∃ v, d.running v ∧ f.holds v y ∧ env w = env v ∧ d.state v a.source = s ∧
    ∀ z, d.req z → z ≠ a.source → d.state w z = d.state v z

/-- The transfer law at k may include a change of scale or direction.
It must admit more than one motion and reach each motion. The other
settings ignore changes confined to this contributor. -/
structure Transmission (k : C) where
  transfer : S → M
  onto : Function.Surjective transfer
  distinct : ∃ s t, transfer s ≠ transfer t
  driven : ∀ u, d.response k u = transfer (u a.source)
  separate : ∀ j, j ≠ k → ∀ u v, (∀ z, d.req z → z ≠ a.source → u z = v z) →
    d.response j u = d.response j v

variable {d} (mechanism : Transmission d k)

include mechanism in
/-- If the named source were omitted, two assignments that
agree on all required inputs except possibly that source could not
yield different responses. -/
theorem member : d.req a.source := by
  classical
  obtain ⟨s,t,diff⟩ := mechanism.distinct
  let change (z : X) := if z = a.source then t else s
  apply Classical.byContradiction
  intro omitted
  have same := d.uses k (fun _ => s) change (fun z hz =>
    (ite_eq_right (show z ≠ a.source from fun eq => omitted (eq ▸ hz))).symm)
  rw [mechanism.driven,mechanism.driven] at same
  exact diff (by simpa [change] using same)

include mechanism in
/-- Realize a motion by changing an earlier input. A different
response requires the source's own state to have changed. -/
theorem transmit (running : d.running w) (edit : adjustable d env w) (m : M) :
    ∃ v, d.running v ∧ f.holds v y ∧ env w = env v ∧
      (a.motion w k ≠ m → d.state w a.source ≠ d.state v a.source) ∧
      a.motion v k = m ∧ ∀ j, j ≠ k → a.motion w j = a.motion v j := by
  obtain ⟨s,rfl⟩ := mechanism.onto m
  obtain ⟨v,on,other,fixed,new,same⟩ := edit s
  refine ⟨v,on,other,fixed,?_,?_,?_⟩
  · intro diff eq
    exact diff (by rw [d.law w running,mechanism.driven,eq,new])
  · rw [d.law v on,mechanism.driven,new]
  · intro j ne
    rw [d.law w running,d.law v on]
    exact mechanism.separate j ne _ _ same

include mechanism in
/-- The stronger test implies the variation used by II.25 and II.27.
Both the original and altered exercise of the prior source are
derived. The order and singularity of that source remain separate. -/
theorem variation (running : d.running w) (edit : adjustable d env w) (untested : k ≠ c)
    (singular : ¬ Substance f a.source) (ordered : ¬ Involves f a.source x) :
    Variation a env w c := by
  have used := member mechanism
  refine ⟨⟨d.req,d.rule,used,running⟩,singular,ordered,k,untested,?_,?_⟩
  · obtain ⟨s,t,ne⟩ := mechanism.distinct
    by_cases eq : mechanism.transfer s = a.motion w k
    · exact ⟨_,fun same => ne (eq.trans (show mechanism.transfer t = a.motion w k from same).symm)⟩
    · exact ⟨_,eq⟩
  · intro m
    obtain ⟨v,on,other,same,_,move,rest⟩ := transmit mechanism running edit m
    exact ⟨v,r.sufficient x _ d.rule v on,other,same,⟨d.req,d.rule,used,on⟩,move,rest⟩


end Ethica.Proofs.II.MotionSource

namespace Ethica.Proofs.II.MotionSource.Examples

open I Profiles PartKnowledgeTests ResponseProfileTests MissingPremiseTests OtherObjectTests

/-- At the second setting a reversal of the earlier contributor's
direction is transmitted. The first setting reads the background
input. These are alternative physical refinements of the existing
two-bit models. -/
def drive (x y z : Nat) (left : candidates x) (right : candidates y)
    (src : ResponseProfileTests.rule x z) (nz : 0 ≠ z) :
    Drive (panel x y z left right) Bool where
  req := ResponseProfileTests.rule x
  rule _ := Iff.rfl
  state w u := if u = z then !w.2 else w.1
  response j u := if j then !u z else u 0
  uses := by
    intro j u v same
    have zero : ResponseProfileTests.rule x 0 :=
      ⟨rootCause _,by rcases left with rfl|rfl <;> decide⟩
    rw [same z src,same 0 zero]
  law := by
    intro v _ j
    simp [panel,motion,nz]

variable {x y z : Nat} {left : candidates x} {right : candidates y}
  {src : ResponseProfileTests.rule x z} {nz : 0 ≠ z}

theorem adjustment : adjustable (drive x y z left right src nz) context (d.date 0) := by
  intro s
  refine ⟨(true,!s),fun _ _ => rfl,Or.inr rfl,rfl,by simp [drive,panel],?_⟩
  intro u _ ne
  change u ≠ z at ne
  simp [drive,ne,d]

def reverse : Transmission (drive x y z left right src nz) true where
  transfer := Bool.not
  onto m := ⟨!m,by simp⟩
  distinct := ⟨true,false,by decide⟩
  driven _ := rfl
  separate := by
    rintro (_|_) ne u v fixed
    · exact fixed 0 ⟨rootCause _,by rcases left with rfl|rfl <;> decide⟩ nz
    · exact (ne rfl).elim

theorem driven (x y z : Nat) (left : candidates x) (right : candidates y)
    (src : ResponseProfileTests.rule x z) (nz : 0 ≠ z) (ordered : ¬ Involves frame z x) :
    Variation (panel x y z left right) context (d.date 0) false :=
  variation (reverse (src := src) (nz := nz)) (fun _ _ => rfl) adjustment
    (by decide) (fun sub => nz (onlyRoot sub).symm) ordered

theorem externalChange : Variation external context (d.date 0) false :=
  driven 4 2 9 _ _ ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),by decide⟩ (by decide) priorExternal

theorem ownChange : Variation own context (d.date 0) false :=
  driven 2 4 6 _ _ ⟨assembly.cause false,by decide⟩ (by decide) priorOwn

/-- Feed the two physical derivations directly into II.25–29. -/
theorem integrated :
    Partial external ideas signal (d.date 0) false 3 ∧
    Partial own ideas signal (d.date 0) false 3 ∧
    Confused ideas external IdeaPartTests.parts individual ((observer false).view 32)
      signal (d.date 0) false 3 ∧
    ¬ Settled (reflected 1) (ideasOf ideas own) (d.date 0) := by
  exact ⟨(p25 d ground reg hit external testedExternal externalChange localExternal).2,
    (p27 d ground reg hit own testedOwn ownChange localOwn).2,
    byMissingProfiles d ground production (evidence false) reg hit now assembly.toFormation
      (fun j => (childBuild j).toFormation) replacement limited external testedExternal
      externalChange localExternal (fun _ eq => by simpa [observer,signal] using eq),
    (byRepeatedProfiles d ground production (evidence false) reg hit own testedOwn
      ownChange localOwn (form 1)).2.2.2.2.2⟩

/-- A second physical explanation of exactly the same two motions.
Both 6 and 7 are genuine constituents of 2. The reported setting
now reads 6. The hidden response comes entirely from 7. -/
def alternate : Drive own Bool where
  req := ResponseProfileTests.rule 2
  rule _ := Iff.rfl
  state w z := if z = 7 then !w.2 else w.1
  response j u := if j then !u 7 else u 6
  uses := by
    intro j u v fixed
    rw [fixed 7 ⟨assembly.cause true,by decide⟩,fixed 6 ⟨assembly.cause false,by decide⟩]
  law := by
    intro v _ j
    simp [own,panel,motion]

/-- The original freedom test still passes. Even an exhaustive
test of these two responses cannot tell which physical refinement
generated them. Under this refinement every change in the hidden
motion requires 7 to change, while 6 stays fixed whenever 2 exists. -/
theorem otherContributor :
    Variation own context (d.date 0) false ∧
    (∀ v, frame.holds v 2 → alternate.state v own.source = alternate.state (d.date 0) own.source) ∧
    (∀ w v, own.motion w true ≠ own.motion v true →
      alternate.state w 7 ≠ alternate.state v 7) ∧
    (alternate.running (true,false) ∧ alternate.state (true,false) 7 ≠
      alternate.state (d.date 0) 7 ∧ signal (true,false) = signal (d.date 0)) ∧
    ¬ adjustable alternate context (d.date 0) ∧
    ¬ Nonempty (Transmission alternate true) := by
  have fixed (v : W) (live : frame.holds v 2) :
      alternate.state v own.source = alternate.state (d.date 0) own.source :=
    live.resolve_left (by decide)
  refine ⟨ownChange,fixed,?_,⟨fun _ _ => rfl,by decide,rfl⟩,?_,?_⟩
  · intro u v diff eq
    apply diff
    simpa [alternate,own,panel,motion] using eq
  · intro vary
    obtain ⟨v,on,_,_,changed,_⟩ := vary false
    have present := account.sufficient _ _ alternate.rule v on
    exact Bool.false_ne_true (changed.symm.trans (fixed v present))
  · rintro ⟨law⟩
    have wrong := (law.driven (alternate.state (true,false))).trans
      (law.driven (alternate.state (d.date 0))).symm
    exact Bool.false_ne_true wrong

/-- Keep both constituents and allow the same change at 7. Now
read 6 in both settings, reversing the second reading. -/
def coupled : Panel account 2 4 Bool Bool := { own with
  motion w c := if c then !w.1 else w.1
  possible := by
    intro v here _ c
    have on : v.1 = true := here.resolve_left (by decide)
    let m := if c then !v.1 else v.1
    exact ⟨rule _,fun _ => Iff.rfl,required 2 (Or.inl rfl) c m,
      required 4 (Or.inr rfl) c m,fun _ _ => on⟩ }

def ignores : Drive coupled Bool where
  req := alternate.req
  rule := alternate.rule
  state := alternate.state
  response j u := if j then !u 6 else u 6
  uses j u v fixed := by rw [fixed 6 ⟨assembly.cause false,by decide⟩]
  law _ _ _ := rfl

/-- The same change of circumstance remains available but cannot
vary the hidden motion. The first reading then settles the complete
profile, even though 7 still contributes to the formation of 2. -/
theorem unusedChange :
    ignores.state (true,false) 7 ≠ ignores.state (d.date 0) 7 ∧
    IdeaEvents.input account (true,false) 7 2 ∧
    coupled.motion (true,false) = coupled.motion (d.date 0) ∧
    ¬ Variation coupled context (d.date 0) false ∧
    Settled signal coupled.profile (d.date 0) := by
  have link (v : W) (same : coupled.motion (d.date 0) false = coupled.motion v false)
      (j : Bool) : coupled.motion (d.date 0) j = coupled.motion v j := by
    change (d.date 0).1 = v.1 at same
    simp only [coupled,same]
  exact ⟨by decide,⟨ignores.req,ignores.rule,⟨assembly.cause true,by decide⟩,
    fun _ _ => rfl⟩,rfl,PresenceProfile.obstruction coupled link,
    PresenceProfile.coupled coupled (c := false) (fun _ eq => eq) link⟩

end Ethica.Proofs.II.MotionSource.Examples
