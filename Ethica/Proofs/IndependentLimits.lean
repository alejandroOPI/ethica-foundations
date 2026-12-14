import Ethica.Proofs.Principles

namespace Ethica.Proofs.I.IndependentLimits

variable {X A W : Type} (f : Frame X A W)

/-- The universal reading of underIff costs precisely I.5. To recover
uniqueness, test the statement on another bearer itself. Neither
discernibility nor a general supply of attributes is needed here. -/
theorem underEquivalence :
    (∀ s, Substance f s → ∀ a, f.has s a → ∀ y,
      UnderAttribute f y a ↔ Involves f y s) ↔ NoSharing f := by
  constructor
  · rintro all x y sx sy ⟨a,hx,hy⟩
    exact involvesSelf f sy ((all x sx a hx y).mp ⟨y,.self _,sy,hy⟩)
  · intro unique s sub a has y
    constructor
    · rintro ⟨t,path,st,attr⟩
      exact (unique t s st sub ⟨a,attr,has⟩) ▸ path
    · exact fun path => ⟨s,path,sub,has⟩

variable (s : X)

/-- When a proposed limiter can be conceived apart from s, pass
the boundary to each substantial bearer along its conceptual paths
that shares an attribute with s. Such a bearer is necessarily distinct. -/
def transfers := ∀ y t, f.limitedBy s y → ¬ Involves f y s →
  Involves f y t → Substance f t → PartI.Shares f.has t s → f.limitedBy s t

/-- For an unlimited subject this criterion is exact. In the forward
direction there are no eligible independent limiters to transfer. -/
theorem transferIff :
    NoIndependentLimit f s ↔ InfiniteInKind f s ∧ transfers f s := by
  constructor
  · intro free
    refine ⟨independentSuffices f free,?_⟩
    rintro y t edge apart path st ⟨a,ht,hs⟩
    exact False.elim (free ⟨y,a,fun eq => apart (eq ▸ Involves.self _),hs,
      ⟨t,path,st,ht⟩,edge,apart⟩)
  · rintro ⟨inf,transfer⟩ ⟨y,a,_,hs,⟨t,path,st,ht⟩,edge,apart⟩
    exact inf ⟨t,st,fun eq => apart (eq ▸ path),⟨a,ht,hs⟩,
      transfer y t edge apart path st ⟨a,ht,hs⟩⟩

/-- A local way to establish transfer. One need only follow immediate
requirements of things conceivable apart from the subject. -/
theorem alongPath
    (step : ∀ y z, f.limitedBy s y → ¬ Involves f y s → f.needs y z → f.limitedBy s z) :
    transfers f s := by
  intro y t edge apart path
  suffices bound : f.limitedBy s t from fun _ _ => bound
  induction path with
  | self => exact edge
  | via need _ ih =>
    exact ih (step _ _ edge apart need) (fun rest => apart (.via need rest))

/-- Retain the original boundaries and record the ones transferred to
substantial bearers. Nothing about presence or conceptual paths changes. -/
def completion (f : Frame X A W) : Frame X A W :=
  { f with limitedBy := fun x t => f.limitedBy x t ∨
      (Substance f t ∧ PartI.Shares f.has t x ∧
       ∃ y, f.limitedBy x y ∧ ¬ Involves f y x ∧ Involves f y t) }

/-- Reading infinity in the enlarged relation measures exactly the
independent limits in the original relation, without assuming I.5. -/
theorem completionIff : InfiniteInKind (completion f) s ↔ NoIndependentLimit f s := by
  constructor
  · rintro inf ⟨y,a,_,hs,⟨t,path,st,ht⟩,edge,apart⟩
    exact inf ⟨t,st,fun eq => apart (eq ▸ path),⟨a,ht,hs⟩,
      Or.inr ⟨st,⟨a,ht,hs⟩,y,edge,apart,path⟩⟩
  · rintro free ⟨t,st,ne,share,bound⟩
    obtain ⟨inf,transfer⟩ := (transferIff f s).mp free
    apply inf
    refine ⟨t,st,ne,share,?_⟩
    rcases bound with edge | ⟨_,_,y,edge,apart,path⟩
    · exact edge
    · exact transfer y t edge apart path st share

/-- In the twin model, fix the first substance as subject. Change
only which substance bears the mode proposed as its limiter. -/
def twins (other : Bool) : Frame Twins.T Nat Unit :=
  { Twins.frame with limitedBy := fun x y => x = (false,true) ∧ y = (other,false) }

private theorem noSubstantial (other : Bool) (x : Twins.T) :
    InfiniteInKind (twins other) x := by
  rintro ⟨y,sy,_,_,_,rfl⟩
  exact (Ne.symm Bool.false_ne_true) (congrArg Prod.snd sy.1)

/-- Each conceptual step stays on the same side of the pair. -/
private theorem side {x y : Twins.T} (h : Involves (twins true) x y) : x.1 = y.1 := by
  induction h with
  | self => rfl
  | via need _ ih => exact (congrArg Prod.fst need).trans ih

/-- An independent mode of the other twin limits the first. No
substance anywhere in the model has a substantial limiter. Transferring
the boundary makes the rival substance an actual limiter. -/
theorem otherMode :
    let f := twins true
    Substance f (false,true) ∧ Necessary f (false,true) ∧
    ModeOf f (true,false) (true,true) ∧ f.limitedBy (false,true) (true,false) ∧
    UnderAttribute f (true,false) 0 ∧ ¬ Involves f (true,false) (false,true) ∧
    (∀ x, Substance f x → InfiniteInKind f x) ∧
    ¬ NoIndependentLimit f (false,true) ∧ ¬ transfers f (false,true) ∧
    (completion f).limitedBy (false,true) (true,true) ∧
    ¬ InfiniteInKind (completion f) (false,true) := by
  intro f
  have apart : ¬ Involves f (true,false) (false,true) :=
    fun path => (Ne.symm Bool.false_ne_true) (side path)
  have path : Involves f (true,false) (true,true) := .via rfl (.self _)
  have under : UnderAttribute f (true,false) 0 :=
    ⟨_,path,Twins.sub true,Or.inl rfl⟩
  have edge : f.limitedBy (false,true) (true,false) := ⟨rfl,rfl⟩
  have bad : ¬ NoIndependentLimit f (false,true) :=
    fun no => no ⟨_,0,by decide,Or.inl rfl,under,edge,apart⟩
  exact ⟨Twins.sub false,fun _ => trivial,⟨Twins.sub true,by decide,rfl,rfl⟩,
    edge,under,apart,fun x _ => noSubstantial true x,bad,
    fun move => bad ((transferIff f _).mpr ⟨noSubstantial true _,move⟩),
    Or.inr ⟨Twins.sub true,⟨0,Or.inl rfl,Or.inl rfl⟩,_,edge,apart,path⟩,
    fun inf => bad ((completionIff f _).mp inf)⟩

/-- The very same boundary proposal with the first twin's own mode
is dependent. The stronger infinity claim now holds despite the
failure of uniqueness under the shared attribute. -/
theorem ownMode :
    let f := twins false
    ¬ NoSharing f ∧ ModeOf f (false,false) (false,true) ∧
    UnderAttribute f (false,false) 0 ∧ f.limitedBy (false,true) (false,false) ∧
    transfers f (false,true) ∧ NoIndependentLimit f (false,true) := by
  intro f
  have path : Involves f (false,false) (false,true) := .via rfl (.self _)
  have move : transfers f (false,true) := by
    apply alongPath
    rintro y z ⟨_,rfl⟩ apart _
    exact False.elim (apart path)
  refine ⟨?_,⟨Twins.sub false,by decide,rfl,rfl⟩,⟨_,path,Twins.sub false,Or.inl rfl⟩,
    ⟨rfl,rfl⟩,move,(transferIff f _).mpr ⟨noSubstantial false _,move⟩⟩
  intro unique
  exact (by decide : (false,true) ≠ (true,true))
    (unique _ _ (Twins.sub false) (Twins.sub true) ⟨0,Or.inl rfl,Or.inl rfl⟩)

end Ethica.Proofs.I.IndependentLimits
