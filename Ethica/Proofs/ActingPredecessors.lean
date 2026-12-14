import Ethica.Proofs.Order

namespace Ethica.Proofs.I

open Determination Cancellation

variable {X A W Point Act K V N : Type} {f : Frame X A W}
  {q : Scope f Point} {t : History f (W × Point) Act} {m : Mechanism f Act K V}
  {w : W} {u : Point} {x : X}

namespace Acting

/-- Dated existence is read through exercise. In particular, a merely
retained record does not count as an exercise at a later date. -/
def Dates (q : Scope f Point) (t : History f (W × Point) Act) :=
  ∀ y i j, q.present y i j ↔ ∃ b, t.acts (i,j) y b

def Input (m : Mechanism f Act K V) (y x : X) :=
  ∃ j k, m.uses (y,j) (x,k)

/-- Classification of consultations, with no existence requirement.
If a rule consults nobody this holds vacuously. The substantive cost
is treating an external modal input as sufficient for transmission. -/
def Classified (q : Scope f Point) (m : Mechanism f Act K V) :=
  ∀ y x, y ≠ x → Input m y x →
    (∃ a, q.direct a x) ∨ (¬ Substance f y ∧ q.via y x)

/-- Restrict mediation to consultations, retaining the very same dates. -/
def consulted (q : Scope f Point) (m : Mechanism f Act K V) : Scope f Point :=
  {q with via := fun y x => q.via y x ∧ Input m y x}

theorem restrict (laws : DatedLaws q) (m : Mechanism f Act K V) :
    DatedLaws (consulted q m) :=
  ⟨laws.absolute,fun y x via => laws.transmits y x via.1⟩

/-- Only the part of the calendar where presence changes is needed. -/
def Lost (q : Scope f Point) (w : W) (u : Point) (v : W × Point) (x : X) :=
  q.present x w u ∧ ¬ q.present x v.1 v.2

/-- A missing exercise forces some consulted answer from outside
to change. I.26 supplies its bearer. If it mediates the effect,
transmission excludes it at the date of absence as well. -/
theorem origins {g : X} {makes : X → X → Prop}
    (r : Root f g) (law : Governed t m) (dates : Dates q t)
    (laws : DatedLaws q) (classify : Classified q m)
    (directed : ∀ y b, t.acts (w,u) y b → Directs t m makes (w,u) g y b)
    (ready : ∀ y b, t.acts (w,u) y b → Ready t m (w,u) y)
    (v : W × Point) : OriginOn (consulted q m) (Lost q w u v) := by
  intro y _ lost
  obtain ⟨b,act⟩ := (dates y w u).mp lost.1
  have same := (r.1.2 _ (t.divine (w,u)).1).trans (r.1.2 _ (t.divine v).1).symm
  apply Classical.byContradiction
  intro none
  apply lost.2
  apply (dates y v.1 v.2).mpr
  apply stillActs law act same _ (ready y b act)
  intro k z j edge other
  obtain ⟨cause,_,c,does,_⟩ := ((directed y b act).2.2 k).1 z j edge
  have input : Input m z y := ⟨j,k,edge⟩
  rcases classify z y other input with direct | ⟨mode,via⟩
  · exact (none (.inl direct)).elim
  exact (none (.inr ⟨z,⟨other,mode,⟨via,input⟩,cause⟩,(dates z w u).mpr ⟨c,does⟩,
    fun hit => lost.2 (laws.transmits z y via _ _ hit)⟩)).elim

end Acting

open Acting

/-- I.28. Select a single chain witnessing existence and the exercised
inputs to action. Each selected contributor supplies a tested answer
under I.26. This need not be the only supplier or a minimal cause. -/
theorem p28 (h : Ground f) (p : Production f) (d : EssenceProduction.Account p N)
    (law : Governed t m) (positive : ∀ i y b, t.acts i y b → Supplied t m i y)
    (dates : Dates q t) (laws : DatedLaws q) (classify : Classified q m)
    (ready : ∀ y b, t.acts (w,u) y b → Ready t m (w,u) y)
    (finite : ModeWithGap q x) (here : q.present x w u) :
    ∃ g, Root f g ∧ ∃ s : Nat → X, s 0 = x ∧ RegressLaws q s ∧
      ∀ i, ModeWithGap q (s i) ∧ q.present (s i) w u ∧ Link q (s (i+1)) (s i) ∧
        ¬ Intrinsic f (s i) ∧ (∃ b, t.acts (w,u) (s i) b) ∧
        (∀ b, t.acts (w,u) (s i) b → Directs t m d.makes (w,u) g (s i) b) ∧
        ∃ j k z, m.uses (s (i+1),j) (s i,k) ∧ From t m d.makes (w,u) g (s (i+1)) j z := by
  obtain ⟨g,r,all⟩ := p26 h p d law positive
  have directed := fun y b => (all (w,u) y b).1.mp
  obtain ⟨v,later,missing⟩ : ∃ v l, ¬ q.present x v l := by
    apply Classical.byContradiction
    exact fun no => finite.2 (fun v l => Classical.byContradiction fun miss => no ⟨v,l,miss⟩)
  have origin := origins r law dates laws classify directed ready (v,later)
  obtain ⟨s,start,kept,steps,_⟩ := regressFromOrigin h _ (restrict laws m) origin
    (x := x) finite ⟨here,missing⟩
  have links (i) : Link q (s (i+1)) (s i) := by
    obtain ⟨ne,mode,⟨via,_⟩,cause⟩ := (steps i).2
    exact ⟨ne,mode,via,cause⟩
  refine ⟨g,r,s,start,traceRegress h laws links,fun i => ?_⟩
  have active := (dates _ w u).mp (kept i).1
  refine ⟨(steps i).1,(kept i).1,links i,(p24 h.cognition (links i).2.2.2 (links i).1).1,
    active,directed _,?_⟩
  obtain ⟨j,k,edge⟩ := (steps i).2.2.2.1.2
  obtain ⟨b,act⟩ := active
  obtain ⟨z,yes⟩ := (((directed _ b act).2.2 k).1 _ _ edge).2
  exact ⟨j,k,z,edge,yes⟩

end Ethica.Proofs.I
