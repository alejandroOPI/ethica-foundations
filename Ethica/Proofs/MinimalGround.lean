import Ethica.Proofs.GroundAudit
import Ethica.Proofs.ProductionCost

namespace Ethica.Proofs.I.MinimalGround
open GroundAudit

/-- The contexts differ in what may be borrowed from later proofs.
A History already supplies a divine individual, but requires no
agreement between reported and actual presence. -/
inductive Context where
  | initial
  | production
  | history

def Given {X A W : Type} (f : Frame X A W) : Context → Prop
  | .initial => True
  | .production => Nonempty (Production f)
  | .history => Nonempty (Production f) ∧ Nonempty (History f Unit Unit)

def Needed : Context → Field → Prop
  | .initial, _ => True
  | .production, d => d = .existing ∨ d = .reasons ∨ d = .abundant ∨ d = .joint
  | .history, d => d = .existing ∨ d = .reasons

def Enough (c : Context) (retain : Field → Prop) :=
  ∀ (X A W : Type) (f : Frame X A W), Nonempty W → A1 f → A4 f → Given f c →
    (∀ d, retain d → holds f d) → ∃ g, Sole f g ∧ Necessary f g

variable {X A W : Type} {f : Frame X A W}

theorem sufficient {c : Context} (given : Given f c) (w : Nonempty W)
    (a1 : A1 f) (a4 : A4 f) (h : ∀ d, Needed c d → holds f d) :
    ∃ g, Sole f g ∧ Necessary f g := by
  have prod (p : Production f) (real : ExistingThing f) (r : Nonempty (SubstanceReasons f))
      (many : Abundant A) (joint : Pairwise f) : ∃ g, Sole f g ∧ Necessary f g := by
    obtain ⟨g,only,necessary,_⟩ := (ProductionCost.necessityIff a1 a4 many joint p real).mp r
    exact ⟨g,only,necessary⟩
  cases c with
  | initial =>
    obtain ⟨u⟩ := w
    exact (monismCost f u a1 a4).mpr ⟨h .existing trivial,h .reasons trivial,
      h .distinction trivial,h .unity trivial,h .fixed trivial,h .abundant trivial,
      h .joint trivial,h .endowed trivial⟩
  | production =>
    obtain ⟨p⟩ := given
    exact prod p (h .existing (.inl rfl)) (h .reasons (.inr (.inl rfl)))
      (h .abundant (.inr (.inr (.inl rfl)))) (h .joint (.inr (.inr (.inr rfl))))
  | history =>
    obtain ⟨⟨p⟩,⟨t⟩⟩ := given
    obtain ⟨s,all,⟨a,inj,_⟩,_⟩ := t.divine ()
    exact prod p (h .existing (.inl rfl)) (h .reasons (.inr rfl))
      ⟨a,inj⟩ (fun u v => ⟨_,s,all u,all v⟩)

private def recordOf {g} (god : Divine f g) : History f Unit Unit :=
  ⟨(),fun _ => g,fun _ => god,fun _ _ => False,fun _ _ _ => False,
    fun x _ => x,fun _ _ _ => False⟩

private theorem unitLaw (f : Frame Unit Nat Bool) (self : f.cause () ()) :
    Nonempty (Production f) :=
  ⟨⟨fun _ _ => True,fun _ _ _ _ => ⟨0,trivial⟩,fun _ _ _ _ _ _ => self⟩⟩

/-- The same omission witnesses work against *all* candidate
subsets. In the last two contexts even the additional production
and history data have to be supplied on the failing frame. -/
theorem omission (c : Context) (d : Field) (need : Needed c d) :
    ∃ X A W : Type, ∃ f : Frame X A W, Row f d ∧ Given f c := by
  have vacantLaw := unitLaw ReasonTests.vacant rfl
  have changingLaw := unitLaw Models.changing rfl
  cases c with
  | initial =>
    obtain ⟨Y,B,V,t,row,_⟩ := independent d
    exact ⟨Y,B,V,t,row,trivial⟩
  | production =>
    rcases need with rfl|rfl|rfl|rfl
    · exact ⟨_,_,_,_,vacant,vacantLaw⟩
    · exact ⟨_,_,_,_,changingOnly,changingLaw⟩
    · exact ⟨_,_,_,_,finite,⟨⟨fun _ _ => True,fun _ _ _ _ => ⟨(),trivial⟩,
        fun _ _ _ _ _ _ => rfl⟩⟩⟩
    exact ⟨_,_,_,_,separate,⟨⟨Eq,fun x _ _ _ => ⟨x,rfl⟩,
      fun _ _ _ _ same hit => same.trans hit.symm⟩⟩⟩
  | history =>
    rcases need with rfl|rfl
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,divine,_⟩ := ReasonTests.neverPresent
      exact ⟨_,_,_,_,vacant,vacantLaw,⟨recordOf divine⟩⟩
    obtain ⟨_,_,_,_,rt,_⟩ := ReasonTests.emptyState
    exact ⟨_,_,_,_,changingOnly,changingLaw,⟨recordOf rt.1.1⟩⟩

theorem basis (c : Context) (retain : Field → Prop) :
    Enough c retain ↔ ∀ d, Needed c d → retain d := by
  constructor
  · intro all d need
    apply Classical.byContradiction
    intro missing
    obtain ⟨Y,B,V,t,row,extra⟩ := omission c d need
    exact fails t row (all Y B V t row.1 row.2.1 row.2.2.1 extra
      (fun i inSet => (row.2.2.2 i).mpr (fun eq => missing (eq ▸ inSet))))
  intro contains _ _ _ _ inhabited a1 a4 data use
  exact sufficient data inhabited a1 a4 (fun d needed => use d (contains d needed))

end Ethica.Proofs.I.MinimalGround
