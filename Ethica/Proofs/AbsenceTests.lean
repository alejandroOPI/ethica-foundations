import Ethica.Proofs.Absence

namespace Ethica.Proofs.I.AbsenceTests
open Absence Models

def noneForbidden (_ _ : Nat) := False
def complete (_ : Nat) := True

theorem consistent : ¬ Conflict noneForbidden complete :=
  fun ⟨_,_,_,_,bad⟩ => bad

/-- An uninstantiated description can satisfy the comparison law
and every positive demand without having a reason for its absence. -/
theorem silent :
    Divine ReasonTests.vacant () ∧ Nonempty (Reasons ReasonTests.vacant) ∧
    ExtendsUnity ReasonTests.vacant complete ∧ ¬ Conflict noneForbidden complete ∧
    ∀ blocks, ¬ Explained ReasonTests.vacant noneForbidden blocks complete := by
  refine ⟨ReasonTests.profileOnly _,(reasonCost _).mpr (fun _ _ _ h _ => h.elim),
    fun _ _ _ _ => Iff.rfl,consistent,?_⟩
  intro blocks reason
  obtain ⟨_,_,here,_⟩ := (reason false (fun ⟨_,_,here,_⟩ => here)).resolve_left consistent
  exact here

/-- The separate islands satisfy the comparison principle between
all represented substances. An external object may still be stipulated
to prevent the missing combination. Every such object has contact. -/
theorem rival :
    Models.Laws islands ∧ AttributeUnity islands ∧ NoSharing islands ∧
    Explained islands noneForbidden (fun s _ => s = 0) complete ∧
    Contact islands (fun s _ => s = 0) complete ∧ ¬ Conflict noneForbidden complete ∧
    ¬ ExtendsUnity islands complete ∧ (∀ w, ¬ InstanceAt islands complete w) := by
  obtain ⟨laws',_,unity,fix,_⟩ := withoutPairwise
  have missing (w) : ¬ InstanceAt islands complete w := by
    rintro ⟨s,_,_,full⟩
    exact Nat.zero_ne_one (Eq.trans (Eq.symm ((full 0).mpr trivial)) ((full 1).mpr trivial))
  refine ⟨laws',unity,fun _ _ => p5 islands withoutPairwise.2.1.substances unity fix,
    fun _ _ => Or.inr ⟨0,sub _ _ _,trivial,rfl⟩,
    contactAll islands laws'.2.2.2.2.1 _,consistent,?_,missing⟩
  exact fun extended => Nat.zero_ne_one ((extended 0 (sub _ _ _) ⟨0,rfl,trivial⟩ 1).mpr trivial)

/-- If two attributes are forbidden together, the uninstantiated
profile can have an internal objection even in a nonempty theory. -/
def bans (a b : Nat) := a = 0 ∧ b = 1

def blank := bare (fun (_ : Unit) (a : Nat) => a = 0) (fun _ _ => False)

theorem internal :
    Sound blank bans ∧ Endowed blank ∧
    Explained blank bans (fun _ _ => False) complete ∧
    Conflict bans complete ∧ ∀ w, ¬ InstanceAt blank complete w := by
  have bad : Conflict bans complete := ⟨0,1,trivial,trivial,rfl,rfl⟩
  refine ⟨?_,fun _ _ => ⟨0,rfl⟩,fun _ _ => Or.inl bad,bad,fun _ ⟨_,_,h,_⟩ => h⟩
  rintro _ _ ⟨a,b,_,hb,_,rfl⟩
  exact Nat.one_ne_zero hb

/-- An empty domain tests the consistency premise with the entire
comparison law and endowment still in force. -/
def empty := bare (fun (_ : Empty) _ => True) (fun _ _ => False)

theorem contradiction :
    Sound empty bans ∧ Endowed empty ∧ ExtendsUnity empty complete ∧
    Explained empty bans (fun _ _ => False) complete ∧
    Conflict bans complete ∧ ∀ w, ¬ InstanceAt empty complete w := by
  have bad : Conflict bans complete := ⟨0,1,trivial,trivial,rfl,rfl⟩
  exact ⟨fun x => Empty.elim x,fun x => Empty.elim x,fun x => Empty.elim x,
    fun _ _ => Or.inl bad,bad,fun _ ⟨x,_⟩ => Empty.elim x⟩

/-- A distinct nature can be a blocker if contact is omitted. The
description here is a proper subset of the available attributes. -/
def lone := bare (fun (_ : Unit) (a : Nat) => a = 0) (fun _ _ => True)

theorem noContact :
    Explained lone noneForbidden (fun _ _ => True) (fun a => a = 1) ∧
    ExtendsUnity lone (fun a => a = 1) ∧
    ¬ Contact lone (fun _ _ => True) (fun a => a = 1) ∧
    ∀ w, ¬ InstanceAt lone (fun a => a = 1) w := by
  have disjoint (s) : ¬ ∃ a, lone.has s a ∧ a = 1 := by
    rintro ⟨_,h,rfl⟩
    exact Nat.one_ne_zero h
  exact ⟨fun _ _ => Or.inr ⟨(),sub _ _ _,trivial,trivial⟩,fun s _ h => (disjoint s h).elim,
    fun touch => apart lone _ (sub _ _ ()) (disjoint ()) (touch () (sub _ _ _) trivial),
    fun _ ⟨_,_,_,profile⟩ => Nat.one_ne_zero ((profile 1).mpr rfl)⟩

/-- Two equally complete profiles alternate. The pointwise conclusion
is true, but it supplies no one subject that exists at every state. -/
def alternating := bare (fun (_ : Bool) _ => True) (fun w x => w = x)

theorem swapping :
    Models.Laws alternating ∧ AttributeUnity alternating ∧ ExtendsUnity alternating complete ∧
    Explained alternating noneForbidden (fun _ _ => False) complete ∧
    (∀ w, InstanceAt alternating complete w) ∧ ¬ NoSharing alternating ∧
    ¬ ∃ g, Necessary alternating g := by
  have each (w) : InstanceAt alternating complete w :=
    ⟨w,sub _ _ _,rfl,fun _ => Iff.rfl⟩
  exact ⟨laws _ _ (fun x => ⟨x,rfl⟩) (fun _ => ⟨0,trivial⟩),
    fun _ _ _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,
    fun w no => (no (each w)).elim,each,
    fun one => Bool.false_ne_true (one false true (sub _ _ _) (sub _ _ _) ⟨0,trivial,trivial⟩),
    fun ⟨_,all⟩ => Bool.false_ne_true (Eq.trans (all false) (Eq.symm (all true)))⟩

/-- Suppress precisely the causal inputs of mode 1. All objects still
occur, and the very same attribute expressions are available. -/
def interrupted := { Witness.frame with
  cause := fun y x => Witness.frame.cause y x ∧ x ≠ 1 }

/-- Build Ground by the negative route. The other varying mode 2 still
has an actual distinct producer. Coverage, growth and I.17 survive,
while both the global reason assignment and I.18 fail. -/
theorem interruption :
    Explained interrupted noneForbidden (fun _ _ => False) complete ∧
    ExtendsUnity interrupted complete ∧ Ground interrupted ∧ Possible interrupted ∧
    interrupted.holds true 1 ∧ ¬ interrupted.holds false 1 ∧
    interrupted.holds true 2 ∧ interrupted.cause 0 2 ∧
    Plenitude Witness.production.express (interrupted.has 0) ∧
    (∀ x, interrupted.cause 0 x → Effects Witness.production.express (interrupted.has 0) x) ∧
    (∀ y, interrupted.cause y 0 → y = 0) ∧
    ¬ ModeExplanation interrupted ∧ ¬ Nonempty (Reasons interrupted) ∧
    ¬ Nonempty (Production interrupted) ∧
    ¬ ∃ g, Root interrupted g ∧ ∀ x, interrupted.cause g x ∧ interrupted.inside x g := by
  have old := Witness.ground
  have a4 : A4 interrupted := fun y x cause => old.cognition y x cause.1
  have always (w) : InstanceAt interrupted complete w :=
    ⟨0,Witness.sub,.inl rfl,fun _ => ⟨fun _ => trivial,fun _ => .inl rfl⟩⟩
  have negative : Explained interrupted noneForbidden (fun _ _ => False) complete :=
    fun w no => (no (always w)).elim
  have extended : ExtendsUnity interrupted complete :=
    fun s sub _ _ => ⟨fun _ => trivial,fun _ => .inl (Witness.only sub)⟩
  have h := fromAbsence interrupted true old.classification a4 many old.endowed
    (Discernible.substances (Witness.labelTests rfl)) old.fixed negative consistent extended
  obtain ⟨g,r,_,plenty⟩ := p16Full h Witness.production.express Witness.production.articulate
    (growthOfDistinctive Witness.privateEffects)
  obtain ⟨s,rs,law,free⟩ := p17 h Witness.production.express Witness.production.articulate
  rw [Witness.only r.1.1.1] at plenty
  rw [Witness.only rs.1.1.1] at law free
  have gap : ¬ interrupted.holds false 1 := by simp [interrupted,Witness.frame]
  have no : ¬ ModeExplanation interrupted := by
    intro explain
    obtain ⟨_,edge,_⟩ := explain 1 0 ⟨Witness.sub,by decide,.inr rfl,.inl rfl⟩
      true false (.inr rfl) gap
    exact edge.2 rfl
  have failure : ¬ ∃ g, Root interrupted g ∧ ∀ x, interrupted.cause g x ∧ interrupted.inside x g :=
    fun ⟨_,_,all⟩ => (all 1).1.2 rfl
  exact ⟨negative,extended,h,fun _ => ⟨true,.inr rfl⟩,.inr rfl,gap,.inr rfl,⟨.inl rfl,by decide⟩,
    plenty,law,free,no,fun book => no ((modeCost interrupted h.classification h.reasons).mp book),
    fun ⟨p⟩ => failure (p18 h p),failure⟩

end Ethica.Proofs.I.AbsenceTests
