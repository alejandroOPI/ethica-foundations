import Ethica.Proofs.Reasons

namespace Ethica.Proofs.I

variable {X A W : Type} {f : Frame X A W}

/-- In a fixed account, adding an empty sufficient rule changes
no exertions and removes no causal explanation. This is possible
exactly for things present in every state. -/
theorem canAddEmpty (r : CausalAccount f) (x : X) :
    (∃ q : CausalAccount f, q.exerts = r.exerts ∧
      (∀ z req, r.rule z req → q.rule z req) ∧ SelfGrounded f q x) ↔ Necessary f x := by
  refine ⟨fun ⟨q,_,_,own⟩ => fromNature f q own,fun always => ?_⟩
  let q : CausalAccount f := {
    r with
    rule := fun z req => r.rule z req ∨ (z = x ∧ req = fun _ => False)
    produces := by
      rintro z req (rule | ⟨_,rfl⟩) y used
      · exact r.produces _ _ rule y used
      · exact used.elim
    external := by
      rintro z req (rule | ⟨_,rfl⟩) y used
      · exact r.external _ _ rule y used
      · exact used.elim
    covers := fun w z here => by
      obtain ⟨req,rule,acts⟩ := r.covers w z here
      exact ⟨req,.inl rule,acts⟩
    sufficient := by
      rintro z req (rule | ⟨rfl,_⟩) w acts
      · exact r.sufficient _ _ rule w acts
      · exact always w }
  exact ⟨q,rfl,fun _ _ rule => .inl rule,.inr ⟨rfl,rfl⟩⟩

/-- If the thing occurs, can some account always explain it
externally? Only the rules and incoming acts at x are replaced.
As in accountIff, the schedule is a logical witness, not a
mechanism predicting the presence of the effect. -/
theorem canOmitEmpty (r : CausalAccount f) (x : X) :
    (∃ q : CausalAccount f, ¬ SelfGrounded f q x) ↔
      ∀ w, f.holds w x → ∃ y, f.cause y x ∧ y ≠ x ∧ f.holds w y := by
  constructor
  · rintro ⟨q,no⟩ w here
    obtain ⟨req,rule,acts⟩ := q.covers w x here
    by_cases some : ∃ y, req y
    · obtain ⟨y,hy⟩ := some
      exact ⟨y,q.produces x req rule y hy,q.external x req rule y hy,
        q.present w y x (acts y hy)⟩
    · have eq : req = (fun _ => False) :=
        funext fun y => propext ⟨fun h => some ⟨y,h⟩,False.elim⟩
      rw [eq] at rule
      exact (no rule).elim
  · intro source
    let q : CausalAccount f := {
      rule := fun z req => (z ≠ x ∧ r.rule z req) ∨
        (z = x ∧ ∃ y, f.cause y x ∧ y ≠ x ∧ req = (fun t => t = y))
      exerts := fun w y z => (z ≠ x ∧ r.exerts w y z) ∨
        (z = x ∧ f.holds w y ∧ f.holds w x)
      produces := by
        rintro z req (⟨_,rule⟩ | ⟨rfl,y,cause,_,rfl⟩) t used
        · exact r.produces _ _ rule t used
        · exact used.symm ▸ cause
      external := by
        rintro z req (⟨_,rule⟩ | ⟨rfl,y,_,ne,rfl⟩) t used
        · exact r.external _ _ rule t used
        · exact used.symm ▸ ne
      present := by
        rintro w y z (⟨_,act⟩ | ⟨_,here,_⟩)
        · exact r.present _ _ _ act
        · exact here
      covers := by
        intro w z here
        by_cases same : z = x
        · subst z
          obtain ⟨y,cause,ne,live⟩ := source w here
          exact ⟨fun t => t = y,.inr ⟨rfl,y,cause,ne,rfl⟩,fun _ eq =>
            .inr ⟨rfl,eq.symm ▸ live,here⟩⟩
        · obtain ⟨req,rule,acts⟩ := r.covers w z here
          exact ⟨req,.inl ⟨same,rule⟩,fun y h => .inl ⟨same,acts y h⟩⟩
      sufficient := by
        rintro z req (⟨ne,rule⟩ | ⟨rfl,y,_,_,rfl⟩) w active
        · exact r.sufficient _ _ rule w fun y h =>
            ((active y h).resolve_right fun a => ne a.1).2
        · exact ((active y rfl).resolve_left fun a => a.1 rfl).2.2 }
    refine ⟨q,?_⟩
    rintro (⟨ne,_⟩ | ⟨_,y,_,_,eq⟩)
    · exact ne rfl
    · exact Eq.mpr (congrFun eq y) rfl

/-- With I.18 the conceptual test of independence agrees with a
test entirely in terms of causal rules. Existence of an account
is proved to avoid a vacuous universal quantifier. -/
theorem allAccounts (h : Ground f) (p : Production f) :
    Nonempty (CausalAccount f) ∧ ∀ x, Intrinsic f x ↔
      ∀ r : CausalAccount f, SelfGrounded f r x := by
  obtain ⟨r⟩ := withProduction f p h
  obtain ⟨g,root,causes⟩ := p18 h p
  obtain ⟨w,_⟩ := h.existing
  refine ⟨⟨r⟩,fun x => ⟨?_,?_⟩⟩
  · intro own q
    exact (q.reasons.explain w x (own.1 w)).resolve_right
      fun ⟨y,cause,ne⟩ => (p24 h.cognition cause ne).1 own
  · intro all
    have same : g = x := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨q,no⟩ := (canOmitEmpty r x).mpr fun v here =>
        ⟨g,(causes x).1,ne,(root.2 x).2.2 v here⟩
      exact no (all q)
    subst x
    exact ⟨fromNature f r (all r),root.1.1.1.2⟩

namespace Witness

/-- Both things are present everywhere. Only the source passes the
test of admitting its concept alone. -/
theorem directProduct24Test :
    A4 constantFrame ∧ Divine constantFrame 0 ∧ FromItself constantFrame 0 ∧
    ModeOf constantFrame 1 0 ∧ constantFrame.cause 0 1 ∧ (0 : Nat) ≠ 1 ∧
    Necessary constantFrame 1 ∧ ¬ FromItself constantFrame 1 := by
  have a4 : A4 constantFrame := constantGround.cognition
  have produced : constantFrame.cause 0 1 := Or.inl rfl
  have distinct : (0 : Nat) ≠ 1 := Nat.zero_ne_one
  refine ⟨a4, divine, ?_, ⟨sub, Ne.symm distinct, Or.inr rfl, Or.inl rfl⟩,
    produced, distinct, fun _ => trivial, directProduct24 true a4 produced distinct⟩
  exact fun _ available here => ⟨trivial, fun y need => (sub.2 y need).symm ▸ here⟩

/-- Remove just the external conceptual requirements in the
constant frame. A divine producer and a necessarily present,
independent effect can then coexist. -/
theorem withoutA4 :
    let f := { constantFrame with needs := Eq }
    A1 f ∧ Determined f ∧ Divine f 0 ∧ f.cause 0 1 ∧ Intrinsic f 1 ∧ ¬ A4 f := by
  intro f
  have each (x) : Substance f x := ⟨.inl rfl,fun _ eq => eq.symm⟩
  have god : Divine f 0 := ⟨each 0,divine.2.1,divine.2.2.1,
    fun ⟨_,_,_,_,lim⟩ => lim⟩
  have effect : Intrinsic f 1 := ⟨fun _ => trivial,(each 1).2⟩
  have edge : f.cause 0 1 := .inl rfl
  have a3 : Determined f := fun _ _ =>
    ⟨fun _ => ⟨0,trivial,.inl rfl⟩,fun _ => trivial⟩
  exact ⟨fun x => .inl (each x),a3,god,edge,effect,
    fun a4 => (p24 a4 edge Nat.zero_ne_one).1 effect⟩

/-- With no states the admission test says nothing. The conceptual
part of the primary conclusion still applies. -/
theorem noStates :
    let f : Frame Nat Nat Empty := { frame with holds := fun _ _ => True }
    A4 f ∧ Divine f 0 ∧ f.cause 0 1 ∧ ¬ Intrinsic f 1 ∧ FromItself f 1 := by
  intro f
  have a4 : A4 f := ground.cognition
  have cause : f.cause 0 1 := .inl rfl
  exact ⟨a4,divine,cause,(p24 a4 cause Nat.zero_ne_one).1,fun w => nomatch w⟩

/-- The mode admits an explanation by the source and still admits
an additional rule with no inputs. Keep all the old acts and rules,
including an exercised rule that requires the divine source. -/
theorem sameActs :
    ∃ r q : CausalAccount constantFrame, q.exerts = r.exerts ∧
      (∀ z req, r.rule z req → q.rule z req) ∧
      r.rule 1 (fun y => y = 0) ∧ (∀ w, r.exerts w 0 1) ∧
      ¬ SelfGrounded constantFrame r 1 ∧ SelfGrounded constantFrame q 1 ∧
      ¬ Intrinsic constantFrame 1 := by
  let r := sourceAccount constantFrame 0 (fun _ _ => True) (fun _ => Or.inl rfl)
    (fun _ _ => ⟨fun _ => Or.inr trivial,fun _ => trivial⟩)
  obtain ⟨q,fixed,kept,own⟩ := (canAddEmpty r 1).mpr (fun _ => trivial)
  exact ⟨r,q,fixed,kept,fun y => ⟨fun eq => ⟨eq,Nat.one_ne_zero⟩,And.left⟩,
    fun _ => ⟨rfl,trivial⟩,fun empty => (empty 0).mpr ⟨rfl,Nat.one_ne_zero⟩,own,
    (p24 constantGround.cognition (g := 0) (.inl rfl) Nat.zero_ne_one).1⟩

/-- Remove production of the modes while keeping the very same
conceptual dependencies and presence in every state. Each thing
has only itself as a cause. -/
def onlySelf : Frame Nat Nat Bool := { constantFrame with cause := Eq }

theorem noProduction :
    Ground onlySelf ∧ Determined onlySelf ∧ Root onlySelf 0 ∧ ModeOf onlySelf 1 0 ∧
    ¬ FromItself onlySelf 1 ∧ ¬ onlySelf.cause 0 1 ∧ ¬ Nonempty (Production onlySelf) ∧
    Nonempty (CausalAccount onlySelf) ∧ (∀ r : CausalAccount onlySelf, SelfGrounded onlySelf r 1) := by
  have h : Ground onlySelf := {
    constantGround with
    distinction := fun _ _ sx sy ne => (ne ((only sx).trans (only sy).symm)).elim
    cognition := by
      rintro y x rfl
      by_cases zero : y = 0
      · exact .inl zero
      · exact .inr zero
    reasons := ⟨⟨fun _ => True,fun _ _ _ _ => .inl trivial,
      fun _ _ ⟨_,absent⟩ _ => absent trivial⟩⟩ }
  have mode : ModeOf onlySelf 1 0 := ⟨sub,Nat.one_ne_zero,.inr rfl,.inl rfl⟩
  have no : ¬ Intrinsic onlySelf 1 := fun own =>
    Nat.zero_ne_one (own.2 0 mode.2.2.2)
  have possible := (accountIff onlySelf).mpr fun _ _ _ _ absent => (absent trivial).elim
  have all (r : CausalAccount onlySelf) : SelfGrounded onlySelf r 1 :=
    (r.reasons.explain true 1 trivial).resolve_right fun ⟨_,edge,ne⟩ => ne edge
  obtain ⟨g,rt⟩ := root h
  rw [only rt.1.1.1] at rt
  have none : ¬ Nonempty (Production onlySelf) := by
    rintro ⟨p⟩
    obtain ⟨s,rs,causes⟩ := p18 h p
    rw [only rs.1.1.1] at causes
    exact Nat.zero_ne_one (causes 1).1
  exact ⟨h,fun _ x => ⟨fun _ => ⟨x,trivial,rfl⟩,fun _ => trivial⟩,
    rt,mode,fun yes => no ((intrinsicIff true).mp yes),Nat.zero_ne_one,
    none,possible,all⟩

end Witness
end Ethica.Proofs.I
