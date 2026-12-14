import Ethica.Proofs.PresenceProfile
import Ethica.Proofs.ResponseProfileTests

namespace Ethica.Proofs.II.PresenceProfileTests

open I Profiles ExternalPresence BodilyDispositions PartKnowledgeTests ResponseProfileTests

/-- Removing 4 at (false,true) leaves the channel for 3 silent.
Any rule for 3 requires 4. The observer registers the first bit. -/
def test : Test d account 2 0 4 where
  gate e := e = 3
  received := by rintro _ rfl _; exact hit.1
  localView := by
    intro v same
    obtain ⟨_,_,body,acts⟩ := (same 3 rfl).mp ((reg.laws 0).active 2 3 rfl hit.1)
    have on : v.1 = true := acts _ body
    simp [observer,d,on]
  remove := by
    refine ⟨(false,true),by simp [frame],?_,?_⟩
    · rintro e _ ⟨_,_,body,acts⟩
      exact (Bool.false_ne_true (acts _ body)).elim
    · rintro _ rfl req law _ missing
      exact (missing ((law 4).mpr (required 4 (Or.inr rfl) false true))).elim

theorem only (e : Nat) (joint : contact d.event account d.date 0 2 4 e) : e = 3 :=
  (joint.1.resolve_right (fun h => (by decide : (2 : Nat) ≠ 4) h.1)).2

theorem conditions :
    PresenceProfile.Conditions d external 0 context (fun _ => signal) := by
  intro e joint
  rw [only e joint]
  exact ⟨false,testedExternal,varyExternal,localExternal⟩

/-- The full II.26 argument locates an affection and II.25 finds
a movement missing from the single report. Removing 4 changes the
first bit. Varying the response to another test changes only the
second. -/
theorem integrated :
    (observer false).subject = 2 ∧ knows d 0 4 ∧ Origin d account 2 0 4 3 ∧
    (∃ c, Partial external ideas signal (d.date 0) c 3) ∧
    ¬ Settled signal external.profile (d.date 0) := by
  obtain ⟨subject,_,iff⟩ := p26 d ground production (evidence false) reg (by decide) test
  have known := iff.mpr ⟨3,hit⟩
  obtain ⟨e,c,original,limited⟩ :=
    PresenceProfile.corollary d external ground reg (by decide) test conditions known
  have eq := only e original.hit
  subst e
  exact ⟨subject,known,original,⟨c,limited⟩,limited.incomplete⟩

/-- The same event type is registered on a second occasion. Even
a lossless reading of the original sensation leaves the question
about the second response open. -/
theorem repeated :
    Imagery.presents d 2 Eq (fun _ _ => False) 0 3 1 4 ∧
    (d.during 1).sees (ideas.idea 3) ∧ ¬ Settled signal external.profile (d.date 0) := by
  have image : Imagery.presents d 2 Eq (fun _ _ => False) 0 3 1 4 := by
    apply (p17 d ground reg hit (.inr rfl) ⟨3,rfl⟩ (by decide) ?_).mpr
    · exact fun _ eq => ⟨3,hit.1,eq⟩
    · exact fun ⟨_,_,bad⟩ => bad
  obtain ⟨_,_,_,gap⟩ := PresenceProfile.image d external ground reg conditions hit image
    signal (fun _ => id)
  exact ⟨image,d.represented ground reg 1 3 hit.1,gap⟩

/-- Change just the relation between the two movements. The unused
setting reverses the tested one. Both possible joint effects still
have exercised rules in the underlying account. -/
def linked : Panel account 4 2 Bool Bool := { external with
  motion w c := if c then !w.1 else w.1
  possible := by
    intro v here _ c
    have on : v.1 = true := here.resolve_left (by decide)
    exact ⟨rule _,fun _ => Iff.rfl,required 4 (Or.inr rfl) c (if c then !v.1 else v.1),
      required 2 (Or.inl rfl) c (if c then !v.1 else v.1),fun _ _ => on⟩ }

theorem law (w v : W) (same : linked.motion w false = linked.motion v false)
    (k : Bool) : linked.motion w k = linked.motion v k := by
  change w.1 = v.1 at same
  simp [linked,same]

/-- Presence, the actual event, the prior contributor, and even
the report stay fixed. There are now two distinct responses at the
actual world, but knowing either movement fixes both. -/
theorem couplingObstruction :
    knows d 0 4 ∧ Origin d account 2 0 4 3 ∧
    IdeaEvents.input account (d.date 0) linked.source 4 ∧
    linked.profile (d.date 0) false = 3 ∧ linked.profile (d.date 0) true = 20 ∧
    (∀ w, linked.profile w false = external.profile w false) ∧
    linked.localizes context signal (d.date 0) false ∧
    ¬ Variation linked context (d.date 0) false ∧
    (∀ w, Settled signal linked.profile w) ∧
    ¬ PresenceProfile.Conditions d linked 0 context (fun _ => signal) := by
  have blocked : ¬ Variation linked context (d.date 0) false :=
    PresenceProfile.obstruction linked (law _)
  refine ⟨integrated.2.1,integrated.2.2.1,varyExternal.prior,rfl,rfl,fun _ => rfl,
    localExternal,blocked,fun w => PresenceProfile.coupled linked (c := false) (fun _ same => same) (law w),?_⟩
  intro assumptions
  obtain ⟨c,tested,variation,_⟩ := assumptions 3 hit
  cases c
  · exact blocked variation
  · exact (by decide : (20 : Nat) ≠ 3) tested

end Ethica.Proofs.II.PresenceProfileTests
