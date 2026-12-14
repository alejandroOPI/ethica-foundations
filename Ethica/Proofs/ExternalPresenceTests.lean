import Ethica.Proofs.ExternalPresence
import Ethica.Proofs.BodilyKnowledgeTests
import Ethica.Proofs.ImageTests

namespace Ethica.Proofs.II.ExternalPresenceTests

open I ExternalPresence BodilyDispositions IdeaEvents

section
open CompositeMindTests IdeaPartTests BodilyKnowledgeTests

/-- The only channel used is the joint change 3. Every rule for
it uses 4. At the alternative no input to 3 is active. -/
def test : Test trials account 2 0 4 where
  gate e := e = 3
  received := by rintro _ rfl _; exact touch.1
  localView := by
    intro v same
    obtain ⟨_,_,body,acts⟩ := (same 3 rfl).mp (registered.active 2 3 rfl touch.1)
    exact Eq.symm (acts _ body)
  remove := by
    refine ⟨false,by simp [world,OtherObjectTests.world,Witness.frame],?_,?_⟩
    · rintro e _ ⟨_,_,body,acts⟩
      exact (Bool.false_ne_true (acts _ body)).elim
    · rintro _ rfl req law _ missing
      exact (missing ((law 4).mpr ⟨Or.inl (Or.inr (Or.inl ⟨Or.inr rfl,rfl⟩)),by decide⟩)).elim

theorem known : knows trials 0 4 :=
  byContact trials registration (body := 2) rfl touch

theorem integrated :
    observer.subject = 2 ∧ knows trials 0 4 ∧ Origin trials account 2 0 4 3 ∧
    ¬ observer.sees (ideas.idea 4) ∧ observer.sees (ideas.idea 3) := by
  obtain ⟨subject,via,_⟩ := II.p26 trials foundation production evidence registration
    (by decide : (2 : Nat) ≠ 4) test
  obtain ⟨e,org⟩ := via.mp known
  have eq : e = 3 := (seen e).mp org.seen
  subst e
  exact ⟨subject,known,org,fun bad => (by decide : (4 : Nat) ≠ 3) ((seen _).mp bad),org.seen⟩

/-- At the second trial the first view still rules out the world
without 4, even though no new affection of 2 is registered. The
source and the body always occur together in this model. -/
theorem silent :
    (∀ v, world.holds v 2 ↔ world.holds v 4) ∧
    knows trials 1 4 ∧ (∀ e, ¬ contact trials.event account trials.date 1 2 4 e) ∧
    ¬ Nonempty (Test trials account 2 1 4) := by
  have knowsNow : knows trials 1 4 := fun _ same => Or.inr (Eq.symm same)
  have none : ∀ e, ¬ contact trials.event account trials.date 1 2 4 e := fun _ h => h.1
  refine ⟨fun v => by simp [world,OtherObjectTests.world,Witness.frame],knowsNow,none,?_⟩
  rintro ⟨access⟩
  obtain ⟨e,hit⟩ := fromKnowledge trials (by decide : (2 : Nat) ≠ 4) access knowsNow
  exact none e hit

end

open DispositionTests ImageTrials ImageTests Imagery

/-- At the initial trial, occurrence of event 6 distinguishes the
actual setting from every alternative. With 4 removed the observer
is still present and receives a different event. -/
def probe : Test d account 3 0 4 where
  gate e := e = 6
  received := by rintro _ rfl _; exact (hit 4 (.inl rfl)).1
  localView := by
    intro v equal
    have current := (reg.laws 0).active 3 6 rfl (hit 4 (.inl rfl)).1
    obtain ⟨req,rule,_,active⟩ := (equal 6 rfl).mp current
    have yes := account.sufficient _ _ rule v active
    change some (false,false) = v
    rcases v with _|⟨(_|_),(_|_)⟩ <;>
      simp [frame,live,state,internal,output] at yes ⊢
  remove := by
    refine ⟨some (true,true),gone 1 (by decide) 4 (.inl rfl),?_,?_⟩
    · rintro _ rfl _
      exact (reg.laws 0).active 3 6 rfl (hit 4 (.inl rfl)).1
    · rintro _ rfl req rfl _ missing
      exact (missing (by unfold inputs; decide)).elim

/-- The two event tokens have a common sensory mark. The profile
records which events the original source actually helps produce. -/
def signal (e : Nat) (w : Option Trial) :=
  stripe e () ∧ ∃ z, frame.holds w z ∧ stripe z ()

def activity (w : Option Trial) (z : Nat) := input account w 4 z

theorem gap (e : Nat) (h : contact d.event account d.date 0 3 4 e) :
    ¬ Profiles.Settled (signal e) activity (d.date 0) := by
  have eq : e = 6 := (eventIff 0 e).mp h.1
  subst e
  have same : signal 6 (d.date 0) = signal 6 (d.date 1) := by
    apply propext
    have before := (actual d.event account d.date h).2.2
    have after : frame.holds (d.date 1) 9 :=
      Or.inr ⟨(true,true),rfl,Or.inr (Or.inr (Or.inl rfl))⟩
    exact iff_of_true ⟨Or.inl rfl,6,before,Or.inl rfl⟩ ⟨Or.inl rfl,9,after,Or.inr rfl⟩
  obtain ⟨_,_,req,law,_,member,acts⟩ := h
  have yes : activity (d.date 0) 6 := ⟨req,law,member,acts⟩
  intro clear
  rw [clear _ same] at yes
  obtain ⟨_,_,active,works⟩ := yes
  exact gone 1 (by decide) 4 (.inl rfl) (account.present _ _ _ (works 4 active))

theorem retained :
    knows d 0 4 ∧ (∃ e, Origin d account 3 0 4 e ∧
      ¬ Profiles.Settled (signal e) activity (d.date 0)) ∧
    presents d 3 stripe quiet 0 6 1 4 ∧
    (∃ z, d.event 1 3 z ∧ (d.during 1).sees (ideas.idea z)) ∧
    ¬ frame.holds (d.date 1) 4 ∧ ¬ knows d 1 4 ∧
    ¬ Profiles.Settled (signal 6) activity (d.date 0) := by
  have touch := hit 4 (.inl rfl)
  have initial := byContact d reg rfl touch
  obtain ⟨image,_,away⟩ := changedToken 1 (by decide)
  obtain ⟨_,_,carrier,no⟩ :=
    imageCorollary d touch image signal activity (signal 6) (fun _ => id) gap
  exact ⟨initial,corollary d ground reg (by decide) probe signal activity gap initial,
    image,carrier,away,fun knownNow => away (knownNow _ rfl),no⟩

/-- Even a known indirect cause can fail the joint-input test.
Stimulus 2 acts on 4, which acts on 6. It is present whenever
the observer is present. No rule for 6 directly uses 2. -/
theorem indirect :
    knows d 0 2 ∧ contributes ideas (d.date 0) 2 6 ∧
    (∀ e, ¬ contact d.event account d.date 0 3 2 e) ∧
    ¬ Nonempty (Test d account 3 0 2) := by
  have kn : knows d 0 2 := by
    intro v same
    change d.date 0 = v at same
    subst v
    exact Or.inr ⟨(false,false),rfl,Or.inl (by decide)⟩
  have none : ∀ e, ¬ contact d.event account d.date 0 3 2 e := by
    rintro e ⟨event,_,req,rfl,_,two,_⟩
    have eq : e = 6 := (eventIff 0 e).mp event
    subst e
    exact (by unfold inputs; decide : ¬ inputs 6 2) two
  refine ⟨kn,⟨kn _ rfl,(actual _ _ _ (hit 4 (.inl rfl))).2.2,
    p7Forward ground.cognition ideas (.step (middle := 4) ?_ (.edge ?_))⟩,none,?_⟩
  · exact (show frame.cause 2 4 from Or.inr (by unfold inputs; decide))
  · exact Or.inr (by unfold inputs; decide)
  · rintro ⟨access⟩
    obtain ⟨e,con⟩ := fromKnowledge d (by decide : (3 : Nat) ≠ 2) access kn
    exact none e con

end Ethica.Proofs.II.ExternalPresenceTests
