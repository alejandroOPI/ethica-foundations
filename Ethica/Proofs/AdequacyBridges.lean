import Ethica.Proofs.SourceClosureTests
import Ethica.Proofs.EssentialKnowledgeTests
import Ethica.Proofs.EqualDirection

namespace Ethica.Proofs.II.AdequacyBridges
open I AnswerParts SourceClosure EssentialKnowledge
open AnswerOrder (Table)

variable {X A W H B K D N O : Type} {f : Frame X A W} {p : Production f}
  {m : Mechanism f B K D} {t : History f H B} {part : X → Prop} {g x : X}

/-- Observe precisely the specified coordinates, without choosing defaults
for hidden ones. Relative fixes the source in addition to the given stock. -/
def restrict {J V : Type} (stock : J → Prop) (u : J → V) (j : Subtype stock) := u j.val

theorem relativeIff :
    Relative m x part ↔ ∀ s, Root f s → ∀ u : Table X K D,
      Profiles.Settled (restrict (fun y => y = s ∨ part y))
        (fun v k => m.answer s x k v) u := by
  constructor
  · intro rel s r u v same
    exact funext fun k => rel s r k u v (congrFun same ⟨s,.inl rfl⟩)
      (fun y h => congrFun same ⟨y,.inr h⟩)
  intro all s r k u v fixed agree
  apply congrFun (all s r u v ?_) k
  funext j
  exact j.2.elim (fun eq => by simp [restrict,eq,fixed]) (agree _)

/-- Here settlement ranges over every record obeying a given law and
then over all local laws, unlike the fixed response function above. -/
theorem determinedIff {uses : N → N → Prop} {base : N → Prop} {z : N} :
    determined uses base z ↔ ∀ law, localLaw uses law →
      ∀ u : Subtype (obeys uses law),
        Profiles.Settled (fun v : Subtype (obeys uses law) => restrict base v.val)
          (fun v => v.val z) u := by
  constructor
  · exact fun h l localTo u v same => h l localTo _ _ u.2 v.2
      (fun y hy => congrFun same ⟨y,hy⟩)
  exact fun h l localTo u v hu hv same =>
    h l localTo ⟨u,hu⟩ ⟨v,hv⟩ (funext fun j => same _ j.2)

/-- The common question concerns all tests of the same actor. Supply
the full stock and source rows both to the graph and to the observer. -/
def graphTest (m : Mechanism f B K D) (g x : X) (part : X → Prop) :=
  ∀ k, determined m.uses (fun j => j.1 = g ∨ part j.1) (x,k)

def observed (t : History f H B) (m : Mechanism f B K D) (g x : X) (part : X → Prop) :=
  ∀ w, Profiles.Settled (fun v => restrict (fun y => y = g ∨ part y) (Readout t m v))
    (fun v => Readout t m v x) w

/-- The II.40 hypothesis supplies this comparison when its visible
mind belongs to the stock. Enlargement may add further observations. -/
theorem ofAdequate {mind : X} {visible : K → Prop} (member : part mind)
    (ok : adequate m.uses mind visible x) : graphTest m g x part := by
  intro k law localTo u v left right fix
  exact ok k law localTo u v left right
    (fun j h => fix j (.inr (h.1.symm ▸ member)))

theorem fromRelative (law : Governed t m) (rooted : Root f g) (rel : Relative m x part) :
    observed t m g x part := by
  intro w v same
  have eq := EqualDirection.transfer law rooted rel w v (congrFun same ⟨g,.inl rfl⟩)
    (fun y hy => congrFun same ⟨y,.inr hy⟩)
  funext k d
  simp only [Readout,eq]

/-- I.29 supplies activity at both ends of each comparison. A change in a
recorded test must then have an earlier change under the same rule. -/
theorem fromGraph (h : Ground f) (op : Operation p t m) (rooted : Root f g)
    (ok : graphTest m g x part) : observed t m g x part := by
  obtain ⟨_,_,actual⟩ := totalOperation h p op
  intro w v same
  have source : t.source w = t.source v :=
    (rooted.1.2 _ (t.divine w).1).trans (rooted.1.2 _ (t.divine v).1).symm
  have agree (j : X × K)
      (tree : Derivation m.uses (fun i => i.1 = g ∨ part i.1) j) : ¬ Varies t m w v j := by
    induction tree with
    | @given j hit =>
      have row : Readout t m w j.1 = Readout t m v j.1 := congrFun same ⟨_,hit⟩
      exact fun diff => diff (by simp only [row, iff_self, implies_true])
    | infer _ _ ih =>
      intro diff
      obtain ⟨a,edge,change⟩ := I.earlier op.law source actual diff
      exact ih a edge change
  funext k d
  exact propext (Classical.byContradiction fun no =>
    agree (x,k) (branches.mp (exactTest.mp (ok k))) (fun all => no (all d)))

/-- A fixed decoder has a stronger specification than settlement. The
question and the signal must be the ones on which it is correct. -/
theorem fromDecoder {signal : H → O} {order : H → X → X → Prop}
    {content : H → X → A → Prop} {w : H}
    (correct : ∀ v, recover (order v) = content v)
    (readable : Profiles.Settled signal order w) : Profiles.Settled signal content w :=
  fun v same => (correct w).symm.trans
    ((congrArg recover (readable v same)).trans (correct v))

/-- Either sufficient stock can settle a decoded question if its
two-level graph is actually readable from the resulting output. -/
theorem viaOutput {Z : Type} {order : H → Z → Z → Prop} {content : H → Z → A → Prop}
    (ok : observed t m g x part)
    (readable : ∀ w, Profiles.Settled (fun v => Readout t m v x) order w)
    (correct : ∀ w, recover (order w) = content w) (w : H) :
    Profiles.Settled (fun v => restrict (fun y => y = g ∨ part y) (Readout t m v)) content w :=
  fromDecoder correct (fun v same => readable w v (ok w v same))

theorem fromProfile (h : Ground f) (prod : Production f) (i : Ideas f)
    (s : H → O) (name : H → X) (w : H) :
    recover (graph i (name w)) = profile i (name w) ∧
    Profiles.Settled s (fun v => profile i (name v)) w :=
  ⟨recovered h prod i _,fun _ _ => uniform h prod i _ _⟩

section Chain
open DurationKnowledgeTests ConstitutiveAnswerTests

private theorem source : Root frame 0 := by
  obtain ⟨g,r⟩ := I.root ground
  have eq : g = 0 := Witness.only r.1.1.1
  exact eq ▸ r

/-- The very same two-key II.34 history and law in every row below.
All rows whose index is a positive multiple of three copy the next such
row. Other rows return a constant, although the actor still exercises. -/
private theorem read (w : World) (y : Nat) (k : Bool) (d : Prop) :
    Readout history mechanism w y k d ↔ value w y k = d := by
  change (∃ b : Act, b = value w y ∧ b k = d) ↔ _
  simp

/-- Both 9 and 12 ultimately depend on 15, but under intervention
one can change 12 while preserving 15. -/
theorem mediated :
    graphTest mechanism 0 9 (· = 15) ∧ observed history mechanism 0 9 (· = 15) ∧
    ¬ Relative mechanism 9 (· = 15) := by
  have graphOk : graphTest mechanism 0 9 (· = 15) := by
    intro k
    exact sound (SourceClosureTests.link (n := 9) (by unfold active; decide)
      (SourceClosureTests.link (n := 12) (by unfold active; decide) (.given (.inr rfl))))
  refine ⟨graphOk,fromGraph ground operation source graphOk,fun rel => ?_⟩
  have equal := rel 0 source false (fun y _ _ => y = 12) (fun _ _ _ => False)
    (by simp) (by rintro _ rfl; simp)
  change (active 9 ∧ (12 : Nat) = 12) = (active 9 ∧ False) at equal
  exact (equal.mp ⟨by unfold active; decide,rfl⟩).2

/-- At 1 the actual rule returns the same answer under every variation.
A graph with no predecessors leaves an unobserved source unconstrained. -/
theorem terminal :
    Relative mechanism 1 (· = 15) ∧ observed history mechanism 0 1 (· = 15) ∧
    ¬ graphTest mechanism 0 1 (· = 15) := by
  have rel : Relative mechanism 1 (· = 15) := by
    intro g _ k u v _ _
    have no : ¬ active 1 := by unfold active; decide
    simp [mechanism,no]
  refine ⟨rel,fromRelative operation.law source rel,fun all => ?_⟩
  have stop : ¬ ∃ y, mechanism.uses y (1,false) :=
    fun ⟨_,edge⟩ => (by unfold active; decide : ¬ active 1) edge.1
  obtain ⟨_,hit⟩ := exactTest.mp (all false) (fun _ => (1,false)) rfl
    (fun _ => .inr ⟨rfl,stop⟩)
  exact (by decide : ¬ ((1 : Nat) = 0 ∨ (1 : Nat) = 15)) hit

/-- Full recovery of the II.46 profile leaves the answers at 9 open
when only the constant rows 0 and 1 are available. -/
theorem hidden :
    recover (graph ideas 9) = profile ideas 9 ∧
    ¬ observed history mechanism 0 9 (· = 1) ∧
    ¬ Relative mechanism 9 (· = 1) ∧ ¬ graphTest mechanism 0 9 (· = 1) := by
  have fail : ¬ observed history mechanism 0 9 (· = 1) := by
    intro seen
    have eq := seen (true,0) (false,0) (by
      funext j k d
      apply propext
      change Readout history mechanism _ j.val k d ↔ Readout history mechanism _ j.val k d
      have no : ¬ active j.val := by rcases j with ⟨_,rfl|rfl⟩ <;> unfold active <;> decide
      simp only [read,value,no,false_and])
    have yes := (read (true,0) 9 false True).mpr
      (eq_true ⟨by unfold active; decide,rfl⟩)
    change Readout history mechanism (true,0) 9 = Readout history mechanism (false,0) 9 at eq
    rw [eq] at yes
    exact Bool.false_ne_true (((read _ _ _ _).mp yes).mpr trivial).2
  exact ⟨recovered ground powers ideas 9,fail,fun rel => fail (fromRelative operation.law source rel),
    fun ok => fail (fromGraph ground operation source ok)⟩

/-- Even when both stronger tests hold, a viewer lacking access to
the stock can miss the second bit. -/
theorem unread :
    Relative mechanism 12 (· = 15) ∧ graphTest mechanism 0 12 (· = 15) ∧
    ¬ Profiles.Settled (observer.view 15) (fun w => value w 12 true) observer.now := by
  refine ⟨?_,fun _ => sound (SourceClosureTests.link (n := 12)
    (by unfold active; decide) (.given (.inr rfl))),?_⟩
  · intro g _ k u v _ same
    change (active 12 ∧ u 15 k True) = (active 12 ∧ v 15 k True)
    rw [same 15 rfl]
  intro h
  exact (by decide : (1 : Nat) ≠ 0) ((h (true,1) rfl).mp ⟨by unfold active; decide,rfl⟩).2

/-- Even with all three operational tests, omitting dependencies
from the input of the decoder can make it name an extra source. -/
theorem missingRow :
    let cut := fun z u => graph ideas 12 z u ∧ (z = 2 → u = z)
    Relative mechanism 12 (· = 15) ∧ graphTest mechanism 0 12 (· = 15) ∧
    observed history mechanism 0 12 (· = 15) ∧
    recover (graph ideas 12) = profile ideas 12 ∧ recover cut ≠ profile ideas 12 := by
  intro cut
  refine ⟨unread.1,unread.2.1,fromRelative operation.law source unread.1,
    recovered ground powers ideas 12,fun eq => ?_⟩
  have extra : recover (A := Nat) cut 2 0 :=
    ⟨⟨⟨.inr (by decide),.inr (by decide)⟩,fun _ => rfl⟩,fun _ h => h.2 rfl⟩
  rw [eq] at extra
  exact (by decide : (0 : Nat) ≠ 2) (extra.2.1 0 (.inl rfl))

end Chain

/-- On live, individually sensitive inputs the only way Relative can
hold is for each direct input to be in the stock or the source. Then
the graph condition follows in one step. -/
theorem direct (rooted : Root f g) (rel : Relative m x part)
    (live : ∀ k, ∃ j, m.uses j (x,k))
    (effective : ∀ k j, m.uses j (x,k) → III.EssentialInputs.sensitive m j (x,k)) :
    graphTest m g x part := by
  intro k
  apply sound
  refine .infer (live k) (fun j link => .given ?_)
  obtain ⟨s,r,u,v,same,diff⟩ := effective k j link
  apply Classical.byContradiction
  intro outside
  have matchRow (y) (hy : y = g ∨ part y) : u y = v y := by
    funext a
    exact same y a fun eq => outside ((congrArg Prod.fst eq) ▸ hy)
  exact diff (rel s r k u v (matchRow s (.inl (rooted.1.2 _ r.1.1.1)))
    (fun y mem => matchRow y (.inr mem)))

/-- Conversely, if the target is not observed and each incoming
test is a terminal input, no hidden intermediate rule can transmit
an answer from further back. -/
theorem flat (rooted : Root f g) (ok : graphTest m g x part)
    (outside : ¬ (x = g ∨ part x))
    (leaf : ∀ k j, m.uses j (x,k) → ¬ ∃ y, m.uses y j) :
    Relative m x part := by
  intro s rs k u v base same
  have eq := rooted.1.2 s rs.1.1.1
  subst s
  apply m.localAnswer
  intro y l edge d
  have input : y = g ∨ part y := by
    have tree := branches.mp (exactTest.mp (ok k))
    cases tree with
    | given h => exact (outside h).elim
    | infer _ all =>
      cases all (y,l) edge with
      | given h => exact h
      | infer live _ => exact (leaf _ _ edge live).elim
  have row : u y = v y := input.elim (fun e => e.symm ▸ base) (same y)
  rw [row]

section Decoder
open EssentialKnowledgeTests

/-- Remove the off-diagonal dependencies of just one nonsource in
the existing II.46 pair. The other rows still identify the trial. -/
def partialGraph (b : Bool) (z u : Nat) :=
  graph (presentation b.toNat (!b).toNat) 5 z u ∧ (z = 2 → u = z)

theorem decodingLimit :
    content false ≠ content true ∧
    (∀ b, Profiles.Settled partialGraph content b) ∧
    (∀ b, recover (partialGraph b) ≠ content b) ∧
    ¬ Profiles.Settled first content false ∧
    ∀ b, recover (graph (presentation b.toNat (!b).toNat) 5) = content b := by
  have diff : partialGraph false ≠ partialGraph true := by
    intro eq
    have edge : partialGraph true 0 1 := by
      exact ⟨⟨.inr (.inr (by decide)),.inl rfl⟩,by decide⟩
    rw [← eq] at edge
    exact (by decide : (1 : Nat) ≠ 0) ((sole 0 1).2 1 edge.1.2)
  refine ⟨contrast.2,?_,?_,fun h => contrast.2 (h true contrast.1),twoLevels.2.2⟩
  · intro b c eq
    cases b <;> cases c
    · rfl
    · exact (diff eq).elim
    · exact (diff eq.symm).elim
    · rfl
  intro b eq
  have falseSource : recover (A := Nat) (partialGraph b) 2 0 :=
    ⟨⟨⟨.inr (.inl rfl),.inr (.inl rfl)⟩,fun _ => rfl⟩,fun _ h => h.2 rfl⟩
  rw [eq] at falseSource
  have bad := falseSource.2.1 b.toNat (.inl rfl)
  exact (by cases b <;> decide : b.toNat ≠ 2) bad

end Decoder
end Ethica.Proofs.II.AdequacyBridges
