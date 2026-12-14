import Ethica.Proofs.ObservedChains
import Ethica.Proofs.AgencyByEffect

namespace Ethica.Proofs
open I PartII

variable {X A W H Act K D O V L T : Type} {f : Frame X A W} {i : II.Ideas f}
  {t : History f H Act} {l : Mechanism f Act K D} {p : Production f}
  (h : Ground f) (op : Operation p t l) (m : II.Mind i) (j : II.Judgment H O V)
  (seen : X × K → Prop) {e : X}

namespace II

include h in
/-- A sense in which the first idea belongs to a larger intellect.
The idea of the source encompasses this idea and is distinct from it.
Infinitely many distinct expressions still require the growth premise. -/
theorem inIntellect (p : Production f) (tracks : ∀ w, f.holds w m.mind → f.holds w m.subject) :
    ∃ g, Root f g ∧ First m.toActivity m.mind ∧ Included p i g m.subject ∧
      Encompasses i (i.idea g) ∧ m.mind ≠ i.idea g ∧ m.mind ≠ g ∧
      (FiniteGrowth p.express → ManyWays (ExpressedIdeas p i (i.idea g)) (f.has g)) := by
  let dates : Scope f Unit := ⟨fun x w _ => f.holds w x,fun _ _ => False, f.cause⟩
  obtain ⟨g,r,all,many,includes,_⟩ := byExpression h p i dates dates.present
  obtain ⟨_,first,_⟩ := embodiedIdea m h
  obtain ⟨d,rd,always,_⟩ := I.p19 h
  rw [r.1.2 d rd.1.1.1] at always
  obtain ⟨w,absent⟩ := m.transient
  refine ⟨g,r,first,includes _,all,?_,?_,many⟩
  · intro same
    have eq : m.subject = g := by simpa only [Mind.mind,i.faithful] using congrArg i.object same
    exact absent (eq.symm ▸ always w)
  · exact fun eq => absent (tracks w (eq.symm ▸ always w))

/-- The interpretation of one content is fixed across the histories.
An act may carry more information than the content being judged. -/
def ExpressedAt (t : History f H Act) (x : X) (value : H → V) :=
  ∃ read : Act → V, ∀ w a, t.acts w x a → value w = read a

/-- The report carries the observed tests of the constitutive act.
It can contain other evidence too. -/
def OwnTests (m : Mind i) (j : Judgment H O V) (t : History f H Act)
    (l : Mechanism f Act K D) (seen : X × K → Prop) :=
  ∀ z, First m.toActivity z →
    PartII.Determines j.signal (fun w => record t l seen w z)

include h op in
/-- II.11 corollary. Restrict the explanation to the constitutive
idea and the selected answers of other ideas. Global sufficiency
follows from coverage of the regress, without assuming a joint law. -/
theorem jointAccount (own : OwnTests m j t l seen)
    (meaning : ExpressedAt t (i.idea e) j.reality)
    (cover : Covers l.uses seen (i.idea e)) :
    IV.WithOthers j m.mind (record t l seen) := by
  obtain ⟨_,first,_⟩ := embodiedIdea m h
  obtain ⟨read,works⟩ := meaning
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  intro w v same rest
  have agree : record t l seen w = record t l seen v := by
    funext z
    by_cases eq : z = m.mind
    · exact own z (eq.symm ▸ first) w v same
    · exact rest z eq
  obtain ⟨a,left,_⟩ := (all w (i.idea e)).2
  obtain ⟨b,right,_⟩ := (all v (i.idea e)).2
  exact (works w a left.1).trans ((congrArg read (fromRecord h p op cover agree left.1 right.1)).trans
    (works v b right.1).symm)

include h op in
/-- If the constitutive idea's own tests meet every regress, the
contribution of other ideas drops out of the explanation. -/
theorem privateAccount (own : OwnTests m j t l seen)
    (meaning : ExpressedAt t (i.idea e) j.reality)
    (cover : Covers l.uses (fun k => k.1 = m.mind ∧ seen k) (i.idea e)) :
    Adequate j ∧ ∀ w, Accurate j w := by
  let small := fun k : X × K => k.1 = m.mind ∧ seen k
  have restricted : OwnTests m j t l small := by
    intro z first w v same
    have eq := own z first w v same
    funext k a
    have bit := Iff.of_eq (congrFun (congrFun eq k) a)
    exact propext ⟨fun ⟨⟨self,hit⟩,value⟩ =>
      ⟨⟨self,hit⟩,(bit.mp ⟨hit,value⟩).2⟩,fun ⟨⟨self,hit⟩,value⟩ =>
      ⟨⟨self,hit⟩,(bit.mpr ⟨hit,value⟩).2⟩⟩
  have clear : Adequate j := by
    intro w v same
    apply jointAccount h op m j small restricted meaning cover w v same
    intro z ne
    funext k a
    simp [record,small,ne]
  exact ⟨clear,supportedTruth j clear⟩

variable (q : Scope f T)

/-- Follow a test dependency back along the kind of mediating
sources used in II.9. This uses the closure hypothesis of II.9.
Existence of one chain does not classify all possible inputs. -/
theorem ideaChain (limited : ModeWithGap q e) (closed : ThoughtSources i q)
    (via : ∀ u v, l.uses u v → q.via u.1 v.1)
    {c : Nat → X × K} (start : (c 0).1 = i.idea e)
    (chain : ∀ n, l.uses (c (n+1)) (c n)) (n : Nat) :
    ModeWithGap q (i.object (c n).1) ∧ i.idea (i.object (c n).1) = (c n).1 ∧
      (n ≠ 0 → Path f.cause (c n).1 (i.idea e)) := by
  induction n with
  | zero => rw [start,i.faithful]; exact ⟨limited,rfl,fun bad => (bad rfl).elim⟩
  | succ n ih =>
    have link := via _ _ (chain n)
    rw [← ih.2.1] at link
    have next := closed _ _ ih.1 link
    refine ⟨next.1,next.2,?_⟩
    intro _
    have edge := l.causal _ _ (chain n)
    by_cases zero : n = 0
    · subst n
      rw [← start]
      exact .edge edge
    · exact .step edge (ih.2.2 zero)

/-- An actual difference in a recorded test along a causal path,
at the idea of a thing other than the object of this mind. -/
def AnotherIdea (m : Mind i) (q : Scope f T) (t : History f H Act)
    (l : Mechanism f Act K D) (seen : X × K → Prop) (e : X) (w v : H) :=
  ∃ z, z ≠ m.subject ∧ z ≠ e ∧ ModeWithGap q z ∧ Path f.cause (i.idea z) (i.idea e) ∧
    record t l seen w (i.idea z) ≠ record t l seen v (i.idea z)

/-- No observation of the very act to be explained. The selected
tests may occur arbitrarily far back along its inputs. -/
structure Access (m : Mind i) (j : Judgment H O V) (q : Scope f T)
    (t : History f H Act) (l : Mechanism f Act K D) (seen : X × K → Prop) (e : X) : Prop where
  own : OwnTests m j t l seen
  meaning : ExpressedAt t (i.idea e) j.reality
  cover : Covers l.uses seen (i.idea e)
  prior : ∀ k, ¬ seen (i.idea e,k)
  limited : ModeWithGap q e
  closed : ThoughtSources i q
  via : ∀ u v, l.uses u v → q.via u.1 v.1

variable {q seen m j}

include h op in
theorem beyond (access : Access m j q t l seen e) {w v : H}
    (same : j.signal w = j.signal v) (gap : j.reality w ≠ j.reality v) :
    AnotherIdea m q t l seen e w v := by
  obtain ⟨_,first,_⟩ := embodiedIdea m h
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨a,left,_⟩ := (all w (i.idea e)).2
  obtain ⟨b,right,_⟩ := (all v (i.idea e)).2
  obtain ⟨read,works⟩ := access.meaning
  have ne : a ≠ b := fun eq =>
    gap ((works w a left.1).trans ((congrArg read eq).trans (works v b right.1).symm))
  obtain ⟨c,start,chain⟩ := traceActs h p op left.1 right.1 ne
  obtain ⟨n,hit⟩ := access.cover c start fun k => (chain k).1
  have pos : n ≠ 0 := by
    rintro rfl
    exact access.prior (c 0).2 (by rw [← start]; exact hit)
  obtain ⟨mode,eq,path⟩ := ideaChain q access.limited access.closed access.via start
    (fun k => (chain k).1) n
  have diff := noticed hit (chain n).2
  refine ⟨i.object (c n).1,?_,?_,mode,eq.symm ▸ path pos,?_⟩
  · intro sameObject
    have isMind : (c n).1 = m.mind := eq.symm.trans (congrArg i.idea sameObject)
    exact diff (access.own _ (isMind.symm ▸ first) w v same)
  · intro target
    have sameNode : (c n).1 = i.idea e := eq.symm.trans (congrArg i.idea target)
    exact access.prior (c n).2 (by rw [← sameNode]; exact hit)
  · rw [eq]
    exact diff

include h op in
theorem partialPerception (access : Access m j q t l seen e) :
    ¬ Adequate j ↔ ∃ w v, j.signal w = j.signal v ∧ j.reality w ≠ j.reality v ∧
      AnotherIdea m q t l seen e w v := by
  constructor
  · intro unclear
    apply Classical.byContradiction
    intro none
    apply unclear
    intro w v same
    exact Classical.byContradiction fun diff => none ⟨w,v,same,diff,beyond h op access same diff⟩
  · rintro ⟨w,v,same,diff,_⟩ clear
    exact diff (clear w v same)

end II

variable {q : Scope f T} {seen : X × K → Prop} {m : II.Mind i} {j : II.Judgment H O V}
  (r : III.Response f H V L)

include h op in
/-- IV.2. The same pair that defeats explanation of an effect
by the mind supplies a difference at a causally prior idea.
The other idea need not suffice on its own. -/
theorem IV.isolatedResponse (access : II.Access m j q t l seen e) (event : m.event m.body e)
    (tracks : ∀ w, f.holds w m.mind → f.holds w m.subject)
    (visible : ReadsPower p m.sees r.probe) (content : j.reality = r.input (i.idea e))
    {y : X} (passion : r.suffers j.signal (i.idea e) y) :
    (∃ g, Root f g ∧ f.inside m.mind g ∧ m.mind ≠ g) ∧
    ¬ III.Active j ∧ ¬ r.acts j.signal (i.idea e) y ∧
    (∀ w v, j.signal w = j.signal v →
      (∀ z, z ≠ m.mind → record t l seen w z = record t l seen v z) →
      r.effect (i.idea e) y w = r.effect (i.idea e) y v) ∧
    ∃ w v, j.signal w = j.signal v ∧ r.effect (i.idea e) y w ≠ r.effect (i.idea e) y v ∧
      II.AnotherIdea m q t l seen e w v := by
  have held := (II.perceptionReport m h e (by rwa [(II.bodyReport m h).1])).1
  have joint := II.jointAccount h op m j seen access.own access.meaning access.cover
  have inactive := (IV.outsideCause h p m r j visible held content passion _ joint).1
  obtain ⟨g,root,_,inside,_,_,distinct,_⟩ := II.inIntellect h m p tracks
  refine ⟨⟨g,root,inside.2.1,distinct⟩,inactive,fun act => r.exclusive act passion,?_,?_⟩
  · intro w v same rest
    have equal := joint w v same rest
    rw [content] at equal
    exact congrArg (r.alone (i.idea e) y) equal
  obtain ⟨_,w,v,same,diff⟩ := passion
  have gap : j.reality w ≠ j.reality v := by
    rw [content]
    exact fun eq => diff (congrArg (r.alone (i.idea e) y) eq)
  exact ⟨w,v,same,diff,II.beyond h op access same gap⟩

include h op in
theorem III.throughAlone (own : II.OwnTests m j t l seen)
    (meaning : II.ExpressedAt t (i.idea e) j.reality)
    (cover : Covers l.uses (fun k => k.1 = m.mind ∧ seen k) (i.idea e))
    (event : m.event m.body e)
    (visible : ReadsPower p m.sees r.probe) (content : j.reality = r.input (i.idea e)) :
    (∀ w, II.Accurate j w) ∧ ∃ y, r.acts j.signal (i.idea e) y := by
  have held := (II.perceptionReport m h e (by rwa [(II.bodyReport m h).1])).1
  have clear := II.privateAccount h op m j seen own meaning cover
  exact ⟨clear.2,(III.isolatedEffects h p m r j visible held content).2.1 clear.1⟩

include h op in
/-- III.1 with the corollary to II.11. In the adequate case the
subject accounts for an effect alone. Otherwise a difference in
the source is traced to another idea. Recovering the source from
the family of effects forces one of them to reflect that very gap. -/
theorem III.throughOthers (access : II.Access m j q t l seen e)
    (event : m.event m.body e)
    (visible : ReadsPower p m.sees r.probe) (content : j.reality = r.input (i.idea e))
    (combined : PartII.Determines (r.family (i.idea e)) (r.input (i.idea e))) :
    (II.Adequate j → ∃ y, r.acts j.signal (i.idea e) y) ∧
    (¬ II.Adequate j → ∃ y w v, r.suffers j.signal (i.idea e) y ∧ j.signal w = j.signal v ∧
      r.effect (i.idea e) y w ≠ r.effect (i.idea e) y v ∧ II.AnotherIdea m q t l seen e w v) := by
  have held := (II.perceptionReport m h e (by rwa [(II.bodyReport m h).1])).1
  refine ⟨(III.isolatedEffects h p m r j visible held content).2.1,fun lack => ?_⟩
  obtain ⟨w,v,same,diff,other⟩ := (II.partialPerception h op access).mp lack
  rw [content] at diff
  apply Classical.byContradiction
  intro none
  apply diff
  apply combined w v
  apply (r.together _ w v).mpr
  intro y made
  exact Classical.byContradiction fun gap =>
    none ⟨y,w,v,⟨made,w,v,same,gap⟩,same,gap,other⟩

end Ethica.Proofs
