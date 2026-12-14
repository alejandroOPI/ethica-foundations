import Ethica.Proofs.CompositeMind

namespace Ethica.Proofs.II

open I PartII

variable {X A W C T V K H Act : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {concepts : Concepts f p.express C} {q : Scope f T}
  {g x : X} {w : W} {t : T}

namespace SecondOrder

/-- One regress of actual singular thoughts as in II.9. The role
of the attribute is distinct from the singular causes at each step. -/
def Chain (d : Dating i q) (e : ExplanationBy concepts) (g : X) (w : W) (t : T)
    (start : X) (s : Nat → X) :=
  s 0 = start ∧ ∀ n,
    ActualIdea i q d g w t (s n) ∧ s (n+1) ≠ s n ∧
    q.via (s (n+1)) (s n) ∧ f.cause (s (n+1)) (s n) ∧
    (∀ role, e.via role (s n) ↔ role = .inl i.thought)

/-- Two senses of order. Each thought has an actual causal chain.
Taking the ideas of the first chain preserves the objective order.
The resulting ideas need not be the second chain's immediate inputs. -/
structure Paired (d : Dating i q) (e : ExplanationBy concepts) (g : X)
    (w : W) (t : T) (x : X) : Prop where
  first : ∃ s, Chain d e g w t (i.idea x) s ∧ ∀ n,
    q.present (i.idea (s n)) w t ∧ IdeaOrder f i (i.idea (s (n+1))) (i.idea (s n))
  second : ∃ s, Chain d e g w t (i.idea (i.idea x)) s
  paths : ∀ z, z = x ∨ z = i.idea x → ∀ y,
    Path f.cause y z ↔ Path (IdeaOrder f i) (i.idea y) (i.idea z)
  dates : ∀ v u, q.present (i.idea x) v u ↔ q.present (i.idea (i.idea x)) v u

theorem sameDate (d : Dating i q) (finite : ModeWithGap q x) (v : W) (u : T) :
    q.present x v u ↔ q.present (i.idea x) v u :=
  d.agreement finite v u

/-- The date clause of II.20 uses only the occurrence of a singular
thought and its idea. The clock records the two levels at the same
instant of each world. No assumption about their causes enters. -/
theorem thoughtDates (d : Dating i q) (finite : ModeWithGap q (i.idea x))
    (clock : W → T)
    (first : ∀ v, q.present (i.idea x) v (clock v) ↔ f.holds v (i.idea x))
    (second : ∀ v, q.present (i.idea (i.idea x)) v (clock v) ↔ f.holds v (i.idea (i.idea x))) :
    ∀ v, f.holds v (i.idea x) ↔ f.holds v (i.idea (i.idea x)) :=
  fun v => (first v).symm.trans ((d.agreement finite v _).trans (second v))

/-- At the same pair of dates the first idea has the very gap
needed to apply II.9 again. Both steps use the same choice law. -/
theorem paired {v : W} {u : T} (h : Ground f) (laws : DatedLaws q)
    (d : Dating i q) (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ z, ModeWithGap q z → q.present z w t → ¬ q.present z v u →
      ¬ Substance f (i.idea z) ∧ p.express (i.idea z) i.thought)
    (choose : SourceChoice i q w t v u)
    (analysis : FiniteAnalysis f (fun z => z = x ∨ z = i.idea x))
    (live : LiveAt q w t) (mode : ¬ Substance f x)
    (absent : ¬ q.present x v u) (now : q.present x w t) :
    ∃ g, Root f g ∧ Paired d e g w t x := by
  have finite : ModeWithGap q x := ⟨mode,fun all => absent (all v u)⟩
  have iterate (z : X) (gap : ModeWithGap q z) (here : q.present z w t)
      (gone : ¬ q.present z v u) :=
    byChoice (p := p) h q laws i d e pass (fun a b c k => (mental a b c k).2)
      choose live gap.1 (mental z gap here gone).1 gone here
  obtain ⟨g,s,rooted,start,steps⟩ := iterate x finite now absent
  have bounded := (steps 0).1.1
  rw [start] at bounded
  have gone := mt (sameDate d finite v u).mpr absent
  obtain ⟨g',r,other,initial,more⟩ :=
    iterate _ bounded ((sameDate d finite w t).mp now) gone
  rw [rooted.1.2 g' other.1.1.1] at more
  refine ⟨g,rooted,⟨s,⟨start,?_⟩,?_⟩,⟨r,initial,?_⟩,
    fun z mem y => byAnalysis h.cognition i analysis y z mem,sameDate d bounded⟩
  · intro n
    obtain ⟨act,ne,via,cause,role,_⟩ := steps n
    exact ⟨act,ne,via,cause,role⟩
  · intro n
    obtain ⟨⟨small,about,canonical,here,_⟩,_,_,_,_,order,_⟩ := steps n
    refine ⟨(sameDate d small w t).mp ?_,order⟩
    exact canonical ▸ (sameDate d about w t).mp here
  · intro n
    obtain ⟨act,ne,via,cause,role,_⟩ := more n
    exact ⟨act,ne,via,cause,role⟩

/-- Matching the selected instants to the three tests of existence
transports the date comparison to the observer's worlds. -/
theorem agreements {d : Dating i q} {e : ExplanationBy concepts}
    (pair : Paired d e g w t x) (atTime : W → T)
    (base : ∀ v, q.present x v (atTime v) ↔ f.holds v x)
    (mind : ∀ v, q.present (i.idea x) v (atTime v) ↔ f.holds v (i.idea x))
    (higher : ∀ v, q.present (i.idea (i.idea x)) v (atTime v) ↔ f.holds v (i.idea (i.idea x))) :
    IdeaEvents.agrees i x ∧ IdeaEvents.agrees i (i.idea x) := by
  obtain ⟨s,⟨start,steps⟩,_⟩ := pair.first
  have finite := (steps 0).1.2.1
  rw [start,i.faithful] at finite
  exact ⟨fun v => (mind v).symm.trans ((sameDate d finite v _).symm.trans (base v)),
    fun v => (higher v).symm.trans ((pair.dates v _).symm.trans (mind v))⟩

end SecondOrder

/-- II.20. II.11 and II.13 identify the first act and its object.
The calendar need only agree with the body's existence at the
selected point of each world. II.3 (candidates) supplies the shared divine
order of activity, distinct from dates of singular occurrences. -/
theorem byTwoChoices (o : Observer i V) (h : Ground f) (p : Production f)
    {r : CausalAccount f} {body : X} (ev : BodyEvidence o p r body K)
    {concepts : Concepts f p.express C} (order : Order f H Act) (real : Realizes p order)
    (laws : DatedLaws q) (d : Dating i q) (e : ExplanationBy concepts) (pass : Passage concepts)
    (mental : ∀ z, ModeWithGap q z → ¬ Substance f (i.idea z) ∧ p.express (i.idea z) i.thought)
    (analysis : FiniteAnalysis f (fun z => z = body ∨ z = i.idea body))
    (atTime : W → T) (calendar : ∀ v, q.present body v (atTime v) ↔ f.holds v body)
    (select : ∀ v, ¬ f.holds v body → SourceChoice i q o.now (atTime o.now) v (atTime v))
    (live : LiveAt q o.now (atTime o.now)) :
    o.subject = body ∧ First o.toActivity (i.idea body) ∧
    ∃ g, Root f g ∧ f.has g i.thought ∧
      f.inside (i.idea body) g ∧ f.inside (i.idea (i.idea body)) g ∧
      (∀ u, Actual order u (i.idea body) ∧ Actual order u (i.idea (i.idea body))) ∧
      SecondOrder.Paired d e g o.now (atTime o.now) body := by
  obtain ⟨_,eq,_,now,mode,_⟩ := byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  obtain ⟨y,first,_,identity,_⟩ := focused h o.toActivity o.a3 o.focus o.absent
  rw [eq] at identity
  obtain ⟨v,gone⟩ := o.absent
  rw [eq] at gone
  obtain ⟨g,rooted,paired⟩ := SecondOrder.paired (p := p) h laws d e pass
    (fun z gap _ _ => mental z gap) (select v gone) analysis live mode
    (mt (calendar v).mp gone) ((calendar o.now).mpr now)
  obtain ⟨s,other,attr,all⟩ := ideasInOrder h p order real i
  rw [rooted.1.2 s other.1.1.1] at attr all
  exact ⟨eq,identity ▸ first,g,rooted,attr,(all body).1,(all (i.idea body)).1,
    fun u => ⟨(all body).2.2 u,(all (i.idea body)).2.2 u⟩,paired⟩

end Ethica.Proofs.II
