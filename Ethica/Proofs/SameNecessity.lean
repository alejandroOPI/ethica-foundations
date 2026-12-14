import Ethica.Proofs.Participation
import Ethica.Proofs.FullAccount

namespace Ethica.Proofs.II.SameNecessity

open I

variable {X A W H Act K T V O D : Type} {f : Frame X A W} {i : Ideas f}
  {t : History f H Act} {l : Mechanism f Act K D} {p : Production f}
  {m : Mind i} {j : Judgment H O V} {q : Scope f T} {e : X}
  {seen : X × K → Prop} (h : Ground f) (op : Operation p t l)

/-- Ask only for records of other ideas prior to the idea being
explained. Neither the target nor arbitrary further things are read. -/
def prior (m : Mind i) (q : Scope f T) (e z : X) :=
  z ≠ m.subject ∧ z ≠ e ∧ ModeWithGap q z ∧ PartII.Path f.cause (i.idea z) (i.idea e)

def together (m : Mind i) (q : Scope f T) (e : X) (j : Judgment H O V)
    (t : History f H Act) (l : Mechanism f Act K D) (seen : X × K → Prop) (w : H) :=
  (j.signal w, fun z : {z // prior m q e z} => record t l seen w (i.idea z.val))

include h op in
theorem byPrior (a : Access m j q t l seen e) :
    PartII.Determines (together m q e j t l seen) j.reality := by
  intro w v same
  apply Classical.byContradiction
  intro diff
  obtain ⟨z,other,ne,finite,chain,missing⟩ := beyond h op a (congrArg Prod.fst same) diff
  exact missing (congrFun (congrArg Prod.snd same) ⟨z,other,ne,finite,chain⟩)

include h op in
/-- In the very pair defeating the observer, both acts are uniquely
determined within their own histories. Their determining inputs must
differ. The limitation is on the observer's access to the difference. -/
theorem privateGap (a : Access m j q t l seen e) (w : H) :
    ¬ Profiles.Settled j.signal j.reality w ↔
      ∃ v, j.signal w = j.signal v ∧ j.reality w ≠ j.reality v ∧
        AnotherIdea m q t l seen e w v ∧ ¬ SameInputs t l w v (i.idea e) ∧
        ∃ g, Root f g ∧ ∃ left right, left ≠ right ∧
          DeterminesAction t w g (i.idea e) left ∧ DeterminesAction t v g (i.idea e) right := by
  constructor
  · intro gap
    obtain ⟨v,same,diff⟩ := Profiles.unsettled.mp gap
    obtain ⟨g,r,act,all,transfer,_⟩ := actionReport (O := O) h p op i
    obtain ⟨read,real⟩ := a.meaning
    have ne : act w e ≠ act v e := fun eq => diff
      ((real w _ (all w e).1.1).trans ((congrArg read eq).trans (real v _ (all v e).1.1).symm))
    exact ⟨v,same,diff,beyond h op a same diff,fun eq => ne (transfer w v e eq),
      g,r,act w e,act v e,ne,all w e,all v e⟩
  · rintro ⟨v,same,diff,_⟩ known
    exact diff (known v same)

include h op in
/-- Recoverability of the expressed content only needs agreement
after reading the act. Some differences of input may be irrelevant. -/
theorem contentIff (meaning : ExpressedAt t (i.idea e) j.reality) (w : H) :
    Profiles.Settled j.signal j.reality w ↔
      ∀ v, j.signal w = j.signal v → ¬ SameInputs t l w v (i.idea e) →
        j.reality w = j.reality v := by
  constructor
  · exact fun known v eq _ => known v eq
  intro cases v eq
  by_cases same : SameInputs t l w v (i.idea e)
  · obtain ⟨_,_,act,all,transfer,_⟩ := actionReport (O := O) h p op i
    obtain ⟨read,real⟩ := meaning
    exact (real w _ (all w e).1.1).trans
      ((congrArg read (transfer w v e same)).trans (real v _ (all v e).1.1).symm)
  · exact cases v eq same

end Ethica.Proofs.II.SameNecessity

namespace Ethica.Proofs.II

open I SameNecessity

variable {X A W H Act K T V O D C : Type} {f : Frame X A W} {i : Ideas f}
  {t : History f H Act} {l : Mechanism f Act K D} {p : Production f}
  {m : Mind i} {j : Judgment H O V} {q : Scope f T} {e : X}
  {seen : X × K → Prop} {basis : Concepts f p.express C}

/-- II.36. Fix a single law, shared by every idea regardless of the
private view. Distinguish the agreement of an idea with its object,
the determination of an act, and access to what the act expresses. -/
theorem byTotalOperation (h : Ground f) (op : Operation p t l)
    (pass : Passage basis) (why : ExplanationBy basis)
    (mental : ∀ x, ¬ Substance f (i.idea x) ∧ p.express (i.idea x) i.thought)
    (analysis : FiniteAnalysis f (fun _ => True)) (access : Access m j q t l seen e) :
    (∃ g, Root f g ∧ ∀ x, f.inside (i.idea x) g ∧ Referral.Agreement i (i.idea x) x ∧
      f.cause g (i.idea x) ∧ (∀ role, why.via role (i.idea x) ↔ role = .inl i.thought) ∧
      (∀ w, ∃ a, DeterminesAction t w g (i.idea x) a) ∧
      ∀ w v a b, t.acts w (i.idea x) a → t.acts v (i.idea x) b →
        SameInputs t l w v (i.idea x) → a = b) ∧
    PartII.Determines (together m q e j t l seen) j.reality ∧
    ∀ w, ¬ Profiles.Settled j.signal j.reality w →
      ∃ v, j.signal w = j.signal v ∧ j.reality w ≠ j.reality v ∧
        AnotherIdea m q t l seen e w v ∧ ¬ SameInputs t l w v (i.idea e) := by
  obtain ⟨g,rt,all⟩ := p32 h i analysis
  obtain ⟨u,ru,roles⟩ := fromRoles h p.articulate p.efficacy basis pass why
  obtain ⟨v,rv,acts⟩ := I.totalOperation h p op
  rw [rt.1.2 _ ru.1.1.1] at roles
  rw [rt.1.2 _ rv.1.1.1] at acts
  refine ⟨⟨g,rt,fun x => ?_⟩,byPrior h op access,fun w gap => ?_⟩
  · obtain ⟨cause,unique⟩ := roles _ _ (mental x).1 (mental x).2
    have eq := (all (i.idea x)).2.1
    rw [i.faithful] at eq
    refine ⟨(all _).1,eq,cause,unique,fun w => (acts w _).2,?_⟩
    intro w v a b left right same
    have source := (rt.1.2 _ (t.divine w).1).trans (rt.1.2 _ (t.divine v).1).symm
    obtain ⟨_,given,uniqueAct⟩ := (acts w (i.idea x)).2
    have also := I.completeCause op.law given v source same
    obtain ⟨_,_,only⟩ := (acts v (i.idea x)).2
    exact (uniqueAct _ left).trans ((only _ also.1).trans (only _ right).symm)
  · obtain ⟨v,same,diff,other,inputs,_⟩ := (privateGap h op access w).mp gap
    exact ⟨v,same,diff,other,inputs⟩

end Ethica.Proofs.II
