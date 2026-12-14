import Ethica.Proofs.LimitTests
import Ethica.Proofs.SourceRolesTests
import Ethica.Proofs.CompositeMindTests
import Ethica.Proofs.CompositeActivity
import Ethica.Proofs.LocalKindsTests
import Ethica.Proofs.JudgmentTests

namespace Ethica.Proofs.I.TextualLimits
variable {X A W T : Type} {f : Frame X A W}

/-- I.16 and I.35. Requiring every expression to transmit the
source's presence has a precise consequence when expression covers
every individual. The converse requires no causal assumptions. -/
theorem transmission (h : Ground f) (p : Production f) :
    ∃ g, Root f g ∧ (∀ x, Follows p g x ∧ f.cause g x) ∧
    ((∀ a x, f.has g a → p.express x a → ∀ w, f.holds w g → f.holds w x) ↔
      ∀ x, Necessary f x) := by
  obtain ⟨g,r,live,coverage,_⟩ := p16 h p.express
  have all := coverage.mp p.articulate
  refine ⟨g,r,?_,?_,fun every _ x _ _ w _ => every x w⟩
  · intro x
    obtain ⟨a,has,hit⟩ := all x
    exact ⟨all x,p.efficacy g x a r.1.1.1 has hit⟩
  intro send x w
  obtain ⟨a,has,hit⟩ := all x
  exact send a x has hit w (live w)

open Witness ScopeTests
theorem varying :
    Ground frame ∧ Distinctive production.express ∧
    (∀ x, Follows production 0 x ∧ frame.cause 0 x) ∧ ¬ Necessary frame 1 := by
  obtain ⟨g,r,all,_⟩ := transmission ground production
  rw [only r.1.1.1] at all
  exact ⟨ground,privateEffects,all,fun live => (live false).elim (by decide) Bool.false_ne_true⟩

/-- I.23. Even add absence of a same-kind limiter to uninterrupted
dated presence. There is a direct member of the kind. The missing
law would turn separation by closed sets into a limit. -/
theorem rotation :
    let q := alternating true
    Ground frame ∧ DatedLaws q ∧ Origin q ∧ (∀ w t, LiveAt q w t) ∧
    ModeOf frame 3 0 ∧ Unbounded q 3 ∧
    ¬ Limited frame LimitTests.kind 0 3 ∧ SeparatesLimits q LimitTests.kind ∧
    (∃ y, LimitTests.kind y 0 ∧ q.direct 0 y) ∧
    ¬ RecordsLimits q LimitTests.kind ∧ ¬ FromNature q 0 3 ∧
    ¬ ((∃ a, q.direct a 3) ∨ ∃ y, Link q y 3 ∧ Unbounded q y) := by
  intro q
  obtain ⟨h,laws,orig,active,m,always,fail⟩ := rotatingSources
  have sep : SeparatesLimits q LimitTests.kind := fun _ _ _ _ _ _ bad => False.elim bad
  have seed : ∃ y, LimitTests.kind y 0 ∧ q.direct 0 y := ⟨6,⟨by decide,rfl⟩,Nat.le_refl _⟩
  have inf : ¬ Limited frame LimitTests.kind 0 3 := fun ⟨_,_,_,_,bad⟩ => bad
  have no : ¬ FromNature q 0 3 := by
    intro force
    obtain ⟨_,a,_,_,direct|⟨y,_,link,prev⟩⟩ := p23 h q m force
    · exact fail (.inl ⟨a,direct⟩)
    · exact fail (.inr ⟨y,link,prev.2.2 laws⟩)
  exact ⟨h,laws,orig,active,m,always,inf,sep,seed,
    fun recs => no (viaLimit h sep recs m ⟨by decide,rfl⟩ seed inf).2.1,no,fail⟩

end Ethica.Proofs.I.TextualLimits

namespace Ethica.Proofs.II.TextualLimits
open I PartII
variable {X A W S K V J T U : Type} {f : Frame X A W} {i : Ideas f}

section Roles
open EssenceProduction ProductiveNames SourceRoles FormationTests
variable {N C : Type} {p : Production f} {book : Account p N}
  {d : Concepts f p.express C} {x : X} {a : A}

/-- II.5–6. Require every cause to supply some possible explanatory
attribute of the effect. Under Alone this amounts exactly to every
cause expressing the unique channel. -/
theorem channelCost (only : Alone book d x a) :
    (∀ y, f.cause y x → ∃ b, p.express y b ∧ ∃ r : Roles d, r.via (.inl b) x) ↔
    ∀ y, f.cause y x → p.express y a := by
  constructor
  · intro links y edge
    obtain ⟨b,supply,role⟩ := links y edge
    have eq : b = a := Sum.inl.inj ((only.2.2.1 _).mp role)
    exact eq ▸ supply
  exact fun provide y edge => ⟨a,provide y edge,(only.2.2.1 _).mpr rfl⟩

theorem crossChannel :
    Alone FormationTests.book concepts 2 0 ∧ mental 2 ∧ object 2 = 1 ∧ frame.cause (object 2) 2 ∧
    ¬ system.express (object 2) 0 ∧
    ¬ (∀ y, frame.cause y 2 → ∃ b, system.express y b ∧
      ∃ r : Roles concepts, r.via (.inl b) 2) := by
  have only : Alone FormationTests.book concepts 2 0 := (SourceRolesTests.allModes.2 2 (by decide)).1
  have edge : frame.cause (object 2) 2 := .inr ⟨by decide,.inr (.inl rfl)⟩
  have no : ¬ system.express (object 2) 0 := by
    rintro (h|h) <;> exact absurd h (by decide)
  exact ⟨only,.inr rfl,by decide,edge,no,fun links => no ((channelCost only).mp links _ edge)⟩
end Roles

section Parts
open IdeaParts CompositeActivity
/-- II.15. Take as parts only the designated components and their
children, not every explanatory ancestor. The interpretation is to
admit these proper contents as acts. No perception of them follows. -/
def member (i : Ideas f) (xs : J → X) (ys : J → K → X) (z : X) :=
  ∃ j, z = i.idea (xs j) ∨ ∃ k, z = i.idea (ys j k)

theorem includeParts (o : Observer i V) (r : CausalAccount f) {p : Production f}
    {xs : J → X} {ys : J → K → X}
    (top : Composite p i o.now (i.idea o.subject) xs)
    (sub : ∀ j, Composite p i o.now (i.idea (xs j)) (ys j)) :
    ∃ m : Activity i, m.now = o.now ∧ A3 m ∧ First m (i.idea o.subject) ∧
      (∀ z, m.act z ↔ (mind o r).act z ∨ member i xs ys z) ∧
      ∀ z, member i xs ys z → m.act z ∧ Strict i z (i.idea o.subject) ∧ ¬ o.act z := by
  let a := mind o r
  obtain ⟨a3,first,_⟩ := preserves o r
  have pieces (z) (hz : member i xs ys z) :
      f.holds o.now z ∧ Strict i z (i.idea o.subject) ∧ i.idea (i.object z) = z := by
    obtain ⟨_,_,_,all⟩ := top.2.2.2
    obtain ⟨j,rfl|⟨k,rfl⟩⟩ := hz
    · exact ⟨(all j).2.1,(all j).2.2,congrArg i.idea (i.faithful _)⟩
    obtain ⟨_,_,_,kids⟩ := (sub j).2.2.2
    exact ⟨(kids k).2.1,(kids k).2.2.trans (all j).2.2,congrArg i.idea (i.faithful _)⟩
  let m : Activity i := {
    act := fun z => a.act z ∨ member i xs ys z
    before := fun y z => (a.act y ∧ a.act z ∧ a.before y z) ∨
      (y = i.idea o.subject ∧ ¬ a.act z)
    asymmetric := by
      rintro y z (⟨u,v,b⟩|⟨rfl,no⟩) (⟨s,t,c⟩|⟨rfl,bad⟩)
      · exact a.asymmetric _ _ b c
      · exact bad u
      · exact no s
      · exact no first.1
    thinking := ⟨_,.inl first.1⟩
    now := o.now
    actual := fun z h => h.elim (a.actual z) (fun mem => (pieces z mem).1)
    fidelity := o.fidelity }
  refine ⟨m,rfl,?_,⟨.inl first.1,?_⟩,fun _ => Iff.rfl,?_⟩
  · rintro z (old|mem) no
    · obtain ⟨u,act,prior⟩ := a3 z old no
      exact ⟨u,.inl act,.inl ⟨act,old,prior⟩⟩
    exact (no (pieces z mem).2.2).elim
  · intro z _
    by_cases old : a.act z
    · exact (first.2 z old).imp_right fun b => .inl ⟨first.1,old,b⟩
    exact .inr (.inr ⟨rfl,old⟩)
  intro z mem
  obtain ⟨_,lt,eq⟩ := pieces z mem
  refine ⟨.inr mem,lt,fun old => ?_⟩
  have named : o.act (i.idea (i.object z)) := by rw [eq]; exact old
  have same := eq.symm.trans (congrArg i.idea (o.focus _ named))
  rw [same] at lt
  exact lt.2.1 lt.1

open CompositeMindTests IdeaPartTests in
theorem sharedPart :
    ∃ m : Activity ideas, First m 12 ∧ m.act 16 ∧ m.act 17 ∧ m.act 18 ∧ m.act 13 ∧
      Strict ideas 18 16 ∧ Strict ideas 18 17 ∧ Strict ideas 18 12 ∧
      ¬ observer.sees 16 ∧ ¬ observer.sees 17 ∧ ¬ m.act 10 := by
  obtain ⟨_,main,sub,_,unseen,_⟩ := integrated
  obtain ⟨m,_,_,first,acts,parts⟩ := includeParts observer account main sub
  obtain ⟨_,_,_,left⟩ := (sub false).2.2.2
  obtain ⟨_,_,_,right⟩ := (sub true).2.2.2
  have event := (p12Composite observer foundation registered 2 rfl 3
    (Or.inl ⟨Or.inl rfl,rfl⟩)).2.2
  have shared := parts 18 ⟨false,.inr ⟨true,rfl⟩⟩
  refine ⟨m,first,(parts 16 ⟨false,.inl rfl⟩).1,(parts 17 ⟨true,.inl rfl⟩).1,
    shared.1,(acts 13).mpr (.inl event),(left true).2.2,(right false).2.2,shared.2.1,
    unseen false,unseen true,fun h => ?_⟩
  rcases (acts _).mp h with (old|⟨x,e,tr,eq⟩)|⟨j,h|⟨k,h⟩⟩
  · exact (by decide : (10 : Nat) ≠ 12) old
  · change 10 = e + 10 at eq
    cases tr with
    | input _ hit _ =>
      obtain ⟨req,rule,use,_⟩ := hit
      have nonzero := account.external _ _ rule _ use
      have edge := account.produces _ _ rule _ use
      have only := source.2 _ (foundation.cognition _ _ (show world.cause x 0 by
        rw [show e = 0 by omega] at edge; exact edge))
      exact nonzero (by omega)
    | @reflect z u _ _ _ _ => change 10 = u + 10 + 10 at eq; omega
  · cases j <;> revert h <;> decide
  · cases j <;> cases k <;> revert h <;> decide
end Parts

open CommonFeatures Profiles in
/-- II.38. Quantify over all views which register this encounter.
The coarsest such view records only its occurrence. -/
theorem everyView {r : CausalAccount f} {body x e : X} {w : W}
    {part : X → X → Prop} {region : W → X → Prop} {feature : W → X → S}
    (response : Response r body x e part feature T) (common : Common f part region feature)
    (members : ∀ v, Joint r body x e v → region v body ∧ region v x)
    (here : Joint r body x e w) :
    uniqueAt response w ↔ ∀ (D : Type) (view : W → D),
      (∀ v, view w = view v → Joint r body x e v) →
      Settled view (fun v => feature v body) w := by
  rw [markIff response common members here]
  constructor
  · exact fun known _ _ sees v eq => known v (propext (iff_of_true here (sees v eq)))
  exact fun all => all Prop (Joint r body x e) (fun _ eq => Eq.mp eq here)

section Routes
open LocalKinds EncounterJudgment
variable {b : EvidenceBook i S K} {stock : K → Prop} {domains : U → S → Prop}
  {s : S} {kind : Kind} {target : S → V}

/-- Confine the test to the very stock used by the route. Under
correct coding, excluding first-kind discrimination is equivalent to
having another live answer on that stock whenever the route is first-kind. -/
theorem ownStock (h : Ground f) (route : LocalKinds.Origin b stock domains s kind target)
    (ok : sound b (· = stock) s) :
    (distinguishesAt b (· = stock) s target ↔ kind ≠ .imagination) ↔
    (kind = .imagination → ∃ t, b.agrees s t stock ∧ target s ≠ target t) := by
  rw [distinctionIff ok]
  constructor
  · intro iff first
    apply Classical.byContradiction
    intro no
    exact iff.mp ⟨stock,rfl,fun t same =>
      Classical.byContradiction fun ne => no ⟨t,same,ne⟩⟩ first
  intro gap
  refine ⟨?_,fun higher => ⟨stock,rfl,route.fixed h higher⟩⟩
  rintro ⟨_,rfl,fixed⟩ first
  obtain ⟨t,same,ne⟩ := gap first
  exact ne (fixed t same)

open Merchants Tests PrivationTests in
theorem recipe :
    Provenance sheet allTerms byFirst .imagination fourth ∧
    ¬ Provenance sheet allTerms byFirst .reason fourth ∧
    ∀ w, distinguishesAt sheet (· = allTerms) w fourth := by
  refine ⟨withoutProof.1,withoutProof.2.1,fun w => ?_⟩
  apply (distinctionIff (ofParallel sheet _ w (soundWorld higher) (faithfulBook terms))).mpr
  exact ⟨allTerms,rfl,fun t same =>
    (solves w).trans ((congrArg calculate (funext fun k => same k trivial)).trans (solves t).symm)⟩
end Routes

section Tokens
variable {a : Acts i T S}
/-- II.49 without a higher-kind or even a truth condition. Opposite
signs need only be ruled out when the two tokens occur together.
At an exact test of the idea, Decides makes the idea itself a token. -/
theorem allKinds (req : a.RequiresIdea) (separate : DistinctPasts f)
    (tests : a.tested) (analysis : FiniteAnalysis f a.subjectIdeas) :
    (∀ v, a.will v → v = i.idea (a.topic v)) ↔
    a.Decides ∧ a.IndividuatesActs ∧
      ∀ u v, a.will u → a.will v → a.topic u = a.topic v →
        ∀ d, a.present d u → a.present d v → a.affirms u = a.affirms v := by
  constructor
  · intro eq
    have one : ∀ u v, a.will u → a.will v → a.topic u = a.topic v → u = v :=
      fun u v hu hv same => (eq u hu).trans ((congrArg i.idea same).trans (eq v hv).symm)
    exact ⟨fun v hv _ live => ⟨v,hv,rfl,eq v hv ▸ live⟩,
      fun u v hu hv same _ => one u v hu hv same,
      fun u v hu hv same _ _ _ => congrArg a.affirms (one u v hu hv same)⟩
  rintro ⟨decides,unique,agree⟩ v will
  obtain ⟨act,same⟩ := a.ideaAnswers req decides separate tests analysis will
  obtain ⟨d,reads⟩ := (tests v will).1
  have live := (reads v).mpr (.self _)
  exact unique v _ will act same.symm (agree v _ will act same.symm (.inr d)
    live (req v will _ live))

open VerdictTests Tests in
/-- The external question is the existence of the imagined horse.
At topic zero the affirmative token represents the attribution, and
is mistaken about existence. This tests compatibility, not a derivation
of the sign from the external fact. -/
theorem imaginative :
    let a := intrinsic false
    Provenance book core domains .imagination Prod.snd ∧
    book.mistaken visible (· = 9) false (fun s => s.2 = true) dream ∧
    (∀ d, a.present d (ideas.idea 0) → ∀ sign,
      (∃ v, a.will v ∧ a.topic v = 0 ∧ a.present d v ∧ a.affirms v = sign) ↔
        book.verdict visible Prod.snd dream False sign) ∧
    (∀ v, a.will v → v = ideas.idea (a.topic v)) ∧
    a.will 3 ∧ a.affirms 3 ≠ dream.2 ∧ a.present (.inr 3) 3 := by
  intro a
  have route : Provenance book core domains .imagination Prod.snd :=
    .experience _ false rfl (fun _ x => x = 1 ∨ x = 2) (fun _ _ => False) 0
      (fun s => .contact (by change readings s false = 1 ∨ readings s false = 2
                             simp [readings]))
  obtain ⟨_,yes,mistake,_⟩ := wingedHorse
  have answers : a.Decides := by
    intro v _ _ here
    exact ⟨_,.inl ⟨a.topic v,rfl⟩,decodes (Nat.zero_le 1) _,here⟩
  have single : a.IndividuatesActs := by
    rintro u v (hu|⟨no,_⟩) (hv|⟨bad,_⟩) <;> try contradiction
    exact unique (Nat.zero_le 1) u v hu hv
  have ids := (allKinds (intrinsicA3 false) distinct (tested false)
    (narrowAnalysis full (fun _ _ => trivial))).mpr
      ⟨answers,single,fun _ _ _ _ same _ _ _ => congrArg verdict same⟩
  have three : a.will 3 := .inl ⟨0,rfl⟩
  refine ⟨route,mistake,?_,ids,three,by decide,Involves.self _⟩
  intro d here sign
  constructor
  · rintro ⟨v,_,same,_,rfl⟩
    have eq : a.affirms v = true := congrArg verdict same
    rw [eq]
    exact yes
  · intro answer
    cases sign
    · exact (yes.1 answer).elim
    · exact ⟨3,three,rfl,here,rfl⟩
end Tokens
end Ethica.Proofs.II.TextualLimits
