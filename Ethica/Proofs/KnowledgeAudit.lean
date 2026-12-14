import Ethica.Proofs.DurationCalendars
import Ethica.Proofs.JointPerception
import Ethica.Proofs.VolitionKnowledge

namespace Ethica.Proofs.II.KnowledgeAudit
open I PartII EncounterJudgment
variable {X A W S K V U L D Act T : Type} {f : Frame X A W} {i : Ideas f}
  {b : EvidenceBook i S K} {s : S} {stock : K → Prop}
  {can : (K → Prop) → Prop} {issue : S → Bool} {notice : Prop}

/-- The local price of treating all usable stocks as sound is
exactly that none of them can exclude the very case at hand. -/
theorem soundIff : sound b can s ↔ ¬ b.excluded can (· = s) s := by
  constructor
  · rintro ok ⟨ks,use,no⟩
    exact no s (ok ks use) rfl
  intro live ks use k mem
  apply Classical.byContradiction
  intro bad
  exact live ⟨ks,use,fun t same eq => bad (eq ▸ same k mem)⟩

/-- A candidate survives every available refutation exactly if
it is the correct answer, provided some accessible information
settles the issue. Decoding works in either presentation. -/
theorem answer (r : ModeIdentity.Reading f) (ok : sound b can s)
    {question : S → V} (settled : decisive b can s question) (candidate : V) :
    (¬ ∃ ks, can ks ∧ ∀ t, (∀ k, ks k → r.object (ModeIdentity.recode r b s k) =
      b.about t k) → question t ≠ candidate) ↔ candidate = question s := by
  rw [← ModeIdentity.excludes r b can (fun t => question t = candidate) s]
  refine ⟨answerAt b can s ok settled,?_⟩
  rintro rfl ⟨ks,use,no⟩
  exact no s (ok ks use) rfl

/-- A conflict is witnessed precisely when a selected stock fails to
settle the issue. The mind may still fail to notice that conflict. -/
theorem conflictIff : b.conflict issue s stock ↔
    ¬ Profiles.Settled (b.view stock) issue s := by
  constructor
  · rintro ⟨u,v,one,two,ne⟩ fixed
    exact ne ((fixed u ((b.viewIff _ _ _).mpr one)).symm.trans
      (fixed v ((b.viewIff _ _ _).mpr two)))
  intro miss
  apply Classical.byContradiction
  intro none
  exact miss fun t same => Classical.byContradiction fun diff =>
    none ⟨s,t,fun _ _ => rfl,(b.viewIff _ _ _).mp same,diff⟩

/-- The verdict of II.49 uses just the settlement delivered by a
higher route. Neither a mode name nor global causal analysis enters. -/
theorem verdict (ok : sound b can s) (use : can stock)
    (fixed : Profiles.Settled (b.view stock) issue s)
    (noticed : notice → b.conflict issue s stock) (sign : Bool) :
    b.verdict can issue s notice sign ↔ issue s = sign := by
  have quiet : ¬ notice := fun h => conflictIff.mp (noticed h) fixed
  have clear : decisive b can s issue :=
    ⟨stock,use,fun t eq => fixed t ((b.viewIff _ _ _).mpr eq)⟩
  have denied : b.excluded can (fun u => issue u = true) s ↔ issue s = false := by
    constructor
    · rintro ⟨ks,allow,no⟩
      exact Bool.eq_false_iff.mpr (no s (ok ks allow))
    intro neg
    exact Classical.byContradiction fun survives =>
      (Ne.symm Bool.false_ne_true) ((answerAt b can s ok clear survives).trans neg)
  cases sign <;> simp [EvidenceBook.verdict,denied,quiet]

/-- II.41–43. Under any recoding of the current entries, every
trial left open by the stock has the same verdict. This transfers
the consequence of a route, without constructing a second observer. -/
theorem reflect (r : ModeIdentity.Reading f) (h : Ground f)
    {domains : U → S → Prop} {kind : Kind}
    (route : LocalKinds.Origin b stock domains s kind issue)
    (high : kind ≠ .imagination) (use : can stock) (ok : sound b can s)
    (noticed : notice → b.conflict issue s stock) (sign : Bool) :
    b.verdict can issue s notice sign ↔
      ∀ t, (∀ k, stock k → r.object (ModeIdentity.recode r b s k) =
        b.about t k) → issue t = sign := by
  have fixed := route.fixed h high
  rw [verdict ok use (fun t eq => fixed t ((b.viewIff _ _ _).mp eq)) noticed]
  simp only [ModeIdentity.recode,r.faithful]
  refine ⟨fun eq t same => (fixed t ?_).symm.trans eq,fun all => all s (ok stock use)⟩
  exact fun k mem => (ok stock use k mem).symm.trans (same k mem)

/-- II.40 supplies a route to a settled answer independent of the
classification into kinds. Recovering the restricted record suffices.
No assumption that the stock recovers the entire view is needed. -/
theorem byRecord (h : Ground f) {p : Production f}
    {t : History f S Act} {l : Mechanism f Act L D}
    (op : Operation p t l) {mind e : X} {visible : L → Prop}
    (adequate : SourceClosure.adequate l.uses mind visible e)
    (reads : ∀ v, b.agrees s v stock →
      let seen := fun z : X × L => z.1 = mind ∧ visible z.2
      record t l seen s = record t l seen v)
    (read : Act → Bool) (expressed : ∀ v a, t.acts v e a → issue v = read a) :
    Profiles.Settled (b.view stock) issue s := by
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  intro v same
  obtain ⟨a,left,_⟩ := (all s e).2
  obtain ⟨c,right,_⟩ := (all v e).2
  have eq := ((SourceClosure.operationalIff h p l.causal mind visible e).mp adequate).2
    t l rfl op s v (reads v ((b.viewIff _ _ _).mp same)) a c left.1 right.1
  exact (expressed _ _ left.1).trans ((congrArg read eq).trans (expressed _ _ right.1).symm)

section Will
variable {a : Acts i T S} (d : Deliberation a b U)

/-- The tests in the identity clause already witness conceivability. -/
theorem conceivable (tests : a.tested) (v : X) (will : a.will v) :
    ∃ t, a.conceived t v := by
  obtain ⟨t,reads⟩ := (tests v will).1
  exact ⟨t,(reads v).mpr (.self _)⟩

/-- Each meaningful reading need only give the same answer. Exact
agreement of intrinsic entries is one sufficient route via II.41. -/
theorem agreement {x : X} (study : d.studies x) {u v : S}
    (left : a.meaning x u) (right : a.meaning x v) :
    a.question x u = a.question x v :=
  (d.route _ study).clear (d.higher _ study) u v
    ((b.viewIff _ _ _).mpr (d.common _ u v left right))

/-- A local alternative to II.49. For tested acts, coherent answers
and identity conditional on individuation follow without assuming
distinct causal pasts, finite analysis, or separate conceivability. -/
theorem identity (a3 : a.RequiresIdea) (tests : a.tested)
    (ok : ∀ t x, d.studies x → a.present t (i.idea x) →
      sound b (d.can t x) (d.sample t x))
    (order : ∀ v, a.will v → ∀ x, Involves f (i.idea (a.topic v)) x →
      Involves f x (i.idea (a.topic v)) → x = i.idea (a.topic v)) :
    a.Coherent ∧ a.Decides ∧
    (a.IndividuatesActs ↔ ∀ v, a.will v → v = i.idea (a.topic v)) := by
  have answers t x (study : d.studies x) (here : a.present t (i.idea x)) sign :=
    (d.response t x study here sign).trans (verdict (ok t x study here) (d.usable t x)
      ((d.route x study).clear (d.higher x study) _) (d.sound t x) sign)
  have choose : a.Decides := by
    intro v will t here
    obtain ⟨u,act,same,live,_⟩ := (answers t _ (d.includes v will) here _).mpr rfl
    exact ⟨u,act,same,live⟩
  have coherent : a.Coherent := by
    constructor
    · intro v will
      obtain ⟨t,live⟩ := conceivable tests v will
      exact ⟨_,d.fits _ _ (a3 _ will (.inr t) live)⟩
    intro v will s fits
    obtain ⟨t,live⟩ := conceivable tests v will
    have here := a3 _ will (.inr t) live
    exact (agreement d (d.includes v will) fits (d.fits _ _ here)).trans
      ((answers _ _ (d.includes v will) here _).mp ⟨v,will,rfl,live,rfl⟩)
  refine ⟨coherent,choose,?_,?_⟩
  · intro unique v will
    have both := (a.essenceIff a3 coherent unique).mpr choose v will
    have pair := a.reciprocal (tests v will).1 (tests v will).2 both
    exact order _ will _ pair.2.1 pair.2.2
  intro all u v left right same _
  exact (all _ left).trans ((congrArg i.idea same).trans (all _ right).symm)

end Will

section Transport
open SourceClosure

/-- A change of test names preserves the entire derivation if all
predecessors of a represented test remain represented. There is no
need for a bijection on the ambient carriers. -/
theorem transport {N M : Type} {uses : N → N → Prop} {other : M → M → Prop}
    {base : N → Prop} {seen : M → Prop} (name : N → M)
    (observed : ∀ x, base x ↔ seen (name x))
    (edges : ∀ x y, uses x y ↔ other (name x) (name y))
    (closed : ∀ y z, other z (name y) → ∃ x, z = name x) (x : N) :
    Derivation uses base x ↔ Derivation other seen (name x) := by
  constructor
  · intro tree
    induction tree with
    | given h => exact .given ((observed _).mp h)
    | @infer y live _ ih =>
      obtain ⟨u,edge⟩ := live
      refine .infer ⟨name u,(edges _ _).mp edge⟩ ?_
      intro z e
      obtain ⟨v,rfl⟩ := closed y z e
      exact ih v ((edges _ _).mpr e)
  intro tree
  generalize eq : name x = z at tree
  induction tree generalizing x with
  | given h => exact .given ((observed _).mpr (eq.symm ▸ h))
  | infer live _ ih =>
    subst_vars
    obtain ⟨u,edge⟩ := live
    obtain ⟨v,rfl⟩ := closed x u edge
    exact .infer ⟨v,(edges _ _).mpr edge⟩
      (fun y e => ih _ ((edges _ _).mp e) y rfl)

/-- II.40. Transport explanatory inputs along either presentation
of ideas, including identity on the very individuals. Causal
parallelism alone does not assert the two graph hypotheses. -/
theorem adequateIff (r : ModeIdentity.Reading f)
    (uses links : X × L → X × L → Prop)
    (edges : ∀ x y, uses x y ↔ links (r.idea x.1,x.2) (r.idea y.1,y.2))
    (closed : ∀ y k z, links z (r.idea y,k) → ∃ x, z.1 = r.idea x)
    (mind e : X) (visible : L → Prop) :
    adequate uses mind visible e ↔ adequate links (r.idea mind) visible (r.idea e) := by
  unfold adequate
  apply forall_congr'
  intro k
  rw [exactTest,branches,exactTest,branches]
  refine transport (fun p => (r.idea p.1,p.2)) ?_ edges ?_ (e,k)
  · intro x
    exact and_congr ⟨congrArg r.idea,fun same => by
      simpa only [r.faithful] using congrArg r.object same⟩ Iff.rfl
  intro y z hit
  obtain ⟨x,name⟩ := closed _ _ _ hit
  exact ⟨(x,z.2),Prod.ext name rfl⟩

open JointFoundation PrivationTests I.Unobserved

/-- Pull back the existing trial inputs along the canonical naming
map. The endpoints are the body and affection in the literal reading. -/
def bodily (x y : Nat × Unit) := Private.links (sight.idea x.1,x.2) (sight.idea y.1,y.2)

theorem bodilyCause (x y : Nat × Unit) (edge : bodily x y) : F.cause x.1 y.1 := by
  change (3*y.1+3 = 9 ∧ 3*x.1+3 = 15) ∨ (15 ≤ 3*y.1+3 ∧ 3*x.1+3 = 3*y.1+3+3) at edge
  exact .inr ⟨by omega,show y.1 < x.1 by omega⟩

theorem diagram (visible : Unit → Prop) :
    adequate bodily (literal.idea 4) visible (literal.idea 2) ↔
      adequate Private.links (sight.idea 4) visible (sight.idea 2) := by
  apply adequateIff (ModeIdentity.named sight) bodily Private.links (fun _ _ => Iff.rfl)
  intro y k z edge
  change (3*y+3 = 9 ∧ z.1 = 15) ∨ (15 ≤ 3*y+3 ∧ z.1 = 3*y+3+3) at edge
  rcases edge with hit|hit
  · exact ⟨4,hit.2⟩
  exact ⟨y+1,show z.1 = 3*(y+1)+3 by omega⟩

/-- Merely renaming the first idea and its event on the old graph
leaves an unexplained terminal input. Transferring the graph restores
both verdicts, including failure when the first test is hidden. -/
theorem switch :
    adequate bodily (literal.idea 4) (fun _ => True) (literal.idea 2) ∧
    ¬ adequate bodily (literal.idea 4) (fun _ => False) (literal.idea 2) ∧
    ¬ adequate Private.links (literal.idea 4) (fun _ => True) (literal.idea 2) := by
  refine ⟨(diagram _).mpr visibility.1,fun yes => visibility.2 ((diagram _).mp yes),?_⟩
  intro yes
  obtain ⟨n,eq,_⟩ := exactTest.mp (yes ()) (fun _ => (2,())) rfl
    (fun _ => .inr ⟨rfl,by rintro ⟨z,e⟩; simp [Private.links] at e⟩)
  exact (by decide : (2 : Nat) ≠ 4) eq

/-- One stock containing the measurement suffices. The same issue
admits an erroneous affirmation when that stock is unavailable. -/
theorem sunVerdict :
    sun.verdict unaided id false False true ∧
    ∀ w sign, sun.verdict both id w False sign ↔ w = sign := by
  classical
  refine ⟨⟨error.1.2,id⟩,?_⟩
  intro w sign
  have fixed : Profiles.Settled (sun.view (· = true)) id w := by
    apply byRecord foundation
      (operation production Private.links Private.off Private.causal Private.atRoot)
      visibility.1 _ (fun a => decide (a ()))
    · intro v a act
      change a = bit Private.links Private.off v 9 at act
      rw [act]
      have yes : bit Private.links Private.off v 9 () ↔ v = true :=
        ⟨And.left,fun ok => ⟨ok,Private.chain⟩⟩
      rw [propext yes]
      cases v <;> simp
    intro v same
    have eq := same true rfl
    change (if w then (8 : Nat) else 7) = (if v then 8 else 7) at eq
    have : w = v := by cases w <;> cases v <;> simp_all
    rw [this]
  exact verdict (LocalKinds.codedHere (fun _ _ _ _ => rfl)) trivial fixed
    (fun no : False => no.elim) sign

end Transport

section Checks
open DurationKnowledge

/-- Every already observed history of a gapped mode admits a completion
with no further exercise of that mode in any world. The completion
preserves the frame, sources, past dates and past idea entries. -/
theorem noRenewal {q : Scope f Nat} (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v t, LiveAt q v t) (d : Dating i q) {x w now}
    (gap : ModeWithGap q x) (here : q.present x w now) :
    ∃ c : Completion d now, c.scope.present x w now ∧
      (∀ v, ¬ c.scope.present x v (now+1)) ∧ ¬ renewal c.scope x w now := by
  obtain ⟨c,limit⟩ := anyEnd (now := now) h laws live d gap.2 now (Nat.le_refl _)
  have current := (c.past w now (Nat.le_refl _) x).mpr here
  have gone (v) : ¬ c.scope.present x v (now+1) :=
    fun later => Nat.not_succ_le_self now ((limit v (now+1) (Nat.le_succ _)).mp later).2
  have small : ModeWithGap c.scope x := ⟨gap.1,fun always => gone w (always _ _)⟩
  refine ⟨c,current,gone,fun again => ?_⟩
  obtain ⟨v,_,future⟩ := extend h c.laws (c.live _ _) small current again _ (Nat.le_succ _)
  exact gone v future

/-- II.39. Closure of membership is the exact uniform condition.
Testing the property of belonging to the region proves necessity.
A given property may agree even outside the region. -/
theorem regionIff (signal : S → V) (region : S → Prop) :
    (∀ s t, region s → signal s = signal t → region t) ↔
      ∀ property : S → Prop, (∀ s t, region s → region t → property s = property t) →
        ∀ s, region s → Profiles.Settled signal property s := by
  refine ⟨fun closed property stable => regionReport signal property region stable closed,?_⟩
  intro all s t inside same
  exact Eq.mp (all region (fun _ _ a c => propext (iff_of_true a c)) s inside t same) inside

/-- II.41. Identifying the entire nature by response tests is exactly
the condition for settling every question about that nature. It is
stronger than identifying one specified consequence. -/
theorem responsesIff (essence : S → V) (response : V → K → D) (tests : K → Prop) :
    (∀ s t, (∀ k, tests k → response (essence s) k = response (essence t) k) →
      essence s = essence t) ↔
      ∀ question : V → Prop, PartII.Determines
        (fun s (k : {k // tests k}) => response (essence s) k.val)
        (fun s => question (essence s)) := by
  refine ⟨fun separate question s t same =>
    congrArg question (separate s t (fun k yes => congrFun same ⟨k,yes⟩)),?_⟩
  intro all s t same
  exact Eq.mp (all (essence s = ·) s t (funext fun k => same _ k.property)) rfl

/-- II.40. A derivation from a family excluding the conclusion
forces a strictly earlier premise on each infinite input path. -/
theorem earlierPremise {l : Mechanism f Act L D} {premise : X → L → Prop}
    {e : X} {key : L} (fresh : ¬ premise e key)
    (tree : SourceClosure.Derivation l.uses
      (fun z => ∃ x, i.idea x = z.1 ∧ premise x z.2) (i.idea e,key)) :
    ConsequentIdeas.follows i l premise e key := by
  intro path start chain
  obtain ⟨n,x,eq,hit⟩ := tree.meets path start (fun n => .inl (chain n))
  cases n with
  | zero =>
    rw [start] at eq hit
    have same : x = e := by simpa only [i.faithful] using congrArg i.object eq
    exact (fresh (same ▸ hit)).elim
  | succ n => exact ⟨n,x,(path (n+1)).2,Prod.ext eq.symm rfl,hit⟩

end Checks

/-- After II.32's analysis and separation, matching an independent
assignment to the past costs precisely decoding every proposed pair
correctly. It cannot be assumed to establish that very decoding. -/
theorem pastIff (h : Ground f) (sep : DistinctPasts f)
    (analysis : FiniteAnalysis f (fun _ => True)) (rep : X → X → Prop) :
    (∀ y x, rep y x → ParallelContent i y x) ↔ ∀ y x, rep y x → i.object y = x := by
  refine ⟨fun all y x hit => (correspondenceIff i h analysis).mpr sep y x (all y x hit),?_⟩
  intro decoded y x hit
  rw [← decoded y x hit]
  exact decodedPast i h analysis y trivial

open LocalKinds
variable {target : S → V} {domains : U → S → Prop} {kind : Kind}

/-- The whole conclusion of II.41 needs no classification of the
prompt as a mode. That classification supports II.35's separate
positive-content result, which is absent from this conclusion. -/
theorem judgmentAt (h : Ground f) (ok : sound b can s)
    (route : LocalKinds.Origin b stock domains s kind target) (use : can stock)
    (P : V → Prop) (prompt : X → Prop) (image : K) :
    let q := fun t => P (target t)
    (kind ≠ .imagination → ∀ a : Prop,
      ¬ b.excluded can (fun t => q t = a) s → a = q s) ∧
    (b.mistaken can prompt image q s ↔ kind = .imagination ∧
      prompt (b.idea s image) ∧ ¬ q s ∧ ¬ decisive b can s q) ∧
    (b.mistaken can prompt image q s → ¬ FullAccount.feature b can s q ∧ b.missing can q s) := by
  intro q
  obtain ⟨right,wrong⟩ := route.judgment h ok use P prompt image
  refine ⟨right,wrong,fun err => ⟨fun hit => err.1.2 ((FullAccount.featureIff b can s ok q).mp hit),
    fun ks allowed => ?_⟩⟩
  exact Classical.byContradiction fun none => err.1.2 ((exclusionAt b can s ok q).mpr
    ⟨ks,allowed,fun t agree yes => none ⟨t,agree,yes⟩⟩)

/-- Without a prompt, what remains of the converse in II.42 is
failure of settlement. A higher route always provides discrimination. -/
theorem unprompted (h : Ground f) (ok : sound b can s)
    (route : LocalKinds.Origin b stock domains s kind target) (use : can stock) :
    (kind ≠ .imagination → distinguishesAt b can s target) ∧
    ((distinguishesAt b can s target ↔ kind ≠ .imagination) ↔
      (kind = .imagination → ¬ decisive b can s target)) := by
  have higher (high : kind ≠ .imagination) : distinguishesAt b can s target :=
    (distinctionIff ok).mpr ⟨stock,use,route.fixed h high⟩
  exact ⟨higher,fun iff first clear => iff.mp ((distinctionIff ok).mpr clear) first,
    fun gap => ⟨fun all first => gap first ((distinctionIff ok).mp all),higher⟩⟩

/-- A clock can track an act exactly at the selected instant while
the act occurs elsewhere in the same world. Use the actual first
idea from II.35 and the dated exercise of the joint construction. -/
theorem offClock :
    let y := PrivationTests.viewer.mind
    (∀ w, JointFoundation.calendar.present y w w ↔ JointFoundation.F.holds w y) ∧
    JointFoundation.calendar.present y false true ∧ ¬ JointFoundation.F.holds false y := by
  refine ⟨fun w => ?_,.inr (.inl rfl),?_⟩
  · change (15 ≤ 1 ∨ w = true ∨ (false = true ∧ 3 ≤ 15)) ↔ ((15 : Nat) = 0 ∨ w = true)
    simp
  · change ¬ ((15 : Nat) = 0 ∨ false = true)
    decide

end Ethica.Proofs.II.KnowledgeAudit
