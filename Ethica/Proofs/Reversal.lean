import Ethica.Proofs.Strength
import Ethica.Proofs.Rehearsing
import Ethica.Proofs.Esteem

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y : Type}

namespace Scene

variable (c : Scene X)

/-- Two successive parts of one change. False is the recovery or
loss of the prior increment. True is the change from the ordinary
baseline. Each part can have a different accompanying idea. -/
def stages (finish : X) (names : Bool → c.a.Entity → Prop) :
    V.Context Bool c.a.Entity c.a.Entity where
  joy b := 0 < (c.transition (if b then c.a.neutral else c.option true)
    (if b then finish else c.a.neutral)).joy
  sadness b := 0 < (c.transition (if b then c.a.neutral else c.option true)
    (if b then finish else c.a.neutral)).pain
  withIdea := names
  presents := Eq

def size (positive : Bool) (x y : X) :=
  if positive then (c.transition x y).joy else (c.transition x y).pain

noncomputable def directedChange (finish : X) (names : Bool → c.a.Entity → Prop)
    (positive : Bool) :=
  amount (fun b => c.size positive (if b then c.a.neutral else c.option true)
    (if b then finish else c.a.neutral))
    ((c.stages finish names).attachment c.object positive) [true,false]

theorem stepIff (finish : X) (names : Bool → c.a.Entity → Prop) (positive b : Bool) :
    (c.stages finish names).attachment c.object positive b ↔
    0 < c.size positive (if b then c.a.neutral else c.option true)
      (if b then finish else c.a.neutral) ∧ names b c.object := by
  cases positive <;> simp [V.Context.attachment,V.Context.hate,V.Context.love,
    V.Context.cause,stages,size]

/-- At a common endpoint both intervals run in the same direction.
The additional change is obtained by subtracting levels. A cause of
one part of the transition need not be a cause of the other. -/
theorem reversal (finish : X) (names : Bool → c.a.Entity → Prop) (positive : Bool)
    (first : 0 < c.size positive (c.option true) c.a.neutral)
    (last : 0 < c.size positive c.a.neutral finish)
    (credit : names true c.object) :
    let initial := c.option true
    let base := c.a.neutral
    let plain := c.size positive base finish
    let whole := c.size positive initial finish
    let extra := c.size positive initial base
    let directed := c.directedChange finish names positive
    whole = plain + extra ∧ plain < whole ∧
    (plain < directed ↔ names false c.object) ∧
    (directed = whole ↔ names false c.object) ∧
    (¬ names false c.object → directed = plain) ∧
    ∀ alt, plain < c.size positive initial alt ↔
      if positive then c.a.mind finish - c.a.mind alt < extra
      else c.a.mind alt - c.a.mind finish < extra := by
  intro initial base plain whole extra directed
  have diff : whole = plain + extra := by
    cases positive <;> simp only [whole,plain,extra,base,initial,size,transition,ite_true,
      Bool.false_eq_true,ite_false] at * <;> omega
  have up : plain < whole := diff.symm ▸ Nat.lt_add_of_pos_right first
  have step := (c.stepIff finish names positive true).mpr ⟨last,credit⟩
  have other := (c.stepIff finish names positive false).trans (and_iff_right first)
  have yes (h : names false c.object) : directed = whole := by
    rw [diff]
    simp only [directed,directedChange,amount,ite_eq_left step,ite_eq_left (other.mpr h),
      ite_true,Bool.false_eq_true,ite_false,Nat.add_zero]
    rfl
  have no (h : ¬ names false c.object) : directed = plain := by
    have absent := mt other.mp h
    simp only [directed,directedChange,amount,ite_eq_left step,ite_eq_right absent,
      ite_true,Nat.add_zero]
    rfl
  refine ⟨diff,up,⟨fun better => Classical.byContradiction fun h =>
    Nat.ne_of_lt better (no h).symm,fun h => (yes h).symm ▸ up⟩,
    ⟨fun eq => Classical.byContradiction fun h =>
      Nat.ne_of_lt up ((no h).symm.trans eq),yes⟩,no,?_⟩
  intro alt
  cases positive <;> simp only [plain,extra,initial,base,size,transition,ite_true,
    Bool.false_eq_true,ite_false] at first last ⊢ <;> omega

end Scene

open Scene

/-- III.38. The loved image formerly supported a pursuit. A new
encounter excludes it and produces a fall even from neutral. -/
theorem endpointLoss (c : Scene X) (prior : (c.attitude (c.option true)).love c.object ())
    (r : Means c) (back : r.analyzed) (route : r.imagined true)
    (finish : X) (fresh : (c.attitude finish).hate c.object ())
    (names : Bool → c.a.Entity → Prop) (credit : names true c.object) :
    let base := c.a.neutral
    let ordinary := c.transition base finish
    let changed := c.transition (c.option true) finish
    let former := c.transition base (c.option true)
    c.affirms ∧ r.tries true ∧
    (c.stages finish names).hate c.object true ∧
    (¬ ∃ b, (c.stages finish names).love c.object b) ∧
    changed.pain = ordinary.pain + former.joy ∧
    (ordinary.pain < c.directedChange finish names false ↔ names false c.object) ∧
    (∀ alt, ordinary.pain < (c.transition (c.option true) alt).pain ↔
      c.a.mind alt - c.a.mind finish < former.joy) ∧
    ∀ earlier, c.a.body (c.option true) < c.a.body earlier →
      changed.pain < (c.transition earlier finish).pain ∧
      ∀ {M : Type} (efforts : Recruitment c M) {p : I.Production c.a.frame},
        Embodiment efforts.life efforts.order p → ∀ {n m},
        Capacity (efforts.engaged true (c.option true)) n →
        Capacity (efforts.engaged true earlier) m →
        (c.attitude earlier).love c.object () ∧
          (n < m ↔ efforts.fresh true (c.option true) earlier) := by
  intro base ordinary changed former
  obtain ⟨keep,joy,_⟩ := lovedOption c _ prior (c.sameActivity _)
  have gain := (c.transitionIff _ _).1.mp joy
  have work := (representedMeans r back true gain route).2
  have was : 0 < former.joy := prior.1
  have now : 0 < ordinary.pain := fresh.1
  have swing := c.reversal finish names false was now credit
  refine ⟨keep,work,(c.stepIff finish names false true).mpr ⟨now,credit⟩,?_,
    swing.1,swing.2.2.1,swing.2.2.2.2.2,?_⟩
  · rintro ⟨(_|_),love⟩
    · have up := ((c.stepIff finish names true false).mp love).1
      simp only [size,transition,former,base,ite_true,Bool.false_eq_true,ite_false] at was up
      omega
    · have up := ((c.stepIff finish names true true).mp love).1
      simp only [size,transition,ordinary,base,ite_true] at now up
      omega
  · intro earlier more
    have larger := (parallelScales c.a.toMeasures _ _).1.mp more
    obtain ⟨_,_,_,external,_⟩ := prior.2
    refine ⟨?_,fun {_} efforts {_} laws {_ _} small large =>
      efforts.attachment laws true (c.option true) earlier external prior ?_ (by simp) small large⟩ <;>
      simp only [magnitude,ite_true,former,base,ordinary,changed,transition] at was now ⊢ <;> omega

/-- Compare two different histories. The ordinary loss is the same,
both subjects blame the person for both stages, and the former joys
need not be measured by the same number of available actions. -/
theorem strongerResentment (c : Scene X) (d : Scene Y)
    (cLove : (c.attitude (c.option true)).love c.object ())
    (dLove : (d.attitude (d.option true)).love d.object ())
    (r : Means c) (back : r.analyzed) (route : r.imagined true)
    (s : Means d) (analysis : s.analyzed) (way : s.imagined true)
    (x : X) (y : Y) (cx : (c.attitude x).hate c.object ())
    (dy : (d.attitude y).hate d.object ())
    (a : Bool → c.a.Entity → Prop) (b : Bool → d.a.Entity → Prop)
    (first : ∀ i, a i c.object) (second : ∀ i, b i d.object)
    (same : (c.transition c.a.neutral x).pain = (d.transition d.a.neutral y).pain) :
    c.directedChange x a false < d.directedChange y b false ↔
      (c.transition c.a.neutral (c.option true)).joy <
        (d.transition d.a.neutral (d.option true)).joy := by
  have left := endpointLoss c cLove r back route x cx a (first true)
  have right := endpointLoss d dLove s analysis way y dy b (second true)
  have full : c.directedChange x a false = (c.transition (c.option true) x).pain :=
    (c.reversal x a false cLove.1 cx.1 (first true)).2.2.2.1.mpr (first false)
  have other : d.directedChange y b false = (d.transition (d.option true) y).pain :=
    (d.reversal y b false dLove.1 dy.1 (second true)).2.2.2.1.mpr (second false)
  rw [full,other,left.2.2.2.2.1,right.2.2.2.2.1,same]
  exact Nat.add_lt_add_iff_left

namespace Exchange

variable (e : Exchange X Y)

def names (release : e.c.a.Entity → Prop) (b : Bool) :=
  if b then e.r.names else release

end Exchange

theorem Exchange.recovery (e : Exchange X Y) (prior : e.hated)
    (returned : e.answer.love e.c.object ())
    (restored : e.c.option false = e.c.a.neutral)
    (finish : X) (fit : e.matching finish) (release : e.c.a.Entity → Prop) :
    let c := e.c
    let whole := (c.transition (c.option true) finish).joy
    let love := c.directedChange finish (e.names release) true
    c.denies ∧ seeks (c.reaction false) ∧
    whole = e.d.response.joy + (c.reaction false).joy ∧
    (e.d.response.joy < love ↔ release c.object) ∧
    (love = whole ↔ release c.object) ∧
    (¬ release c.object → love = e.d.response.joy) ∧
    ∀ alt, e.d.response.joy < (c.transition (c.option true) alt).joy ↔
      c.a.mind finish - c.a.mind alt < (c.reaction false).joy := by
  intro c whole love
  have cut := hatedOption c _ prior (c.sameActivity _) (Or.inl restored)
  have relieved := (cut.2.2 false).mpr cut.1.2.2
  have recovery : 0 < (c.reaction false).joy := Nat.lt_of_le_of_lt (Nat.zero_le _) relieved
  have eq : c.reaction false = c.transition (c.option true) c.a.neutral := by
    unfold Scene.reaction
    exact congrArg _ restored
  have named : e.r.names e.c.object := by
    obtain ⟨p,thought,refers⟩ := returned.2
    exact Eq.mp (congrArg e.r.names (show p = e.c.object from refers)) thought
  have joy : 0 < e.d.response.joy := returned.1
  rw [eq] at recovery
  have base := e.baseline finish fit
  have swing := c.reversal finish (e.names release) true recovery
    (show 0 < (c.transition c.a.neutral finish).joy from base.symm ▸ joy) named
  refine ⟨cut.1,relieved,?_⟩
  rw [eq,← base]
  exact ⟨swing.1,swing.2.2.1,swing.2.2.2.1,swing.2.2.2.2.1,swing.2.2.2.2.2⟩

/-- Proportional reading of III.44. Victory over the hostile project, absence of independent
reminders and restoration of the ordinary baseline are separate.
The last equivalence allows the matched endpoint to change. -/
theorem matchedLove (e : Exchange X Y) (prior : e.hated) (reply : e.incoming true)
    (strong : e.old.pain < e.d.response.joy) (quiet : ¬ e.reminder)
    (restored : e.c.option false = e.c.a.neutral)
    (finish : X) (fit : e.matching finish) (release : e.c.a.Entity → Prop) :
    let c := e.c
    let whole := (c.transition (c.option true) finish).joy
    let love := c.directedChange finish (e.names release) true
    e.erased ∧ e.after.love c.object true ∧ c.denies ∧ seeks (c.reaction false) ∧
    whole = e.d.response.joy + (c.reaction false).joy ∧
    (e.d.response.joy < love ↔ release c.object) ∧
    (love = whole ↔ release c.object) ∧
    (¬ release c.object → love = e.d.response.joy) ∧
    ∀ alt, e.d.response.joy < (c.transition (c.option true) alt).joy ↔
      c.a.mind finish - c.a.mind alt < (c.reaction false).joy := by
  intro c whole love
  obtain ⟨erased,returned⟩ := erasure e prior reply strong quiet
  exact ⟨erased,returned,e.recovery prior (e.projects prior reply).2.2.1 restored finish fit release⟩

theorem greaterLove (e : Exchange X Y) (prior : e.hated) (reply : e.incoming true)
    (strong : e.old.pain < e.d.response.joy) (quiet : ¬ e.reminder)
    (restored : e.c.option false = e.c.a.neutral)
    (finish : X) (fit : e.matching finish) (release : e.c.a.Entity → Prop)
    (credit : release e.c.object) :
    e.erased ∧ e.after.love e.c.object true ∧
    e.d.response.joy < e.c.directedChange finish (e.names release) true := by
  have result := matchedLove e prior reply strong quiet restored finish fit release
  exact ⟨result.1,result.2.1,result.2.2.2.2.2.1.mpr credit⟩

variable {e : Exchange X Y} {M : Type}

namespace Contest

variable (k : Contest e M)

/-- Probe the relief with only signs traceable to these sources.
Count one useful response per new level, holding the hostile effort
fixed. We do not assume that more signs always help. -/
def beats (xs : List e.c.a.Entity) :=
  k.power false < e.d.own.number (e.r.input xs) - e.d.start

def contributes (x : e.c.a.Entity) :=
  ∃ xs, ¬ k.beats xs ∧ k.beats (x :: xs)

def essential (x : e.c.a.Entity) :=
  ∀ xs, k.beats xs → x ∈ xs

/-- A group without the original person can restore enough of the
attitude by association to break the tie. -/
def substitute := ∃ xs, e.c.object ∉ xs ∧
  e.d.start + k.power false < e.d.depicted.number (e.r.residue xs)

theorem source (prior : e.hated) (reply : e.incoming true) (sep : k.distinct) :
    (k.beats [e.c.object] ↔ k.power false < k.power true) ∧
    (k.power false < k.power true → k.contributes e.c.object) ∧
    (k.essential e.c.object ↔ ¬ k.substitute) ∧
    (k.substitute → e.r.alternative) := by
  have main : k.beats [e.c.object] ↔ k.power false < k.power true := by
    have all := e.r.complete e.clear e.unearned (List.mem_singleton_self e.c.object)
    rw [beats,all,(e.d.toDisplay.intact e.d.accurate).mpr e.d.openMarks,
      e.d.own.sameNumber _ e.d.alike,(k.amounts prior reply sep).2]
    simp only [Recruitment.span,ite_true,k.fit.1,k.fit.2.1]
    exact Iff.rfl
  have zero : ¬ k.beats [] := by
    have empty : e.r.input [] = fun _ => False := by funext c; simp [Testimony.input]
    rw [beats,empty,e.d.own.sameNumber _ e.d.alike,Rehearsal.start,Nat.sub_self]
    exact Nat.not_lt_zero _
  have other (xs) (absent : e.c.object ∉ xs) : k.beats xs ↔
      e.d.start + k.power false < e.d.depicted.number (e.r.residue xs) := by
    rw [beats,e.r.historical absent,e.d.own.sameNumber _ e.d.alike]
    omega
  refine ⟨main,fun wins => ⟨[],zero,main.mpr wins⟩,⟨?_,?_⟩,?_⟩
  · rintro every ⟨xs,apart,more⟩
    exact apart (every xs ((other xs apart).mpr more))
  · intro none xs beats
    exact Classical.byContradiction fun apart => none ⟨xs,apart,(other xs apart).mp beats⟩
  · rintro ⟨xs,apart,more⟩
    have up : e.d.start < e.d.depicted.number (e.r.residue xs) :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) more
    exact ⟨xs,apart,true,(e.d.depicted.direction _).2.2.1.mp reply.1,
      (e.d.depicted.direction _).1.mpr up⟩

/-- Change the signs available to support the friendly project.
Hold the sources of reminders fixed and compare the two efforts.
This probes the return of the old hurt, not a fresh hostile reply. -/
def quietWith (xs : List e.c.a.Entity) :=
  let gain := e.d.own.number (e.r.input xs) - e.d.start
  ¬ k.probeHurt (fun b => if b then k.power false ≤ gain else gain ≤ k.power false)

def relieves (x : e.c.a.Entity) :=
  ∃ xs, ¬ k.quietWith xs ∧ k.quietWith (x :: xs)

theorem reliefIff (outside : ¬ e.reminder) (inside : ¬ k.paired true) (x : e.c.a.Entity) :
    k.relieves x ↔ k.paired false ∧ k.contributes x := by
  have quiet (xs) : k.quietWith xs ↔ (k.paired false → k.beats xs) := by
    simp only [quietWith,k.probeIff,Bool.exists_bool,Bool.false_eq_true,ite_false,
      ite_true,inside,outside,and_false,or_false,false_or,beats]
    grind
  constructor
  · rintro ⟨xs,before,after⟩
    have link : k.paired false := Classical.byContradiction fun no =>
      before ((quiet xs).mpr fun h => (no h).elim)
    exact ⟨link,xs,fun win => before ((quiet xs).mpr fun _ => win),
      (quiet _).mp after link⟩
  · rintro ⟨link,xs,before,after⟩
    exact ⟨xs,fun absent => before ((quiet _).mp absent link),(quiet _).mpr fun _ => after⟩

end Contest

/-- III.44. A strictly prevailing reply which completely removes
hatred. Credit for relief follows under the same contribution test
used for ordinary joy. Requiring indispensability changes the result. -/
theorem winningContest (k : Contest e M) (prior : e.hated) (reply : e.incoming true)
    (restored : e.c.option false = e.c.a.neutral)
    (sep : k.distinct) (strong : k.power false < k.power true) (gone : k.erased) :
    let c := e.c
    let whole := (c.transition (c.option true) k.finish).joy
    let love := c.directedChange k.finish (e.names k.contributes) true
    k.state.love c.object true ∧ ¬ e.reminder ∧ ¬ k.paired true ∧
    c.denies ∧ seeks (c.reaction false) ∧
    whole = e.d.response.joy + (c.reaction false).joy ∧
    love = whole ∧ e.d.response.joy < love ∧
    (e.d.response.joy < c.directedChange k.finish (e.names k.essential) true ↔
      ¬ k.substitute) ∧
    (e.d.response.joy < c.directedChange k.finish (e.names k.relieves) true ↔
      k.paired false) ∧
    ∀ alt, e.d.response.joy < (c.transition (c.option true) alt).joy ↔
      c.a.mind k.finish - c.a.mind alt < (c.reaction false).joy := by
  intro c whole love
  obtain ⟨returned,clear⟩ := k.victory prior reply strong
  obtain ⟨outside,inside⟩ := clear.mp gone
  have yes : e.answer.love e.c.object () := ⟨returned.1.2,returned.2⟩
  have gain := e.recovery prior yes restored k.finish k.fit
  obtain ⟨_,source,only,_⟩ := k.source prior reply sep
  obtain ⟨cut,joy,add,larger,full,_,alt⟩ := gain k.contributes
  exact ⟨returned,outside,inside,cut,joy,add,full.mpr (source strong),larger.mpr (source strong),
    (gain k.essential).2.2.2.1.trans only,
    (gain k.relieves).2.2.2.1.trans ((k.reliefIff outside inside _).trans
      (and_iff_left (source strong))),alt⟩

end Ethica.Proofs.III
