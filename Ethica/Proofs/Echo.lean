import Ethica.Proofs.Credit
import Ethica.Proofs.Association

namespace Ethica.Proofs.III

open PartIII Affect

variable {X F : Type} {d : Rehearsal} {me other : X}

/-- The viewer separates marks of another's attitude explained by a
remembered deed from those seen directly or recalled through others.
The people in this account are roles in the viewer's imagination. -/
structure Testimony (d : Rehearsal) (me other : X) where
  different : me ≠ other
  now : Nat
  acted : Nat → Prop
  explains : Nat → d.Cue → Prop
  direct : d.Cue → Prop
  memory : Nat → X ⊕ d.Cue → Prop

namespace Testimony

variable (r : Testimony d me other)

def earned (c : d.Cue) := ∃ t, t < r.now ∧ r.acted t ∧ r.explains t c
def unearned := ∀ c, d.shown c → ¬ r.earned c
def immediate := ∀ c, d.shown c → r.direct c

def presented := ∀ c, d.shown c → r.direct c ∨
  ∃ t, t < r.now ∧ r.memory t (.inl other) ∧ r.memory t (.inr c)

theorem directView (clear : r.immediate) : r.presented :=
  fun c seen => Or.inl (clear c seen)

/-- Each candidate can supply marks by association. The other
person also supplies the marks seen directly on that person. -/
def supplies (x : X) (c : d.Cue) :=
  (x = other ∧ r.direct c ∧ d.shown c) ∨ (x ≠ me ∧ stirred r.memory r.now (· = x) c)

theorem supplied (x : X) (c : d.Cue) :
    r.supplies x c ↔ (x = other ∧ r.direct c ∧ d.shown c) ∨
      x ≠ me ∧ ∃ t, t < r.now ∧ r.memory t (.inl x) ∧ r.memory t (.inr c) := by
  rw [supplies,(featureHistory _ _ _ _).1]
  simp

/-- Screen off signs referred back to a deed of mine. Reconstruct
the remaining display from a finite list of candidate sources. -/
def input (xs : List X) (c : d.Cue) :=
  d.received c ∧ ¬ r.earned c ∧ ∃ x ∈ xs, r.supplies x c

def repeats (xs : List X) :=
  ∃ b, approves b d.response ∧ approves b (d.own.change (r.input xs))

/-- Credit is awarded when introducing this person can restore
the direction of the response against some background. -/
def names (x : X) := ∃ xs, ¬ r.repeats xs ∧ r.repeats (x :: xs)

/-- The historical test uses only retained marks paired with
external people apart from the sender, and the depicted body's
capacity under those marks. -/
def residue (xs : List X) (c : d.Cue) :=
  d.shown c ∧ ¬ r.earned c ∧ ∃ x ∈ xs, x ≠ me ∧
    ∃ t, t < r.now ∧ r.memory t (.inl x) ∧ r.memory t (.inr c)

def alternative := ∃ xs, other ∉ xs ∧ ∃ b, approves b d.observed ∧
  approves b (d.depicted.change (r.residue xs))

theorem external (x : X) (hit : r.names x) : x ≠ me := by
  rintro rfl
  obtain ⟨xs,no,⟨b,h,yes⟩⟩ := hit
  have same : r.input (x::xs) = r.input xs := by
    funext c
    apply propext
    simp only [input,List.mem_cons]
    constructor
    · rintro ⟨a,u,y,(rfl|mem),gave⟩
      · exact (gave.elim (fun h => r.different h.1) (fun h => h.1 rfl)).elim
      · exact ⟨a,u,y,mem,gave⟩
    · rintro ⟨a,u,y,mem,gave⟩
      exact ⟨a,u,y,Or.inr mem,gave⟩
  rw [same] at yes
  exact no ⟨b,h,yes⟩

theorem historical {xs : List X} (apart : other ∉ xs) : r.input xs = r.residue xs := by
  funext c
  apply propext
  unfold input residue
  rw [(d.toDisplay.intact d.accurate).mpr d.openMarks]
  constructor
  · rintro ⟨seen,free,x,mem,given⟩
    exact ⟨seen,free,x,mem,((r.supplied x c).mp given).resolve_left
      (fun h => apart (h.1 ▸ mem))⟩
  · rintro ⟨seen,free,x,mem,given⟩
    exact ⟨seen,free,x,mem,(r.supplied x c).mpr (Or.inr given)⟩

theorem alternatives :
    r.alternative ↔ ∃ xs, other ∉ xs ∧ r.repeats xs := by
  apply exists_congr
  intro xs
  apply and_congr_right
  intro apart
  unfold repeats
  rw [r.historical apart]
  apply exists_congr
  intro b
  have copy := imitationDisplay d.toDisplay d.alike d.accurate d.openMarks
  have matchSign : approves b d.observed ↔ approves b d.response := by
    cases b
    · exact copy.2.1.symm
    · exact copy.1.symm
  rw [matchSign]
  apply and_congr_right
  intro _
  have own := d.own.direction (r.residue xs)
  have pictured := d.depicted.direction (r.residue xs)
  rw [d.own.sameNumber _ d.alike,d.own.sameNumber _ d.alike] at own
  cases b
  · exact pictured.2.1.trans own.2.1.symm
  · exact pictured.1.trans own.1.symm

theorem blank : ¬ r.repeats [] := by
  have eq : r.input [] = fun _ => False := by funext c; simp [input]
  rintro ⟨b,_,yes⟩
  rw [eq] at yes
  cases b <;> simp [approves,avoids,seeks,Disposition.change] at yes

theorem first {xs : List X} (yes : r.repeats xs) : ∃ x ∈ xs, r.names x := by
  induction xs with
  | nil => exact (r.blank yes).elim
  | cons x xs ih =>
    by_cases before : r.repeats xs
    · obtain ⟨y,mem,hit⟩ := ih before
      exact ⟨y,List.mem_cons_of_mem _ mem,hit⟩
    · exact ⟨x,List.mem_cons_self,_,before,yes⟩

theorem complete (clear : r.presented) (innocent : r.unearned) {xs : List X}
    (present : other ∈ xs) : r.input xs = d.received := by
  funext c
  apply propext
  refine ⟨fun h => h.1,fun h => ?_⟩
  have shown := d.accurate c h.2.1
  refine ⟨h,innocent c shown,other,present,(r.supplied other c).mpr ?_⟩
  exact (clear c shown).imp (fun yes => ⟨rfl,yes,shown⟩) (fun pair => ⟨Ne.symm r.different,pair⟩)

/-- Full restoration from one person is equivalent to two
independently checkable facts about the history. The return
of a feeling can require fewer than all these marks. -/
theorem exactInput : r.input [other] = d.received ↔ r.presented ∧ r.unearned := by
  have received (c) (seen : d.shown c) : d.received c := by
    rw [(d.toDisplay.intact d.accurate).mpr d.openMarks]
    exact seen
  constructor
  · intro eq
    have all (c) (seen : d.shown c) : r.input [other] c := by
      rw [eq]
      exact received c seen
    refine ⟨?_,fun c seen => (all c seen).2.1⟩
    intro c seen
    obtain ⟨x,mem,sign⟩ := (all c seen).2.2
    rw [List.mem_singleton.mp mem] at sign
    exact ((r.supplied other c).mp sign).imp (fun h => h.2.1) (fun h => h.2)
  · rintro ⟨clear,innocent⟩
    exact r.complete clear innocent List.mem_cons_self

theorem unique (clear : r.presented) (innocent : r.unearned) {b : Bool}
    (felt : approves b d.response) :
    r.names other ∧ (soleSource r.names other ↔ ¬ r.alternative) := by
  rw [r.alternatives]
  have all {xs} (h : other ∈ xs) : r.repeats xs :=
    ⟨b,felt,by rw [r.complete clear innocent h]; exact felt⟩
  have hit : r.names other := ⟨[],r.blank,all List.mem_cons_self⟩
  refine ⟨hit,⟨?_,fun alone => ⟨hit,?_⟩⟩⟩
  · rintro only ⟨xs,out,yes⟩
    obtain ⟨x,mem,found⟩ := r.first yes
    exact out (only.2 x found ▸ mem)
  · rintro x ⟨xs,no,yes⟩
    apply Classical.byContradiction
    intro diff
    exact alone ⟨x::xs,fun mem => (List.mem_cons.mp mem).elim
      (fun eq => diff eq.symm) (fun h => no (all h)),yes⟩

/-- Test whether another group supplies enough remembered marks
to reproduce the direction of the change in the depicted body. -/
theorem substitute (b : Bool) (felt : approves b d.response) :
    r.alternative ↔ ∃ xs, other ∉ xs ∧
      (if b then d.depicted.number (fun _ => False) < d.depicted.number (r.input xs)
        else d.depicted.number (r.input xs) < d.depicted.number (fun _ => False)) := by
  rw [r.alternatives]
  apply exists_congr
  intro xs
  apply and_congr_right
  intro _
  have same : r.repeats xs ↔ approves b (d.own.change (r.input xs)) := by
    refine ⟨?_,fun yes => ⟨b,felt,yes⟩⟩
    rintro ⟨a,left,right⟩
    have eq : a = b := by
      cases a <;> cases b <;> simp [approves,avoids,seeks] at left felt ⊢ <;> omega
    exact eq ▸ right
  rw [same,← d.own.sameNumber _ d.alike,← d.own.sameNumber _ d.alike]
  cases b
  · exact (d.own.direction _).2.1
  · exact (d.own.direction _).1

theorem exchange (b : Bool) (ascribed : X → Prop)
    (incoming : (withCauses d.observed ascribed).attachment me b ())
    (clear : r.presented) (innocent : r.unearned) :
    let reply := withCauses d.response r.names
    approves b d.response ∧ reply.attachment other b () ∧
    (soleSource r.names other ↔ ¬ r.alternative) ∧
    (r.alternative ↔ ∃ x, x ≠ other ∧ reply.attachment x b ()) := by
  intro reply
  have incomingSign := ((withCausesIff _ _ _ _).mp incoming).1
  have imitation := imitationDisplay d.toDisplay d.alike d.accurate d.openMarks
  have copied : if b then 0 < d.response.joy else 0 < d.response.pain := by
    cases b
    · exact imitation.2.2.2.mpr incomingSign
    · exact imitation.2.2.1.mpr incomingSign
  have sign : approves b d.response := by
    cases b
    · exact (d.own.direction _).2.2.2.mp copied
    · exact (d.own.direction _).2.2.1.mp copied
  obtain ⟨hit,only⟩ := r.unique clear innocent sign
  have byName (x) : reply.attachment x b () ↔ r.names x :=
    (withCausesIff _ _ _ _).trans (and_iff_right copied)
  refine ⟨sign,(byName _).mpr hit,only,?_⟩
  constructor
  · intro possible
    obtain ⟨xs,no,yes⟩ := r.alternatives.mp possible
    obtain ⟨x,mem,named⟩ := r.first yes
    exact ⟨x,fun eq => no (eq ▸ mem),(byName _).mpr named⟩
  · rintro ⟨x,diff,love⟩
    exact Classical.byContradiction fun no => diff ((only.mpr no).2 _ ((byName _).mp love))

end Testimony

theorem echoOfHatred (d : Rehearsal) (me other : X) (ascribed : X → Prop)
    (hated : (withCauses d.observed ascribed).hate me ())
    (r : Testimony d me other) (clear : r.presented) (innocent : r.unearned) :
    (withCauses d.response r.names).hate other () ∧ avoids d.response ∧
    (avoids (directed r.names other d.response) ↔ ¬ r.alternative) := by
  obtain ⟨pain,hate,only,_⟩ := r.exchange false ascribed hated clear innocent
  exact ⟨hate,pain,(directedIff _ _ _).trans ((and_iff_left pain).trans only)⟩

theorem echoOfLove (d : Rehearsal) (me other : X) (ascribed : X → Prop)
    (loved : (withCauses d.observed ascribed).love me ())
    (r : Testimony d me other) (clear : r.presented) (innocent : r.unearned) :
    (withCauses d.response r.names).love other () ∧ seeks d.response ∧
    (seeks (directed r.names other d.response) ↔ ¬ r.alternative) := by
  obtain ⟨joy,love,only,_⟩ := r.exchange true ascribed loved clear innocent
  refine ⟨love,joy,?_⟩
  classical
  rw [← only]
  by_cases h : soleSource r.names other
  · simp [directed,h,show seeks d.response from joy]
  · simp [directed,h,seeks]

/-- A first encounter can occasion an attitude through a resemblance
to someone else. Assume that any remembered deed offered as a reason
would have brought the agent to the other's notice before this meeting. -/
theorem fromResemblance (r : Testimony d me other) (clear : r.presented)
    (e : Encounter X F) (b : Bool) {first : X} {t : Nat} {f : F}
    (before : t < r.now) (seen : e.seen t first) (feeling : e.felt t d.observed)
    (shared : e.feature first f ∧ e.feature me f)
    (new : ∀ s, s < r.now → ¬ e.seen s me)
    (noticed : ∀ s, r.acted s → e.seen s me)
    (assigns : e.evokes r.now me d.observed → e.credits r.now me d.observed)
    (sign : approves b d.observed) :
    let names := fun x => e.credits r.now x d.observed
    first ≠ me ∧ r.unearned ∧ (if b then e.love r.now me else e.hate r.now me) ∧
    (withCauses d.observed names).attachment me b () ∧
    (withCauses d.response r.names).attachment other b () := by
  intro names
  have innocent : r.unearned := by
    rintro c _ ⟨s,prior,act,_⟩
    exact new s prior (noticed s act)
  obtain ⟨hit,love,hate⟩ := featureAttachment e before seen feeling shared assigns
  have named : names me := assigns hit
  refine ⟨fun eq => new t before (eq ▸ seen),innocent,?_⟩
  cases b
  · have pain := (d.depicted.direction _).2.2.2.mpr sign
    have start := (withCausesIff d.observed names me false).mpr ⟨pain,named⟩
    exact ⟨hate pain,start,(echoOfHatred d me other names start r clear innocent).1⟩
  · have joy := (d.depicted.direction _).2.2.1.mpr sign
    have start := (withCausesIff d.observed names me true).mpr ⟨joy,named⟩
    exact ⟨love joy,start,(echoOfLove d me other names start r clear innocent).1⟩

/-- A direct encounter without a remembered deed or intermediaries. -/
def Testimony.alone (d : Rehearsal) {me other : X} (apart : me ≠ other) :
    Testimony d me other where
  different := apart
  now := 1
  acted _ := False
  explains _ _ := False
  direct _ := True
  memory _ _ := False

theorem Testimony.unprompted (apart : me ≠ other) :
    (Testimony.alone d apart).unearned := by
  rintro _ _ ⟨_,_,absurd,_⟩
  exact absurd

theorem Testimony.noSubstitute (apart : me ≠ other) :
    ¬ (Testimony.alone d apart).alternative := by
  let r := Testimony.alone d apart
  rintro ⟨xs,_,b,_,yes⟩
  have nothing : r.residue xs = fun _ => False := by
    funext c
    simp [Testimony.residue,r,Testimony.alone]
  rw [nothing] at yes
  cases b <;> simp [approves,avoids,seeks,Disposition.change] at yes

end Ethica.Proofs.III
