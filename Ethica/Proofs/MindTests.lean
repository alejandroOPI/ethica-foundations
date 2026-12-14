import Ethica.Proofs.AspectTests

namespace Ethica.Proofs.II.Tests

open I I.Witness V

def dating : Dating presentation scope where
  dated y w t := scope.present (presentation.object y) w t
  sound _ _ _ := id
  complete x w t := by rw [presentation.faithful]; exact id
  realized := by
    intro x finite w t
    rw [presentation.faithful]
    have large : ¬ x ≤ 1 := fun small => finite.2 (fun _ _ => Or.inl small)
    change (3*x+3 ≤ 1 ∨ t = true) ↔ (x ≤ 1 ∨ t = true)
    rw [or_iff_right large, or_iff_right (by omega : ¬ 3*x+3 ≤ 1)]

theorem finiteAbove {x : Nat} (large : 2 ≤ x) : ModeWithGap scope x := by
  refine ⟨fun sub => ?_, fun all => ?_⟩
  · have := only sub
    omega
  · have small := (all true false).resolve_right Bool.false_ne_true
    omega

theorem viaCause : ∀ y x, scope.via y x → frame.cause y x := by
  intro y x via
  have two : 2 ≤ x := via.1
  exact Or.inr ⟨by omega, Or.inl via.2⟩

theorem withoutThoughtSources :
    Ground frame ∧ Origin scope ∧ RequiresSource scope ∧
    (∀ y x, scope.via y x → frame.cause y x) ∧
    ModeWithGap scope 2 ∧ scope.present 2 true true ∧
    ¬ ThoughtSources presentation scope ∧
    ∀ y, scope.via y (presentation.idea 2) →
      presentation.idea (presentation.object y) ≠ y := by
  have no (y) (via : scope.via y (presentation.idea 2)) :
      presentation.idea (presentation.object y) ≠ y := by
    have eq : y = 10 := via.2
    subst y
    exact (by decide : 9 ≠ 10)
  exact ⟨ground, origin, consistent.2.2.2.1, viaCause, finiteAbove (Nat.le_refl _),
    Or.inr rfl, fun close => no 10 ⟨by change 2 ≤ 9; decide, rfl⟩
      (close _ _ (finiteAbove (Nat.le_refl 2)) ⟨by change 2 ≤ 9; decide, rfl⟩).2, no⟩

def mentalScope : Scope frame Bool := { scope with
  via := fun y x => 2 ≤ x ∧ y = if x % 3 = 0 then x+3 else x+1 }

theorem mentalCalendar : DatedLaws mentalScope where
  absolute := calendar.absolute
  transmits := by
    rintro y x ⟨large, eq⟩ w t (small | yes)
    · split at eq <;> omega
    · exact Or.inr yes

def mentalDating : Dating presentation mentalScope where
  dated := dating.dated
  sound := dating.sound
  complete := dating.complete
  realized := dating.realized

theorem mentalChain :
    ∃ seq : Nat → Nat, seq 0 = presentation.idea 2 ∧ Function.Injective seq ∧
      ∀ n, ActualIdea presentation mentalScope mentalDating 0 true true (seq n) ∧
        frame.cause (seq (n+1)) (seq n) ∧ explanation.via (.inl 0) (seq n) := by
  have cause : ∀ y x, mentalScope.via y x → frame.cause y x := by
    rintro y x ⟨large, eq⟩
    refine Or.inr ⟨by omega, ?_⟩
    split at eq
    · exact Or.inr (Or.inr ⟨by assumption, eq⟩)
    · exact Or.inl eq
  have orig : Origin mentalScope := by
    intro x mode
    rcases origin x mode with direct | ⟨_, _, _, via, _⟩
    · exact Or.inl direct
    have two : 2 ≤ x := via.1
    let y := if x % 3 = 0 then x+3 else x+1
    have gt : x < y := by unfold y; split <;> omega
    exact Or.inr ⟨y, Nat.ne_of_gt gt, fun s => (by have := only s; omega), ⟨two,rfl⟩,cause y x ⟨two,rfl⟩⟩
  have required : RequiresSource mentalScope := by
    rintro x y ⟨large, _⟩ w t (small | yes)
    · omega
    · exact Or.inr yes
  have closed : ThoughtSources presentation mentalScope := by
    rintro y x finite ⟨_, eq⟩
    have large : ¬ x ≤ 1 := fun small => finite.2 (fun _ _ => Or.inl small)
    change y = if (3*x+3) % 3 = 0 then 3*x+3+3 else 3*x+3+1 at eq
    have next : y = presentation.idea (x+1) := by
      change y = 3*(x+1)+3
      split at eq <;> omega
    rw [next, presentation.faithful]
    exact ⟨finiteAbove (by omega), rfl⟩
  obtain ⟨g, seq, r, start, step⟩ := II.p9OfAll (p := products) ground mentalScope mentalCalendar presentation
    mentalDating explanation passage (fun x _ => ⟨(ideaMode (.inl x)).1, presentation.thinking x⟩)
    closed (x := 2) (w := true) (t := true) (liveOfRequires orig required _ _)
    (finiteAbove (Nat.le_refl _)) (Or.inr rfl)
  have zero := only r.1.1.1
  subst g
  have strict (n) : seq n < seq (n+1) := by
    have eq := (step n).2.2.1.2
    split at eq <;> omega
  have lt (a b : Nat) (less : a < b) : seq a < seq b := by
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ less) with earlier | eq
      · exact Nat.lt_trans (ih earlier) (strict b)
      · subst a; exact strict b
  refine ⟨seq, start, ?_, fun n => ⟨(step n).1, (step n).2.2.2.1,
    ((step n).2.2.2.2 _).mpr rfl⟩⟩
  intro a b eq
  rcases Nat.lt_trichotomy a b with ab | same | ba
  · exact (Nat.ne_of_lt (lt _ _ ab) eq).elim
  · exact same
  · exact (Nat.ne_of_lt (lt _ _ ba) eq.symm).elim

theorem timedChain :
    ∃ seq : Nat → Nat, seq 0 = 2 ∧ Function.Injective seq ∧
      ∀ n, ActualLink presentation scope dating 0 true true (seq n) (seq (n+1)) := by
  have finite := finiteAbove (Nat.le_refl 2)
  obtain ⟨g, seq, r, start, step⟩ := II.timedOrder (p := products) ground scope calendar
    presentation dating explanation passage
    (fun x _ => ⟨(ideaMode (.inl x)).1, presentation.thinking x⟩)
    (liveOfRequires origin consistent.2.2.2.1 true true) finite (Or.inr rfl)
  have zero := only r.1.1.1
  subst g
  have value (n : Nat) : seq n = 2 + n := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have via : scope.via (seq (n+1)) (seq n) := (step n).1.2.2.2.2.2.2.2.1
      have next : seq (n+1) = seq n + 1 := via.2
      omega
  exact ⟨seq, start, fun a b eq => Nat.add_left_cancel
    ((value a).symm.trans (eq.trans (value b))), fun n => (step n).1⟩

/-- The effect can occur where its only immediate finite source does
not. Transmission in the forward direction is preserved. -/
def delayed : Scope frame Bool where
  present x w t := x ≤ 1 ∨ t = true ∨ (x = 2 ∧ w = true)
  direct := scope.direct
  via := scope.via

theorem delayedCalendar : DatedLaws delayed where
  absolute _ _ _ _ direct _ _ _ _ := Or.inl (Nat.le_of_eq direct)
  transmits := by
    intro y x via _ t present
    have large : 2 ≤ x := via.1
    have next : y = x+1 := via.2
    rcases present with small | yes | ⟨two, _⟩
    · omega
    · exact Or.inr (Or.inl yes)
    · omega

theorem withoutSource :
    DatedLaws delayed ∧ Origin delayed ∧ ¬ RequiresSource delayed ∧ ¬ LiveAt delayed true false ∧
    ModeWithGap delayed 2 ∧ delayed.present 2 true false ∧
    ∀ y, delayed.via y 2 → ¬ delayed.present y true false := by
  have absent (y) (via : delayed.via y 2) : ¬ delayed.present y true false := by
    have three : y = 3 := via.2
    subst y
    change ¬ (3 ≤ 1 ∨ false = true ∨ (3 = 2 ∧ true = true))
    decide
  have here : delayed.present 2 true false := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have via : delayed.via 3 2 := ⟨Nat.le_refl _, rfl⟩
  have orig : Origin delayed := by
    intro x mode
    rcases origin x mode with direct | ⟨y,ne,nonSub,edge,cause⟩
    · exact Or.inl direct
    · exact Or.inr ⟨y,ne,nonSub,edge,cause⟩
  have nonSub : ¬ Substance frame 2 := fun s => (by decide : 2 ≠ 0) (only s)
  have noLive : ¬ LiveAt delayed true false := by
    intro live
    rcases live 2 nonSub here with ⟨_,raw⟩ | ⟨y,edge,present⟩
    · exact (by decide : 2 ≠ 1) raw
    · exact absent y edge.2.2.1 present
  refine ⟨delayedCalendar,orig,fun rule => absent _ via (rule 2 3 via true false here),
    noLive,⟨nonSub,fun all => ?_⟩,here,absent⟩
  exact (by decide : ¬ (2 ≤ 1 ∨ false = true ∨ (2 = 2 ∧ false = true))) (all false false)

def divided : Activity presentation := { observer.toActivity with
  act := fun y => y = 6 ∨ y = 9
  before := fun _ _ => False
  asymmetric := fun _ _ h => h.elim
  thinking := ⟨6, Or.inl rfl⟩
  actual := fun _ _ => Or.inr rfl }

theorem withoutFocus :
    A3 divided ∧ (¬ ∃ x, Focus divided x) ∧ ¬ ∃ y, First divided y := by
  refine ⟨?_, ?_, ?_⟩
  · rintro y (rfl | rfl) ne <;> exact (ne rfl).elim
  · rintro ⟨x, common⟩
    exact (by decide : 1 ≠ 2) ((common 1 (Or.inl rfl)).trans (common 2 (Or.inr rfl)).symm)
  · rintro ⟨y, _, least⟩
    exact (by decide : 6 ≠ 9) (((least 6 (Or.inl rfl)).resolve_right id).symm.trans
      ((least 9 (Or.inr rfl)).resolve_right id))

def contact : Experience observer Bool where
  here := true
  live s _ := s = true
  occurs s e := s = true ∧ e = 2
  signal s y := s = true ∧ y = 9
  actual _ := ⟨And.right, fun eq => ⟨rfl, eq⟩⟩
  own := by
    intro e eq
    change e = 2 at eq
    subst e
    exact Or.inr ⟨by change 2 ≠ 0; decide, Or.inr (Or.inl rfl)⟩
  source _ _ _ occurs _ := occurs.1
  report s e := by
    change (s = true ∧ 3*e+3 = 9) ↔ (s = true ∧ e = 2)
    exact and_congr Iff.rfl (by omega)

theorem contactLaw : Supervenes contact := by
  intro s t same
  have eq : (s = true ∧ 2 = 2) ↔ (t = true ∧ 2 = 2) := iff_of_eq (congrFun same 2)
  have st : s = t := by cases s <;> cases t <;> simp_all
  rw [st]

theorem eraseSource (x : Nat) (cause : frame.cause x 2) : Removable contact x := by
  intro s
  refine ⟨false, Bool.false_ne_true, fun e => ⟨fun h => (Bool.false_ne_true h.1).elim, ?_⟩⟩
  rintro ⟨⟨_, rfl⟩, no⟩
  exact (no cause).elim

theorem agreement : Correspondence contact :=
  ⟨fun _ x live => ⟨presentation.idea x, live, presentation.faithful x, congrArg presentation.idea
    (presentation.faithful x)⟩, fun _ _ live => live⟩

theorem embodiedObserver :
    Ground frame ∧ Correspondence contact ∧ Supervenes contact ∧
    Perceives contact observer.body ∧ Perceives contact 3 ∧ SelfKnowledge contact ∧
    United contact observer.mind observer.body ∧
    United contact (presentation.idea observer.mind) observer.mind := by
  have body := eraseSource _ (contact.own 2 rfl)
  have outside := eraseSource 3 (Or.inr ⟨by decide, Or.inl rfl⟩)
  have perceived : Perceives contact observer.body := by
    intro t eq
    exact (Eq.mp (congrFun eq 9) (show contact.signal true 9 from ⟨rfl, rfl⟩)).1
  obtain ⟨e, ev⟩ := (II.mediationReport contact ground contactLaw body).1.mp perceived
  refine ⟨ground, agreement, contactLaw, perceived, ?_,
    (II.selfReport contact ground agreement contactLaw body).mpr
      ⟨e, ev, (II.reflectionReport contact ground ev.1).2.2⟩, II.unitedPresence contact ground agreement⟩
  exact Classical.byContradiction fun no => (II.externalReport contact ground contactLaw outside).2.mpr no
    2 rfl (Or.inr ⟨by decide, Or.inl rfl⟩)

theorem correlation :
    Supervenes contact ∧ Perceives contact 4 ∧ ¬ Removable contact 4 ∧
      ∀ e, observer.event observer.body e → ¬ frame.cause 4 e := by
  have no (e) (event : observer.event observer.body e) : ¬ frame.cause 4 e := by
    change e = 2 at event
    subst e
    change ¬ (4 = 0 ∨ (2 ≠ 0 ∧ (4 = 2+1 ∨ 2 = 4+1 ∨ (2 % 3 = 0 ∧ 4 = 2+3))))
    decide
  have known : Perceives contact 4 := embodiedObserver.2.2.2.1
  exact ⟨contactLaw, known, fun remove =>
    (II.externalReport contact ground contactLaw remove).2.mp no known, no⟩

/-- A non-event signal distinguishes the two tests even though the
subject receives no bodily reports at all. -/
def silent : Mind presentation := { observer with
  event := fun x e => x ≠ 1 ∧ e = x
  sees := fun _ => False
  localize := fun _ event _ => (event.1 rfl).elim
  occurrence := fun _ _ _ => Or.inr rfl
  discriminate := fun x diff => ⟨x, ⟨diff, rfl⟩, id⟩ }

def extra : Experience silent Bool where
  here := true
  live s _ := s = true
  occurs _ _ := False
  signal s y := s = true ∧ y = 1
  actual _ := ⟨False.elim, fun e => e.1 rfl⟩
  own _ event := (event.1 rfl).elim
  source _ _ _ h := h.elim
  report s e := by
    change (s = true ∧ 3*e+3 = 1) ↔ False
    exact ⟨fun h => by have := h.2; omega, False.elim⟩

theorem extraInformation :
    Ground frame ∧ Correspondence extra ∧ Removable extra silent.body ∧
    ¬ Supervenes extra ∧ Perceives extra silent.body ∧ SelfKnowledge extra ∧
    ¬ (∃ e, silent.event silent.body e) := by
  refine ⟨ground, ⟨fun _ x live => ⟨presentation.idea x, live, presentation.faithful x,
    congrArg presentation.idea (presentation.faithful x)⟩, fun _ _ live => live⟩,
    fun _ => ⟨false, Bool.false_ne_true, fun _ => ⟨False.elim, And.left⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro rule
    have same := rule true false rfl
    exact Bool.false_ne_true (Eq.mp (congrFun same 1)
      (show extra.signal true 1 from ⟨rfl, rfl⟩)).1
  · intro t same
    exact (Eq.mp (congrFun same 1) (show extra.signal true 1 from ⟨rfl, rfl⟩)).1
  · intro t same
    have raw : Reflection extra extra.here (presentation.idea 1) := ⟨1, ⟨rfl, rfl⟩, rfl⟩
    rw [same] at raw
    obtain ⟨_, signal, _⟩ := raw
    exact signal.1
  · rintro ⟨e, ne, _⟩
    exact ne rfl

def unpaired : Experience silent Bool := { extra with
  live := fun _ x => x = 1
  source := fun _ _ _ h => h.elim }

theorem withoutCorrespondence :
    (presentation.object silent.mind = silent.body ∧
      presentation.object (presentation.idea silent.mind) = silent.mind) ∧ ¬ United unpaired silent.mind silent.body ∧
    ¬ Correspondence unpaired := by
  have no : ¬ United unpaired silent.mind silent.body := fun u =>
    (by decide : 6 ≠ 1) ((u.2.2 true).mpr rfl)
  exact ⟨⟨(II.bodyReport silent ground).1, presentation.faithful _⟩, no, fun c =>
    no (II.unitedPresence unpaired ground c).1⟩

def twoAspects : Ideas frame := { presentation with
  aspect := fun x => if x % 3 = 1 then 1 else 0
  thinking := by
    intro x
    change (if (3*x+3) % 3 = 1 then 1 else 0) = 0
    split <;> omega }

def subjectAt (b : Nat) : Mind twoAspects where
  subject := 3*b+1
  body := 3*b+1
  now := true
  event := Eq
  sees y := y = twoAspects.idea (3*b+1)
  act y := y = twoAspects.idea (3*b+1)
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_, rfl⟩
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  a3 := by
    rintro y rfl ne
    exact (ne (congrArg twoAspects.idea (twoAspects.faithful _))).elim
  focus := by
    intro z eq
    change twoAspects.idea z = twoAspects.idea (3*b+1) at eq
    simpa only [twoAspects.faithful] using congrArg twoAspects.object eq
  transient := ⟨false, fun h => Nat.succ_ne_zero _ (h.resolve_right Bool.false_ne_true)⟩
  localize e eq _ := congrArg twoAspects.idea eq.symm
  occurrence _ _ _ := Or.inr rfl
  discriminate x diff := ⟨x, rfl, fun same =>
    diff (by simpa only [twoAspects.faithful] using congrArg twoAspects.object same)⟩
  extended := by
    change (if (3*b+1) % 3 = 1 then 1 else 0) = 1
    split <;> omega

def sumChannel : Channel Nat Unit Nat := ⟨Nat.add, 1, 2, by decide, Nat.add_comm, ()⟩

theorem indistinctMinds :
    ∀ s : Encounter Nat Unit, s.body ≠ s.other → ∃ t,
      presentation.idea (observe sumChannel s) = presentation.idea (observe sumChannel t) ∧
      (subjectAt s.body).mind ≠ (subjectAt t.body).mind :=
  (II.mindReport sumChannel ground (fun s => subjectAt s.body) (fun n => n / 3)
    (fun s => by change (3*s.body+1)/3 = s.body; omega) presentation.idea).2

def brief (n e : Nat) := n = 0 ∧ e = 2
def removed (n x : Nat) := n = 2 ∧ x = 3

theorem lingeringImage :
    Appears observer brief removed 1 3 ∧ ¬ Presents observer brief 1 3 ∧
    ¬ Appears observer brief removed 2 3 ∧ ¬ frame.holds false 3 := by
  have clear (j : Nat) (le : j ≤ 1) : ¬ removed (0+j) 3 := fun no => by
    have := no.1
    omega
  obtain ⟨during, after⟩ := II.appearanceReport observer ground (record := brief) (excluded := removed)
    (x := 3) (e := 2) (start := 0) ⟨rfl, rfl⟩ rfl
    ⟨contact.own 2 rfl, Or.inr ⟨by decide, Or.inl rfl⟩⟩ 1 clear
  exact ⟨during 1 (Nat.le_refl _), fun ⟨_, entry, _⟩ => Nat.one_ne_zero entry.1,
    after ⟨rfl, rfl⟩, fun h => h.elim (by decide) Bool.false_ne_true⟩

end Ethica.Proofs.II.Tests
