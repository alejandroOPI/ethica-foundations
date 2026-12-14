import Ethica.Proofs.Loss
import Ethica.Proofs.Endeavour

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y F : Type}

theorem Disposition.level (d : Disposition F) (input : F → Prop) :
    d.a.mind (d.state input) = d.a.mental (d.number input) := by
  have count := equalCapacity d.a.ground _ (d.a.reports (d.state input))
    (d.a.countBody _) (d.a.countMind _)
  unfold Measures.mind number
  rw [count]

namespace Rehearsal

variable (d e : Rehearsal)

def start := d.depicted.number (fun _ => False)
def finish := d.depicted.number d.shown

/-- Units can differ across persons. Comparing two encounters
requires stable units for each and a common starting capacity. -/
def comparable := d.start = e.start ∧ d.own.a.mental = e.own.a.mental ∧
  d.depicted.a.mental = e.depicted.a.mental

theorem amounts :
    d.observed.joy = d.depicted.a.mental d.finish - d.depicted.a.mental d.start ∧
    d.response.joy = d.own.a.mental d.finish - d.own.a.mental d.start := by
  have same := (d.toDisplay.intact d.accurate).mpr d.openMarks
  simp only [Display.observed,Display.response,Disposition.change,same,Disposition.level,
    d.own.sameNumber _ d.alike,start,finish,and_self]

theorem stronger (consistent : d.comparable e) (glad : seeks d.observed) :
    d.observed.joy < e.observed.joy ↔ d.response.joy < e.response.joy := by
  have rise : d.start < d.finish := (d.depicted.direction d.shown).1.mp glad
  obtain ⟨base,own,other⟩ := consistent
  rw [d.amounts.1,e.amounts.1,d.amounts.2,e.amounts.2,← base,← own,← other]
  have up := d.depicted.a.mindScale _ _ rise
  have copy := d.own.a.mindScale _ _ rise
  have a := scaleComparison d.depicted.a.mindScale d.finish e.finish
  have b := scaleComparison d.own.a.mindScale d.finish e.finish
  omega

end Rehearsal

/-- One service and the giver's forecast for this service.
The predicted encounter is independent of the subsequent report.
The image in the scene is that of a return, not the recipient's
continued bodily presence. -/
structure Gift (X Y F : Type) where
  scene : Scene X
  external : scene.object ≠ scene.viewer.body
  initial : X
  kept : EmbedsEvents (scene.activity initial) (scene.activity (scene.option true))
  giver : Y
  recipient : Y
  distinct : giver ≠ recipient
  now : Nat
  mine : Encounter Y F
  predicted : Encounter Y F
  image : Rehearsal
  service : scene.a.Entity
  performed : PartII.Path scene.a.frame.cause scene.viewer.body service
  analyzed : II.FiniteAnalysis scene.a.frame (fun u => u = service)
  sees : predicted.seen now giver
  felt : predicted.felt now image.observed
  pleasure : seeks image.observed
  source : Y
  identifies : ∀ y a, predicted.credits now y a → y = source
  /-- The scene compares the bodily repertoires in the forecast
  with and without the marks of the anticipated response. -/
  base : scene.a.events scene.a.neutral = image.own.number (fun _ => False)
  present : scene.a.events initial = image.own.number image.received

namespace Gift

variable (g : Gift X Y F)

def means : Means g.scene where
  serves b u := b = true ∧ u = g.service

def expects (u : g.scene.a.Entity) (_ : Unit) := u = g.service
def accepted := g.predicted.love g.now g.giver
def aims := g.means.aims true g.expects (fun _ => g.accepted)

def esteem [DecidableEq Y] := attributed g.source g.giver g.image.response

theorem initialRise (joy : seeks g.image.response) :
    g.scene.a.body g.scene.a.neutral < g.scene.a.body g.initial := by
  apply (scaleComparison g.scene.a.bodyScale _ _).mpr
  rw [g.base,g.present]
  exact (g.image.own.direction _).1.mp joy

theorem gains (joy : seeks g.image.response) : g.scene.gain :=
  Nat.lt_of_lt_of_le (g.initialRise joy) (g.scene.bodyOrder g.kept)

/-- The action must be envisaged as pleasing the recipient and
as the only candidate for that particular joy. Loving someone
alone does not specify the forecast for each favor. -/
structure FromLove : Prop where
  loves : g.mine.love g.now g.recipient
  ascribes : ∃ y, g.predicted.credits g.now y g.image.observed
  only : ∀ y, g.predicted.credits g.now y g.image.observed → y = g.giver

theorem seeksReturn (motive : g.FromLove) : g.aims ∧ g.accepted := by
  have analysis : g.means.analyzed := by
    apply II.narrowAnalysis g.analyzed
    rintro u ⟨b,h⟩
    exact h.2
  have route : g.means.imagined true :=
    (g.means.routeIff analysis true).mpr ⟨g.service,⟨rfl,rfl⟩,g.performed⟩
  have tried : g.aims := forecastReciprocity g.image g.pleasure g.means analysis route
    g.giver g.recipient g.mine g.now motive.loves
    (fun b _ _ h => g.gains (by
      have yes : (scale b.joy g.image.response).pain < (scale b.joy g.image.response).joy := h
      simp only [scale] at yes
      exact Nat.lt_of_not_ge fun no => Nat.not_lt_of_ge (Nat.mul_le_mul_left _ no) yes))
    g.expects (fun _ _ => g.predicted) (fun _ h => ⟨(),h.2⟩)
    (fun _ _ _ _ => ⟨g.sees,g.felt⟩) (fun _ _ _ _ => motive.ascribes)
    (fun _ _ y _ => motive.only y)
  obtain ⟨_,_,_,⟨w,expected⟩,result⟩ := id tried
  exact ⟨tried,result w expected⟩

theorem ownership (yes : g.accepted) : g.source = g.giver := by
  obtain ⟨a,_,credited,_⟩ := yes
  exact (g.identifies _ a credited).symm

end Gift

/-- III.34. A return of the love pursued in III.33 supplies an
occasion for the self-directed joy of III.30. For comparable
encounters its order follows that of the imagined joy. -/
theorem forecastReturn [DecidableEq Y] (g : Gift X Y F) (motive : g.FromLove) :
    g.aims ∧ g.accepted ∧ seeks g.esteem ∧
    ∀ e : Rehearsal, g.image.comparable e →
      (g.image.observed.joy < e.observed.joy ↔
        g.esteem.joy < (attributed g.giver g.giver e.response).joy) := by
  obtain ⟨aim,yes⟩ := g.seeksReturn motive
  have credit := g.ownership yes
  have glad := (rehearsedCredit g.image g.giver g.source).1.mpr ⟨credit,g.pleasure⟩
  refine ⟨aim,yes,glad,fun e consistent => ?_⟩
  simp only [Gift.esteem,attributed,credit,ite_true]
  exact g.image.stronger e consistent g.pleasure

end Ethica.Proofs.III
