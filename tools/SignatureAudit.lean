open Lean Meta in
/-- Return direct Ground parameters and the immediate Ground fields
of record parameters. The latter can be aligned by propositional
equalities, so report their indices separately from the direct guard. -/
private def groundSources (x : Expr) (ty : Expr) (label : Name) :
    MetaM (Array (String × Expr)) := do
  if ty.isAppOf ``Ethica.Proofs.I.Ground then
    return #[(label.toString, ty.appArg!)]
  let some s := ty.getAppFn.constName? | return #[]
  let env ← getEnv
  unless isStructure env s do return #[]
  let mut sources := #[]
  for field in getStructureFields env s do
    let fieldType ← whnf (← inferType (← mkProjection x field))
    if fieldType.isAppOf ``Ethica.Proofs.I.Ground then
      sources := sources.push (s!"{label}.{field}", fieldType.appArg!)
  return sources

open Lean Meta in
/-- Inspect the elaborated outer telescope, including section parameters.
Unfold abbreviations before comparing the frame indices of Ground.
Keep one source per definitionally distinct frame for the review. -/
def auditTarget (name : Name) : MetaM (Nat × Nat × Nat × Array String) := do
  let info ← getConstInfo name
  forallTelescope info.type fun args _ => do
    let mut count := 0
    let mut props := 0
    let mut grounds := #[]
    let mut frames : Array Expr := #[]
    let mut paths := #[]
    for x in args do
      let decl ← x.fvarId!.getDecl
      if decl.binderInfo.isExplicit then
        count := count + 1
        if ← isProp decl.type then props := props + 1
      let ty ← whnf decl.type
      if ty.isAppOf ``Ethica.Proofs.I.Ground then
        let frame := ty.appArg!
        for other in grounds do
          unless ← isDefEq frame other do
            throwError "{name} requires Ground for two different frames"
        grounds := grounds.push frame
      for (path, frame) in ← groundSources x ty decl.userName do
        unless ← frames.anyM (fun other => isDefEq frame other) do
          frames := frames.push frame
          paths := paths.push path
    return (count, props, grounds.size, paths)

open Lean Meta in
/-- Count outer proof abstractions actually occurring in the elaborated
body, including occurrences as arguments and in types. This is a syntactic
check. A weaker lemma may still exist. Do not count eta-expanded arguments. -/
def auditBinders (name : Name) : MetaM (Nat × Nat) := do
  let info ← getConstInfo name
  let some v := info.value? true | throwError "Missing theorem body {name}"
  lambdaTelescope v fun args body => do
    let mut types := #[]
    let mut explicit := 0
    for x in args do
      let d ← x.fvarId!.getDecl
      if ← isProp d.type then
        unless body.containsFVar x.fvarId! do
          throwError "Unused proof parameter {d.userName} at {name}"
        if ← types.anyM (fun other => isDefEq other d.type) then
          throwError "Repeated proof type {d.userName} at {name}"
        types := types.push d.type
        if d.binderInfo.isExplicit then explicit := explicit + 1
    return (types.size, explicit)

namespace SignatureAuditTests
open Ethica.Proofs.I

private abbrev Foundation {X A W : Type} (f : Frame X A W) := Ground f

private theorem duplicate {X A W : Type} {f g : Frame X A W}
    (_ : Ground f) {_ : Foundation g} : True := trivial

private structure Wrapped {X A W : Type} (f : Frame X A W) where
  basis : Foundation f

private theorem nested {X A W : Type} {f g : Frame X A W}
    (_h : Ground f) (_same : Wrapped f) {_other : Wrapped g} : True := trivial

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let rejected ← try
      let _ ← auditTarget ``duplicate
      pure false
    catch e =>
      pure ((← e.toMessageData.toString).contains "Ground for two different frames")
    unless rejected do throwError "Two-frame regression escaped the signature audit"
    let (_, _, direct, paths) ← auditTarget ``nested
    unless direct == 1 && paths == #["_h", "_other.basis"] do
      throwError "Incorrect grouping of Ground fields {paths}"

end SignatureAuditTests

open Lean Meta Elab Command in
run_cmd do
  liftTermElabM do
    for name in ("PRIMARY_TARGETS".splitOn " ").map String.toName do
      let (count, props, grounds, paths) ← auditTarget name
      let info ← getConstInfo name
      let named ← forallTelescope info.type fun xs _ => do
        xs.anyM fun x => do
          let ty ← whnf (← inferType x)
          return ty.isAppOf ``Ethica.Proofs.II.Ideas
      -- Ideas has a single-valued aspect. A direct extension premise
      -- excludes identity at that individual by ModeIdentity.distinctNames.
      let extended ← forallTelescope info.type fun xs _ => do
        xs.anyM fun x => do
          let some (_, lhs, rhs) := (← inferType x).eq? | return false
          unless lhs.isAppOf ``Ethica.Proofs.II.Ideas.aspect &&
              rhs.isAppOf ``Ethica.Proofs.II.Ideas.extension do return false
          return lhs.appFn!.appArg! == rhs.appArg!
      let (outer,used) ← if name.toString.startsWith "Ethica.Proofs.I." ||
          name.toString.startsWith "Ethica.Proofs.II." then auditBinders name else pure (0,0)
      logInfo m!"@audit {name} {outer} {used} {count} {props} {grounds} {named} {extended} {(toJson paths).compress}"
