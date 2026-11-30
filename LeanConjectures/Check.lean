import Lean

/-!
# Statement checks used by `scripts/verify.py`

`#same_statement ours theirs` fails unless the type of `ours` is definitionally equal to the type of `theirs`.
`#negated_statement ours theirs` fails unless the type of `ours` is `¬ (type of theirs)`.
Universe parameters of `theirs` are renamed to those of `ours` (same count required), so `Type*` binders match.
-/

open Lean Elab Command Meta

private def typesFor (ours theirs : Name) : CommandElabM (Expr × Expr) := do
  let env ← getEnv
  let some a := env.find? ours | throwError "unknown declaration {ours}"
  let some b := env.find? theirs | throwError "unknown declaration {theirs}"
  unless a.levelParams.length == b.levelParams.length do
    throwError "universe parameter count differs: {a.levelParams} vs {b.levelParams}"
  let bt := b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
  return (a.type, bt)

syntax (name := sameStatement) "#same_statement " ident ident : command
syntax (name := negatedStatement) "#negated_statement " ident ident : command

@[command_elab sameStatement] def elabSameStatement : CommandElab := fun stx => do
  let ours ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let theirs ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let (a, b) ← typesFor ours theirs
  let ok ← liftTermElabM <| withoutModifyingState <| isDefEq a b
  unless ok do throwError "STATEMENT MISMATCH: {ours} does not have the statement of {theirs}"
  logInfo m!"STATEMENT MATCH: {ours} = {theirs}"

@[command_elab negatedStatement] def elabNegatedStatement : CommandElab := fun stx => do
  let ours ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let theirs ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let (a, b) ← typesFor ours theirs
  let ok ← liftTermElabM <| withoutModifyingState <| isDefEq a (mkNot b)
  unless ok do throwError "STATEMENT MISMATCH: {ours} is not the negation of {theirs}"
  logInfo m!"NEGATION MATCH: {ours} = ¬ {theirs}"
