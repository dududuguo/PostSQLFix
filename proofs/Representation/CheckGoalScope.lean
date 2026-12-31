import Lean
import Fidelity.Targets
open Lean Elab Command

-- Inspect elaborated projection types, including nested occurrences under binders.
private def risky (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``Iff 2 && t.getAppArgs[0]!.isForall).isSome

run_cmd do
  let env ← getEnv
  let mut failed := false
  for (base, expected) in [(`FrontierLab.Targets, 192), (`Fidelity.Targets, 128)] do
    let mut count := 0
    let mut flagged := #[]
    for group in getStructureFields env base do
      let c ← getConstInfo (base ++ group)
      let n := c.type.getForallBody.getAppFn.constName!
      for field in getStructureFields env n do
        count := count + 1
        let info ← getConstInfo (n ++ field)
        if risky info.type then
          flagged := flagged.push info.name
    logInfo m!"{base} checked {count}, flagged {flagged}"
    unless count == expected && flagged.isEmpty do
      failed := true
  if failed then
    throwError "Unexpected goal count or implication/quantifier on the left of an equivalence"
