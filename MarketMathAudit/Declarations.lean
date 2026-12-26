import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

namespace MarketMathAudit

private def isAllowedAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

/-- Check every declaration owned by an imported project module, including
private, generated and root-namespace declarations. -/
def auditProjectDeclarations : CommandElabM Unit := do
  let env ← getEnv
  let mut checked := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless mod.module.getRoot == `MarketMath do continue
    for info in data.constants do
      let name := info.name
      if info.isUnsafe then
        throwError m!"Unsafe project declaration: {name}"
      match info with
      | .axiomInfo _ =>
          throwError m!"Project axiom declaration: {name}"
      | _ =>
          for dep in (← Lean.collectAxioms name) do
            if !isAllowedAxiom dep then
              throwError m!"Project declaration {name} depends on unexpected axiom {dep}"
      checked := checked + 1
  if checked == 0 then
    throwError "No compiled project declarations found"
  logInfo m!"Audited {checked} compiled project declarations."

end MarketMathAudit
