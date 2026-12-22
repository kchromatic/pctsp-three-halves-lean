module

public import Lean.Replay
public import Lean.Util.Path

@[expose] public section

open Lean

/-- Rebuild the project in an environment that initially contains only
non-project imports. The kernel checks the stored proof terms anew. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{ module := `PCTSP }, { module := `Solution }] {}
  let mut base : Array Import := #[]
  for mod in src.header.moduleNames do
    if mod != `Solution && !(`PCTSP).isPrefixOf mod && !(`Uniform).isPrefixOf mod then base := base.push {module := mod}
  let initial ← importModules base {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut helpers : Array Name := #[]
  -- Read the actual constants of every project module. The global name
  -- table alone can attribute a generated equation to an earlier import.
  for (mod,md) in src.header.moduleNames.zip src.header.moduleData do
    if mod != `Solution && !(`PCTSP).isPrefixOf mod && !(`Uniform).isPrefixOf mod then continue
    for ci in md.constants do
      let n := ci.name
      if ci.isUnsafe then continue
      if ci.isPartial then
        -- Lean emits a separate runtime copy of structural recursion.
        if !n.toString.endsWith "._unsafe_rec" then
          throw <| IO.userError s!"Unexpected partial constant: {n}"
        helpers := helpers.push n
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom: {n}"
      -- The same equation lemma can be generated independently in
      -- several modules. Check its statement against the first copy and
      -- replay each additional proof under a fresh name. The usual
      -- kernel replay skips theorem names already in its environment.
      let prior := seen[n]? <|> initial.find? n
      if !seen.contains n then seen := seen.insert n ci
      if let some prev := prior then
        let .thmInfo th := ci | throw <| IO.userError s!"Repeated non-theorem: {n}"
        let .thmInfo old := prev | throw <| IO.userError s!"Not a theorem: {n}"
        if th.toConstantVal != old.toConstantVal || th.all != [n] || old.all != [n] then
          throw <| IO.userError s!"Conflicting or mutual declarations: {n}"
        let fresh := `PCTSPVerificationReplay ++ mod ++ n
        if src.contains fresh || initial.contains fresh || decls.contains fresh then
          throw <| IO.userError s!"Replay name already used: {fresh}"
        decls := decls.insert fresh (.thmInfo {th with name := fresh, all := [fresh]})
        if initial.contains n then
          if ci != prev then throw <| IO.userError s!"Different imported proof: {n}"
          IO.println s!"Identical imported theorem {n} in {mod}, replaying under {fresh}."
      else
        decls := decls.insert n ci
  if decls.isEmpty then throw <| IO.userError "No declarations"
  for n in helpers do
    if !decls.contains n.getPrefix then
      throw <| IO.userError s!"No logical definition for {n}"
  IO.println s!"Runtime recursion helpers: {helpers.size}; all logical originals included."
  let dst := Environment.ofKernelEnv (← Kernel.Environment.replay decls initial.toKernelEnv)
  for (n,_) in decls do
    if !dst.contains n then throw <| IO.userError s!"Not replayed: {n}"
  IO.println s!"Kernel replay passed: {seen.size} distinct safe declarations."
  IO.println s!"Checked {decls.size} declarations including repeated module-local proofs."

