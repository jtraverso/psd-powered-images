import PSDPoweredSolution

open Lean Elab Command

/-- Dump every constant of the given modules: name, kind, universe parameters, type and value
(definitions), with raw `Expr` printing (no notation). -/
def dumpMods (mods : List Name) (path : System.FilePath) : CommandElabM Unit := do
  let env ← getEnv
  let mut lines : Array String := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError m!"no module {m}"
    let md := env.header.moduleData[idx.toNat]!
    for n in md.constNames do
      let some ci := env.find? n | continue
      let kind := match ci with
        | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec" | .quotInfo _ => "quot"
      let v := match ci with
        | .defnInfo d => toString d.value
        | .opaqueInfo d => toString d.value
        | _ => ""
      let clean := fun (s : String) => s.replace "\n" " "
      lines := lines.push
        s!"{n}\t{kind}\t{ci.levelParams}\t{clean (toString ci.type)}\t{clean v}"
  IO.FS.writeFile path (String.intercalate "\n" lines.toList)
  logInfo m!"{lines.size} constants"

#eval dumpMods [`PSDPoweredSpec, `PSDPoweredSolution] "C:/lean/psd_powered_pkg/.lake/dump_solution.tsv"
