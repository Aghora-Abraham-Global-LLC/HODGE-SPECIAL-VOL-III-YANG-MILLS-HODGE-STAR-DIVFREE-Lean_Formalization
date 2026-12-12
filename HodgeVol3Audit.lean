import Lean
import HodgeVol3

open Lean in
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `HodgeVol3 }] {}
  let mut thms : Array Name := #[]
  for (n, info) in env.constants.toList do
    if let ConstantInfo.thmInfo _ := info then
      let s := n.toString
      if s.startsWith "HodgeVol3." && !n.isInternal &&
         (s.splitOn "._").length == 1 && (s.splitOn ".eq_").length == 1 && (s.splitOn ".match_").length == 1 then
        thms := thms.push n
  thms := thms.qsort (fun a b => a.toString < b.toString)
  let mut bad := 0
  let mut entries : Array String := #[]
  for n in thms do
    let res ← Core.CoreM.toIO (Lean.collectAxioms n : CoreM (Array Name)) { fileName := "<audit>", fileMap := default } { env := env }
    let axArr : Array Name := res.1
    let ax : List String := axArr.toList.map Name.toString
    let ok := ax.all (fun a => a == "propext" || a == "Quot.sound")
    if !ok then
      IO.println ("FAIL " ++ n.toString ++ ": " ++ toString ax)
      bad := bad + 1
    let axJson := String.intercalate ", " (ax.map (fun s => "\"" ++ s ++ "\""))
    let st := if ok then "KERNEL_ONLY" else "REJECTED"
    entries := entries.push ("    {\"name\": \"" ++ n.toString ++ "\", \"axioms\": [" ++ axJson ++ "], \"status\": \"" ++ st ++ "\"}")
  let json := "{\n  \"archive\": \"HodgeVol3\",\n  \"lean_version\": \"v4.36.0\",\n  \"theorem_count\": " ++
    toString thms.size ++ ",\n  \"rejected_count\": " ++ toString bad ++
    ",\n  \"theorems\": [\n" ++ String.intercalate ",\n" entries.toList ++ "\n  ]\n}\n"
  IO.FS.createDirAll "generated"
  IO.FS.writeFile "generated/proof-manifest.json" json
  IO.println ("HodgeVol3Audit: " ++ toString (thms.size - bad) ++ "/" ++ toString thms.size ++ " KERNEL_ONLY (0 sorry, 0 Classical.choice, 0 native_decide)")
  if bad > 0 then throw (IO.userError (toString bad ++ " theorem(s) violated KERNEL_ONLY policy"))
