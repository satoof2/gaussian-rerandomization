import Rerandomization
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.toList.filter fun n =>
    n.getRoot == `Rerandomization && n != `Rerandomization
  if modules.isEmpty then throwError "no project modules found"
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "missing {m}"
    let ns := env.header.moduleData[idx.toNat]!.constNames
    if ns.isEmpty then throwError "empty {m}"
    for n in ns do
      let ax ← collectAxioms n
      unless ax.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
        throwError "unexpected axiom in {n}: {ax}"
      IO.println s!"{m}\t{n}\t{ax}"
