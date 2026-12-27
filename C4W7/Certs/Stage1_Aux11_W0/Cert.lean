import C4W7.Certs.Stage1_Aux11_W0.Data
import C4W7.Certs.Stage1_Aux11_W0.W00
import C4W7.Certs.Stage1_Aux11_W0.W01

/-! Source: `偶高14起_中柱11_白0_附表剩一格.c4e` | kind: `C4EC` | N=175 | T=14 R=6 free=false | B-entries=31 -/
namespace C4W7.Certs.Stage1_Aux11_W0
open C4W7.PackTree C4W7.Check78Core

theorem all_ok : checkSubtree78 dag 4 0 stateTree proofTree = true :=
  (checkSubtree78_node chk_0 chk_1)

theorem cert_ok : check78All dag proofTree = true := by
  unfold check78All
  have h1 : dag.cfg.valid = true := by decide
  have h2 : Nat.ble 1 dag.numNodes = true := by decide
  have h3 : checkSubtree78 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2, h3]; rfl

theorem root_list_ok : checkRoots78 dag rootList = true := by
  decide +kernel

end C4W7.Certs.Stage1_Aux11_W0
