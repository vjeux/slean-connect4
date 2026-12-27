import C4W7.Certs.Stage2_Aux13_W0.Data
import C4W7.Certs.Stage2_Aux13_W0.W00
import C4W7.Certs.Stage2_Aux13_W0.W01
import C4W7.Certs.Stage2_Aux13_W0.W02
import C4W7.Certs.Stage2_Aux13_W0.W03
import C4W7.Certs.Stage2_Aux13_W0.W04
import C4W7.Certs.Stage2_Aux13_W0.W05
import C4W7.Certs.Stage2_Aux13_W0.W06
import C4W7.Certs.Stage2_Aux13_W0.W07
import C4W7.Certs.Stage2_Aux13_W0.W08
import C4W7.Certs.Stage2_Aux13_W0.W09
import C4W7.Certs.Stage2_Aux13_W0.W10
import C4W7.Certs.Stage2_Aux13_W0.W11
import C4W7.Certs.Stage2_Aux13_W0.W12
import C4W7.Certs.Stage2_Aux13_W0.W13
import C4W7.Certs.Stage2_Aux13_W0.W14

/-! Source: `偶高14起_中柱11_白0_附表中柱13.c4e` | kind: `C4ED` | N=3740 | pairs=109 | A-entries=323 | usedB=[Stage1_Aux13_W0(62),Stage1_Aux13_W1(12),Stage1_OneLeft_W2(1),Stage1_OneLeft_W0(9),Stage1_OneLeft_W1(25)] -/
namespace C4W7.Certs.Stage2_Aux13_W0
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem all_ok : checkSubtree12 dag 8 0 stateTree proofTree = true :=
  (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_0 chk_1) (checkSubtree12_node chk_2 chk_3)) (checkSubtree12_node (checkSubtree12_node chk_4 chk_5) (checkSubtree12_node chk_6 chk_7))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_8 chk_9) (checkSubtree12_node chk_10 chk_11)) (checkSubtree12_node (checkSubtree12_node chk_12 chk_13) (checkSubtree12_node chk_14 checkSubtree12_empty))))

theorem cert_ok : check12All dag proofTree = true := by
  unfold check12All
  have h1 : dag.cfg.valid = true := by decide
  have h2 : Nat.ble 1 dag.numNodes = true := by decide
  have h3 : checkSubtree12 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2, h3]; rfl

theorem root_list_ok : checkRoots12 dag rootList = true := by
  decide +kernel

end C4W7.Certs.Stage2_Aux13_W0
