import C4W7.Certs.Stage1_Aux11_W1.Data
import C4W7.Certs.Stage1_Aux11_W1.W00
import C4W7.Certs.Stage1_Aux11_W1.W01
import C4W7.Certs.Stage1_Aux11_W1.W02
import C4W7.Certs.Stage1_Aux11_W1.W03
import C4W7.Certs.Stage1_Aux11_W1.W04
import C4W7.Certs.Stage1_Aux11_W1.W05
import C4W7.Certs.Stage1_Aux11_W1.W06
import C4W7.Certs.Stage1_Aux11_W1.W07
import C4W7.Certs.Stage1_Aux11_W1.W08
import C4W7.Certs.Stage1_Aux11_W1.W09
import C4W7.Certs.Stage1_Aux11_W1.W10
import C4W7.Certs.Stage1_Aux11_W1.W11
import C4W7.Certs.Stage1_Aux11_W1.W12
import C4W7.Certs.Stage1_Aux11_W1.W13
import C4W7.Certs.Stage1_Aux11_W1.W14
import C4W7.Certs.Stage1_Aux11_W1.W15
import C4W7.Certs.Stage1_Aux11_W1.W16
import C4W7.Certs.Stage1_Aux11_W1.W17
import C4W7.Certs.Stage1_Aux11_W1.W18
import C4W7.Certs.Stage1_Aux11_W1.W19
import C4W7.Certs.Stage1_Aux11_W1.W20
import C4W7.Certs.Stage1_Aux11_W1.W21
import C4W7.Certs.Stage1_Aux11_W1.W22
import C4W7.Certs.Stage1_Aux11_W1.W23
import C4W7.Certs.Stage1_Aux11_W1.W24
import C4W7.Certs.Stage1_Aux11_W1.W25

/-! Source: `偶高14起_中柱11_白1_附表剩一格.c4e` | kind: `C4EC` | N=13101 | T=14 R=6 free=false | B-entries=1222 -/
namespace C4W7.Certs.Stage1_Aux11_W1
open C4W7.PackTree C4W7.Check78Core

theorem all_ok : checkSubtree78 dag 10 0 stateTree proofTree = true :=
  (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_0 chk_1) (checkSubtree78_node chk_2 chk_3)) (checkSubtree78_node (checkSubtree78_node chk_4 chk_5) (checkSubtree78_node chk_6 chk_7))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_8 chk_9) (checkSubtree78_node chk_10 chk_11)) (checkSubtree78_node (checkSubtree78_node chk_12 chk_13) (checkSubtree78_node chk_14 chk_15)))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_16 chk_17) (checkSubtree78_node chk_18 chk_19)) (checkSubtree78_node (checkSubtree78_node chk_20 chk_21) (checkSubtree78_node chk_22 chk_23))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_24 chk_25) checkSubtree78_empty) checkSubtree78_empty)))

theorem cert_ok : check78All dag proofTree = true := by
  unfold check78All
  have h1 : dag.cfg.valid = true := by decide
  have h2 : Nat.ble 1 dag.numNodes = true := by decide
  have h3 : checkSubtree78 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2, h3]; rfl

theorem root_list_ok : checkRoots78 dag rootList = true := by
  decide +kernel

end C4W7.Certs.Stage1_Aux11_W1
