import C4W7.Certs.Stage1_Aux13_W0.Data
import C4W7.Certs.Stage1_Aux13_W0.W00
import C4W7.Certs.Stage1_Aux13_W0.W01
import C4W7.Certs.Stage1_Aux13_W0.W02
import C4W7.Certs.Stage1_Aux13_W0.W03
import C4W7.Certs.Stage1_Aux13_W0.W04
import C4W7.Certs.Stage1_Aux13_W0.W05
import C4W7.Certs.Stage1_Aux13_W0.W06
import C4W7.Certs.Stage1_Aux13_W0.W07
import C4W7.Certs.Stage1_Aux13_W0.W08
import C4W7.Certs.Stage1_Aux13_W0.W09
import C4W7.Certs.Stage1_Aux13_W0.W10
import C4W7.Certs.Stage1_Aux13_W0.W11
import C4W7.Certs.Stage1_Aux13_W0.W12
import C4W7.Certs.Stage1_Aux13_W0.W13
import C4W7.Certs.Stage1_Aux13_W0.W14
import C4W7.Certs.Stage1_Aux13_W0.W15
import C4W7.Certs.Stage1_Aux13_W0.W16
import C4W7.Certs.Stage1_Aux13_W0.W17
import C4W7.Certs.Stage1_Aux13_W0.W18
import C4W7.Certs.Stage1_Aux13_W0.W19
import C4W7.Certs.Stage1_Aux13_W0.W20
import C4W7.Certs.Stage1_Aux13_W0.W21
import C4W7.Certs.Stage1_Aux13_W0.W22
import C4W7.Certs.Stage1_Aux13_W0.W23
import C4W7.Certs.Stage1_Aux13_W0.W24
import C4W7.Certs.Stage1_Aux13_W0.W25
import C4W7.Certs.Stage1_Aux13_W0.W26
import C4W7.Certs.Stage1_Aux13_W0.W27
import C4W7.Certs.Stage1_Aux13_W0.W28
import C4W7.Certs.Stage1_Aux13_W0.W29
import C4W7.Certs.Stage1_Aux13_W0.W30
import C4W7.Certs.Stage1_Aux13_W0.W31

/-! Source: `偶高16起_中柱13以上_白0_附表剩一格.c4e` | kind: `C4EC` | N=20676 | T=14 R=6 free=false | B-entries=2832 -/
namespace C4W7.Certs.Stage1_Aux13_W0
open C4W7.PackTree C4W7.Check78Core

theorem all_ok : checkSubtree78 dag 11 0 stateTree proofTree = true :=
  (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_0 chk_1) (checkSubtree78_node chk_2 chk_3)) (checkSubtree78_node (checkSubtree78_node chk_4 chk_5) (checkSubtree78_node chk_6 chk_7))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_8 chk_9) (checkSubtree78_node chk_10 chk_11)) (checkSubtree78_node (checkSubtree78_node chk_12 chk_13) (checkSubtree78_node chk_14 chk_15)))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_16 chk_17) (checkSubtree78_node chk_18 chk_19)) (checkSubtree78_node (checkSubtree78_node chk_20 chk_21) (checkSubtree78_node chk_22 chk_23))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_24 chk_25) (checkSubtree78_node chk_26 chk_27)) (checkSubtree78_node (checkSubtree78_node chk_28 chk_29) (checkSubtree78_node chk_30 chk_31))))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_32 chk_33) (checkSubtree78_node chk_34 chk_35)) (checkSubtree78_node (checkSubtree78_node chk_36 chk_37) (checkSubtree78_node chk_38 chk_39))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_40 checkSubtree78_empty) checkSubtree78_empty) checkSubtree78_empty)) checkSubtree78_empty))

theorem cert_ok : check78All dag proofTree = true := by
  unfold check78All
  have h1 : dag.cfg.valid = true := by decide
  have h2 : Nat.ble 1 dag.numNodes = true := by decide
  have h3 : checkSubtree78 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2, h3]; rfl

theorem root_list_ok : checkRoots78 dag rootList = true := by
  decide +kernel

end C4W7.Certs.Stage1_Aux13_W0
