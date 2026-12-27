import C4W7.Certs.Stage2_Aux13_W1.Data
import C4W7.Certs.Stage2_Aux13_W1.W00
import C4W7.Certs.Stage2_Aux13_W1.W01
import C4W7.Certs.Stage2_Aux13_W1.W02
import C4W7.Certs.Stage2_Aux13_W1.W03
import C4W7.Certs.Stage2_Aux13_W1.W04
import C4W7.Certs.Stage2_Aux13_W1.W05
import C4W7.Certs.Stage2_Aux13_W1.W06
import C4W7.Certs.Stage2_Aux13_W1.W07
import C4W7.Certs.Stage2_Aux13_W1.W08
import C4W7.Certs.Stage2_Aux13_W1.W09
import C4W7.Certs.Stage2_Aux13_W1.W10
import C4W7.Certs.Stage2_Aux13_W1.W11
import C4W7.Certs.Stage2_Aux13_W1.W12
import C4W7.Certs.Stage2_Aux13_W1.W13
import C4W7.Certs.Stage2_Aux13_W1.W14
import C4W7.Certs.Stage2_Aux13_W1.W15
import C4W7.Certs.Stage2_Aux13_W1.W16
import C4W7.Certs.Stage2_Aux13_W1.W17
import C4W7.Certs.Stage2_Aux13_W1.W18
import C4W7.Certs.Stage2_Aux13_W1.W19
import C4W7.Certs.Stage2_Aux13_W1.W20
import C4W7.Certs.Stage2_Aux13_W1.W21
import C4W7.Certs.Stage2_Aux13_W1.W22
import C4W7.Certs.Stage2_Aux13_W1.W23
import C4W7.Certs.Stage2_Aux13_W1.W24
import C4W7.Certs.Stage2_Aux13_W1.W25
import C4W7.Certs.Stage2_Aux13_W1.W26
import C4W7.Certs.Stage2_Aux13_W1.W27
import C4W7.Certs.Stage2_Aux13_W1.W28
import C4W7.Certs.Stage2_Aux13_W1.W29
import C4W7.Certs.Stage2_Aux13_W1.W30
import C4W7.Certs.Stage2_Aux13_W1.W31

/-! Source: `偶高14起_中柱11_白1_附表中柱13.c4e` | kind: `C4ED` | N=17561 | pairs=330 | A-entries=1079 | usedB=[Stage1_Aux13_W0(56),Stage1_Aux13_W1(8),Stage1_Aux13_W2(12),Stage1_Aux11_W1(188),Stage1_OneLeft_W0(10),Stage1_OneLeft_W1(56)] -/
namespace C4W7.Certs.Stage2_Aux13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem all_ok : checkSubtree12 dag 11 0 stateTree proofTree = true :=
  (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_0 chk_1) (checkSubtree12_node chk_2 chk_3)) (checkSubtree12_node (checkSubtree12_node chk_4 chk_5) (checkSubtree12_node chk_6 chk_7))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_8 chk_9) (checkSubtree12_node chk_10 chk_11)) (checkSubtree12_node (checkSubtree12_node chk_12 chk_13) (checkSubtree12_node chk_14 chk_15)))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_16 chk_17) (checkSubtree12_node chk_18 chk_19)) (checkSubtree12_node (checkSubtree12_node chk_20 chk_21) (checkSubtree12_node chk_22 chk_23))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_24 chk_25) (checkSubtree12_node chk_26 chk_27)) (checkSubtree12_node (checkSubtree12_node chk_28 chk_29) (checkSubtree12_node chk_30 chk_31))))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_32 chk_33) (checkSubtree12_node chk_34 checkSubtree12_empty)) checkSubtree12_empty) checkSubtree12_empty) checkSubtree12_empty))

theorem cert_ok : check12All dag proofTree = true := by
  unfold check12All
  have h1 : dag.cfg.valid = true := by decide
  have h2 : Nat.ble 1 dag.numNodes = true := by decide
  have h3 : checkSubtree12 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2, h3]; rfl

theorem root_list_ok : checkRoots12 dag rootList = true := by
  decide +kernel

end C4W7.Certs.Stage2_Aux13_W1
