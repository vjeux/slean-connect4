import C4W7.Certs.Stage3_Mid11_W2.Data
import C4W7.Certs.Stage3_Mid11_W2.W00
import C4W7.Certs.Stage3_Mid11_W2.W01
import C4W7.Certs.Stage3_Mid11_W2.W02
import C4W7.Certs.Stage3_Mid11_W2.W03
import C4W7.Certs.Stage3_Mid11_W2.W04
import C4W7.Certs.Stage3_Mid11_W2.W05
import C4W7.Certs.Stage3_Mid11_W2.W06
import C4W7.Certs.Stage3_Mid11_W2.W07
import C4W7.Certs.Stage3_Mid11_W2.W08
import C4W7.Certs.Stage3_Mid11_W2.W09
import C4W7.Certs.Stage3_Mid11_W2.W10
import C4W7.Certs.Stage3_Mid11_W2.W11
import C4W7.Certs.Stage3_Mid11_W2.W12
import C4W7.Certs.Stage3_Mid11_W2.W13
import C4W7.Certs.Stage3_Mid11_W2.W14
import C4W7.Certs.Stage3_Mid11_W2.W15
import C4W7.Certs.Stage3_Mid11_W2.W16
import C4W7.Certs.Stage3_Mid11_W2.W17
import C4W7.Certs.Stage3_Mid11_W2.W18
import C4W7.Certs.Stage3_Mid11_W2.W19
import C4W7.Certs.Stage3_Mid11_W2.W20
import C4W7.Certs.Stage3_Mid11_W2.W21
import C4W7.Certs.Stage3_Mid11_W2.W22
import C4W7.Certs.Stage3_Mid11_W2.W23
import C4W7.Certs.Stage3_Mid11_W2.W24
import C4W7.Certs.Stage3_Mid11_W2.W25
import C4W7.Certs.Stage3_Mid11_W2.W26
import C4W7.Certs.Stage3_Mid11_W2.W27
import C4W7.Certs.Stage3_Mid11_W2.W28
import C4W7.Certs.Stage3_Mid11_W2.W29
import C4W7.Certs.Stage3_Mid11_W2.W30
import C4W7.Certs.Stage3_Mid11_W2.W31

/-! Source: `偶高14起_中柱11_白2.c4e` | kind: `C4EF` | N=31675 | pairs=619 | usedA=[Stage2_Aux13_W2(94),Stage2_Mid13_W2(524),Stage2_Mid13_W1(1)] | usedB=[Stage1_Aux13_W0(3),Stage1_Aux13_W1(2),Stage1_Aux13_W2(306),Stage1_OneLeft_W2(308)] -/
namespace C4W7.Certs.Stage3_Mid11_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem all_ok : checkSubtree13 dag 11 0 stateTree proofTree = true :=
  (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node chk_0 chk_1) (checkSubtree13_node chk_2 chk_3)) (checkSubtree13_node (checkSubtree13_node chk_4 chk_5) (checkSubtree13_node chk_6 chk_7))) (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node chk_8 chk_9) (checkSubtree13_node chk_10 chk_11)) (checkSubtree13_node (checkSubtree13_node chk_12 chk_13) (checkSubtree13_node chk_14 chk_15)))) (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node chk_16 chk_17) (checkSubtree13_node chk_18 chk_19)) (checkSubtree13_node (checkSubtree13_node chk_20 chk_21) (checkSubtree13_node chk_22 chk_23))) (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node chk_24 chk_25) (checkSubtree13_node chk_26 chk_27)) (checkSubtree13_node (checkSubtree13_node chk_28 chk_29) (checkSubtree13_node chk_30 chk_31))))) (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node chk_32 chk_33) (checkSubtree13_node chk_34 chk_35)) (checkSubtree13_node (checkSubtree13_node chk_36 chk_37) (checkSubtree13_node chk_38 chk_39))) (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node chk_40 chk_41) (checkSubtree13_node chk_42 chk_43)) (checkSubtree13_node (checkSubtree13_node chk_44 chk_45) (checkSubtree13_node chk_46 chk_47)))) (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node chk_48 chk_49) (checkSubtree13_node chk_50 chk_51)) (checkSubtree13_node (checkSubtree13_node chk_52 chk_53) (checkSubtree13_node chk_54 chk_55))) (checkSubtree13_node (checkSubtree13_node (checkSubtree13_node chk_56 chk_57) (checkSubtree13_node chk_58 chk_59)) (checkSubtree13_node (checkSubtree13_node chk_60 chk_61) checkSubtree13_empty)))))

theorem cert_ok : check13All dag proofTree = true := by
  unfold check13All
  have h1 : Nat.ble 1 dag.numNodes = true := by decide
  have h2 : checkSubtree13 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2]; rfl

theorem only_root_ok : checkOnlyRoot13 dag root175 rootWm rootProof = true := by
  decide +kernel

end C4W7.Certs.Stage3_Mid11_W2
