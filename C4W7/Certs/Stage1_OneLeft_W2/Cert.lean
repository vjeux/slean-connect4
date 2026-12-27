import C4W7.Certs.Stage1_OneLeft_W2.Data
import C4W7.Certs.Stage1_OneLeft_W2.W00
import C4W7.Certs.Stage1_OneLeft_W2.W01
import C4W7.Certs.Stage1_OneLeft_W2.W02
import C4W7.Certs.Stage1_OneLeft_W2.W03
import C4W7.Certs.Stage1_OneLeft_W2.W04
import C4W7.Certs.Stage1_OneLeft_W2.W05
import C4W7.Certs.Stage1_OneLeft_W2.W06
import C4W7.Certs.Stage1_OneLeft_W2.W07
import C4W7.Certs.Stage1_OneLeft_W2.W08
import C4W7.Certs.Stage1_OneLeft_W2.W09
import C4W7.Certs.Stage1_OneLeft_W2.W10
import C4W7.Certs.Stage1_OneLeft_W2.W11
import C4W7.Certs.Stage1_OneLeft_W2.W12
import C4W7.Certs.Stage1_OneLeft_W2.W13
import C4W7.Certs.Stage1_OneLeft_W2.W14
import C4W7.Certs.Stage1_OneLeft_W2.W15
import C4W7.Certs.Stage1_OneLeft_W2.W16
import C4W7.Certs.Stage1_OneLeft_W2.W17
import C4W7.Certs.Stage1_OneLeft_W2.W18
import C4W7.Certs.Stage1_OneLeft_W2.W19
import C4W7.Certs.Stage1_OneLeft_W2.W20
import C4W7.Certs.Stage1_OneLeft_W2.W21
import C4W7.Certs.Stage1_OneLeft_W2.W22
import C4W7.Certs.Stage1_OneLeft_W2.W23
import C4W7.Certs.Stage1_OneLeft_W2.W24
import C4W7.Certs.Stage1_OneLeft_W2.W25
import C4W7.Certs.Stage1_OneLeft_W2.W26
import C4W7.Certs.Stage1_OneLeft_W2.W27
import C4W7.Certs.Stage1_OneLeft_W2.W28
import C4W7.Certs.Stage1_OneLeft_W2.W29
import C4W7.Certs.Stage1_OneLeft_W2.W30
import C4W7.Certs.Stage1_OneLeft_W2.W31

/-! Source: `偶高14起_中柱剩一格_白2.c4e` | kind: `C4E6` | N=33794 | T=14 R=6 free=false | B-entries=4528 -/
namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem all_ok : checkSubtree78 dag 12 0 stateTree proofTree = true :=
  (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_0 chk_1) (checkSubtree78_node chk_2 chk_3)) (checkSubtree78_node (checkSubtree78_node chk_4 chk_5) (checkSubtree78_node chk_6 chk_7))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_8 chk_9) (checkSubtree78_node chk_10 chk_11)) (checkSubtree78_node (checkSubtree78_node chk_12 chk_13) (checkSubtree78_node chk_14 chk_15)))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_16 chk_17) (checkSubtree78_node chk_18 chk_19)) (checkSubtree78_node (checkSubtree78_node chk_20 chk_21) (checkSubtree78_node chk_22 chk_23))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_24 chk_25) (checkSubtree78_node chk_26 chk_27)) (checkSubtree78_node (checkSubtree78_node chk_28 chk_29) (checkSubtree78_node chk_30 chk_31))))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_32 chk_33) (checkSubtree78_node chk_34 chk_35)) (checkSubtree78_node (checkSubtree78_node chk_36 chk_37) (checkSubtree78_node chk_38 chk_39))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_40 chk_41) (checkSubtree78_node chk_42 chk_43)) (checkSubtree78_node (checkSubtree78_node chk_44 chk_45) (checkSubtree78_node chk_46 chk_47)))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_48 chk_49) (checkSubtree78_node chk_50 chk_51)) (checkSubtree78_node (checkSubtree78_node chk_52 chk_53) (checkSubtree78_node chk_54 chk_55))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_56 chk_57) (checkSubtree78_node chk_58 chk_59)) (checkSubtree78_node (checkSubtree78_node chk_60 chk_61) (checkSubtree78_node chk_62 chk_63)))))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_64 chk_65) (checkSubtree78_node chk_66 checkSubtree78_empty)) checkSubtree78_empty) checkSubtree78_empty) checkSubtree78_empty) checkSubtree78_empty))

theorem cert_ok : check78All dag proofTree = true := by
  unfold check78All
  have h1 : dag.cfg.valid = true := by decide
  have h2 : Nat.ble 1 dag.numNodes = true := by decide
  have h3 : checkSubtree78 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2, h3]; rfl

theorem only_root_ok : checkOnlyRoot78 dag root196 rootWm rootProof = true := by
  decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
