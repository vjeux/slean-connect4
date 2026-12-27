import C4W7.Certs.Stage1_MidFull.Data
import C4W7.Certs.Stage1_MidFull.W00
import C4W7.Certs.Stage1_MidFull.W01
import C4W7.Certs.Stage1_MidFull.W02
import C4W7.Certs.Stage1_MidFull.W03
import C4W7.Certs.Stage1_MidFull.W04
import C4W7.Certs.Stage1_MidFull.W05
import C4W7.Certs.Stage1_MidFull.W06
import C4W7.Certs.Stage1_MidFull.W07
import C4W7.Certs.Stage1_MidFull.W08
import C4W7.Certs.Stage1_MidFull.W09
import C4W7.Certs.Stage1_MidFull.W10
import C4W7.Certs.Stage1_MidFull.W11
import C4W7.Certs.Stage1_MidFull.W12
import C4W7.Certs.Stage1_MidFull.W13
import C4W7.Certs.Stage1_MidFull.W14
import C4W7.Certs.Stage1_MidFull.W15

/-! Source: `偶高14起_中柱满_轮到黑.c4e` | kind: `C4E6` | N=24854 | T=14 R=6 free=false | B-entries=0 -/
namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem all_ok : checkSubtree78 dag 11 0 stateTree proofTree = true :=
  (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_0 chk_1) (checkSubtree78_node chk_2 chk_3)) (checkSubtree78_node (checkSubtree78_node chk_4 chk_5) (checkSubtree78_node chk_6 chk_7))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_8 chk_9) (checkSubtree78_node chk_10 chk_11)) (checkSubtree78_node (checkSubtree78_node chk_12 chk_13) (checkSubtree78_node chk_14 chk_15)))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_16 chk_17) (checkSubtree78_node chk_18 chk_19)) (checkSubtree78_node (checkSubtree78_node chk_20 chk_21) (checkSubtree78_node chk_22 chk_23))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_24 chk_25) (checkSubtree78_node chk_26 chk_27)) (checkSubtree78_node (checkSubtree78_node chk_28 chk_29) (checkSubtree78_node chk_30 chk_31))))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_32 chk_33) (checkSubtree78_node chk_34 chk_35)) (checkSubtree78_node (checkSubtree78_node chk_36 chk_37) (checkSubtree78_node chk_38 chk_39))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_40 chk_41) (checkSubtree78_node chk_42 chk_43)) (checkSubtree78_node (checkSubtree78_node chk_44 chk_45) (checkSubtree78_node chk_46 chk_47)))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_48 chk_49) (checkSubtree78_node chk_50 chk_51)) (checkSubtree78_node (checkSubtree78_node chk_52 chk_53) (checkSubtree78_node chk_54 chk_55))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_56 chk_57) (checkSubtree78_node chk_58 chk_59)) (checkSubtree78_node (checkSubtree78_node chk_60 chk_61) (checkSubtree78_node chk_62 chk_63)))))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_64 chk_65) (checkSubtree78_node chk_66 chk_67)) (checkSubtree78_node (checkSubtree78_node chk_68 chk_69) (checkSubtree78_node chk_70 chk_71))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_72 chk_73) (checkSubtree78_node chk_74 chk_75)) (checkSubtree78_node (checkSubtree78_node chk_76 chk_77) (checkSubtree78_node chk_78 chk_79)))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_80 chk_81) (checkSubtree78_node chk_82 chk_83)) (checkSubtree78_node (checkSubtree78_node chk_84 chk_85) (checkSubtree78_node chk_86 chk_87))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_88 chk_89) (checkSubtree78_node chk_90 chk_91)) (checkSubtree78_node (checkSubtree78_node chk_92 chk_93) (checkSubtree78_node chk_94 chk_95))))) (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node (checkSubtree78_node chk_96 chk_97) checkSubtree78_empty) checkSubtree78_empty) checkSubtree78_empty) checkSubtree78_empty)))

theorem cert_ok : check78All dag proofTree = true := by
  unfold check78All
  have h1 : dag.cfg.valid = true := by decide
  have h2 : Nat.ble 1 dag.numNodes = true := by decide
  have h3 : checkSubtree78 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2, h3]; rfl

theorem root_state : PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree rootIdx = (if rootMir then mirrorState196 root196 else root196) := by
  decide +kernel

theorem root_list_ok : checkRoots78 dag rootList = true := by
  decide +kernel

end C4W7.Certs.Stage1_MidFull
