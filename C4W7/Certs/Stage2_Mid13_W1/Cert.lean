import C4W7.Certs.Stage2_Mid13_W1.Data
import C4W7.Certs.Stage2_Mid13_W1.W00
import C4W7.Certs.Stage2_Mid13_W1.W01
import C4W7.Certs.Stage2_Mid13_W1.W02
import C4W7.Certs.Stage2_Mid13_W1.W03
import C4W7.Certs.Stage2_Mid13_W1.W04
import C4W7.Certs.Stage2_Mid13_W1.W05
import C4W7.Certs.Stage2_Mid13_W1.W06
import C4W7.Certs.Stage2_Mid13_W1.W07
import C4W7.Certs.Stage2_Mid13_W1.W08
import C4W7.Certs.Stage2_Mid13_W1.W09
import C4W7.Certs.Stage2_Mid13_W1.W10
import C4W7.Certs.Stage2_Mid13_W1.W11
import C4W7.Certs.Stage2_Mid13_W1.W12
import C4W7.Certs.Stage2_Mid13_W1.W13
import C4W7.Certs.Stage2_Mid13_W1.W14
import C4W7.Certs.Stage2_Mid13_W1.W15
import C4W7.Certs.Stage2_Mid13_W1.W16
import C4W7.Certs.Stage2_Mid13_W1.W17
import C4W7.Certs.Stage2_Mid13_W1.W18
import C4W7.Certs.Stage2_Mid13_W1.W19
import C4W7.Certs.Stage2_Mid13_W1.W20
import C4W7.Certs.Stage2_Mid13_W1.W21
import C4W7.Certs.Stage2_Mid13_W1.W22
import C4W7.Certs.Stage2_Mid13_W1.W23
import C4W7.Certs.Stage2_Mid13_W1.W24
import C4W7.Certs.Stage2_Mid13_W1.W25
import C4W7.Certs.Stage2_Mid13_W1.W26
import C4W7.Certs.Stage2_Mid13_W1.W27
import C4W7.Certs.Stage2_Mid13_W1.W28
import C4W7.Certs.Stage2_Mid13_W1.W29
import C4W7.Certs.Stage2_Mid13_W1.W30
import C4W7.Certs.Stage2_Mid13_W1.W31
import C4W7.Certs.Stage2_Mid13_W1.W32
import C4W7.Certs.Stage2_Mid13_W1.W33
import C4W7.Certs.Stage2_Mid13_W1.W34
import C4W7.Certs.Stage2_Mid13_W1.W35
import C4W7.Certs.Stage2_Mid13_W1.W36
import C4W7.Certs.Stage2_Mid13_W1.W37
import C4W7.Certs.Stage2_Mid13_W1.W38
import C4W7.Certs.Stage2_Mid13_W1.W39
import C4W7.Certs.Stage2_Mid13_W1.W40
import C4W7.Certs.Stage2_Mid13_W1.W41
import C4W7.Certs.Stage2_Mid13_W1.W42
import C4W7.Certs.Stage2_Mid13_W1.W43
import C4W7.Certs.Stage2_Mid13_W1.W44
import C4W7.Certs.Stage2_Mid13_W1.W45
import C4W7.Certs.Stage2_Mid13_W1.W46
import C4W7.Certs.Stage2_Mid13_W1.W47
import C4W7.Certs.Stage2_Mid13_W1.W48
import C4W7.Certs.Stage2_Mid13_W1.W49
import C4W7.Certs.Stage2_Mid13_W1.W50
import C4W7.Certs.Stage2_Mid13_W1.W51
import C4W7.Certs.Stage2_Mid13_W1.W52
import C4W7.Certs.Stage2_Mid13_W1.W53
import C4W7.Certs.Stage2_Mid13_W1.W54
import C4W7.Certs.Stage2_Mid13_W1.W55
import C4W7.Certs.Stage2_Mid13_W1.W56
import C4W7.Certs.Stage2_Mid13_W1.W57
import C4W7.Certs.Stage2_Mid13_W1.W58
import C4W7.Certs.Stage2_Mid13_W1.W59
import C4W7.Certs.Stage2_Mid13_W1.W60
import C4W7.Certs.Stage2_Mid13_W1.W61
import C4W7.Certs.Stage2_Mid13_W1.W62
import C4W7.Certs.Stage2_Mid13_W1.W63

/-! Source: `偶高16起_中柱13以上_白1.c4e` | kind: `C4EB` | N=94108 | pairs=1065 | A-entries=5404 | usedB=[Stage1_Aux13_W0(128),Stage1_Aux13_W1(145),Stage1_Aux13_W2(19),Stage1_Aux11_W1(121),Stage1_OneLeft_W2(9),Stage1_OneLeft_W0(52),Stage1_OneLeft_W1(591)] -/
namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem all_ok : checkSubtree12 dag 13 0 stateTree proofTree = true :=
  (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_0 chk_1) (checkSubtree12_node chk_2 chk_3)) (checkSubtree12_node (checkSubtree12_node chk_4 chk_5) (checkSubtree12_node chk_6 chk_7))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_8 chk_9) (checkSubtree12_node chk_10 chk_11)) (checkSubtree12_node (checkSubtree12_node chk_12 chk_13) (checkSubtree12_node chk_14 chk_15)))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_16 chk_17) (checkSubtree12_node chk_18 chk_19)) (checkSubtree12_node (checkSubtree12_node chk_20 chk_21) (checkSubtree12_node chk_22 chk_23))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_24 chk_25) (checkSubtree12_node chk_26 chk_27)) (checkSubtree12_node (checkSubtree12_node chk_28 chk_29) (checkSubtree12_node chk_30 chk_31))))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_32 chk_33) (checkSubtree12_node chk_34 chk_35)) (checkSubtree12_node (checkSubtree12_node chk_36 chk_37) (checkSubtree12_node chk_38 chk_39))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_40 chk_41) (checkSubtree12_node chk_42 chk_43)) (checkSubtree12_node (checkSubtree12_node chk_44 chk_45) (checkSubtree12_node chk_46 chk_47)))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_48 chk_49) (checkSubtree12_node chk_50 chk_51)) (checkSubtree12_node (checkSubtree12_node chk_52 chk_53) (checkSubtree12_node chk_54 chk_55))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_56 chk_57) (checkSubtree12_node chk_58 chk_59)) (checkSubtree12_node (checkSubtree12_node chk_60 chk_61) (checkSubtree12_node chk_62 chk_63)))))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_64 chk_65) (checkSubtree12_node chk_66 chk_67)) (checkSubtree12_node (checkSubtree12_node chk_68 chk_69) (checkSubtree12_node chk_70 chk_71))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_72 chk_73) (checkSubtree12_node chk_74 chk_75)) (checkSubtree12_node (checkSubtree12_node chk_76 chk_77) (checkSubtree12_node chk_78 chk_79)))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_80 chk_81) (checkSubtree12_node chk_82 chk_83)) (checkSubtree12_node (checkSubtree12_node chk_84 chk_85) (checkSubtree12_node chk_86 chk_87))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_88 chk_89) (checkSubtree12_node chk_90 chk_91)) (checkSubtree12_node (checkSubtree12_node chk_92 chk_93) (checkSubtree12_node chk_94 chk_95))))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_96 chk_97) (checkSubtree12_node chk_98 chk_99)) (checkSubtree12_node (checkSubtree12_node chk_100 chk_101) (checkSubtree12_node chk_102 chk_103))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_104 chk_105) (checkSubtree12_node chk_106 chk_107)) (checkSubtree12_node (checkSubtree12_node chk_108 chk_109) (checkSubtree12_node chk_110 chk_111)))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_112 chk_113) (checkSubtree12_node chk_114 chk_115)) (checkSubtree12_node (checkSubtree12_node chk_116 chk_117) (checkSubtree12_node chk_118 chk_119))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_120 chk_121) (checkSubtree12_node chk_122 chk_123)) (checkSubtree12_node (checkSubtree12_node chk_124 chk_125) (checkSubtree12_node chk_126 chk_127))))))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_128 chk_129) (checkSubtree12_node chk_130 chk_131)) (checkSubtree12_node (checkSubtree12_node chk_132 chk_133) (checkSubtree12_node chk_134 chk_135))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_136 chk_137) (checkSubtree12_node chk_138 chk_139)) (checkSubtree12_node (checkSubtree12_node chk_140 chk_141) (checkSubtree12_node chk_142 chk_143)))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_144 chk_145) (checkSubtree12_node chk_146 chk_147)) (checkSubtree12_node (checkSubtree12_node chk_148 chk_149) (checkSubtree12_node chk_150 chk_151))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_152 chk_153) (checkSubtree12_node chk_154 chk_155)) (checkSubtree12_node (checkSubtree12_node chk_156 chk_157) (checkSubtree12_node chk_158 chk_159))))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_160 chk_161) (checkSubtree12_node chk_162 chk_163)) (checkSubtree12_node (checkSubtree12_node chk_164 chk_165) (checkSubtree12_node chk_166 chk_167))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_168 chk_169) (checkSubtree12_node chk_170 chk_171)) (checkSubtree12_node (checkSubtree12_node chk_172 chk_173) (checkSubtree12_node chk_174 chk_175)))) (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node (checkSubtree12_node chk_176 chk_177) (checkSubtree12_node chk_178 chk_179)) (checkSubtree12_node (checkSubtree12_node chk_180 chk_181) (checkSubtree12_node chk_182 chk_183))) checkSubtree12_empty))) checkSubtree12_empty))

theorem cert_ok : check12All dag proofTree = true := by
  unfold check12All
  have h1 : dag.cfg.valid = true := by decide
  have h2 : Nat.ble 1 dag.numNodes = true := by decide
  have h3 : checkSubtree12 dag dag.stateDepth 0 dag.stateTree proofTree = true := all_ok
  rw [h1, h2, h3]; rfl

theorem only_root_ok : checkOnlyRoot12 dag root196 rootWm rootProof = true := by
  decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
