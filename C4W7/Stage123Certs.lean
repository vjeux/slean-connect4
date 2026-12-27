import C4W7.Stage123Top
import C4W7.Certs.Stage1_Aux11_W0.Cert
import C4W7.Certs.Stage1_Aux11_W1.Cert
import C4W7.Certs.Stage1_Aux13_W0.Cert
import C4W7.Certs.Stage1_Aux13_W1.Cert
import C4W7.Certs.Stage1_Aux13_W2.Cert
import C4W7.Certs.Stage1_MidFull.Cert
import C4W7.Certs.Stage1_OneLeft_W0.Cert
import C4W7.Certs.Stage1_OneLeft_W1.Cert
import C4W7.Certs.Stage1_OneLeft_W2.Cert
import C4W7.Certs.Stage2_Aux13_W0.Cert
import C4W7.Certs.Stage2_Aux13_W1.Cert
import C4W7.Certs.Stage2_Aux13_W2.Cert
import C4W7.Certs.Stage2_Mid13_W0.Cert
import C4W7.Certs.Stage2_Mid13_W1.Cert
import C4W7.Certs.Stage2_Mid13_W2.Cert
import C4W7.Certs.Stage3_Mid11_W0.Cert
import C4W7.Certs.Stage3_Mid11_W1.Cert
import C4W7.Certs.Stage3_Mid11_W2.Cert

/-!
# 18 份真实证书的合流 (`C4W7.Stage123Certs`)

等 `scripts/build_stage123_all.sh` 把 18 个证书模块编译完，直接编译这个文件即可。模块名就是脚本里的名字。最后两条：

* `won_side_ge11`：偶数 `H ≥ 14`、`n` 奇、`11 ≤ n < H`、`w ≤ 2`，黑必胜；
* `won_full_ge14`：偶数 `H ≥ 14` 的满中柱，黑必胜。
-/

namespace C4W7.Stage123Certs

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core C4W7.Block C4W7.Check78Sound C4W7.Check1213Sound C4W7.Stage123Top C4W7.Certs

/-! 每张第一阶段表都合格。 -/
theorem g1_a0 : Good1 14 6 Stage1_Aux11_W0.table196 := ⟨_, _, rfl, Stage1_Aux11_W0.cert_ok, rfl, rfl⟩
theorem g1_a1 : Good1 14 6 Stage1_Aux11_W1.table196 := ⟨_, _, rfl, Stage1_Aux11_W1.cert_ok, rfl, rfl⟩
theorem g1_b0 : Good1 14 6 Stage1_Aux13_W0.table196 := ⟨_, _, rfl, Stage1_Aux13_W0.cert_ok, rfl, rfl⟩
theorem g1_b1 : Good1 14 6 Stage1_Aux13_W1.table196 := ⟨_, _, rfl, Stage1_Aux13_W1.cert_ok, rfl, rfl⟩
theorem g1_b2 : Good1 14 6 Stage1_Aux13_W2.table196 := ⟨_, _, rfl, Stage1_Aux13_W2.cert_ok, rfl, rfl⟩
theorem g1_f : Good1 14 6 Stage1_MidFull.table196 := ⟨_, _, rfl, Stage1_MidFull.cert_ok, rfl, rfl⟩
theorem g1_o0 : Good1 14 6 Stage1_OneLeft_W0.table196 := ⟨_, _, rfl, Stage1_OneLeft_W0.cert_ok, rfl, rfl⟩
theorem g1_o1 : Good1 14 6 Stage1_OneLeft_W1.table196 := ⟨_, _, rfl, Stage1_OneLeft_W1.cert_ok, rfl, rfl⟩
theorem g1_o2 : Good1 14 6 Stage1_OneLeft_W2.table196 := ⟨_, _, rfl, Stage1_OneLeft_W2.cert_ok, rfl, rfl⟩

/-- 证书实际引用哪几张表由导出器决定；这里逐张对上，不依赖具体名单。 -/
macro "stage1_tabs" : tactic => `(tactic|
  repeat (first
    | exact Stage1Tables.nil
    | refine Stage1Tables.cons (by with_reducible first
        | exact g1_a0 | exact g1_a1 | exact g1_b0 | exact g1_b1 | exact g1_b2 | exact g1_f | exact g1_o0 | exact g1_o1 | exact g1_o2) ?_))

/-! 每张第二阶段表都合格。 -/
theorem g2_a0 : Good2 Stage2_Aux13_W0.table196 := ⟨_, _, rfl, Stage2_Aux13_W0.cert_ok, rfl, rfl, by unfold Stage2_Aux13_W0.dag; stage1_tabs⟩
theorem g2_a1 : Good2 Stage2_Aux13_W1.table196 := ⟨_, _, rfl, Stage2_Aux13_W1.cert_ok, rfl, rfl, by unfold Stage2_Aux13_W1.dag; stage1_tabs⟩
theorem g2_a2 : Good2 Stage2_Aux13_W2.table196 := ⟨_, _, rfl, Stage2_Aux13_W2.cert_ok, rfl, rfl, by unfold Stage2_Aux13_W2.dag; stage1_tabs⟩
theorem g2_m0 : Good2 Stage2_Mid13_W0.table196 := ⟨_, _, rfl, Stage2_Mid13_W0.cert_ok, rfl, rfl, by unfold Stage2_Mid13_W0.dag; stage1_tabs⟩
theorem g2_m1 : Good2 Stage2_Mid13_W1.table196 := ⟨_, _, rfl, Stage2_Mid13_W1.cert_ok, rfl, rfl, by unfold Stage2_Mid13_W1.dag; stage1_tabs⟩
theorem g2_m2 : Good2 Stage2_Mid13_W2.table196 := ⟨_, _, rfl, Stage2_Mid13_W2.cert_ok, rfl, rfl, by unfold Stage2_Mid13_W2.dag; stage1_tabs⟩

macro "stage2_tabs" : tactic => `(tactic|
  repeat (first
    | exact Stage2Tables.nil
    | refine Stage2Tables.cons (by with_reducible first
        | exact g2_a0 | exact g2_a1 | exact g2_a2 | exact g2_m0 | exact g2_m1 | exact g2_m2) ?_))

/-! 九个开局证书。 -/
theorem o0 : OneLeft 0 Stage1_OneLeft_W0.dag Stage1_OneLeft_W0.proofTree Stage1_OneLeft_W0.root196 Stage1_OneLeft_W0.rootProof :=
  ⟨Stage1_OneLeft_W0.cert_ok, rfl, rfl, by decide +kernel, by decide +kernel, Stage1_OneLeft_W0.only_root_ok⟩
theorem o1 : OneLeft 1 Stage1_OneLeft_W1.dag Stage1_OneLeft_W1.proofTree Stage1_OneLeft_W1.root196 Stage1_OneLeft_W1.rootProof :=
  ⟨Stage1_OneLeft_W1.cert_ok, rfl, rfl, by decide +kernel, by decide +kernel, Stage1_OneLeft_W1.only_root_ok⟩
theorem o2 : OneLeft 2 Stage1_OneLeft_W2.dag Stage1_OneLeft_W2.proofTree Stage1_OneLeft_W2.root196 Stage1_OneLeft_W2.rootProof :=
  ⟨Stage1_OneLeft_W2.cert_ok, rfl, rfl, by decide +kernel, by decide +kernel, Stage1_OneLeft_W2.only_root_ok⟩

theorem m0 : Mid13 0 Stage2_Mid13_W0.dag Stage2_Mid13_W0.proofTree Stage2_Mid13_W0.root196 Stage2_Mid13_W0.rootProof :=
  ⟨Stage2_Mid13_W0.cert_ok, rfl, rfl, by unfold Stage2_Mid13_W0.dag; stage1_tabs, by decide +kernel, by decide +kernel, Stage2_Mid13_W0.only_root_ok⟩
theorem m1 : Mid13 1 Stage2_Mid13_W1.dag Stage2_Mid13_W1.proofTree Stage2_Mid13_W1.root196 Stage2_Mid13_W1.rootProof :=
  ⟨Stage2_Mid13_W1.cert_ok, rfl, rfl, by unfold Stage2_Mid13_W1.dag; stage1_tabs, by decide +kernel, by decide +kernel, Stage2_Mid13_W1.only_root_ok⟩
theorem m2 : Mid13 2 Stage2_Mid13_W2.dag Stage2_Mid13_W2.proofTree Stage2_Mid13_W2.root196 Stage2_Mid13_W2.rootProof :=
  ⟨Stage2_Mid13_W2.cert_ok, rfl, rfl, by unfold Stage2_Mid13_W2.dag; stage1_tabs, by decide +kernel, by decide +kernel, Stage2_Mid13_W2.only_root_ok⟩

theorem e0 : Mid11 0 Stage3_Mid11_W0.dag Stage3_Mid11_W0.proofTree Stage3_Mid11_W0.root175 Stage3_Mid11_W0.rootProof :=
  ⟨Stage3_Mid11_W0.cert_ok, by unfold Stage3_Mid11_W0.dag; stage2_tabs, by unfold Stage3_Mid11_W0.dag; stage1_tabs, by decide +kernel, by decide +kernel, Stage3_Mid11_W0.only_root_ok⟩
theorem e1 : Mid11 1 Stage3_Mid11_W1.dag Stage3_Mid11_W1.proofTree Stage3_Mid11_W1.root175 Stage3_Mid11_W1.rootProof :=
  ⟨Stage3_Mid11_W1.cert_ok, by unfold Stage3_Mid11_W1.dag; stage2_tabs, by unfold Stage3_Mid11_W1.dag; stage1_tabs, by decide +kernel, by decide +kernel, Stage3_Mid11_W1.only_root_ok⟩
theorem e2 : Mid11 2 Stage3_Mid11_W2.dag Stage3_Mid11_W2.proofTree Stage3_Mid11_W2.root175 Stage3_Mid11_W2.rootProof :=
  ⟨Stage3_Mid11_W2.cert_ok, by unfold Stage3_Mid11_W2.dag; stage2_tabs, by unfold Stage3_Mid11_W2.dag; stage1_tabs, by decide +kernel, by decide +kernel, Stage3_Mid11_W2.only_root_ok⟩

/-- **偶数 `H ≥ 14`：中柱 `n ≥ 11` 颗、白走第 `0、1、2` 列之后，黑必胜。** -/
theorem won_side_ge11 {H n : Nat} (hH : 14 ≤ H) (he : H % 2 = 0) (hn : n % 2 = 1) (h11 : 11 ≤ n) (hlt : n < H) :
    ∀ w : Fin 7, w.val ≤ 2 → Won H (play (towerPos n) w .white) := by
  intro w hw
  have h : w = 0 ∨ w = 1 ∨ w = 2 := by
    rcases w with ⟨v, hv⟩
    have hw : v ≤ 2 := hw
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with e | e | e <;> subst e <;> simp
  rcases h with e | e | e <;> subst e
  · exact side_ge11 (by decide) o0 m0 e0 hH he hn h11 hlt
  · exact side_ge11 (by decide) o1 m1 e1 hH he hn h11 hlt
  · exact side_ge11 (by decide) o2 m2 e2 hH he hn h11 hlt

/-- 满中柱证书的根：黑先在第 `w` 列落一子。 -/
theorem won_full_ge14 {H : Nat} (hH : 14 ≤ H) (he : H % 2 = 0) : Won H (towerPos H) :=
  full_ge14 Stage1_MidFull.cert_ok rfl Stage1_MidFull.root_list_ok (List.mem_cons_self ..) (w := 2) (by decide) (by decide +kernel) hH he

end C4W7.Stage123Certs
