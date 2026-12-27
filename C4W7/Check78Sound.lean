import C4W7.Block.Br78i
import C4W7.Block.Tower

/-!
# `check7` / `check8` 的正确性 (`C4W7.Check78Sound`)

`check78All dag pt = true` ⇒ 对每个 `k`，高 `H = T + 2k` 的实盘上，凡是对应到表里某个状态、轮到白、白还没有四连的局面，
黑都必胜。

对外只需要这几条：

* `check78All_sound`：整张表；
* `checkRoots78_sound`：表里指定下标的根（可左右翻转）；
* `checkOnlyRoot78_sound`：只声明白某一手的根；
* `tower_side_of_onlyRoot78`、`tower_side_of_root78`、`tower_full_of_root78`：直接给出
  `C4W7.seven_even_win_of_all_odd_towers` 要的中柱开局结论；
* `tower_cover_78`：实盘中柱高 `n` 落在模型中柱哪个高 `h`。
-/

namespace C4W7.Check78Sound

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Block

/-- 本检查器对应的模型参数：顶已知，`H = T + 2k`。 -/
def bcfg (cfg : C78Cfg) : BCfg where
  T := cfg.T
  R := cfg.R
  CAP := cfg.T
  LOW := cfg.T
  known := true
  free := cfg.hasFreeInBlock

theorem land_one (n : Nat) : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n

theorem valid_num {cfg : C78Cfg} (h : cfg.valid = true) :
    cfg.T % 2 = 0 ∧ cfg.T ≤ 18 ∧ cfg.R % 2 = 0 ∧ 2 ≤ cfg.R ∧ cfg.R + 6 ≤ cfg.T := by
  unfold C78Cfg.valid at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_t, ble_t, beq_t, ble_t, ble_t, land_one, land_one] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h5 : cfg.R + 5 ≤ cfg.T := h5
  omega

theorem bcfg_ok {cfg : C78Cfg} (h : cfg.valid = true) : (bcfg cfg).Ok := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := valid_num h
  exact ⟨h3, h1, h4, h2, by show cfg.R ≤ 18; omega, fun _ => ⟨rfl, rfl, h5⟩, fun h => by cases h⟩

theorem bcfg_cfgR {cfg : C78Cfg} (h : cfg.valid = true) : CfgR (bcfg cfg) cfg := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := valid_num h
  exact ⟨rfl, rfl, rfl, by show cfg.R + 6 ≤ 18; omega, h2⟩

theorem hok {cfg : C78Cfg} (h : cfg.valid = true) (k : Nat) : HOk (bcfg cfg) k (cfg.T + 2 * k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := valid_num h
  exact ⟨by omega, fun _ => rfl, fun h => (by cases h), fun h => (by have h : cfg.T + 2 ≤ cfg.R := h; omega)⟩

/-- 高 `T + 2k` 的实盘 `b` 属于 196 位状态 `s196`。 -/
def Matches78 (cfg : C78Cfg) (k : Nat) (s196 : Nat) (b : Board) : Prop :=
  Matches (bcfg cfg) k (cfg.T + 2 * k) (dec196 s196) b

/-- 状态 `s196` 必胜：每个 `k`，对应的实盘轮到白、白没有四连时，黑必胜。 -/
def StateWon78 (cfg : C78Cfg) (s196 : Nat) : Prop :=
  ∀ k b, Matches78 cfg k s196 b → toMove b = .white → ¬ HasFour (cfg.T + 2 * k) b .white → Won (cfg.T + 2 * k) b

/-- 表里每个状态都必胜。 -/
def TableWon78 (dag : C78Dag) : Prop :=
  ∀ i, i < dag.numNodes → StateWon78 dag.cfg (PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree i)

theorem all_valid {dag : C78Dag} {pt : PTree} (h : check78All dag pt = true) : dag.cfg.valid = true := by
  unfold check78All at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.1

/-- 归纳形式（供 Stage 2 / 3 续用）。 -/
theorem check78All_winN {dag : C78Dag} {pt : PTree} (h : check78All dag pt = true) :
    ∀ N i, i < dag.numNodes → WinN (bcfg dag.cfg) N (dec196 (PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree i)) :=
  all_sound (bcfg_ok (all_valid h)) (bcfg_cfgR (all_valid h)) rfl h

/-- **`check78All` 的正确性。** -/
theorem check78All_sound {dag : C78Dag} {pt : PTree} (h : check78All dag pt = true) : TableWon78 dag := by
  intro i hi k b hM ht hnw
  exact check78All_winN h _ i hi k _ b (hok (all_valid h) k) hM ht hnw (Nat.le_refl _)

/-- 左右翻转后的状态必胜，则原状态必胜。 -/
theorem StateWon78.of_mirror {cfg : C78Cfg} {x : Nat} (h : StateWon78 cfg (mirrorState196 x)) : StateWon78 cfg x := by
  intro k b hM ht hnw
  have h1 : Matches78 cfg k (mirrorState196 x) (mirrorBoard b) :=
    matches_cov (dec_mirror x).cov hM.mir
  have := h k (mirrorBoard b) h1 (by rw [toMove_mirrorBoard]; exact ht) (fun h => hnw (hasFour_of_mirrorBoard h))
  have := won_mirrorBoard this
  rwa [mirrorBoard_involutive] at this

/-- **根的核对。** -/
theorem checkRoots78_sound {dag : C78Dag} (hT : TableWon78 dag) :
    ∀ {l : List (Nat × Nat × Bool)}, checkRoots78 dag l = true → ∀ r ∈ l, StateWon78 dag.cfg r.1
  | [], _, r, hr => by cases hr
  | (e, i, m) :: rest, h, r, hr => by
      unfold checkRoots78 at h
      dsimp only at h
      rw [Bool.and_eq_true, Bool.and_eq_true, ble_t, beq_t] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rcases List.mem_cons.mp hr with hr | hr
      · subst hr
        have h4 := hT i h1
        rw [h2] at h4
        cases m
        · exact h4
        · exact h4.of_mirror
      · exact checkRoots78_sound hT h3 r hr

/-- **只声明白某一手的根。** 白下完那一手没有成四，则黑必胜。
    `rootShape78` 是与普通状态同一套的形状检查，内核可直接算。 -/
theorem checkOnlyRoot78_sound {dag : C78Dag} {pt : PTree} (hall : check78All dag pt = true) {root wm ps : Nat}
    (hs : rootShape78 dag.cfg root = true) (h : checkOnlyRoot78 dag root wm ps = true) :
    ∃ h7 : wm < 7, ∀ k b, Matches78 dag.cfg k root b → toMove b = .white →
      ¬ HasFour (dag.cfg.T + 2 * k) (play b ⟨wm, h7⟩ .white) .white → Won (dag.cfg.T + 2 * k) (play b ⟨wm, h7⟩ .white) := by
  obtain ⟨h7, h1⟩ := onlyRoot_sound (bcfg_ok (all_valid hall)) (bcfg_cfgR (all_valid hall)) rfl hall hs h
  exact ⟨h7, fun k b => h1 k _ b (hok (all_valid hall) k)⟩

/-! ## 中柱开局 -/

theorem towerS_lt {h c r : Nat} (hh : h ≤ 18) (h1 : (towerS h).B c r = 1) : r < 19 := by
  unfold towerS at h1; dsimp only at h1
  split at h1
  · omega
  · cases h1

theorem fullS_lt {h w c r : Nat} (hh : h ≤ 18) (h1 : (fullS h w).B c r = 1) : r < 19 := by
  unfold fullS at h1; dsimp only at h1
  split at h1
  · rename_i h2; rcases h2 with h2 | h2 <;> omega
  · cases h1

/-- 由“只声明白第 `w` 手”的证书得到中柱开局的结论。 -/
theorem tower_side_of_onlyRoot78 {dag : C78Dag} {pt : PTree} (hall : check78All dag pt = true) {root ps h : Nat} {w : Fin 7}
    (hw : w ≠ 3) (hs : rootShape78 dag.cfg root = true) (hr : rootIs root (towerS h) = true) (hh : h ≤ 18)
    (hc : checkOnlyRoot78 dag root w.val ps = true) {k n : Nat} (hn : n % 2 = 1)
    (hT : TowerH (bcfg dag.cfg) k (dag.cfg.T + 2 * k) h n) :
    Won (dag.cfg.T + 2 * k) (play (towerPos n) w .white) := by
  have hv := all_valid hall
  obtain ⟨h7, h1⟩ := checkOnlyRoot78_sound hall hs hc
  refine h1 k (towerPos n) ?_ ?_ (tower_play_no_four hw .white .white)
  · exact matches_cov (rootIs_seq (fun _ _ => towerS_lt hh) hr).cov (matches_tower (bcfg_ok hv) (hok hv k) hT)
  · rw [toMove_towerPos]; unfold turnPlayer; rw [ite_eq_right (by omega)]

/-- 由“表里有中柱状态”的证书得到中柱开局的结论（白任何一手都行）。 -/
theorem tower_side_of_root78 {cfg : C78Cfg} (hv : cfg.valid = true) {root h : Nat} {w : Fin 7} (hw : w ≠ 3)
    (hr : rootIs root (towerS h) = true) (hh : h ≤ 18) (hS : StateWon78 cfg root) {k n : Nat} (hn : n % 2 = 1)
    (hT : TowerH (bcfg cfg) k (cfg.T + 2 * k) h n) : Won (cfg.T + 2 * k) (play (towerPos n) w .white) := by
  have ht : toMove (towerPos n) = .white := by
    rw [toMove_towerPos]; unfold turnPlayer; rw [ite_eq_right (by omega)]
  have hW := hS k (towerPos n) (matches_cov (rootIs_seq (fun _ _ => towerS_lt hh) hr).cov (matches_tower (bcfg_ok hv) (hok hv k) hT)) ht
    (towerPos_no_white_four _ _)
  have hvn := valid_num hv
  have hl : Legal (cfg.T + 2 * k) (towerPos n) w := by
    unfold Legal towerPos; rw [ite_eq_right hw]; show 0 < _; omega
  exact won_after_white hW ht (tower_no_four _ _ _) hl

/-- 由“中柱满、黑先在第 `w` 列落一子”的证书得到满中柱的结论。 -/
theorem tower_full_of_root78 {cfg : C78Cfg} (hv : cfg.valid = true) {root : Nat} {w : Fin 7} (hw : w ≠ 3)
    (hr : rootIs root (fullS cfg.T w.val) = true) (hS : StateWon78 cfg root) (k : Nat) :
    Won (cfg.T + 2 * k) (towerPos (cfg.T + 2 * k)) := by
  have hvn := valid_num hv
  have hT : TowerH (bcfg cfg) k (cfg.T + 2 * k) cfg.T (cfg.T + 2 * k) :=
    Or.inr (Or.inr (Or.inl ⟨by show cfg.R + 5 ≤ cfg.T; omega, rfl, Nat.le_refl _⟩))
  have hw' : w.val ≠ 3 := fun h => hw (Fin.ext h)
  have ht : toMove (towerPos (cfg.T + 2 * k)) = .black := by
    rw [toMove_towerPos]; unfold turnPlayer; rw [ite_eq_left (by omega)]
  have hl : Legal (cfg.T + 2 * k) (towerPos (cfg.T + 2 * k)) w := by
    unfold Legal towerPos; rw [ite_eq_right hw]; show 0 < _; omega
  refine won_step_black ht (towerPos_no_white_four _ _) hl ?_
  refine hS k _ (matches_cov (rootIs_seq (fun _ _ => fullS_lt hvn.2.1) hr).cov (matches_full hw' (bcfg_ok hv) (hok hv k) hT)) (white_move ht)
    (tower_play_no_four hw .black .white)

/-- 高 `T + 2k` 的实盘上，每个奇数高的中柱落在哪个模型中柱。 -/
theorem tower_cover_78 {cfg : C78Cfg} (hv : cfg.valid = true) {k n : Nat} (hn : n % 2 = 1) (hlt : n < cfg.T + 2 * k) :
    ∃ h, h % 2 = 1 ∧ h < cfg.T ∧ (h < cfg.R ∨ h = cfg.R + 1 ∨ cfg.R + 5 ≤ h) ∧ TowerH (bcfg cfg) k (cfg.T + 2 * k) h n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := valid_num hv
  by_cases a : n < cfg.R
  · exact ⟨n, hn, by omega, Or.inl a, Or.inl ⟨Nat.le_of_lt a, rfl, by show n ≤ cfg.T + 1; omega⟩⟩
  · by_cases b : n ≤ cfg.R + 5 + 2 * k
    · exact ⟨cfg.R + 1, by omega, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, h5, hn, by show cfg.R + 1 ≤ n; omega, b⟩)⟩
    · exact ⟨n - 2 * k, by omega, by omega, Or.inr (Or.inr (by omega)), Or.inr (Or.inr (Or.inl ⟨by show cfg.R + 5 ≤ n - 2 * k; omega, by omega, by
        show n - 2 * k ≤ cfg.T; omega⟩))⟩

end C4W7.Check78Sound
