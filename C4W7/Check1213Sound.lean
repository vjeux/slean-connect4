import C4W7.Block.Br13f
import C4W7.Check78Sound

/-!
# `check12` / `check13` 的正确性 (`C4W7.Check1213Sound`)

第二阶段（`check12`）：顶未知，`H ≥ CAP + 2 + 2k`；中心对一半用本表归纳，一半用第一阶段（`check7/8`，`T = CAP`，`R` 相同）的表。
第三阶段（`check13`）：没有重复块，`H ≥ 14`；中心对用第二阶段（`CAP = 14, R = 6`）和第一阶段（`T = 14, R = 6`）的表。

对外只需要这几条：

* `check12All_sound`、`check13All_sound`：整张表；
* `checkRoots12_sound`、`checkOnlyRoot12_sound`、`checkOnlyRoot13_sound`、`root13_sound`：根；
* `tower_side_of_onlyRoot12`、`tower_side_of_root12`、`tower_side_of_onlyRoot13`、`tower_side_of_root13`：直接给出
  `C4W7.seven_even_win_of_all_odd_towers` 要的中柱开局结论；
* `tower_cover_12`、`tower_cover_13`：实盘中柱高 `n` 落在模型中柱哪个高 `h`。
-/

namespace C4W7.Check1213Sound

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core C4W7.Block C4W7.Check78Sound
open C4W7.Check5Core (colH colF stateB stateHF mirrorState175)

/-! ## 第二阶段 -/

/-- `check12` 的模型参数。 -/
def g12 (cfg : C12Cfg) : BCfg where
  T := 18
  R := cfg.R
  CAP := cfg.cap
  LOW := cfg.cap + 2
  known := false
  free := false

theorem valid12_num {cfg : C12Cfg} (h : cfg.valid = true) :
    cfg.cap % 2 = 0 ∧ cfg.cap ≤ 14 ∧ cfg.R % 2 = 0 ∧ 2 ≤ cfg.R ∧ cfg.R + 6 ≤ cfg.cap := by
  unfold C12Cfg.valid at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_t, ble_t, beq_t, ble_t, ble_t, land_one, land_one] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h5 : cfg.R + 5 ≤ cfg.cap := h5
  omega

theorem g12_c {cfg : C12Cfg} (h : cfg.valid = true) : C12R (g12 cfg) cfg := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := valid12_num h
  exact ⟨⟨h3, h1, h4, by show 18 ≤ 18; omega, by show cfg.R ≤ 18; omega, fun h => (by cases h), fun _ => ⟨rfl, by show cfg.cap + 4 ≤ 18; omega, Or.inl h5⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, h5, h2⟩

theorem hok12 {cfg : C12Cfg} (h : cfg.valid = true) {k H : Nat} (h2 : H % 2 = 0) (hH : cfg.cap + 2 + 2 * k ≤ H) : HOk (g12 cfg) k H := by
  have hn := valid12_num h
  exact ⟨h2, fun h => (by cases h), fun _ => hH, fun h => (by have h : cfg.cap + 2 ≤ cfg.R := h; omega)⟩

/-- 高 `H` 的实盘 `b`（块加长 `2k`）属于 196 位状态 `s196`。 -/
def Matches12 (cfg : C12Cfg) (k H : Nat) (s196 : Nat) (b : Board) : Prop := Matches (g12 cfg) k H (dec196 s196) b

/-- 状态 `s196` 必胜：每个 `k`、每个偶数 `H ≥ CAP + 2 + 2k`，对应的实盘轮到白、白没有四连时，黑必胜。 -/
def StateWon12 (cfg : C12Cfg) (s196 : Nat) : Prop :=
  ∀ k H b, H % 2 = 0 → cfg.cap + 2 + 2 * k ≤ H → Matches12 cfg k H s196 b → toMove b = .white → ¬ HasFour H b .white → Won H b

def TableWon12 (dag : C12Dag) : Prop :=
  ∀ i, i < dag.numNodes → StateWon12 dag.cfg (PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree i)

/-- 一串第一阶段的表：每张都是某个通过 `check78All` 的证书的表，`T` 和 `R` 指定。 -/
def Stage1Tables (T R : Nat) (ts : List StateTable196) : Prop :=
  ∀ t, t ∈ ts → ∃ (d : C78Dag) (pt : PTree), t = d.toTable196 ∧ check78All d pt = true ∧ d.cfg.T = T ∧ d.cfg.R = R

theorem stage1_win {t : StateTable196} {d : C78Dag} {pt : PTree} (e : t = d.toTable196) (h : check78All d pt = true) :
    ∀ i, i < t.numNodes → ∀ N, WinN (bcfg d.cfg) N (tabS t.chunkLog t.stateDepth t.stateTree i) := by
  subst e
  exact fun i hi N => check78All_winN h N i hi

theorem btabs {cfg : C12Cfg} {ts : List StateTable196} (h : Stage1Tables cfg.cap cfg.R ts) : BTabs (g12 cfg) ts := by
  intro t ht
  obtain ⟨d, pt, e, h1, h2, h3⟩ := h t ht
  exact ⟨bcfg d.cfg, bcfg_ok (all_valid h1), rfl, h2, h3, stage1_win e h1⟩

theorem all_valid12 {dag : C12Dag} {pt : PTree} (h : check12All dag pt = true) : dag.cfg.valid = true := by
  unfold check12All at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.1

theorem check12All_winN {dag : C12Dag} {pt : PTree} (hB : Stage1Tables dag.cfg.cap dag.cfg.R dag.bTables) (h : check12All dag pt = true) :
    ∀ N i, i < dag.numNodes → WinN (g12 dag.cfg) N (dec196 (PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree i)) :=
  all_sound12 (g12_c (all_valid12 h)) (btabs hB) h

/-- **`check12All` 的正确性。** -/
theorem check12All_sound {dag : C12Dag} {pt : PTree} (hB : Stage1Tables dag.cfg.cap dag.cfg.R dag.bTables) (h : check12All dag pt = true) :
    TableWon12 dag := by
  intro i hi k H b h2 hH hM ht hnw
  exact check12All_winN hB h _ i hi k H b (hok12 (all_valid12 h) h2 hH) hM ht hnw (Nat.le_refl _)

/-- 左右翻转后的状态必胜，则原状态必胜。 -/
theorem StateWon12.of_mirror {cfg : C12Cfg} {x : Nat} (h : StateWon12 cfg (mirrorState196 x)) : StateWon12 cfg x := by
  intro k H b h2 hH hM ht hnw
  have h1 : Matches12 cfg k H (mirrorState196 x) (mirrorBoard b) := matches_cov (dec_mirror x).cov hM.mir
  have := h k H (mirrorBoard b) h2 hH h1 (by rw [toMove_mirrorBoard]; exact ht) (fun h => hnw (hasFour_of_mirrorBoard h))
  have := won_mirrorBoard this
  rwa [mirrorBoard_involutive] at this

/-- **根的核对。** -/
theorem checkRoots12_sound {dag : C12Dag} (hT : TableWon12 dag) :
    ∀ {l : List (Nat × Nat × Bool)}, checkRoots12 dag l = true → ∀ r ∈ l, StateWon12 dag.cfg r.1
  | [], _, r, hr => by cases hr
  | (e, i, m) :: rest, h, r, hr => by
      unfold checkRoots12 at h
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
      · exact checkRoots12_sound hT h3 r hr

/-- **只声明白某一手的根。** `rootShape12` 是与普通状态同一套的形状检查，内核可直接算。 -/
theorem checkOnlyRoot12_sound {dag : C12Dag} {pt : PTree} (hB : Stage1Tables dag.cfg.cap dag.cfg.R dag.bTables)
    (hall : check12All dag pt = true) {root wm ps : Nat} (hs : rootShape12 dag.cfg root = true) (h : checkOnlyRoot12 dag root wm ps = true) :
    ∃ h7 : wm < 7, ∀ k H b, H % 2 = 0 → dag.cfg.cap + 2 + 2 * k ≤ H → Matches12 dag.cfg k H root b → toMove b = .white →
      ¬ HasFour H (play b ⟨wm, h7⟩ .white) .white → Won H (play b ⟨wm, h7⟩ .white) := by
  obtain ⟨h7, h1⟩ := onlyRoot_sound12 (g12_c (all_valid12 hall)) (btabs hB) hall hs h
  exact ⟨h7, fun k H b h2 hH => h1 k H b (hok12 (all_valid12 hall) h2 hH)⟩

/-! ## 第三阶段 -/

/-- 一串第二阶段的表：每张都是某个通过 `check12All` 的证书的表（`CAP = 14, R = 6`）。 -/
def Stage2Tables (ts : List StateTable196) : Prop :=
  ∀ t, t ∈ ts → ∃ (d : C12Dag) (pt : PTree), t = d.toTable196 ∧ check12All d pt = true ∧ d.cfg.cap = 14 ∧ d.cfg.R = 6 ∧ Stage1Tables 14 6 d.bTables

/-- 高 `H` 的实盘 `b` 属于 175 位状态 `s175`。 -/
def Matches13 (H : Nat) (s175 : Nat) (b : Board) : Prop := Matches g13 0 H (dec175 s175) b

def StateWon13 (s175 : Nat) : Prop :=
  ∀ H b, H % 2 = 0 → 14 ≤ H → Matches13 H s175 b → toMove b = .white → ¬ HasFour H b .white → Won H b

def TableWon13 (dag : C13Dag) : Prop :=
  ∀ i, i < dag.numNodes → StateWon13 (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree i)

theorem tabs13 {dag : C13Dag} (hA : Stage2Tables dag.aTables) (hB : Stage1Tables 14 6 dag.bTables) : Tabs13 dag := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨d, pt, e, h1, h2, h3, h4⟩ := hA t ht
    refine ⟨g12 d.cfg, (g12_c (all_valid12 h1)).ok, rfl, h2, h3, ?_⟩
    subst e
    exact fun i hi N => check12All_winN (by rw [h2, h3]; exact h4) h1 N i hi
  · obtain ⟨d, pt, e, h1, h2, h3⟩ := hB t ht
    exact ⟨bcfg d.cfg, bcfg_ok (all_valid h1), rfl, h2, h3, stage1_win e h1⟩

/-- **`check13All` 的正确性。** -/
theorem check13All_sound {dag : C13Dag} {pt : PTree} (hA : Stage2Tables dag.aTables) (hB : Stage1Tables 14 6 dag.bTables)
    (h : check13All dag pt = true) : TableWon13 dag := by
  intro i hi H b h2 hH hM ht hnw
  exact all_sound13 (tabs13 hA hB) h _ i hi 0 H b (g13_hok h2 hH) hM ht hnw (Nat.le_refl _)

theorem StateWon13.of_mirror {x : Nat} (h : StateWon13 (mirrorState175 x)) : StateWon13 x := by
  intro H b h2 hH hM ht hnw
  have h1 : Matches13 H (mirrorState175 x) (mirrorBoard b) := matches_cov (dec_mirror13 x).cov hM.mir
  have := h H (mirrorBoard b) h2 hH h1 (by rw [toMove_mirrorBoard]; exact ht) (fun h => hnw (hasFour_of_mirrorBoard h))
  have := won_mirrorBoard this
  rwa [mirrorBoard_involutive] at this

/-- **表里指定下标的根**（可左右翻转）。 -/
theorem root13_sound {dag : C13Dag} (hT : TableWon13 dag) {root i : Nat} {mir : Bool}
    (h : (Nat.ble (Nat.add i 1) dag.numNodes && Nat.beq (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree i)
      (if mir then mirrorState175 root else root)) = true) : StateWon13 root := by
  rw [Bool.and_eq_true, ble_t, beq_t] at h
  have h4 := hT i h.1
  rw [h.2] at h4
  cases mir
  · exact h4
  · exact h4.of_mirror

/-- **只声明白某一手的根。** -/
theorem checkOnlyRoot13_sound {dag : C13Dag} {pt : PTree} (hA : Stage2Tables dag.aTables) (hB : Stage1Tables 14 6 dag.bTables)
    (hall : check13All dag pt = true) {root wm ps : Nat} (hs : rootShape13 root = true) (h : checkOnlyRoot13 dag root wm ps = true) :
    ∃ h7 : wm < 7, ∀ H b, H % 2 = 0 → 14 ≤ H → Matches13 H root b → toMove b = .white →
      ¬ HasFour H (play b ⟨wm, h7⟩ .white) .white → Won H (play b ⟨wm, h7⟩ .white) :=
  onlyRoot_sound13 (tabs13 hA hB) hall hs h

/-! ## 中柱开局 -/

theorem white_turn {n : Nat} (hn : n % 2 = 1) : toMove (towerPos n) = .white := by
  rw [toMove_towerPos]; unfold turnPlayer; rw [ite_eq_right (by omega)]

theorem side_legal {H n : Nat} {w : Fin 7} (hw : w ≠ 3) (hH : 0 < H) : Legal H (towerPos n) w := by
  unfold Legal towerPos; rw [ite_eq_right hw]; exact hH

/-- 由第二阶段“只声明白第 `w` 手”的证书得到中柱开局的结论。 -/
theorem tower_side_of_onlyRoot12 {dag : C12Dag} {pt : PTree} (hB : Stage1Tables dag.cfg.cap dag.cfg.R dag.bTables)
    (hall : check12All dag pt = true) {root ps h : Nat} {w : Fin 7} (hw : w ≠ 3) (hs : rootShape12 dag.cfg root = true)
    (hr : rootIs root (towerS h) = true) (hh : h ≤ 18) (hc : checkOnlyRoot12 dag root w.val ps = true) {k H n : Nat} (h2 : H % 2 = 0)
    (hH : dag.cfg.cap + 2 + 2 * k ≤ H) (hn : n % 2 = 1) (hT : TowerH (g12 dag.cfg) k H h n) : Won H (play (towerPos n) w .white) := by
  have hv := all_valid12 hall
  obtain ⟨h7, h1⟩ := checkOnlyRoot12_sound hB hall hs hc
  exact h1 k H (towerPos n) h2 hH (matches_cov (rootIs_seq (fun _ _ => towerS_lt hh) hr).cov (matches_tower (g12_c hv).ok (hok12 hv h2 hH) hT))
    (white_turn hn) (tower_play_no_four hw .white .white)

/-- 由第二阶段“表里有中柱状态”的证书得到中柱开局的结论。 -/
theorem tower_side_of_root12 {cfg : C12Cfg} (hv : cfg.valid = true) {root h : Nat} {w : Fin 7} (hw : w ≠ 3)
    (hr : rootIs root (towerS h) = true) (hh : h ≤ 18) (hS : StateWon12 cfg root) {k H n : Nat} (h2 : H % 2 = 0)
    (hH : cfg.cap + 2 + 2 * k ≤ H) (hn : n % 2 = 1) (hT : TowerH (g12 cfg) k H h n) : Won H (play (towerPos n) w .white) := by
  have hW := hS k H (towerPos n) h2 hH
    (matches_cov (rootIs_seq (fun _ _ => towerS_lt hh) hr).cov (matches_tower (g12_c hv).ok (hok12 hv h2 hH) hT)) (white_turn hn) (towerPos_no_white_four _ _)
  exact won_after_white hW (white_turn hn) (tower_no_four _ _ _) (side_legal hw (by omega))

/-- 175 位状态 `x` 恰好就是抽象态 `s`（内核可直接算）。 -/
def rootIs13 (x : Nat) (s : ASt) : Bool :=
  (List.range 7).all fun c =>
    Nat.beq (colH (stateHF x) c) (s.h c) && Nat.beq (colF (stateHF x) c) (s.f c) && Nat.beq 0 (s.m c) &&
      (List.range 19).all fun r => (Nat.testBit (stateB x) (19 * c + r)) == Nat.beq (s.B c r) 1

theorem rootIs13_seq {x : Nat} {s : ASt} (hB : ∀ c r, s.B c r = 1 → r < 19) (h : rootIs13 x s = true) : SEq (dec175 x) s := by
  intro c hc
  unfold rootIs13 at h
  rw [List.all_eq_true] at h
  have h := h c (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun r => ?_, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3⟩
  unfold dec175
  rw [dec13_B]
  constructor
  · rintro ⟨hr, h5⟩
    have := h4 r (List.mem_range.mpr hr)
    rw [h5] at this
    exact beq_t.mp (by simpa using this)
  · intro h5
    have hr := hB c r h5
    have := h4 r (List.mem_range.mpr hr)
    rw [beq_t.mpr h5] at this
    exact ⟨hr, by simpa using this⟩

/-- 由第三阶段“只声明白第 `w` 手”的证书得到中柱开局的结论。 -/
theorem tower_side_of_onlyRoot13 {dag : C13Dag} {pt : PTree} (hA : Stage2Tables dag.aTables) (hB : Stage1Tables 14 6 dag.bTables)
    (hall : check13All dag pt = true) {root ps h : Nat} {w : Fin 7} (hw : w ≠ 3) (hs : rootShape13 root = true)
    (hr : rootIs13 root (towerS h) = true) (hh : h ≤ 18) (hc : checkOnlyRoot13 dag root w.val ps = true) {H n : Nat} (h2 : H % 2 = 0)
    (hH : 14 ≤ H) (hn : n % 2 = 1) (hT : TowerH g13 0 H h n) : Won H (play (towerPos n) w .white) := by
  obtain ⟨h7, h1⟩ := checkOnlyRoot13_sound hA hB hall hs hc
  exact h1 H (towerPos n) h2 hH (matches_cov (rootIs13_seq (fun _ _ => towerS_lt hh) hr).cov (matches_tower g13_ok (g13_hok h2 hH) hT))
    (white_turn hn) (tower_play_no_four hw .white .white)

/-- 由第三阶段“表里有中柱状态”的证书得到中柱开局的结论。 -/
theorem tower_side_of_root13 {root h : Nat} {w : Fin 7} (hw : w ≠ 3) (hr : rootIs13 root (towerS h) = true) (hh : h ≤ 18)
    (hS : StateWon13 root) {H n : Nat} (h2 : H % 2 = 0) (hH : 14 ≤ H) (hn : n % 2 = 1) (hT : TowerH g13 0 H h n) :
    Won H (play (towerPos n) w .white) := by
  have hW := hS H (towerPos n) h2 hH (matches_cov (rootIs13_seq (fun _ _ => towerS_lt hh) hr).cov (matches_tower g13_ok (g13_hok h2 hH) hT))
    (white_turn hn) (towerPos_no_white_four _ _)
  exact won_after_white hW (white_turn hn) (tower_no_four _ _ _) (side_legal hw (by omega))

/-- 第二阶段：高 `H` 的实盘上，每个奇数高的中柱落在哪个模型中柱。 -/
theorem tower_cover_12 {cfg : C12Cfg} (hv : cfg.valid = true) {k H n : Nat} (h2 : H % 2 = 0) (hn : n % 2 = 1) (hlt : n < H) :
    ∃ h, h % 2 = 1 ∧ h ≤ cfg.cap + 1 ∧ (h < cfg.R ∨ h = cfg.R + 1 ∨ cfg.R + 5 ≤ h) ∧ TowerH (g12 cfg) k H h n := by
  obtain ⟨h1, _, h3, h4, h5⟩ := valid12_num hv
  by_cases a : n < cfg.R
  · exact ⟨n, hn, by omega, Or.inl a, Or.inl ⟨Nat.le_of_lt a, rfl, by show n ≤ cfg.cap + 1; omega⟩⟩
  · by_cases b : n ≤ cfg.R + 5 + 2 * k
    · exact ⟨cfg.R + 1, by omega, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, h5, hn, by show cfg.R + 1 ≤ n; omega, b⟩)⟩
    · by_cases c : n ≤ cfg.cap + 1 + 2 * k
      · exact ⟨n - 2 * k, by omega, by omega, Or.inr (Or.inr (by omega)), Or.inr (Or.inr (Or.inl ⟨by show cfg.R + 5 ≤ n - 2 * k; omega, by omega, by
          show n - 2 * k ≤ cfg.cap + 1; omega⟩))⟩
      · exact ⟨cfg.cap + 1, by omega, by omega, Or.inr (Or.inr (by omega)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hn, by show cfg.cap + 1 + 2 * k ≤ n; omega, by omega⟩))⟩

/-- 第三阶段：每个奇数高的中柱落在哪个模型中柱（`13` 代表 `13` 以上）。 -/
theorem tower_cover_13 {H n : Nat} (hn : n % 2 = 1) (hlt : n < H) :
    ∃ h, h % 2 = 1 ∧ h ≤ 13 ∧ TowerH g13 0 H h n := by
  by_cases a : n ≤ 13
  · exact ⟨n, hn, a, Or.inl ⟨by show n ≤ 18; omega, rfl, a⟩⟩
  · exact ⟨13, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hn, by show 12 + 1 + 2 * 0 ≤ n; omega, by omega⟩))⟩

end C4W7.Check1213Sound
