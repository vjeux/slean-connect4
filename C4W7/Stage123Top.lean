import C4W7.Check1213Sound

/-!
# 三个阶段合起来：中柱 11 颗以上的全部开局 (`C4W7.Stage123Top`)

这里只假设证书通过检查器，不引用具体证书模块。最后得到：每个偶数 `H ≥ 14`，

* 中柱满（`H` 颗）时黑必胜；
* 中柱 `n` 颗（`n` 奇，`11 ≤ n < H`）、白在第 `0、1、2` 列落子后，黑必胜。

这正是 `C4W7.seven_even_win_of_all_odd_towers` 里 `n ≥ 11` 的部分和 `hfull`；`n ≤ 9` 归 `check5`。
-/

namespace C4W7.Stage123Top

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core C4W7.Block C4W7.Check78Sound C4W7.Check1213Sound

/-! ## 拼 `Stage1Tables` / `Stage2Tables` 用的小工具 -/

/-- 一张合格的第一阶段表。 -/
def Good1 (T R : Nat) (t : StateTable196) : Prop :=
  ∃ (d : C78Dag) (pt : PTree), t = d.toTable196 ∧ check78All d pt = true ∧ d.cfg.T = T ∧ d.cfg.R = R

/-- 一张合格的第二阶段表。 -/
def Good2 (t : StateTable196) : Prop :=
  ∃ (d : C12Dag) (pt : PTree), t = d.toTable196 ∧ check12All d pt = true ∧ d.cfg.cap = 14 ∧ d.cfg.R = 6 ∧ Stage1Tables 14 6 d.bTables

theorem Stage1Tables.nil {T R : Nat} : Stage1Tables T R [] := fun _ h => by cases h

theorem Stage1Tables.cons {T R : Nat} {t : StateTable196} {ts : List StateTable196} (h : Good1 T R t) (hs : Stage1Tables T R ts) :
    Stage1Tables T R (t :: ts) := fun x hx => by
  rcases List.mem_cons.mp hx with e | e
  · subst e; exact h
  · exact hs x e

theorem Stage2Tables.nil : Stage2Tables [] := fun _ h => by cases h

theorem Stage2Tables.cons {t : StateTable196} {ts : List StateTable196} (h : Good2 t) (hs : Stage2Tables ts) :
    Stage2Tables (t :: ts) := fun x hx => by
  rcases List.mem_cons.mp hx with e | e
  · subst e; exact h
  · exact hs x e

/-! ## 每个阶段的开局 -/

/-- 第一阶段“中柱剩一格、白第 `w` 手”的证书。 -/
structure OneLeft (w : Fin 7) (dag : C78Dag) (pt : PTree) (root ps : Nat) : Prop where
  all : check78All dag pt = true
  T : dag.cfg.T = 14
  R : dag.cfg.R = 6
  shape : rootShape78 dag.cfg root = true
  is : rootIs root (towerS 13) = true
  only : checkOnlyRoot78 dag root w.val ps = true

/-- 第二阶段“中柱 13 颗以上、白第 `w` 手”的证书。 -/
structure Mid13 (w : Fin 7) (dag : C12Dag) (pt : PTree) (root ps : Nat) : Prop where
  all : check12All dag pt = true
  cap : dag.cfg.cap = 14
  R : dag.cfg.R = 6
  tabs : Stage1Tables 14 6 dag.bTables
  shape : rootShape12 dag.cfg root = true
  is : rootIs root (towerS 13) = true
  only : checkOnlyRoot12 dag root w.val ps = true

/-- 第三阶段“中柱 11 颗、白第 `w` 手”的证书。 -/
structure Mid11 (w : Fin 7) (dag : C13Dag) (pt : PTree) (root ps : Nat) : Prop where
  all : check13All dag pt = true
  tabsA : Stage2Tables dag.aTables
  tabsB : Stage1Tables 14 6 dag.bTables
  shape : rootShape13 root = true
  is : rootIs13 root (towerS 11) = true
  only : checkOnlyRoot13 dag root w.val ps = true

/-- 中柱只剩一格：`n = H - 1`。 -/
theorem OneLeft.won {w : Fin 7} (hw : w ≠ 3) {dag : C78Dag} {pt : PTree} {root ps : Nat} (h : OneLeft w dag pt root ps) (k : Nat) :
    Won (14 + 2 * k) (play (towerPos (13 + 2 * k)) w .white) := by
  have hT : TowerH (bcfg dag.cfg) k (dag.cfg.T + 2 * k) 13 (13 + 2 * k) :=
    Or.inr (Or.inr (Or.inl ⟨by show dag.cfg.R + 5 ≤ 13; rw [h.R]; omega, rfl, by show 13 ≤ dag.cfg.T; rw [h.T]; omega⟩))
  have := tower_side_of_onlyRoot78 h.all hw h.shape h.is (by omega) h.only (k := k) (n := 13 + 2 * k) (by omega) hT
  rwa [h.T] at this

/-- 中柱 `13` 到 `H - 3`。 -/
theorem Mid13.won {w : Fin 7} (hw : w ≠ 3) {dag : C12Dag} {pt : PTree} {root ps : Nat} (h : Mid13 w dag pt root ps) {H k : Nat}
    (h2 : H % 2 = 0) (hH : 16 + 2 * k ≤ H) : Won H (play (towerPos (13 + 2 * k)) w .white) := by
  have hT : TowerH (g12 dag.cfg) k H 13 (13 + 2 * k) :=
    Or.inr (Or.inr (Or.inl ⟨by show dag.cfg.R + 5 ≤ 13; rw [h.R]; omega, rfl, by show 13 ≤ dag.cfg.cap + 1; rw [h.cap]; omega⟩))
  exact tower_side_of_onlyRoot12 (by rw [h.cap, h.R]; exact h.tabs) h.all hw h.shape h.is (by omega) h.only h2
    (by rw [h.cap]; omega) (by omega) hT

/-- 中柱 `11`。 -/
theorem Mid11.won {w : Fin 7} (hw : w ≠ 3) {dag : C13Dag} {pt : PTree} {root ps : Nat} (h : Mid11 w dag pt root ps) {H : Nat}
    (h2 : H % 2 = 0) (hH : 14 ≤ H) : Won H (play (towerPos 11) w .white) :=
  tower_side_of_onlyRoot13 h.tabsA h.tabsB h.all hw h.shape h.is (by omega) h.only h2 hH (by omega)
    (Or.inl ⟨by show 11 ≤ 18; omega, rfl, by show 11 ≤ 13; omega⟩)

/-- 白在第 `w` 列：三个阶段拼起来，盖住全部 `n ≥ 11`。 -/
theorem side_ge11 {w : Fin 7} (hw : w ≠ 3) {d1 : C78Dag} {p1 : PTree} {r1 s1 : Nat} (h1 : OneLeft w d1 p1 r1 s1)
    {d2 : C12Dag} {p2 : PTree} {r2 s2 : Nat} (h2 : Mid13 w d2 p2 r2 s2) {d3 : C13Dag} {p3 : PTree} {r3 s3 : Nat} (h3 : Mid11 w d3 p3 r3 s3)
    {H n : Nat} (hH : 14 ≤ H) (he : H % 2 = 0) (hn : n % 2 = 1) (h11 : 11 ≤ n) (hlt : n < H) : Won H (play (towerPos n) w .white) := by
  by_cases a : n = 11
  · subst a; exact h3.won hw he hH
  · by_cases b : n + 1 = H
    · have e1 : H = 14 + 2 * ((n - 13) / 2) := by omega
      have e2 : n = 13 + 2 * ((n - 13) / 2) := by omega
      rw [e1, e2, show (13 + 2 * ((n - 13) / 2) - 13) / 2 = (n - 13) / 2 by omega]
      exact h1.won hw _
    · have e2 : n = 13 + 2 * ((n - 13) / 2) := by omega
      rw [e2]
      exact h2.won hw he (by omega)

/-- 第一阶段“中柱满、黑先在第 `w` 列落一子”的证书。 -/
theorem full_ge14 {dag : C78Dag} {pt : PTree} (hall : check78All dag pt = true) (hT : dag.cfg.T = 14) {root i : Nat} {m : Bool} {l : List (Nat × Nat × Bool)}
    (hr : checkRoots78 dag l = true) (hmem : (root, i, m) ∈ l) {w : Fin 7} (hw : w ≠ 3) (his : rootIs root (fullS 14 w.val) = true)
    {H : Nat} (hH : 14 ≤ H) (he : H % 2 = 0) : Won H (towerPos H) := by
  have hS := checkRoots78_sound (check78All_sound hall) hr _ hmem
  have := tower_full_of_root78 (all_valid hall) hw (by rw [hT]; exact his) hS ((H - 14) / 2)
  rw [hT] at this
  have e : 14 + 2 * ((H - 14) / 2) = H := by omega
  rwa [e] at this

end C4W7.Stage123Top
