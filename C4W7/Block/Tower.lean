import C4W7.Block.Dec

/-!
# 中柱开局与抽象态的对应 (`C4W7.Block.Tower`)

证书的根状态大多是“中间一列叠了若干颗棋子、别处全空”。本文件给出：

* `matches_tower`：高 `h` 的模型中柱对应哪些实盘中柱 `towerPos n`；
* `tower_play_no_four`：中柱开局上白再下一子不会成四；
* `rootIs`：核对一个 196 位根状态就是指定的抽象态（可由内核直接算）。
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

theorem towerCol_stone : ∀ m k, k < m → stone (towerCol m) k = some (turnPlayer k) := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
      intro k hk
      simp only [towerCol, stone_append, towerCol_length]
      by_cases hlt : k < m
      · rw [ite_eq_left hlt]; exact ih k hlt
      · have heq : k = m := by omega
        rw [ite_eq_right hlt, ite_eq_left heq, heq]

theorem towerCol_cl {n y : Nat} (h : y < n) : cl (towerCol n) y = 2 ↔ y % 2 = 0 := by
  rw [cl_eq_two, towerCol_stone n y h]
  unfold turnPlayer
  by_cases h0 : y % 2 = 0
  · rw [ite_eq_left h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
  · rw [ite_eq_right h0]; exact ⟨fun h => (by cases h), fun h => absurd h h0⟩

/-- 高 `h` 的中柱、别处全空。 -/
def towerS (h : Nat) : ASt where
  B := fun c r => if c = 3 ∧ r < h ∧ r % 2 = 0 then 1 else 0
  h := fun c => if c = 3 then h else 0
  f := fun _ => 0
  m := fun _ => 0

/-- 模型盘高 `h` 的中柱对应实盘高 `n` 的中柱。 -/
def TowerH (g : BCfg) (k H h n : Nat) : Prop :=
  (h ≤ g.R ∧ n = h ∧ h ≤ g.CAP + 1) ∨
  (h = g.R + 1 ∧ g.R + 6 ≤ g.CAP ∧ n % 2 = 1 ∧ g.R + 1 ≤ n ∧ n ≤ g.R + 5 + 2 * k) ∨
  (g.R + 5 ≤ h ∧ n = h + 2 * k ∧ (if g.known then h ≤ g.T else h ≤ g.CAP + 1)) ∨
  (g.known = false ∧ h = g.CAP + 1 ∧ n % 2 = 1 ∧ g.CAP + 1 + 2 * k ≤ n ∧ n ≤ H)

/-- 空列。 -/
theorem col_empty {g : BCfg} {k H : Nat} (hg : g.Ok) {Bc : Nat → Nat} (hB : ∀ r, Bc r ≠ 1) :
    ColMatch g k H Bc 0 0 0 [] := by
  have hR := hg.Rpos
  refine ⟨0, 5 + 2 * k, 0, ?_⟩
  refine ⟨Or.inl ⟨by omega, rfl, rfl⟩, fun r _ => hB r, fun h => absurd rfl h, ?_, fun h => absurd h (by omega), Nat.le_refl _, Nat.zero_le _,
    fun y h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), ?_, fun _ => ⟨by omega, fun h => absurd h (by omega)⟩⟩
  · split
    · omega
    · exact ⟨by omega, fun h => absurd h (by omega)⟩
  · refine Or.inl ⟨Or.inl rfl, rfl, fun y _ h => absurd h (Nat.not_lt_zero _), fun _ => ⟨fun h => ?_, fun _ _ => rfl⟩⟩
    unfold InB at h; omega

/-- 只有一颗黑子的列。 -/
theorem col_black1 {g : BCfg} {k H : Nat} (hg : g.Ok) (hH : HOk g k H) {Bc : Nat → Nat} (h0 : Bc 0 = 1) (hB : ∀ r, 1 ≤ r → Bc r ≠ 1)
    : ColMatch g k H Bc 1 0 0 [.black] := by
  have hR := hg.Rpos
  have hn := ok_num hg
  have h1 := hH.kn
  have h2 := hH.un
  have hC : 2 ≤ g.CAP ∨ g.known = false := by rcases hn with a | a
                                              · left; omega
                                              · exact Or.inr a.1
  refine ⟨0, 5 + 2 * k, 1, ?_⟩
  refine ⟨Or.inl ⟨by omega, rfl, rfl⟩, hB, fun h => absurd rfl h, ?_, fun h => absurd h (by omega), Nat.le_refl _, ?_,
    fun y h _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega), ?_, fun _ => ⟨by omega, fun h => absurd h (by omega)⟩⟩
  · split
    · rename_i hk; have := (hg.kn hk).2.2; omega
    · refine ⟨by omega, fun h => ?_⟩
      have : g.CAP = 0 := by omega
      rw [this]; exact h0
  · show 1 ≤ H
    rcases hn with a | a
    · have := h1 a.1; omega
    · have := h2 a.1; omega
  · have : y = 0 := by omega
    subst this
    exact ⟨fun _ => h0, fun _ => rfl⟩
  · refine Or.inl ⟨Or.inl rfl, rfl, fun y h h' => ?_, fun _ => ⟨fun h => ?_, fun _ _ => rfl⟩⟩
    · have : y < 1 := h'
      omega
    · unfold InB at h; omega

/-- 中柱那一列。 -/
theorem col_tower {g : BCfg} {k H h n : Nat} (hg : g.Ok) (hH : HOk g k H) (hT : TowerH g k H h n) {Bc : Nat → Nat}
    (hB : ∀ r, Bc r = 1 ↔ r < h ∧ r % 2 = 0) : ColMatch g k H Bc h 0 0 (towerCol n) := by
  have hR := hg.Rpos
  have R2 := hg.R2
  have C2 := hg.C2
  have hn := ok_num hg
  have h1 := hH.kn
  have h2 := hH.un
  have h3 := hH.nb
  have eb : ∀ y, y < n → (cl (towerCol n) y = 2 ↔ y % 2 = 0) := fun y h => towerCol_cl h
  have hocc : ∀ r, h ≤ r → Bc r ≠ 1 := fun r hr h => by have := (hB r).mp h; omega
  have hhT : if g.known then h ≤ g.T else h ≤ g.CAP + 1 ∧ (h = g.CAP + 1 → Bc g.CAP = 1) := by
    unfold TowerH at hT
    split
    · rename_i hk
      rw [ite_eq_left hk] at hT
      rcases hn with a | a
      · rcases hT with b | b | b | b
        · omega
        · omega
        · exact b.2.2
        · rw [hk] at b; cases b.1
      · rw [hk] at a; cases a.1
    · rename_i hk
      rw [ite_eq_right hk] at hT
      refine ⟨?_, fun h => (hB _).mpr ⟨by omega, C2⟩⟩
      rcases hT with b | b | b | b <;> omega
  have hnH : n ≤ H := by
    unfold TowerH at hT
    rcases hn with a | a
    · have := h1 a.1
      rw [a.1] at hT
      simp only [ite_true] at hT
      rcases hT with b | b | b | b
      · omega
      · omega
      · omega
      · cases b.1
    · have := h2 a.1
      rw [a.1] at hT
      simp only [Bool.false_eq_true, ite_false] at hT
      rcases hT with b | b | b | b <;> omega
  by_cases hin : h = g.R + 1 ∧ g.R + 6 ≤ g.CAP
  · -- 停在块里
    have hnn : n % 2 = 1 ∧ g.R + 1 ≤ n ∧ n ≤ g.R + 5 + 2 * k := by
      unfold TowerH at hT
      rcases hT with b | b | b | b <;> omega
    refine ⟨0, 5 + 2 * k, g.R + 1, ?_⟩
    refine ⟨Or.inr (Or.inl ⟨hin.1, by omega, Or.inl ⟨rfl, rfl, rfl, (hB _).mpr ⟨by omega, R2⟩⟩⟩), hocc, fun h => absurd rfl h, hhT,
      fun h => absurd h (by omega), by rw [towerCol_length]; omega, by rw [towerCol_length]; exact hnH, fun y h h' => ?_,
      fun _ y h h' h'' => ?_, fun h => absurd h (by omega), ?_, fun _ => ⟨by omega, fun _ => rfl⟩⟩
    · rw [eb y (by omega), hB]; exact ⟨fun a => ⟨h, a⟩, fun a => a.2⟩
    · rw [eb y (by omega)]
      unfold blkB
      omega
    · refine Or.inl ⟨Or.inl rfl, by rw [towerCol_length]; omega, fun y h h' => ?_, fun _ => ⟨fun _ => ?_, fun h => ?_⟩⟩
      · rw [towerCol_length] at h'
        rw [eb y h']; omega
      · rw [towerCol_length, ite_eq_left hin.1]; omega
      · exact absurd (Or.inr (Or.inl hin.1)) h
  · by_cases hlo : h ≤ g.R
    · refine ⟨0, 5 + 2 * k, h, ?_⟩
      refine ⟨Or.inl ⟨hlo, rfl, rfl⟩, hocc, fun h => absurd rfl h, hhT,
        fun h => absurd h (by omega), ?_, by rw [towerCol_length]; exact hnH, fun y h h' => ?_,
        fun h => absurd h (by omega), fun h => absurd h (by omega), ?_, fun _ => ⟨by omega, fun h => absurd h (by omega)⟩⟩
      · rw [towerCol_length]
        unfold TowerH at hT
        rcases hT with b | b | b | b <;> omega
      · rw [eb y (by unfold TowerH at hT; rcases hT with b | b | b | b <;> omega), hB]; exact ⟨fun a => ⟨h, a⟩, fun a => a.2⟩
      · have hx : n = h ∨ (g.known = false ∧ h = g.CAP + 1 ∧ n % 2 = 1 ∧ h ≤ n) := by
          unfold TowerH at hT
          rcases hT with b | b | b | b
          · exact Or.inl b.2.1
          · omega
          · omega
          · exact Or.inr ⟨b.1, b.2.1, b.2.2.1, by omega⟩
        refine Or.inl ⟨Or.inl rfl, by rw [towerCol_length]; omega, fun y h h' => ?_, fun _ => ⟨fun h => ?_, fun _ h => ?_⟩⟩
        · rw [towerCol_length] at h'
          rw [eb y h']; omega
        · rw [towerCol_length]
          unfold InB at h
          split
          · omega
          · rcases hx with a | a
            · omega
            · have := hn; omega
        · rw [towerCol_length]; omega
    · have hh5 : g.R + 5 ≤ h := by
        unfold TowerH at hT
        rcases hT with b | b | b | b
        · omega
        · omega
        · exact b.1
        · rcases hn with a | a
          · rw [a.1] at b; cases b.1
          · omega
      have hx : n = h + 2 * k ∨ (g.known = false ∧ h = g.CAP + 1 ∧ n % 2 = 1 ∧ h + 2 * k ≤ n) := by
        unfold TowerH at hT
        rcases hT with b | b | b | b
        · omega
        · omega
        · exact Or.inl b.2.1
        · exact Or.inr ⟨b.1, b.2.1, b.2.2.1, by omega⟩
      refine ⟨0, 5 + 2 * k, h + 2 * k, ?_⟩
      refine ⟨Or.inr (Or.inr (Or.inr ⟨hh5, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), fun j hj => ?_⟩⟩)), hocc, fun h => absurd rfl h, hhT,
        fun h => absurd h (by omega), by rw [towerCol_length]; omega, by rw [towerCol_length]; exact hnH, fun y h h' => ?_,
        fun _ y h h' h'' => ?_, fun _ y h h' => ?_, ?_, fun _ => ⟨by omega, fun _ => rfl⟩⟩
      · rw [hB]; unfold blkB; omega
      · rw [eb y (by omega), hB]; exact ⟨fun a => ⟨h, a⟩, fun a => a.2⟩
      · rw [eb y (by omega)]
        unfold blkB
        omega
      · rw [eb y (by omega), hB]; omega
      · refine Or.inl ⟨Or.inl rfl, by rw [towerCol_length]; omega, fun y h h' => ?_, fun _ => ⟨fun h => ?_, fun _ h => ?_⟩⟩
        · rw [towerCol_length] at h'
          rw [eb y h']; omega
        · unfold InB at h; omega
        · rw [towerCol_length]; omega

theorem colN_tower {n c : Nat} (hc : c < 7) : colN (towerPos n) c = if c = 3 then towerCol n else [] := by
  unfold colN towerPos
  rw [dite_eq_left hc]
  by_cases h : c = 3
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (congrArg Fin.val h'))]

/-- **中柱开局属于高 `h` 的模型中柱状态。** -/
theorem matches_tower {g : BCfg} {k H h n : Nat} (hg : g.Ok) (hH : HOk g k H) (hT : TowerH g k H h n) :
    Matches g k H (towerS h) (towerPos n) := by
  intro c hc
  rw [colN_tower hc]
  unfold towerS
  dsimp only
  by_cases h3 : c = 3
  · subst h3
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine col_tower hg hH hT fun r => ?_
    split
    · rename_i h; exact ⟨fun _ => h.2, fun _ => rfl⟩
    · rename_i h; exact ⟨fun h => (by cases h), fun h' => absurd ⟨rfl, h'⟩ h⟩
  · rw [ite_eq_right h3, ite_eq_right h3]
    refine col_empty hg fun r h => ?_
    rw [ite_eq_right (fun h => h3 h.1)] at h; cases h

/-- 满中柱加黑在第 `w` 列的一颗子。 -/
def fullS (T w : Nat) : ASt where
  B := fun c r => if (c = 3 ∧ r < T ∧ r % 2 = 0) ∨ (c = w ∧ r = 0) then 1 else 0
  h := fun c => if c = 3 then T else if c = w then 1 else 0
  f := fun _ => 0
  m := fun _ => 0

theorem matches_full {g : BCfg} {k H h n : Nat} {w : Fin 7} (hw : w.val ≠ 3) (hg : g.Ok) (hH : HOk g k H) (hT : TowerH g k H h n) :
    Matches g k H (fullS h w.val) (play (towerPos n) w .black) := by
  intro c hc
  unfold fullS
  dsimp only
  by_cases h3 : c = 3
  · subst h3
    rw [colN_play_ne (fun h => hw h.symm), colN_tower hc, ite_eq_left rfl, ite_eq_left rfl]
    refine col_tower hg hH hT fun r => ?_
    split
    · rename_i h; exact ⟨fun _ => h.elim (fun h => h.2) (fun h => absurd h.1.symm hw), fun _ => rfl⟩
    · rename_i h; exact ⟨fun h => (by cases h), fun h' => absurd (Or.inl ⟨rfl, h'⟩) h⟩
  · rw [ite_eq_right h3]
    by_cases hcw : c = w.val
    · subst hcw
      rw [colN_play_eq, colN_tower hc, ite_eq_right h3, ite_eq_left rfl]
      refine col_black1 hg hH ?_ fun r hr h => ?_
      · rw [ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
      · rw [ite_eq_right (fun h => h.elim (fun h => h3 h.1) (fun h => by omega))] at h; cases h
    · rw [colN_play_ne hcw, colN_tower hc, ite_eq_right h3, ite_eq_right hcw]
      refine col_empty hg fun r h => ?_
      rw [ite_eq_right (fun h => h.elim (fun h => h3 h.1) (fun h => hcw h.1))] at h; cases h

/-! ## 中柱开局上没有四连 -/

theorem two_cols_no_four {H : Nat} {b : Board} {p : Player} {c1 c2 : Fin 7}
    (h : ∀ (c : Fin 7) (r : Nat), stone (b c) r = some p → c = c1 ∨ c = c2)
    (hv : ∀ (c : Fin 7) (r : Nat), ¬ (stone (b c) r = some p ∧ stone (b c) (r + 1) = some p)) : ¬ HasFour H b p := by
  have key : ∀ x y dy : Int, ¬ HasFourDir H b p x y 1 dy := by
    intro x y dy hd
    obtain ⟨d0, hx0, _, _, hs0⟩ := cellAtInt_some (hd 0)
    obtain ⟨d1, hx1, _, _, hs1⟩ := cellAtInt_some (hd 1)
    obtain ⟨d2, hx2, _, _, hs2⟩ := cellAtInt_some (hd 2)
    have h0 := h d0 _ hs0
    have h1 := h d1 _ hs1
    have h2 := h d2 _ hs2
    have e0 : (x : Int) = d0.val := by simpa using hx0
    have e1 : x + 1 = d1.val := by simpa using hx1
    have e2 : x + 2 = d2.val := by simpa using hx2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> subst h0 <;> subst h1 <;> subst h2 <;> omega
  rintro (⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩)
  · obtain ⟨c0, hx0, hy0, _, hs0⟩ := cellAtInt_some (hd 0)
    obtain ⟨c1', hx1, hy1, _, hs1⟩ := cellAtInt_some (hd 1)
    have e0 : (x : Int) = c0.val := by simpa using hx0
    have e1 : (x : Int) = c1'.val := by simpa using hx1
    have : c1' = c0 := Fin.ext (by omega)
    subst this
    have e2 : (y + ((0 : Fin 4) : Int) * 1).toNat = y.toNat := by simp
    have e3 : (y + ((1 : Fin 4) : Int) * 1).toNat = y.toNat + 1 := by
      have : 0 ≤ y := by simpa using hy0
      have h : y + ((1 : Fin 4) : Int) * 1 = y + 1 := by simp
      rw [h]; omega
    rw [e2] at hs0
    rw [e3] at hs1
    exact hv _ _ ⟨hs0, hs1⟩
  · exact key _ _ _ hd
  · exact key _ _ _ hd
  · exact key _ _ _ hd

/-- 中柱开局上任一方在侧列下一子，双方都没有四连。 -/
theorem tower_play_no_four {H n : Nat} {w : Fin 7} (hw : w ≠ 3) (q p : Player) : ¬ HasFour H (play (towerPos n) w q) p := by
  have hcol : ∀ (c : Fin 7), play (towerPos n) w q c = if c = 3 then towerCol n else if c = w then [q] else [] := by
    intro c
    by_cases h : c = w
    · subst h
      rw [play_eq, ite_eq_right hw, ite_eq_left rfl]
      unfold towerPos; rw [ite_eq_right hw]; rfl
    · rw [play_ne _ _ _ _ h, ite_eq_right h]; rfl
  refine two_cols_no_four (c1 := 3) (c2 := w) (fun c r h => ?_) (fun c r h => ?_)
  · rw [hcol] at h
    by_cases h3 : c = 3
    · exact Or.inl h3
    · by_cases h4 : c = w
      · exact Or.inr h4
      · rw [ite_eq_right h3, ite_eq_right h4] at h; cases r <;> cases h
  · rw [hcol] at h
    by_cases h3 : c = 3
    · rw [ite_eq_left h3] at h
      have h1 : r < n := by simpa [towerCol_length] using stone_bound _ _ _ h.1
      have h2 : r + 1 < n := by simpa [towerCol_length] using stone_bound _ _ _ h.2
      rw [towerCol_stone n r h1, towerCol_stone n (r + 1) h2] at h
      have h5 := h.1.trans h.2.symm
      unfold turnPlayer at h5
      by_cases he : r % 2 = 0
      · rw [ite_eq_left he, ite_eq_right (by omega)] at h5; cases h5
      · rw [ite_eq_right he, ite_eq_left (by omega)] at h5; cases h5
    · rw [ite_eq_right h3] at h
      by_cases h4 : c = w
      · rw [ite_eq_left h4] at h; cases h.2
      · rw [ite_eq_right h4] at h; cases r <;> cases h.1

/-- 中柱开局上双方都没有四连。 -/
theorem tower_no_four (H n : Nat) (p : Player) : ¬ HasFour H (towerPos n) p := by
  refine two_cols_no_four (c1 := 3) (c2 := 3) (fun c r h => ?_) (fun c r h => ?_)
  · by_cases h3 : c = 3
    · exact Or.inl h3
    · unfold towerPos at h; rw [ite_eq_right h3] at h; cases r <;> cases h
  · unfold towerPos at h
    by_cases h3 : c = 3
    · rw [ite_eq_left h3] at h
      have h1 : r < n := by simpa [towerCol_length] using stone_bound _ _ _ h.1
      have h2 : r + 1 < n := by simpa [towerCol_length] using stone_bound _ _ _ h.2
      rw [towerCol_stone n r h1, towerCol_stone n (r + 1) h2] at h
      have h5 := h.1.trans h.2.symm
      unfold turnPlayer at h5
      by_cases he : r % 2 = 0
      · rw [ite_eq_left he, ite_eq_right (by omega)] at h5; cases h5
      · rw [ite_eq_right he, ite_eq_left (by omega)] at h5; cases h5
    · rw [ite_eq_right h3] at h; cases r <;> cases h.1

/-- 白先的必胜局面，若黑还没有四连，则白下任何一手之后黑仍必胜。 -/
theorem won_after_white {H : Nat} {b : Board} (hW : Won H b) (ht : toMove b = .white) (hnb : ¬ HasFour H b .black)
    {c : Fin 7} (hl : Legal H b c) : Won H (play b c .white) := by
  obtain ⟨m, hW⟩ := hW
  cases m with
  | zero => exact absurd hW.1 hnb
  | succ m =>
      rcases hW.2 with h | ⟨_, h⟩
      · exact absurd h hnb
      · rw [ite_eq_right (by rw [ht]; decide)] at h
        exact ⟨m, h c hl⟩

/-! ## 根状态的核对 -/

/-- 196 位状态 `x` 恰好就是抽象态 `s`（逐列逐格比较，内核可直接算）。 -/
def rootIs (x : Nat) (s : ASt) : Bool :=
  (List.range 7).all fun c =>
    Nat.beq (colH9 (state196HFM x) c) (s.h c) && Nat.beq (colF9 (state196HFM x) c) (s.f c) &&
      Nat.beq (colM9 (state196HFM x) c) (s.m c) &&
      (List.range 19).all fun r => (Nat.testBit (state196B x) (19 * c + r)) == Nat.beq (s.B c r) 1

theorem rootIs_seq {x : Nat} {s : ASt} (hB : ∀ c r, s.B c r = 1 → r < 19) (h : rootIs x s = true) : SEq (dec196 x) s := by
  intro c hc
  unfold rootIs at h
  rw [List.all_eq_true] at h
  have h := h c (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun r => ?_, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3⟩
  unfold dec196
  rw [dec_B]
  unfold Cs
  constructor
  · rintro ⟨hr, hb⟩
    have := h4 r (List.mem_range.mpr hr)
    rw [hb, beq_iff_eq] at this
    exact Nat.eq_of_beq_eq_true this.symm
  · intro hb
    have hr := hB c r hb
    have := h4 r (List.mem_range.mpr hr)
    rw [hb, beq_iff_eq] at this
    exact ⟨hr, this⟩

end C4W7.Block
