import C4W7.Block.Trans2

/-!
# 逐列转移（三）：各种动作的成品引理 (`C4W7.Block.Trans3`)
-/

namespace C4W7.Block

open C4W7

variable {g : BCfg} {k H : Nat} {Bc Bc' : Nat → Nat} {h f m : Nat} {col : List Player} {e fr G0 : Nat}

/-- 停在块里的列只在有块时出现。 -/
theorem inB_mode (hg : g.Ok) (M : ColM g k H Bc h f m col e fr G0) (hb : InB g.R h) :
    (g.known = true ∧ g.R + 6 ≤ g.T) ∨ (g.known = false ∧ g.R + 6 ≤ g.CAP) := by
  have hT := M.hT
  unfold InB at hb
  rcases ok_num hg with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨a, d⟩
  · rw [a] at hT; simp only [Bool.false_eq_true, ite_false] at hT
    refine Or.inr ⟨a, ?_⟩; omega

/-- 白走出块时落子的模型行。 -/
def leaveT (R h : Nat) : Nat := if h = R + 1 then R + 5 else R + 4

theorem inblk_n (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0) (hb : InB g.R h) :
    (col.length - G0) % 2 = 0 ∧ G0 ≤ col.length ∧ col.length ≤ g.R + 4 + 2 * k + (if h = g.R + 1 then 1 else 0) := by
  have hlo := M.lo
  rcases tail_flag M.tail with a | a | a | a | a | a
  · exact ⟨a.2.2.1, hlo, a.2.2.2⟩
  · exact absurd hb a.2.1
  · exact absurd hb a.2.1
  all_goals omega

theorem nf_fr (M : ColM g k H Bc h f m col e fr G0) (hf : g.free = false) : h ≤ g.R ∨ fr = 5 + 2 * k := by
  by_cases h1 : h ≤ g.R
  · exact Or.inl h1
  · exact Or.inr ((M.nf hf).2 (by omega))

/-- **走出块**。 -/
theorem ColM.leave (hg : g.Ok) (M : ColM g k H Bc h 0 m col e fr G0) (hb : InB g.R h)
    (hn : g.R + 4 + 2 * k ≤ col.length) (hl : col.length < H)
    (hB : ClimbB g Bc Bc' h m (leaveT g.R h) .white) :
    ∃ e' fr', ColM g k H Bc' (leaveT g.R h + 1) 0 m (col ++ [.white]) e' fr' (leaveT g.R h + 1 + 2 * k) ∧
      (col ++ [Player.white]).length = leaveT g.R h + 1 + 2 * k := by
  have hi := inblk_n M rfl hb
  have hp := G0_par hg.R2 M.shape
  have R2 := hg.R2
  have hmd := inB_mode hg M hb
  have hs := shape_num M.shape
  have hL : (col ++ [Player.white]).length = col.length + 1 := len_app
  have hlen : col.length = leaveT g.R h + 2 * k := by
    unfold leaveT; unfold InB at hb
    split at hi <;> split <;> omega
  have hlt : g.R + 4 ≤ leaveT g.R h ∧ leaveT g.R h ≤ g.R + 5 := by unfold leaveT; split <;> omega
  refine ⟨_, _, climb_core hg M (Or.inl rfl) ?_ hB (Or.inl hlt.1) ?_ ?_ (by omega) hl ?_ ?_ (nf_fr M) ?_, by omega⟩
  · unfold InB at hb; omega
  · unfold InB at hb; omega
  · rcases hmd with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a]; simp only [ite_true]; omega
    · rw [a]; simp only [Bool.false_eq_true, ite_false]; omega
  · omega
  · intro hm _
    have : h = g.R + 1 := by unfold InB at hb; omega
    refine (hB _).mpr (Or.inr (Or.inl ⟨by omega, ?_, by omega, by omega⟩))
    unfold leaveT; rw [ite_eq_left this]; omega
  · refine Or.inl ⟨Or.inl rfl, by omega, fun y h1 h2 => by omega, fun _ => ⟨fun h => ?_, fun _ _ => by omega⟩⟩
    unfold InB at h; omega

/-- 顶未知、没有块（`CAP + 2 ≤ R`）：爬到第 `last` 行，仍在块口以下。 -/
theorem climb_low (M : ColM g k H Bc h f m col e fr G0) (hf : f = 0 ∨ f = 3)
    (hk : g.known = false) (hR : g.CAP + 2 ≤ g.R) {last f' : Nat} {q : Player}
    (hB : ClimbB g Bc Bc' h m last q) (h2 : h ≤ last + 1)
    (hT : last ≤ g.CAP ∧ (last = g.CAP → Bc' g.CAP = 1))
    (hn : last < col.length) (hl : col.length < H)
    (hq : h ≤ last → (q = .black ↔ (last - h) % 2 = 1))
    (ht : Tail g k H (last + 1) f' (last + 1) (col.length + 1) (cl (col ++ [q]))) :
    ColM g k H Bc' (last + 1) f' m (col ++ [q]) 0 (5 + 2 * k) (last + 1) := by
  have hL : (col ++ [q]).length = col.length + 1 := len_app
  have hT0 := M.hT
  rw [hk] at hT0; simp only [Bool.false_eq_true, ite_false] at hT0
  have hs := shape_num M.shape
  have hm : m = 0 := by omega
  have hG : G0 = h := by omega
  obtain ⟨t1, t2⟩ := tail_col M hf
  refine ⟨Or.inl ⟨by omega, hm, rfl⟩, ?_, fun h => absurd hm h, ?_, fun h => by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr h9
    rcases (hB r).mp h9 with a | a | a
    · exact M.occ r (by omega) a
    · omega
    · omega
  · rw [hk]; simp only [Bool.false_eq_true, ite_false]
    exact ⟨by omega, fun h => hT.2 (by omega)⟩
  · intro y y1 y2
    rw [cl_app_lt (by omega), hB y]
    by_cases hyh : y < h
    · rw [M.base y hyh y2]
      constructor
      · intro a; exact Or.inl a
      · rintro (a | a | a)
        · exact a
        · omega
        · omega
    · have hoc := M.occ y (by omega)
      rw [t2 y (by omega) (by omega), hG]
      by_cases hyl : y = last
      · rw [hyl, ← hq (by omega)]
        constructor
        · intro a; exact Or.inr (Or.inr ⟨by omega, rfl, a⟩)
        · rintro (a | a | a)
          · rw [← hyl] at a; exact absurd a hoc
          · omega
          · exact a.2.2
      · clear hB t2 ht hq hT; omega
  · intro h1; omega
  · intro h1; omega
  · rw [hL]; exact ht
  · intro _; exact ⟨by omega, fun h => by omega⟩

/-- “用尽”时模型列的最后一行。 -/
def closeL (g : BCfg) (h : Nat) : Nat := if g.known then g.T - 1 else if h < g.CAP then g.CAP - 1 else h - 1

/-- **用尽**：白用掉奇列的最后一格。 -/
theorem ColM.close (hg : g.Ok) (hH : HOk g k H) (M : ColM g k H Bc h f m col e fr G0)
    (hf : f = 0 ∨ f = 3) (ho : h % 2 = 1) (hn : col.length + 1 = H)
    (hB : ClimbB g Bc Bc' h m (closeL g h) .white) :
    ∃ e' fr' G', ColM g k H Bc' (closeL g h + 1) 1 m (col ++ [.white]) e' fr' G' := by
  have hbd := h_bd hg hH M
  have C2 := hg.C2
  have R2 := hg.R2
  have H2 := hH.H2
  have hp := G0_par hg.R2 M.shape
  have hs := shape_num M.shape
  have hlo := M.lo
  obtain ⟨t1, t2⟩ := tail_col M hf
  have hL : (col ++ [Player.white]).length = col.length + 1 := len_app
  have hl : (g.known = true ∧ closeL g h = g.T - 1 ∧ g.CAP = g.T ∧ g.R + 6 ≤ g.T ∧ h ≤ g.T ∧ H = g.T + 2 * k) ∨
      (g.known = false ∧ h < g.CAP ∧ closeL g h = g.CAP - 1 ∧ g.CAP + 2 + 2 * k ≤ H ∧ 2 ≤ g.CAP ∧
        (g.R + 6 ≤ g.CAP ∨ (g.CAP + 2 ≤ g.R ∧ k = 0))) ∨
      (g.known = false ∧ h = g.CAP + 1 ∧ closeL g h = g.CAP ∧ g.CAP + 2 + 2 * k ≤ H ∧
        (g.R + 6 ≤ g.CAP ∨ (g.CAP + 2 ≤ g.R ∧ k = 0))) := by
    unfold closeL
    rcases hbd with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6, a7⟩
    · left; rw [a1]; exact ⟨rfl, by simp, a2, a4, a5, a6⟩
    · rw [a1]; simp only [Bool.false_eq_true, ite_false]
      by_cases hc : h < g.CAP
      · right; left; refine ⟨trivial, hc, by rw [ite_eq_left hc], by omega, by omega, a7⟩
      · right; right; refine ⟨trivial, by omega, ?_, by omega, a7⟩; rw [ite_eq_right hc]; omega
  have hGG : G0 ≤ closeL g h + 1 + 2 * k ∧ g.CAP ≤ closeL g h + 1 := by
    clear t2 hB; omega
  have htl : ∀ G', G0 ≤ G' → Tail g k H (closeL g h + 1) 1 G' (col.length + 1) (cl (col ++ [Player.white])) := by
    intro G' hG'
    refine Or.inr (Or.inr ⟨rfl, hn, hGG.2, fun y y1 y2 => ?_⟩)
    by_cases hy : y = col.length
    · rw [cl_app_eq hy]; simp only [pcode]; omega
    · rw [cl_app_lt (by omega), t2 y (by omega) (by omega)]; omega
  have hw : closeL g h < col.length + 1 → h ≤ closeL g h → (Player.white = Player.black ↔ (closeL g h - h) % 2 = 1) := by
    intro _ h1
    constructor
    · intro h; cases h
    · intro h; exfalso; clear t2 hB htl; omega
  have hcap : closeL g h = g.CAP → g.known = false → Bc' g.CAP = 1 := by
    intro h1 h2
    refine (hB _).mpr (Or.inl ?_)
    rcases hbd with a | a
    · rw [h2] at a; exact absurd a.1 (by simp)
    · exact a.2.2.2.2.2.1 (by omega)
  by_cases hblk : g.R + 6 ≤ g.CAP
  · refine ⟨_, _, _, climb_core (f' := 1) hg M hf (fun _ => ho) hB ?_ ?_ ?_ ?_ (by omega) ?_ (fun _ h => absurd rfl h) (nf_fr M) (htl _ hGG.1)⟩
    · left; clear t2 hB htl; omega
    · clear t2 hB htl; omega
    · rcases hbd with a | a
      · rw [a.1]; simp only [ite_true]; clear t2 hB htl; omega
      · rw [a.1]; simp only [Bool.false_eq_true, ite_false]
        exact ⟨by clear t2 hB htl; omega, fun h => hcap h a.1⟩
    · clear t2 hB htl; omega
    · intro _ h2; exact hw (by clear t2 hB htl; omega) h2
  · have hu : g.known = false ∧ g.CAP + 2 ≤ g.R ∧ k = 0 := by
      rcases hl with a | ⟨a, _, _, _, _, b⟩ | ⟨a, _, _, _, b⟩
      · omega
      · exact ⟨a, by omega, by omega⟩
      · exact ⟨a, by omega, by omega⟩
    refine ⟨_, _, _, climb_low M hf hu.1 hu.2.1 hB ?_ ⟨?_, fun h => hcap h hu.1⟩ ?_ (by omega) (fun h2 => hw ?_ h2) (htl _ ?_)⟩
    all_goals clear t2 hB htl; omega

/-! ## 晚进与块内自由着 -/

/-- **晚进**：黑把子下在停在块口（第 `R` 行）的列里，落在实盘第 `n = R + j` 行。 -/
theorem ColM.late (hg : g.Ok) (M : ColM g k H Bc h 0 m col e fr G0) (hR : h = g.R) (hl : col.length < H) :
    (col.length = g.R ∧ ∀ Bc', (∀ r, Bc' r = 1 ↔ (Bc r = 1 ∨ r = g.R)) →
        ∃ e' fr' G', ColM g k H Bc' (g.R + 1) 0 0 (col ++ [.black]) e' fr' G') ∨
    (col.length = g.R + 4 + 2 * k ∧ ∀ Bc', ClimbB g Bc Bc' h m (g.R + 4) .black →
        ∃ e' fr' G', ColM g k H Bc' (g.R + 5) 0 0 (col ++ [.black]) e' fr' G') ∨
    (∃ e' fr' G', ColM g k H Bc (g.R + 1) 0 1 (col ++ [.black]) e' fr' G') := by
  subst hR
  have hb : InB g.R g.R := Or.inl rfl
  have hi := inblk_n M rfl hb
  have hs := shape_num M.shape
  have hmd := inB_mode hg M hb
  have R2 := hg.R2
  have hL : (col ++ [Player.black]).length = col.length + 1 := len_app
  have hm0 : m = 0 := by omega
  have hG : G0 = g.R := by omega
  subst hm0
  rw [ite_eq_right (by omega)] at hi
  obtain ⟨t1, t2⟩ := tail_col M (Or.inl rfl)
  by_cases h1 : col.length = g.R
  · left
    refine ⟨h1, fun Bc' hB => ?_⟩
    obtain ⟨e', fr', G', hM, _⟩ := M.drop (Bc' := Bc') hg (q := .black) (by omega) (Or.inl (Nat.le_refl _)) (fun _ => rfl)
      (by
        rcases hmd with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a]; simp only [ite_true]; omega
        · rw [a]; simp only [Bool.false_eq_true, ite_false]; omega) hl
      (fun r hr => by
        rw [hB r]; constructor
        · rintro (a | a)
          · exact a
          · exact absurd a hr
        · intro a; exact Or.inl a)
      ⟨fun _ => rfl, fun _ => (hB _).mpr (Or.inr rfl)⟩
    exact ⟨e', fr', G', hM⟩
  · by_cases h2 : col.length = g.R + 4 + 2 * k
    · right; left
      refine ⟨h2, fun Bc' hB => ?_⟩
      refine ⟨_, _, _, climb_core hg M (Or.inl rfl) (fun h => by omega) hB (Or.inl (Nat.le_refl _)) (by omega) ?_ (by omega) hl (fun h => by omega) (fun h => by omega) (nf_fr M) ?_⟩
      · rcases hmd with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a]; simp only [ite_true]; omega
        · rw [a]; simp only [Bool.false_eq_true, ite_false]; omega
      · refine Or.inl ⟨Or.inl rfl, by omega, fun y h1 h2 => by omega, fun _ => ⟨fun h => ?_, fun _ _ => by omega⟩⟩
        unfold InB at h; omega
    · right; right
      refine ⟨col.length - g.R, 5 + 2 * k, col.length + 1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · unfold Shape MixPar
        refine Or.inr (Or.inl ⟨rfl, by omega, Or.inr ⟨rfl, ?_⟩⟩); omega
      · intro r hr; exact M.occ r (by omega)
      · intro _ j hj; exact M.occ _ (by omega)
      · rcases hmd with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a]; simp only [ite_true]; omega
        · rw [a]; simp only [Bool.false_eq_true, ite_false]; omega
      · intro _ h; omega
      · omega
      · omega
      · intro y y1 y2; rw [cl_app_lt (by omega)]; exact M.base y y2 y2
      · intro _ y y1 y2 y3
        by_cases hy : y = col.length
        · rw [cl_app_eq hy, hy]; simp only [pcode, true_iff]; unfold blkB; omega
        · rw [cl_app_lt (by omega), t2 y (by omega) (by omega)]; unfold blkB; omega
      · intro h; omega
      · refine Or.inl ⟨Or.inl rfl, by omega, fun y h1 h2 => by omega, fun _ => ⟨fun _ => ?_, fun h => ?_⟩⟩
        · rw [ite_eq_left rfl]; omega
        · exact absurd (Or.inr (Or.inl rfl)) h
      · intro _; exact ⟨by omega, fun _ => rfl⟩

/-- **块内自由着**：黑把子下在停在块里、站在黑子上（`h = R + 1`）的列里。 -/
theorem ColM.freeB (hg : g.Ok) (hfr : g.free = true) (M : ColM g k H Bc h 0 m col e fr G0) (hR : h = g.R + 1)
    (hl : col.length < H) :
    (m = 0 ∧ col.length = g.R + 1 ∧ ∀ Bc', (∀ r, Bc' r = 1 ↔ (Bc r = 1 ∨ r = g.R + 1)) →
        ∃ e' fr' G', ColM g k H Bc' (g.R + 2) 0 0 (col ++ [.black]) e' fr' G') ∨
    (col.length = g.R + 5 + 2 * k ∧ ∀ Bc', ClimbB g Bc Bc' h m (g.R + 5) .black →
        ∃ e' fr' G', ColM g k H Bc' (g.R + 6) 0 m (col ++ [.black]) e' fr' G') ∨
    (∀ Bc', (∀ r, Bc' r = 1 ↔ (Bc r = 1 ∧ r ≠ g.R)) →
        ∃ e' fr' G', ColM g k H Bc' (g.R + 2) 0 (m + 2) (col ++ [.black]) e' fr' G') := by
  subst hR
  have hb : InB g.R (g.R + 1) := Or.inr (Or.inl rfl)
  have hi := inblk_n M rfl hb
  have hs := shape_num M.shape
  have hmd := inB_mode hg M hb
  have R2 := hg.R2
  have hocc := M.occ
  have hL : (col ++ [Player.black]).length = col.length + 1 := len_app
  rw [ite_eq_left rfl] at hi
  obtain ⟨t1, t2⟩ := tail_col M (Or.inl rfl)
  have hn : (m = 0 ∧ e = 0 ∧ Bc g.R = 1 ∨ m = 1 ∧ 2 ≤ e) ∧ e % 2 = 0 ∧ e ≤ 2 + 2 * k ∧ fr = 5 + 2 * k ∧ G0 = g.R + e + 1 := by
    have h := M.shape
    unfold Shape MixPar at h; omega
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  have hTT : ∀ t, t ≤ g.R + 6 → if g.known then t ≤ g.T else t ≤ g.CAP + 1 ∧ (t = g.CAP + 1 → False) := by
    intro t ht
    rcases hmd with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a]; simp only [ite_true]; omega
    · rw [a]; simp only [Bool.false_eq_true, ite_false]; omega
  have hbase : ∀ y, y < g.R → cl (col ++ [Player.black]) y = cl col y := fun y hy => cl_app_lt (by omega)
  have hbl : ∀ y, g.R ≤ y → y ≤ col.length → y < g.R + 4 + 2 * k → col.length ≤ g.R + 3 + 2 * k →
      (cl (col ++ [Player.black]) y = 2 ↔ blkB e (col.length - g.R) (y - g.R)) := by
    intro y y1 y2 y3 y4
    by_cases hy : y = col.length
    · rw [cl_app_eq hy, hy]; simp only [pcode, true_iff]; unfold blkB; omega
    · rw [cl_app_lt (by omega)]
      by_cases hy2 : G0 ≤ y
      · rw [t2 y hy2 (by omega)]; unfold blkB; omega
      · rw [M.blk (by omega) y y1 (by omega) y3]; unfold blkB; omega
  by_cases h2 : col.length = g.R + 5 + 2 * k
  · right; left
    refine ⟨h2, fun Bc' hB => ?_⟩
    refine ⟨_, _, _, climb_core hg M (Or.inl rfl) (fun h => by omega) hB (Or.inl (by omega)) (by omega) ?_ (by omega) hl (fun h => by omega) (fun h _ => ?_) (nf_fr M) ?_⟩
    · rcases hmd with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a]; simp only [ite_true]; omega
      · rw [a]; simp only [Bool.false_eq_true, ite_false]; omega
    · exact (hB _).mpr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    · refine Or.inl ⟨Or.inl rfl, by omega, fun y h1 h2 => by omega, fun _ => ⟨fun h => ?_, fun _ _ => by omega⟩⟩
      unfold InB at h; omega
  · have h3 : col.length ≤ g.R + 3 + 2 * k := by omega
    have htl : ∀ h', h' = g.R + 2 → Tail g k H h' 0 (col.length + 1) (col.length + 1) (cl (col ++ [Player.black])) := by
      intro h' hh
      refine Or.inl ⟨Or.inl rfl, by omega, fun y h1 h2 => by omega, fun _ => ⟨fun _ => ?_, fun h => ?_⟩⟩
      · split <;> omega
      · exact absurd (Or.inr (Or.inr hh)) h
    by_cases h4 : col.length = g.R + 1
    · left
      have hm0 : m = 0 := by omega
      refine ⟨hm0, h4, fun Bc' hB => ⟨0, 1, g.R + 2, ⟨?_, ?_, fun h => absurd rfl h, ?_, fun h => by omega, by omega, by omega, ?_, ?_, fun h => by omega, ?_, ?_⟩⟩⟩
      · unfold Shape
        refine Or.inr (Or.inr (Or.inl ⟨rfl, by omega, Or.inl ⟨rfl, rfl, rfl, (hB _).mpr (Or.inl (by omega)), (hB _).mpr (Or.inr rfl)⟩⟩))
      · intro r hr h
        rcases (hB r).mp h with a | a
        · exact hocc r (by omega) a
        · omega
      · have := hTT (g.R + 2) (by omega)
        revert this; split
        · exact fun h => h
        · intro h; exact ⟨h.1, fun h5 => (h.2 h5).elim⟩
      · intro y y1 y2; rw [hbase y y2, M.base y (by omega) y2, hB y]
        constructor
        · intro a; exact Or.inl a
        · rintro (a | a)
          · exact a
          · omega
      · intro _ y y1 y2 y3
        have := hbl y y1 (by omega) y3 h3
        have e1 : e = 0 := by omega
        have e2 : col.length - g.R = 1 := by omega
        rw [e1, e2] at this; exact this
      · rw [hL, h4]; have := htl (g.R + 2) rfl; rw [h4] at this; exact this
      · intro h; rw [hfr] at h; cases h
    · right; right
      refine fun Bc' hB => ⟨e, col.length - g.R, col.length + 1, ⟨?_, ?_, ?_, ?_, fun h => by omega, by omega, by omega, ?_, ?_, fun h => by omega, ?_, ?_⟩⟩
      · unfold Shape MixPar
        refine Or.inr (Or.inr (Or.inl ⟨rfl, by omega, Or.inr ⟨by omega, ?_⟩⟩)); omega
      · intro r hr h; exact hocc r (by omega) ((hB r).mp h).1
      · intro _ j hj h
        have := (hB _).mp h
        by_cases hj0 : j = 0
        · exact this.2 (by omega)
        · exact hocc _ (by omega) this.1
      · have := hTT (g.R + 2) (by omega)
        revert this; split
        · exact fun h => h
        · intro h; exact ⟨h.1, fun h5 => (h.2 h5).elim⟩
      · intro y y1 y2; rw [hbase y y2, M.base y (by omega) y2, hB y]
        constructor
        · intro a; exact ⟨a, by omega⟩
        · intro a; exact a.1
      · intro _ y y1 y2 y3; exact hbl y y1 (by omega) y3 h3
      · rw [hL]; exact htl _ rfl
      · intro h; rw [hfr] at h; cases h

end C4W7.Block
