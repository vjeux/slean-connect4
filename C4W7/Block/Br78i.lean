import C4W7.Block.Br78h

/-!
# 整张表 (`C4W7.Block.Br78i`)

1. `subtree_cov`：`checkSubtree78` 通过 ⇒ 表里每个下标取出来的状态，要么是 0（空子树），要么过了 `check78Step`。
2. `zero_win`：状态 0 只对应黑先走的局面，所以空子树不会漏掉东西。
3. `all_sound`：`check78All` 通过 ⇒ 表里每个状态、任意实盘高度都是黑必胜。
4. `onlyRoot_sound`：`checkOnlyRoot78` 通过 ⇒ 白在指定列落子后黑必胜。
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core

variable {dag : C78Dag} {g : BCfg}

/-! ## 逐个状态 -/

theorem stream_cov : ∀ (rem i s p : Nat), checkLeafStream78 dag i rem s p = true → ∀ j, j < rem → i + j < dag.numNodes →
    ∃ ps ps', check78Step dag (i + j) (Nat.land (Nat.shiftRight s (196 * j)) mask196) ps = some ps'
  | 0, _, _, _, _, j, hj, _ => absurd hj (by omega)
  | rem + 1, i, s, p, h, j, hj, hn => by
      unfold checkLeafStream78 at h
      simp only [forceN_eq] at h
      split at h
      · rename_i h1; rw [ble_t] at h1; omega
      · split at h
        · cases h
        · rename_i pn e
          cases j with
          | zero => exact ⟨_, _, e⟩
          | succ j =>
              obtain ⟨ps, ps', h2⟩ := stream_cov rem _ _ _ h j (by omega) (by change i + 1 + j < _; omega)
              refine ⟨ps, ps', ?_⟩
              have e1 : i + (j + 1) = Nat.add i 1 + j := by change _ = i + 1 + j; omega
              have e2 : Nat.shiftRight s (196 * (j + 1)) = Nat.shiftRight (Nat.shiftRight s 196) (196 * j) := by
                change s >>> (196 * (j + 1)) = s >>> 196 >>> (196 * j)
                rw [← Nat.shiftRight_add]; congr 1; omega
              rw [e1, e2]; exact h2

/-- 第 `d` 层的方向位。 -/
theorem bit_step (L d : Nat) : (Nat.beq (Nat.land L (Nat.shiftLeft 1 d)) 0 = true ↔ L / 2 ^ d % 2 = 0) := by
  rw [beq_t]
  have e : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [e]
  have hb : L.testBit d = decide (L / 2 ^ d % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  constructor
  · intro h
    have := congrArg (fun x => x.testBit d) h
    simp only [testBit_land, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    rw [hb] at this
    have := of_decide_eq_false this
    omega
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_land, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hi : d = i
    · subst hi; rw [hb, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hi, Bool.and_false]

theorem mod_split (L d : Nat) : L % 2 ^ (d + 1) = 2 ^ d * (L / 2 ^ d % 2) + L % 2 ^ d := by
  rw [Nat.pow_succ, Nat.mod_mul]; omega

theorem shr_bit (d : Nat) : Nat.shiftRight (Nat.shiftLeft 1 (d + 1)) 1 = Nat.shiftLeft 1 d := by
  change (1 <<< (d + 1)) >>> 1 = 1 <<< d
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.pow_succ]; omega

theorem go_bit0 {L slot : Nat} {b b' : Nat} : ∀ t : PTree, PTree.get196.go L slot 0 b t = PTree.get196.go L slot 0 b' t
  | .empty => rfl
  | .leaf _ => rfl
  | .node _ _ => rfl

theorem subtree_cov (L slot : Nat) (hs : slot < 2 ^ dag.chunkLog) : ∀ (d pref : Nat) (s p : PTree), checkSubtree78 dag d pref s p = true →
    (pref * 2 ^ d + L % 2 ^ d) * 2 ^ dag.chunkLog + slot < dag.numNodes →
    PTree.get196.go L slot d (Nat.shiftLeft 1 (d - 1)) s = 0 ∨
    ∃ ps ps', check78Step dag ((pref * 2 ^ d + L % 2 ^ d) * 2 ^ dag.chunkLog + slot) (PTree.get196.go L slot d (Nat.shiftLeft 1 (d - 1)) s) ps = some ps'
  | d, pref, .empty, _, _, _ => by left; cases d <;> rfl
  | 0, pref, .leaf sc, .leaf pc, h, hn => by
      right
      change checkLeafStream78 dag (Nat.shiftLeft pref dag.chunkLog) (Nat.shiftLeft 1 dag.chunkLog) sc pc = true at h
      have e : pref * 2 ^ 0 + L % 2 ^ 0 = pref := by rw [Nat.pow_zero, Nat.mod_one]; omega
      rw [e] at hn ⊢
      have e1 : Nat.shiftLeft pref dag.chunkLog = pref * 2 ^ dag.chunkLog := Nat.shiftLeft_eq _ _
      have e2 : Nat.shiftLeft 1 dag.chunkLog = 2 ^ dag.chunkLog := by
        change 1 <<< _ = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [e1, e2] at h
      exact stream_cov _ _ _ _ h slot hs hn
  | 0, _, .leaf _, .empty, h, _ => by simp [checkSubtree78] at h
  | 0, _, .leaf _, .node _ _, h, _ => by simp [checkSubtree78] at h
  | 0, _, .node _ _, .empty, h, _ => by simp [checkSubtree78] at h
  | 0, _, .node _ _, .leaf _, h, _ => by simp [checkSubtree78] at h
  | 0, _, .node _ _, .node _ _, h, _ => by simp [checkSubtree78] at h
  | d + 1, _, .leaf _, .empty, h, _ => by simp [checkSubtree78] at h
  | d + 1, _, .leaf _, .leaf _, h, _ => by simp [checkSubtree78] at h
  | d + 1, _, .leaf _, .node _ _, h, _ => by simp [checkSubtree78] at h
  | d + 1, _, .node _ _, .empty, h, _ => by simp [checkSubtree78] at h
  | d + 1, _, .node _ _, .leaf _, h, _ => by simp [checkSubtree78] at h
  | d + 1, pref, .node l r, .node pl pr, h, hn => by
      unfold checkSubtree78 at h
      rw [Bool.and_eq_true] at h
      have hms := mod_split L d
      have hbt : ∀ t, PTree.get196.go L slot d (Nat.shiftRight (Nat.shiftLeft 1 (d + 1 - 1)) 1) t =
          PTree.get196.go L slot d (Nat.shiftLeft 1 (d - 1)) t := by
        intro t
        cases d with
        | zero => exact go_bit0 t
        | succ d => rw [Nat.add_sub_cancel, shr_bit, Nat.add_sub_cancel]
      unfold PTree.get196.go
      rw [Nat.add_sub_cancel] at hbt ⊢
      by_cases hb : L / 2 ^ d % 2 = 0
      · rw [ite_eq_left ((bit_step L d).mpr hb), hbt]
        have e : pref * 2 ^ (d + 1) + L % 2 ^ (d + 1) = Nat.mul 2 pref * 2 ^ d + L % 2 ^ d := by
          rw [hms, hb, Nat.pow_succ]
          change _ = 2 * pref * 2 ^ d + _
          rw [Nat.mul_zero, Nat.zero_add, Nat.mul_comm 2 pref, Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2]
        rw [e] at hn ⊢
        exact subtree_cov L slot hs d _ l pl h.1 hn
      · have hb1 : L / 2 ^ d % 2 = 1 := by omega
        rw [ite_eq_right (fun h => hb ((bit_step L d).mp h)), hbt]
        have e : pref * 2 ^ (d + 1) + L % 2 ^ (d + 1) = Nat.add (Nat.mul 2 pref) 1 * 2 ^ d + L % 2 ^ d := by
          rw [hms, hb1, Nat.pow_succ]
          change _ = (2 * pref + 1) * 2 ^ d + _
          rw [Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 pref, Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2, Nat.add_assoc]
        rw [e] at hn ⊢
        exact subtree_cov L slot hs d _ r pr h.2 hn

theorem land_slot (i cl : Nat) : Nat.land i (Nat.sub (Nat.shiftLeft 1 cl) 1) = i % 2 ^ cl := by
  have e2 : Nat.shiftLeft 1 cl = 2 ^ cl := by change 1 <<< _ = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [e2]; exact Nat.and_two_pow_sub_one_eq_mod i cl

/-- 表里每个下标的状态：要么是 0，要么过了核查。 -/
theorem all_cov {pt : PTree} (h : checkSubtree78 dag dag.stateDepth 0 dag.stateTree pt = true) {i : Nat} (hi : i < dag.numNodes) :
    PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree i = 0 ∨
    ∃ j ps ps', j < dag.numNodes ∧ check78Step dag j (PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree i) ps = some ps' := by
  unfold PTree.get196
  simp only [forceN_eq]
  rw [land_slot]
  have e : Nat.shiftRight i dag.chunkLog = i / 2 ^ dag.chunkLog := Nat.shiftRight_eq_div_pow _ _
  rw [e]
  have hp : 0 < 2 ^ dag.chunkLog := Nat.two_pow_pos _
  have hs : i % 2 ^ dag.chunkLog < 2 ^ dag.chunkLog := Nat.mod_lt _ hp
  have hle : (0 * 2 ^ dag.stateDepth + i / 2 ^ dag.chunkLog % 2 ^ dag.stateDepth) * 2 ^ dag.chunkLog + i % 2 ^ dag.chunkLog < dag.numNodes := by
    have h1 := Nat.mod_le (i / 2 ^ dag.chunkLog) (2 ^ dag.stateDepth)
    have h2 := Nat.div_add_mod i (2 ^ dag.chunkLog)
    have h3 := Nat.mul_le_mul_right (2 ^ dag.chunkLog) h1
    rw [Nat.mul_comm] at h2
    rw [Nat.zero_mul, Nat.zero_add]; omega
  have e3 : Nat.sub dag.stateDepth 1 = dag.stateDepth - 1 := rfl
  rw [e3]
  rcases subtree_cov (i / 2 ^ dag.chunkLog) (i % 2 ^ dag.chunkLog) hs _ _ _ _ h hle with h | ⟨ps, ps', h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, ps, ps', hle, h⟩

/-! ## 状态 0 -/

theorem dec_zero (c : Nat) : (dec196 0).h c = 0 ∧ (dec196 0).f c = 0 ∧ (dec196 0).m c = 0 := by
  have e : state196HFM 0 = 0 := by decide
  have h0 : ∀ n, Nat.shiftRight 0 n = 0 := Nat.zero_shiftRight
  have h1 : ∀ n, Nat.land 0 n = 0 := Nat.zero_and
  unfold dec196 dec
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · show colH9 0 c = 0
    unfold colH9; rw [h0, h1]
  · show colF9 0 c = 0
    unfold colF9; rw [h0, h1]
  · show colM9 0 c = 0
    unfold colM9; rw [h0, h1]

theorem zero_win (hg : g.Ok) (N : Nat) : WinN g N (dec196 0) := by
  intro k H b hH hM ht hnw hN
  exfalso
  have key : ∀ c : Fin 7, (b c).length % 2 = 0 := by
    intro c
    obtain ⟨e, fr, G0, M⟩ := hM c.val c.isLt
    obtain ⟨h1, h2, h3⟩ := dec_zero c.val
    rw [h1, h2, h3, colN_fin] at M
    have hG : G0 = 0 := by
      have := hg.Rpos
      rcases shape_num M.shape with a | a | a | a <;> omega
    rcases M.tail with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rw [hG] at h; exact h
    · cases h
    · cases h
  have : totalStones b % 2 = 0 := by
    unfold totalStones
    have := key 0; have := key 1; have := key 2; have := key 3; have := key 4; have := key 5; have := key 6
    omega
  unfold toMove at ht
  rw [ite_eq_left this] at ht
  cases ht

/-! ## 整张表 -/

theorem all_sound (hg : g.Ok) (hc : CfgR g dag.cfg) (hk : g.known = true) {pt : PTree} (h : check78All dag pt = true) :
    ∀ N i, i < dag.numNodes → WinN g N (tabS dag.chunkLog dag.stateDepth dag.stateTree i) := by
  unfold check78All at h
  rw [Bool.and_eq_true] at h
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro i hi
    unfold tabS
    rcases all_cov h.2 hi with h0 | ⟨j, ps, ps', hj, h1⟩
    · rw [h0]; exact zero_win hg N
    · refine step_ok hg hc hk (Nat.le_of_lt hj) h1 (fun u hu => ?_) (fun N' hN' => ih N' hN' i hi)
      rcases hu with hu | ⟨i', hi', hu | hu⟩
      · exact Or.inr hu
      · exact Or.inl fun N' hN' => (ih N' hN' i' hi').cov hu.cov
      · exact Or.inl fun N' hN' => ((ih N' hN' i' hi').cov hu.cov).of_mir

/-! ## 只查一列的根 -/

/-- 根状态的形状检查（与普通状态同一套），供 `checkOnlyRoot78` 的根使用。 -/
def rootShape78 (cfg : C78Cfg) (root : Nat) : Bool := validF cfg (state196B root) (state196HFM root)

theorem onlyRoot_sound (hg : g.Ok) (hc : CfgR g dag.cfg) (hk : g.known = true) {pt : PTree} (hall : check78All dag pt = true)
    {root wm ps : Nat} (hv : rootShape78 dag.cfg root = true) (h : checkOnlyRoot78 dag root wm ps = true) :
    ∃ h7 : wm < 7, ∀ k H b, HOk g k H → Matches g k H (dec196 root) b → toMove b = .white →
      ¬ HasFour H (play b ⟨wm, h7⟩ .white) .white → Won H (play b ⟨wm, h7⟩ .white) := by
  obtain ⟨hC, hL, hRT⟩ := hg.kn hk
  have hTb := all_sound hg hc hk hall
  have hv := valid_ok hc hv
  have hR := hc.R12
  have h18 := hc.T18
  have C2 := hg.C2
  have eR := hc.R
  have hcfg := cfg_eq hc
  unfold checkOnlyRoot78 at h
  dsimp only at h
  unfold dec196
  generalize state196B root = B at h hv ⊢
  generalize state196HFM root = x at h hv ⊢
  split at h; · cases h
  rename_i h7
  have h7 : wm < 7 := by rw [ble_t] at h7; omega
  split at h; · cases h
  rename_i ha
  split at h
  case h_2 => cases h
  rename_i pn hr
  refine ⟨h7, fun k H b hH hM ht hnw1 => ?_⟩
  have hna : ¬ Ans g (colH9 x wm) (colF9 x wm) := fun h => ha ((ans_ok hc hC hv h7).mpr h)
  have f0 : colF9 x wm = 0 := Classical.byContradiction fun h => hna (Or.inl h)
  have hh : colH9 x wm < g.CAP := Nat.lt_of_not_le fun h => hna (Or.inr (Or.inl h))
  have hnb : ¬ InB g.R (colH9 x wm) := fun h => hna (Or.inr (Or.inr h))
  have hsh : colH9 x wm < g.R ∨ g.R + 5 ≤ colH9 x wm := by
    have h1 := hv.sh wm h7 f0
    rw [← hcfg] at h1
    unfold InB at hnb
    rcases h1 with a | a | a
    · omega
    · exact Or.inr a
    · have := (ib_ok hc a).2; unfold InB at this; omega
  have hm4 := colM9_lt x wm
  have hf4 := colF9_lt x wm
  have eh1 : Nat.add (colH9 x wm) 1 = colH9 x wm + 1 := rfl
  rw [eh1, f0, hc.R] at hr
  have a3 : colH9 x wm + 1 < 32 := by omega
  have T1 : TV g dag.cfg B (setColHFM x wm (colH9 x wm + 1) 0 (colM9 x wm)) (if Nat.beq (colH9 x wm + 1) g.R then wm else 7) := by
    refine ⟨hv.bd, fun d hd => ?_, fun d hd hf => ?_, fun d hd hm => ?_, fun h => ?_⟩
    · rw [colH9_set a3 (by omega) hm4]; split
      · omega
      · exact hv.hT d hd
    · rw [colF9_set a3 (by omega) hm4] at hf
      by_cases hdc : d = wm
      · rw [colH9_set a3 (by omega) hm4, ite_eq_left hdc]; clear hr; omega
      · rw [ite_eq_right hdc] at hf
        have e1 : colH9 (setColHFM x wm (colH9 x wm + 1) 0 (colM9 x wm)) d = colH9 x d := by rw [colH9_set a3 (by omega) hm4, ite_eq_right hdc]
        have e2 : colF9 (setColHFM x wm (colH9 x wm + 1) 0 (colM9 x wm)) d = colF9 x d := by rw [colF9_set a3 (by omega) hm4, ite_eq_right hdc]
        have e3 : colM9 (setColHFM x wm (colH9 x wm + 1) 0 (colM9 x wm)) d = colM9 x d := by rw [colM9_set a3 (by omega) hm4, ite_eq_right hdc]
        rw [ib_congr (by omega) e1 e2 e3 (fun _ => Iff.rfl), e1, hcfg]
        exact hv.sh d hd hf
    · rw [colM9_set a3 (by omega) hm4] at hm
      rw [colH9_set a3 (by omega) hm4]
      by_cases hdc : d = wm
      · rw [ite_eq_left hdc] at hm ⊢; have := hv.m2 wm h7 hm; omega
      · rw [ite_eq_right hdc] at hm ⊢; exact hv.m2 d hd hm
    · split at h
      · rename_i h1
        rw [ite_eq_left h1, colH9_set a3 (by omega) hm4, ite_eq_left rfl]; exact beq_t.mp h1
      · omega
  have hrep := reply_ok ⟨hg, hc, hk, T1, Nat.le_refl _⟩ (fun h => by cases h) hr
  obtain ⟨e, fr, G0, D⟩ := hM.data
  have M := D.col _ h7
  have hvd := D.valid
  have hol := open_len M f0 hnb hh
  have hbd := h_bd hg hH M
  have hkn := hH.kn hk
  have hl' : (colN b wm).length < H := by
    have h1 : (dec B x).h wm = colH9 x wm := rfl
    rw [h1] at hol
    have h2 := hol.2
    unfold rh at h2
    split at h2 <;> omega
  have hl : Legal H b ⟨wm, h7⟩ := by
    have := colN_fin b ⟨wm, h7⟩
    unfold Legal; rw [← this]; exact hl'
  have M0 := M
  have hfe : (dec B x).f wm = 0 := f0
  rw [hfe] at M0
  have hocc := M.occ _ (Nat.le_refl _)
  obtain ⟨e', fr', G', M', hn'⟩ := M0.drop (Bc' := (dec B x).B wm) hg (q := .white) hol.1
    (by have h1 : (dec B x).h wm = colH9 x wm := rfl
        rw [h1]; omega)
    (fun h => by have h1 : (dec B x).h wm = colH9 x wm := rfl
                 rw [h1] at h; omega)
    (by rw [hk]; simp only [ite_true]
        have h1 : (dec B x).h wm = colH9 x wm := rfl
        rw [h1]; omega) hl'
    (fun r _ => Iff.rfl) ⟨fun h => absurd h hocc, fun h => by cases h⟩
  have hU : ColUpd (dec B x) (dec B (setColHFM x wm (colH9 x wm + 1) 0 (colM9 x wm))) wm (fun r => (dec B x).B wm r = 1) ((dec B x).h wm + 1) 0 ((dec B x).m wm) := by
    refine mkUpd h7 (fun _ _ _ => Iff.rfl) (fun r => dec_B.symm) (fun d _ => ?_) (fun d _ => ?_) (fun d _ => ?_)
    · exact colH9_set a3 (by omega) hm4
    · have : colF9 (setColHFM x wm (colH9 x wm + 1) 0 (colM9 x wm)) d = if d = wm then 0 else colF9 x d := colF9_set a3 (by omega) hm4
      rw [this]; exact Or.inl rfl
    · exact colM9_set a3 (by omega) hm4
  refine reply_sound (N := empties H (play b ⟨wm, h7⟩ .white)) hg hH (fun u hu => ?_)
    (matches_upd (Bc' := (dec B x).B wm) (fun d hd _ => hM d hd) hU (fun d hd => colN_play_ne hd) ?_ (fun r => Iff.rfl))
    (black_move ht) hnw1 (Nat.le_refl _) ?_ hrep
  · rcases hu with hu | ⟨i', hi', hu | hu⟩
    · exact Or.inr hu
    · exact Or.inl fun N' _ => (hTb N' i' hi').cov hu.cov
    · exact Or.inl fun N' _ => ((hTb N' i' hi').cov hu.cov).of_mir
  · have : colN (play b ⟨wm, h7⟩ .white) wm = colN b wm ++ [.white] := colN_play_eq (c0 := ⟨wm, h7⟩)
    rw [this]; exact ⟨e', fr', G', M'⟩
  · intro h1 _
    split at h1
    · rename_i h2
      have h2 := beq_t.mp h2
      rw [ite_eq_left (beq_t.mpr h2), hU.h, hU.m]
      have : colN (play b ⟨wm, h7⟩ .white) wm = colN b wm ++ [.white] := colN_play_eq (c0 := ⟨wm, h7⟩)
      rw [this]
      refine ⟨e', fr', _, M'.congr hU.B, hn', ?_⟩
      have h1 : (dec B x).h wm = colH9 x wm := rfl
      omega
    · omega

end C4W7.Block
