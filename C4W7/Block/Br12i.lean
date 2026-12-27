import C4W7.Block.Br12h
import C4W7.Block.Br78i

/-!
# 接 `check12`（九）：一个状态、整张表、只查一列的根 (`C4W7.Block.Br12i`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

variable {g : BCfg} {dag : C12Dag} {B x : Nat} {pa pl : Nat → Nat}

theorem acts_ok12 {i : Nat} {sym : Bool} {psB ps' : Nat} (h : actsF12 dag i B x sym pa psB = some ps') :
    ∀ c, c < 7 → ∃ p ok p', stepActionCol12 dag i B x sym c (colH9 x c) (colF9 x c) (colM9 x c)
      (ansF12 dag.cfg B x c) (ibF12 dag.cfg B x c) (pa c) p = some (ok, p') := by
  unfold actsF12 at h
  dsimp only at h
  split at h; · cases h
  rename_i e0
  split at h; · cases h
  rename_i e1
  split at h; · cases h
  rename_i e2
  split at h; · cases h
  rename_i e3
  split at h; · cases h
  rename_i e4
  split at h; · cases h
  rename_i e5
  split at h; · cases h
  rename_i e6
  intro c hc
  match c, hc with
  | 0, _ => exact ⟨_, _, _, e0⟩
  | 1, _ => exact ⟨_, _, _, e1⟩
  | 2, _ => exact ⟨_, _, _, e2⟩
  | 3, _ => exact ⟨_, _, _, e3⟩
  | 4, _ => exact ⟨_, _, _, e4⟩
  | 5, _ => exact ⟨_, _, _, e5⟩
  | 6, _ => exact ⟨_, _, _, e6⟩
  | _ + 7, h => omega

theorem dblF_ok12 {cfg : C12Cfg} (hc : C12R g cfg) (hv : Val g B x) {am : Bool} {psB ps' : Nat}
    (h : dblF12 cfg B x am psB = some ps') : DblOK g (dec B x) := by
  have hblk := hc.blk
  have key : ∀ {c}, c < 7 → ¬ answered12 cfg B c (colH9 x c) (colF9 x c) (colM9 x c) = true →
      ¬ Ans g (colH9 x c) (colF9 x c) ∧ (colH9 x c ≤ g.R ∨ g.R + 4 ≤ colH9 x c) := by
    intro c h7 ha
    have ha : ¬ ansF12 cfg B x c = true := ha
    have hna := fun h => ha ((ans_ok12 hc hv h7).mpr h)
    refine ⟨hna, ?_⟩
    have f0 : colF9 x c = 0 := Classical.byContradiction fun h => hna (Or.inl h)
    rcases hv.sh c h7 f0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
    · rw [← cfg_eq hc.c] at h
      exact absurd (Or.inr (Or.inr (ib_ok hc.c h).2)) hna
  unfold dblF12 at h
  dsimp only at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i v1
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i v2
  rw [ble_t] at h1
  rw [Bool.or_eq_true, not_or, ble_t, beq_t] at h3
  have k1 := key (Nat.lt_of_not_le h1) h2
  have k2 := key (Nat.lt_of_not_le h3.1) h4
  exact ⟨_, _, Nat.lt_of_not_le h1, Nat.lt_of_not_le h3.1, h3.2, k1.1, k2.1, (vNow12 hc hv.bd (Nat.lt_of_not_le h1) v1 k1.2).2.2,
    (vNow12 hc hv.bd (Nat.lt_of_not_le h3.1) v2 k2.2).2.2⟩

theorem pois_ok12 {cfg : C12Cfg} (hc : C12R g cfg) (hB : Bd B) {am : Bool} {ps : Nat}
    {pa0 pa1 pa2 pa3 pa4 pa5 pa6 pl0 pl1 pl2 pl3 pl4 pl5 pl6 psB : Nat}
    (h : poisF12 cfg B x am ps = some (pa0, pa1, pa2, pa3, pa4, pa5, pa6, pl0, pl1, pl2, pl3, pl4, pl5, pl6, psB)) :
    ∀ c, c < 7 → PoiOK g (dec B x) c (vec7 pa0 pa1 pa2 pa3 pa4 pa5 pa6 c) (vec7 pl0 pl1 pl2 pl3 pl4 pl5 pl6 c) := by
  unfold poisF12 at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    have e : vec7 0 0 0 0 0 0 0 c = 0 := by unfold vec7; split <;> rfl
    rw [e]; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  · split at h
    · split at h
      · rename_i h1
        have h1 := and7_iff.mp h1
        cases h
        intro c h7
        have := fast_ok12 hc hB h7 (h1 c h7)
        match c, h7 with
        | 0, _ => exact this
        | 1, _ => exact this
        | 2, _ => exact this
        | 3, _ => exact this
        | 4, _ => exact this
        | 5, _ => exact this
        | 6, _ => exact this
        | _ + 7, h => omega
      · cases h
    · split at h; · cases h
      rename_i e0
      split at h; · cases h
      rename_i e1
      split at h; · cases h
      rename_i e2
      split at h; · cases h
      rename_i e3
      split at h; · cases h
      rename_i e4
      split at h; · cases h
      rename_i e5
      split at h; · cases h
      rename_i e6
      cases h
      intro c h7
      match c, h7 with
      | 0, _ => exact ext_ok12 hc hB (by omega) e0
      | 1, _ => exact ext_ok12 hc hB (by omega) e1
      | 2, _ => exact ext_ok12 hc hB (by omega) e2
      | 3, _ => exact ext_ok12 hc hB (by omega) e3
      | 4, _ => exact ext_ok12 hc hB (by omega) e4
      | 5, _ => exact ext_ok12 hc hB (by omega) e5
      | 6, _ => exact ext_ok12 hc hB (by omega) e6
      | _ + 7, h => omega

/-! ## 中心对 -/

/-- 第一阶段的表都已经证完：每张表里的状态、任意实盘高度黑都必胜。 -/
def BTabs (g : BCfg) (ts : List StateTable196) : Prop :=
  ∀ t, t ∈ ts → ∃ g' : BCfg, g'.Ok ∧ g'.known = true ∧ g'.T = g.CAP ∧ g'.R = g.R ∧
    ∀ i, i < t.numNodes → ∀ N, WinN g' N (tabS t.chunkLog t.stateDepth t.stateTree i)

theorem tabM_win {N : Nat} {t : StateTable196} {i : Nat} {m : Bool} (h : WinN g N (tabS t.chunkLog t.stateDepth t.stateTree i)) :
    WinN g N (dec196 (tabM t i m)) := by
  unfold tabM
  cases m
  · exact h
  · exact h.mir.cov (dec_mirror _).symm.cov

theorem pair_open (hc : C12R g dag.cfg) (hv : Val g B x) (hcap : ∀ c, c < 7 → colH9 x c ≤ g.CAP + 1) {N : Nat}
    (hA : ∀ N', N' < N → ∀ i, i < dag.numNodes → WinN g N' (tabS dag.chunkLog dag.stateDepth dag.stateTree i)) (hT : BTabs g dag.bTables)
    (hna : ¬ Ans g (colH9 x 3) (colF9 x 3)) (low : Nat) (hl : lowered196 dag.cfg B x = some low) (hq : PairQ dag low) :
    OpenW g N (dec B x) 3 := by
  have hS := lowered_ok (x := x) hc.R hc.C hc.blk hc.C14 hv.bd hcap hl
  have h3 : colH9 x 3 = g.R + 7 := hS.h3
  have hh : colH9 x 3 < g.CAP := Nat.lt_of_not_le fun h => hna (Or.inr (Or.inl h))
  obtain ⟨⟨i, m, hi, q1⟩, t, ht, j, m', hj, q2⟩ := hq
  obtain ⟨g', a1, a2, a3, a4, a5⟩ := hT t ht
  exact openW_pair hc.ok hc.un hc.nf hc.blk (by omega) hS
    (fun N' hN => (tabM_win (t := dag.toTable196) (hA N' hN i hi)).cov q1)
    ⟨g', a1, a2, a3, a4, fun N' => (tabM_win (a5 j hj N')).cov q2⟩

/-! ## 一个状态 -/

theorem step_ok12 (hc : C12R g dag.cfg) (hT : BTabs g dag.bTables) {i s196 ps ps' N : Nat} (hi : i ≤ dag.numNodes)
    (h : check12Step dag i s196 ps = some ps')
    (hA : ∀ N', N' < N → ∀ i, i < dag.numNodes → WinN g N' (tabS dag.chunkLog dag.stateDepth dag.stateTree i))
    (hself : ∀ N', N' < N → WinN g N' (dec196 s196)) : WinN g N (dec196 s196) := by
  have hg := hc.ok
  have hQ : ∀ u, QD12 g dag u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u := by
    intro u hu
    rcases hu with hu | ⟨i', hi', hu | hu⟩
    · exact Or.inr hu
    · exact Or.inl fun N' hN' => (hA N' hN' i' hi').cov hu.cov
    · exact Or.inl fun N' hN' => ((hA N' hN' i' hi').cov hu.cov).of_mir
  rw [step_eq12] at h
  have eB : Nat.land s196 mask133 = state196B s196 := rfl
  have eH : Nat.land (Nat.shiftRight s196 133) mask63 = state196HFM s196 := rfl
  have eD : dec196 s196 = dec (state196B s196) (state196HFM s196) := rfl
  rw [eB, eH] at h
  rw [eD] at hself ⊢
  have hsy : s196 = mirrorState196 s196 → SymS (dec (state196B s196) (state196HFM s196)) := sym_ok
  generalize state196B s196 = B at h hself hsy ⊢
  generalize state196HFM s196 = x at h hself hsy ⊢
  unfold stepF12 at h
  dsimp only at h
  split at h; · cases h
  rename_i hv
  obtain ⟨hv, hcm⟩ := valid_ok12 hc (by simpa using hv)
  have hcap := fun c h7 => (hcm c h7).1
  split at h; · cases h
  split at h; · cases h
  rename_i hp
  have hpoi := pois_ok12 hc hv.bd hp
  generalize vec7 _ _ _ _ _ _ _ = pa at h hpoi
  generalize vec7 _ _ _ _ _ _ _ = pl at h hpoi
  unfold tailF12 at h
  dsimp only at h
  have hCc : ∀ c r, Cs (covF 18 dag.cfg.R B (colH9 x) (colM9 x) (!(!(Nat.beq (xF dag.cfg.R (colH9 x) (colM9 x)) 0)))) c r →
      c < 7 ∧ Cov g (dec B x) c r := fun c r h => by
    rw [Bool.not_not] at h
    exact cs_cov hc.c hv h
  split at h
  · rw [plan_eq12] at h
    obtain ⟨mm, y, both, bo, E, n, hD⟩ := planF_ok12 hc hv hcap hCc h
    exact plan_sound hg hpoi hD N
  · split at h; · cases h
    rename_i hs
    obtain ⟨b1, b2, b3⟩ := safeOK_of12 hc hv hCc (by simpa using hs)
    have hBase : BaseOK g (dec B x) pa pl := ⟨hpoi, b1, b2⟩
    split at h
    · exact dbl_sound hg hBase b3 (dblF_ok12 hc hv h) N
    · split at h
      · split at h; · cases h
        rename_i hsym
        have hsym : Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1 = true → s196 = mirrorState196 s196 := by
          intro h1
          rw [h1, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, beq_t] at hsym; exact hsym
        have ha := acts_ok12 h
        have hP := pair_open hc hv hcap hA hT
        refine nodeG_sound hg hQ hself hBase fun c h7 => ?_
        obtain ⟨p, ok, p', h1⟩ := ha c h7
        rcases act_ok12 hc hv hcap hi hQ hP h7 (b3 c h7) h1 with ⟨h2, h3⟩ | h2
        · obtain ⟨p, ok, p', h1⟩ := ha (6 - c) (by omega)
          rcases act_ok12 hc hv hcap hi hQ hP (by omega) (b3 (6 - c) (by omega)) h1 with ⟨_, h4⟩ | h4
          · omega
          · exact Or.inr ⟨hsy (hsym h2), h4⟩
        · exact Or.inl h2
      · cases h

/-! ## 整张表 -/

theorem stream_cov12 : ∀ (rem i s p : Nat), checkLeafStream12 dag i rem s p = true → ∀ j, j < rem → i + j < dag.numNodes →
    ∃ ps ps', check12Step dag (i + j) (Nat.land (Nat.shiftRight s (196 * j)) mask196) ps = some ps'
  | 0, _, _, _, _, j, hj, _ => absurd hj (by omega)
  | rem + 1, i, s, p, h, j, hj, hn => by
      unfold checkLeafStream12 at h
      simp only [forceN_eq] at h
      split at h
      · rename_i h1; rw [ble_t] at h1; omega
      · split at h
        · cases h
        · rename_i pn e
          cases j with
          | zero => exact ⟨_, _, e⟩
          | succ j =>
              obtain ⟨ps, ps', h2⟩ := stream_cov12 rem _ _ _ h j (by omega) (by change i + 1 + j < _; omega)
              refine ⟨ps, ps', ?_⟩
              have e1 : i + (j + 1) = Nat.add i 1 + j := by change _ = i + 1 + j; omega
              have e2 : Nat.shiftRight s (196 * (j + 1)) = Nat.shiftRight (Nat.shiftRight s 196) (196 * j) := by
                change s >>> (196 * (j + 1)) = s >>> 196 >>> (196 * j)
                rw [← Nat.shiftRight_add]; congr 1; omega
              rw [e1, e2]; exact h2

theorem subtree_cov12 (L slot : Nat) (hs : slot < 2 ^ dag.chunkLog) : ∀ (d pref : Nat) (s p : PTree), checkSubtree12 dag d pref s p = true →
    (pref * 2 ^ d + L % 2 ^ d) * 2 ^ dag.chunkLog + slot < dag.numNodes →
    PTree.get196.go L slot d (Nat.shiftLeft 1 (d - 1)) s = 0 ∨
    ∃ ps ps', check12Step dag ((pref * 2 ^ d + L % 2 ^ d) * 2 ^ dag.chunkLog + slot) (PTree.get196.go L slot d (Nat.shiftLeft 1 (d - 1)) s) ps = some ps'
  | d, pref, .empty, _, _, _ => by left; cases d <;> rfl
  | 0, pref, .leaf sc, .leaf pc, h, hn => by
      right
      change checkLeafStream12 dag (Nat.shiftLeft pref dag.chunkLog) (Nat.shiftLeft 1 dag.chunkLog) sc pc = true at h
      have e : pref * 2 ^ 0 + L % 2 ^ 0 = pref := by rw [Nat.pow_zero, Nat.mod_one]; omega
      rw [e] at hn ⊢
      have e1 : Nat.shiftLeft pref dag.chunkLog = pref * 2 ^ dag.chunkLog := Nat.shiftLeft_eq _ _
      have e2 : Nat.shiftLeft 1 dag.chunkLog = 2 ^ dag.chunkLog := by
        change 1 <<< _ = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [e1, e2] at h
      exact stream_cov12 _ _ _ _ h slot hs hn
  | 0, _, .leaf _, .empty, h, _ => by simp [checkSubtree12] at h
  | 0, _, .leaf _, .node _ _, h, _ => by simp [checkSubtree12] at h
  | 0, _, .node _ _, .empty, h, _ => by simp [checkSubtree12] at h
  | 0, _, .node _ _, .leaf _, h, _ => by simp [checkSubtree12] at h
  | 0, _, .node _ _, .node _ _, h, _ => by simp [checkSubtree12] at h
  | d + 1, _, .leaf _, .empty, h, _ => by simp [checkSubtree12] at h
  | d + 1, _, .leaf _, .leaf _, h, _ => by simp [checkSubtree12] at h
  | d + 1, _, .leaf _, .node _ _, h, _ => by simp [checkSubtree12] at h
  | d + 1, _, .node _ _, .empty, h, _ => by simp [checkSubtree12] at h
  | d + 1, _, .node _ _, .leaf _, h, _ => by simp [checkSubtree12] at h
  | d + 1, pref, .node l r, .node pl pr, h, hn => by
      unfold checkSubtree12 at h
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
        exact subtree_cov12 L slot hs d _ l pl h.1 hn
      · have hb1 : L / 2 ^ d % 2 = 1 := by omega
        rw [ite_eq_right (fun h => hb ((bit_step L d).mp h)), hbt]
        have e : pref * 2 ^ (d + 1) + L % 2 ^ (d + 1) = Nat.add (Nat.mul 2 pref) 1 * 2 ^ d + L % 2 ^ d := by
          rw [hms, hb1, Nat.pow_succ]
          change _ = (2 * pref + 1) * 2 ^ d + _
          rw [Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 pref, Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2, Nat.add_assoc]
        rw [e] at hn ⊢
        exact subtree_cov12 L slot hs d _ r pr h.2 hn

theorem all_cov12 {pt : PTree} (h : checkSubtree12 dag dag.stateDepth 0 dag.stateTree pt = true) {i : Nat} (hi : i < dag.numNodes) :
    PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree i = 0 ∨
    ∃ j ps ps', j < dag.numNodes ∧ check12Step dag j (PTree.get196 dag.chunkLog dag.stateDepth dag.stateTree i) ps = some ps' := by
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
  rcases subtree_cov12 (i / 2 ^ dag.chunkLog) (i % 2 ^ dag.chunkLog) hs _ _ _ _ h hle with h | ⟨ps, ps', h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, ps, ps', hle, h⟩

theorem all_sound12 (hc : C12R g dag.cfg) (hT : BTabs g dag.bTables) {pt : PTree} (h : check12All dag pt = true) :
    ∀ N i, i < dag.numNodes → WinN g N (tabS dag.chunkLog dag.stateDepth dag.stateTree i) := by
  unfold check12All at h
  rw [Bool.and_eq_true] at h
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro i hi
    unfold tabS
    rcases all_cov12 h.2 hi with h0 | ⟨j, ps, ps', hj, h1⟩
    · rw [h0]; exact zero_win hc.ok N
    · exact step_ok12 hc hT (Nat.le_of_lt hj) h1 ih (fun N' hN' => ih N' hN' i hi)

/-! ## 只查一列的根 -/

def rootShape12 (cfg : C12Cfg) (root : Nat) : Bool := validF12 cfg (state196B root) (state196HFM root)

/-- 白在开放列落子、应手检查通过 ⇒ 之后黑必胜（和 `act_ok12` 的第一种情形相同）。 -/
theorem open_act12 (hc : C12R g dag.cfg) (hv : Val g B x) (hcap : ∀ c, c < 7 → colH9 x c ≤ g.CAP + 1) {N limit : Nat} (hi : limit ≤ dag.numNodes)
    (hQ : ∀ u, QD12 g dag u → (∀ N', N' < N → WinN g N' u) ∨ BadB g u)
    (hP : ¬ Ans g (colH9 x 3) (colF9 x 3) → ∀ low, lowered196 dag.cfg B x = some low → PairQ dag low → OpenW g N (dec B x) 3)
    {c ps pn : Nat} (h7 : c < 7) (hna : ¬ Ans g (colH9 x c) (colF9 x c)) {chg : Bool}
    (hr : checkReply12 dag limit chg B x (Nat.beq c 3) B (setColHFM x c (Nat.add (colH9 x c) 1) (colF9 x c) (colM9 x c))
      (if Nat.beq (Nat.add (colH9 x c) 1) dag.cfg.R || Nat.beq (Nat.add (colH9 x c) 1) dag.cfg.cap then c else 7) ps = some pn) :
    OpenW g N (dec B x) c := by
  have hg := hc.ok
  have h14 := hc.C14
  have R2 := hg.R2
  have eR := hc.R
  have eC := hc.C
  have hblk := hc.blk
  have hf4 := colF9_lt x c
  have hm4 := colM9_lt x c
  have f0 : colF9 x c = 0 := Classical.byContradiction fun h => hna (Or.inl h)
  have hh : colH9 x c < g.CAP := Nat.lt_of_not_le fun h => hna (Or.inr (Or.inl h))
  have hnb : ¬ InB g.R (colH9 x c) := fun h => hna (Or.inr (Or.inr h))
  have hsh : colH9 x c < g.R ∨ g.R + 5 ≤ colH9 x c := by
    have h1 := hv.sh c h7 f0
    rw [← cfg_eq hc.c] at h1
    unfold InB at hnb
    rcases h1 with a | a | a
    · omega
    · omega
    · exact absurd ((ib_ok hc.c a).2) hnb
  have e1 : Nat.add (colH9 x c) 1 = colH9 x c + 1 := rfl
  have a3 : colH9 x c + 1 < 32 := by omega
  have hfr : ∀ {q : Nat}, q = (if Nat.beq (Nat.add (colH9 x c) 1) dag.cfg.R || Nat.beq (Nat.add (colH9 x c) 1) dag.cfg.cap then c else 7) →
      (q < 7 → q = c ∧ (colH9 x c + 1 = g.R ∨ colH9 x c + 1 = g.CAP)) ∧ (q = c ∨ 7 ≤ q) := by
    intro q hq
    by_cases h1 : colH9 x c + 1 = g.R ∨ colH9 x c + 1 = g.CAP
    · rw [ite_eq_left (by rw [Bool.or_eq_true, beq_t, beq_t, eR, eC, e1]; exact h1)] at hq
      exact ⟨fun _ => ⟨hq, h1⟩, Or.inl hq⟩
    · rw [ite_eq_right (fun h => h1 (by rw [Bool.or_eq_true, beq_t, beq_t, eR, eC, e1] at h; exact h))] at hq
      exact ⟨fun h => by omega, Or.inr (by omega)⟩
  have hfr := hfr rfl
  rw [e1] at hr hfr
  have hTV : TV12 g dag.cfg B (setColHFM x c (colH9 x c + 1) (colF9 x c) (colM9 x c))
      (if Nat.beq (colH9 x c + 1) dag.cfg.R || Nat.beq (colH9 x c + 1) dag.cfg.cap then c else 7) := by
    refine ⟨hv.bd, fun d hd => ?_, fun d hd hf => ?_, fun h => ?_⟩
    · rw [colH9_set a3 hf4 hm4]; split
      · omega
      · exact hcap d hd
    · rw [colF9_set a3 hf4 hm4] at hf
      by_cases hdc : d = c
      · rw [colH9_set a3 hf4 hm4, ite_eq_left hdc]; clear hr hfr; omega
      · rw [ite_eq_right hdc] at hf
        have e1 : colH9 (setColHFM x c (colH9 x c + 1) (colF9 x c) (colM9 x c)) d = colH9 x d := by rw [colH9_set a3 hf4 hm4, ite_eq_right hdc]
        have e2 : colF9 (setColHFM x c (colH9 x c + 1) (colF9 x c) (colM9 x c)) d = colF9 x d := by rw [colF9_set a3 hf4 hm4, ite_eq_right hdc]
        have e3 : colM9 (setColHFM x c (colH9 x c + 1) (colF9 x c) (colM9 x c)) d = colM9 x d := by rw [colM9_set a3 hf4 hm4, ite_eq_right hdc]
        rw [ib_congr12 (by omega) e1 e2 e3 (fun _ => Iff.rfl), e1, ib_eq12, cfg_eq hc.c]
        exact hv.sh d hd hf
    · obtain ⟨h1, h2⟩ := hfr.1 h
      rw [h1, colH9_set a3 hf4 hm4, ite_eq_left rfl]; exact h2
  rcases reply_ok12 ⟨hc, hTV, hi⟩ hr with hrep | ⟨h3, low, hl, hq⟩
  · refine openW_reply hg hQ hna (mkUpd h7 (fun _ _ _ => Iff.rfl) (fun r => dec_B.symm) (fun d _ => ?_) (f' := 0) (fun d _ => ?_) (fun d _ => ?_)) hfr.2 hrep
    · exact colH9_set a3 hf4 hm4
    · rw [colF9_set a3 hf4 hm4, f0]; exact Or.inl rfl
    · exact colM9_set a3 hf4 hm4
  · have h3 := beq_t.mp h3
    subst h3
    exact hP hna low hl hq

theorem onlyRoot_sound12 (hc : C12R g dag.cfg) (hT : BTabs g dag.bTables) {pt : PTree} (hall : check12All dag pt = true)
    {root wm ps : Nat} (hv : rootShape12 dag.cfg root = true) (h : checkOnlyRoot12 dag root wm ps = true) :
    ∃ h7 : wm < 7, ∀ k H b, HOk g k H → Matches g k H (dec196 root) b → toMove b = .white →
      ¬ HasFour H (play b ⟨wm, h7⟩ .white) .white → Won H (play b ⟨wm, h7⟩ .white) := by
  have hg := hc.ok
  have hTb := all_sound12 hc hT hall
  obtain ⟨hv, hcm⟩ := valid_ok12 hc hv
  have hcap := fun c h7 => (hcm c h7).1
  unfold checkOnlyRoot12 at h
  dsimp only at h
  unfold dec196
  generalize state196B root = B at h hv hcap ⊢
  generalize state196HFM root = x at h hv hcap ⊢
  clear hcm
  split at h; · cases h
  rename_i h7
  have h7 : wm < 7 := by rw [ble_t] at h7; omega
  split at h; · cases h
  rename_i ha
  split at h
  case h_2 => cases h
  rename_i pn hr
  refine ⟨h7, fun k H b hH hM ht hnw1 => ?_⟩
  have hna : ¬ Ans g (colH9 x wm) (colF9 x wm) := fun h => ha ((ans_ok12 hc hv h7).mpr h)
  have hO := open_act12 (N := empties H b) hc hv hcap (Nat.le_refl _) (fun u hu => by
    rcases hu with hu | ⟨i', hi', hu | hu⟩
    · exact Or.inr hu
    · exact Or.inl fun N' _ => (hTb N' i' hi').cov hu.cov
    · exact Or.inl fun N' _ => ((hTb N' i' hi').cov hu.cov).of_mir) (pair_open hc hv hcap (fun N' _ => hTb N') hT) h7 hna hr
  obtain ⟨e, fr, G0, D⟩ := hM.data
  have M := D.col _ h7
  have f0 : colF9 x wm = 0 := Classical.byContradiction fun h => hna (Or.inl h)
  have hh : colH9 x wm < g.CAP := Nat.lt_of_not_le fun h => hna (Or.inr (Or.inl h))
  have hnb : ¬ InB g.R (colH9 x wm) := fun h => hna (Or.inr (Or.inr h))
  have hol := open_len M f0 hnb hh
  have hu := hH.un hc.un
  have hL := hc.L
  have hl' : (colN b wm).length < H := by
    have h1 : (dec B x).h wm = colH9 x wm := rfl
    rw [h1] at hol
    have h2 := hol.2.1
    unfold rh at h2
    split at h2 <;> omega
  have hl : Legal H b ⟨wm, h7⟩ := by
    have := colN_fin b ⟨wm, h7⟩
    unfold Legal; rw [← this]; exact hl'
  by_cases hnbk : HasFour H b .black
  · exact won_of_hasFour_black (hasFour_play_mono hnbk) hnw1
  · exact hO k H b h7 hH hM ht hl hnw1 hnbk (Nat.le_refl _)

end C4W7.Block
