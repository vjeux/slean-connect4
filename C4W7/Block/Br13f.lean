import C4W7.Block.Br13e

/-!
# 接 `check13`（六）：一个状态、整张表、只查一列的根 (`C4W7.Block.Br13f`)
-/

namespace C4W7.Block

open C4W7 C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core
open C4W7.Check5Core (colH colF setColHF packState175 stateB stateHF isLive5 isSealed5 nextCellCol19 mirrorState175
  applySealMask boardMask19Fast mask42)

variable {B x : Nat} {pa : Nat → Nat} {dag : C13Dag}

/-! ## `check13Step` 的函数式写法 -/

def hasPy (ps : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight ps 3) 1) 1
def pyF (ps c : Nat) : Nat := if hasPy ps then Nat.land (Nat.shiftRight (Nat.shiftRight ps 4) (Nat.mul 4 c)) 15 else 0
def psB13 (ps : Nat) : Nat := if hasPy ps then Nat.shiftRight (Nat.shiftRight ps 4) 28 else Nat.shiftRight ps 4

def dbl13 (B x psB : Nat) : Option Nat :=
  let c1 := Nat.land psB 7
  let c2 := Nat.land (Nat.shiftRight psB 3) 7
  if Nat.ble (Nat.add c1 1) 7 && Nat.ble (Nat.add c2 1) 7 && !(Nat.beq c1 c2) && !(ans13 x c1) && !(ans13 x c2) &&
     realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c1) (colH x c1)))) &&
     realFourLit (Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 19 c2) (colH x c2)))) then some (Nat.shiftRight psB 6)
  else none

def acts13 (dag : C13Dag) (i B x : Nat) (sym : Bool) (pa : Nat → Nat) (psB : Nat) : Option Nat :=
  let st := fun c p => stepActionCol13 dag i B x sym c (colH x c) (colF x c) (pa c) p
  match st 0 psB with
  | none => none | some (a0, p1) =>
  match st 1 p1 with
  | none => none | some (a1, p2) =>
  match st 2 p2 with
  | none => none | some (a2, p3) =>
  match st 3 p3 with
  | none => none | some (a3, p4) =>
  match st 4 p4 with
  | none => none | some (a4, p5) =>
  match st 5 p5 with
  | none => none | some (a5, p6) =>
  match st 6 p6 with
  | none => none | some (a6, p7) =>
  if a0 || a1 || a2 || a3 || a4 || a5 || a6 then some p7 else none

def step13F (dag : C13Dag) (i s B x ps : Nat) : Option Nat :=
  let pa := pyF ps
  let tag := Nat.land ps 3
  let sym := Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1
  if !(valid13 B x) then none
  else if realFourLit B then none
  else if hasPy ps && !(and7 fun c => poisonValid13 B c (colH x c) (colF x c) (pa c)) then none
  else if Nat.beq tag 1 then
    if planF13 B (W13 B x) x (cov13 B x) pa (Nat.land (psB13 ps) 255) then some (Nat.shiftRight (psB13 ps) 8) else none
  else if !(safe13 (wp13 B x pa) (wv13 B x pa) (cov13 B x) x) then none
  else if Nat.beq tag 0 then dbl13 B x (psB13 ps)
  else if Nat.beq tag 2 then
    if sym && !(Nat.beq s (mirrorState175 s)) then none else acts13 dag i B x sym pa (psB13 ps)
  else none

theorem step_eq13 (dag : C13Dag) (i s ps : Nat) : check13Step dag i s ps = step13F dag i s (stateB s) (stateHF s) ps := by
  unfold check13Step
  simp only [forceN_eq]
  rfl

/-! ## 一个状态 -/

theorem acts_ok13 {i : Nat} {sym : Bool} {psB ps' : Nat} (h : acts13 dag i B x sym pa psB = some ps') :
    ∀ c, c < 7 → ∃ p ok p', stepActionCol13 dag i B x sym c (colH x c) (colF x c) (pa c) p = some (ok, p') := by
  unfold acts13 at h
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

theorem dbl_ok13 (hv : Val13 B x) {psB ps' : Nat} (h : dbl13 B x psB = some ps') : DblOK g13 (dec13 B x) := by
  unfold dbl13 at h
  dsimp only at h
  generalize Nat.land psB 7 = c1 at h
  generalize Nat.land (Nat.shiftRight psB 3) 7 = c2 at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_f] at h1
    obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h1
    have a1 : c1 < 7 := ble_t.mp a1
    have a2 : c2 < 7 := ble_t.mp a2
    have n1 : ¬ Ans g13 (colH x c1) (colF x c1) := fun h => by rw [(ans_ok13 hv a1).mpr h] at a4; cases a4
    have n2 : ¬ Ans g13 (colH x c2) (colF x c2) := fun h => by rw [(ans_ok13 hv a2).mpr h] at a5; cases a5
    have b1 := hv.hT c1 a1
    have b2 := hv.hT c2 a2
    exact ⟨c1, c2, a1, a2, a3, n1, n2, now13 (r := colH x c1) hv.bd a1 (by omega) a6, now13 (r := colH x c2) hv.bd a2 (by omega) a7⟩
  · cases h

theorem sym_ok13 {s : Nat} (h : s = mirrorState175 s) : SymS (dec175 s) := by
  have := dec_mirror13 s
  rw [← h] at this
  exact fun c hc => this c hc

theorem step_ok13 (hT : Tabs13 dag) {i s ps ps' N : Nat} (hi : i ≤ dag.numNodes) (h : check13Step dag i s ps = some ps')
    (hA : ∀ N', N' < N → ∀ i, i < dag.numNodes → WinN g13 N' (tab13 dag i)) (hself : ∀ N', N' < N → WinN g13 N' (dec175 s)) :
    WinN g13 N (dec175 s) := by
  have hQ : ∀ u, Q13 dag u → (∀ N', N' < N → WinN g13 N' u) ∨ BadB g13 u := by
    intro u hu
    rcases hu with hu | ⟨i', hi', hu | hu⟩
    · exact Or.inr hu
    · exact Or.inl fun N' hN' => (hA N' hN' i' hi').cov hu.cov
    · exact Or.inl fun N' hN' => ((hA N' hN' i' hi').cov hu.cov).of_mir
  rw [step_eq13] at h
  have eD : dec175 s = dec13 (stateB s) (stateHF s) := rfl
  rw [eD] at hself ⊢
  have hsy : s = mirrorState175 s → SymS (dec13 (stateB s) (stateHF s)) := sym_ok13
  generalize stateB s = B at h hself hsy ⊢
  generalize stateHF s = x at h hself hsy ⊢
  unfold step13F at h
  dsimp only at h
  split at h; · cases h
  rename_i hv
  have hv := valid_ok13 (B := B) (x := x) (by simpa using hv)
  split at h; · cases h
  split at h; · cases h
  rename_i hp
  have hpoi : ∀ c, c < 7 → PoiOK g13 (dec13 B x) c (pyF ps c) (pyF ps c) := by
    intro c h7
    cases hh : hasPy ps
    · have e : pyF ps c = 0 := by unfold pyF; rw [hh, ite_eq_right (by decide)]
      rw [e]; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
    · rw [hh, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hp
      exact poi13 hv.bd h7 (and7_iff.mp hp c h7)
  generalize pyF ps = pa at h hpoi
  split at h
  · split at h
    · rename_i hpl
      obtain ⟨mm, y, both, bo, E, n, hD⟩ := planF_ok13 hv hpl
      exact plan_sound g13_ok hpoi hD N
    · cases h
  · split at h; · cases h
    rename_i hs
    obtain ⟨b1, b2, b3⟩ := safeOK_of13 hv (by simpa using hs)
    have hBase : BaseOK g13 (dec13 B x) pa pa := ⟨hpoi, b1, b2⟩
    split at h
    · exact dbl_sound g13_ok hBase b3 (dbl_ok13 hv h) N
    · split at h
      · split at h; · cases h
        rename_i hsym
        have hsym : Nat.beq (Nat.land (Nat.shiftRight ps 2) 1) 1 = true → s = mirrorState175 s := by
          intro h1
          rw [h1, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, beq_t] at hsym; exact hsym
        have ha := acts_ok13 h
        refine nodeG_sound g13_ok hQ hself hBase fun c h7 => ?_
        obtain ⟨p, ok, p', h1⟩ := ha c h7
        rcases act_ok13 hv hT hi hQ h7 (b3 c h7) h1 with ⟨h2, h3⟩ | h2
        · obtain ⟨p, ok, p', h1⟩ := ha (6 - c) (by omega)
          rcases act_ok13 hv hT hi hQ (by omega) (b3 (6 - c) (by omega)) h1 with ⟨_, h4⟩ | h4
          · omega
          · exact Or.inr ⟨hsy (hsym h2), h4⟩
        · exact Or.inl h2
      · cases h

/-! ## 整张表 -/

theorem stream_cov13 : ∀ (rem i s p : Nat), checkLeafStream13 dag i rem s p = true → ∀ j, j < rem → i + j < dag.numNodes →
    ∃ ps ps', check13Step dag (i + j) (Nat.land (Nat.shiftRight s (175 * j)) mask175) ps = some ps'
  | 0, _, _, _, _, j, hj, _ => absurd hj (by omega)
  | rem + 1, i, s, p, h, j, hj, hn => by
      unfold checkLeafStream13 at h
      simp only [forceN_eq] at h
      split at h
      · rename_i h1; rw [ble_t] at h1; omega
      · split at h
        · cases h
        · rename_i pn e
          cases j with
          | zero => exact ⟨_, _, e⟩
          | succ j =>
              obtain ⟨ps, ps', h2⟩ := stream_cov13 rem _ _ _ h j (by omega) (by change i + 1 + j < _; omega)
              refine ⟨ps, ps', ?_⟩
              have e1 : i + (j + 1) = Nat.add i 1 + j := by change _ = i + 1 + j; omega
              have e2 : Nat.shiftRight s (175 * (j + 1)) = Nat.shiftRight (Nat.shiftRight s 175) (175 * j) := by
                change s >>> (175 * (j + 1)) = s >>> 175 >>> (175 * j)
                rw [← Nat.shiftRight_add]; congr 1; omega
              rw [e1, e2]; exact h2

theorem go_bit13 {L slot : Nat} {b b' : Nat} : ∀ t : PTree, PTree.get175.go L slot 0 b t = PTree.get175.go L slot 0 b' t
  | .empty => rfl
  | .leaf _ => rfl
  | .node _ _ => rfl

theorem subtree_cov13 (L slot : Nat) (hs : slot < 2 ^ dag.chunkLog) : ∀ (d pref : Nat) (s p : PTree), checkSubtree13 dag d pref s p = true →
    (pref * 2 ^ d + L % 2 ^ d) * 2 ^ dag.chunkLog + slot < dag.numNodes →
    PTree.get175.go L slot d (Nat.shiftLeft 1 (d - 1)) s = 0 ∨
    ∃ ps ps', check13Step dag ((pref * 2 ^ d + L % 2 ^ d) * 2 ^ dag.chunkLog + slot) (PTree.get175.go L slot d (Nat.shiftLeft 1 (d - 1)) s) ps = some ps'
  | d, pref, .empty, _, _, _ => by left; cases d <;> rfl
  | 0, pref, .leaf sc, .leaf pc, h, hn => by
      right
      change checkLeafStream13 dag (Nat.shiftLeft pref dag.chunkLog) (Nat.shiftLeft 1 dag.chunkLog) sc pc = true at h
      have e : pref * 2 ^ 0 + L % 2 ^ 0 = pref := by rw [Nat.pow_zero, Nat.mod_one]; omega
      rw [e] at hn ⊢
      have e1 : Nat.shiftLeft pref dag.chunkLog = pref * 2 ^ dag.chunkLog := Nat.shiftLeft_eq _ _
      have e2 : Nat.shiftLeft 1 dag.chunkLog = 2 ^ dag.chunkLog := by
        change 1 <<< _ = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [e1, e2] at h
      exact stream_cov13 _ _ _ _ h slot hs hn
  | 0, _, .leaf _, .empty, h, _ => by simp [checkSubtree13] at h
  | 0, _, .leaf _, .node _ _, h, _ => by simp [checkSubtree13] at h
  | 0, _, .node _ _, .empty, h, _ => by simp [checkSubtree13] at h
  | 0, _, .node _ _, .leaf _, h, _ => by simp [checkSubtree13] at h
  | 0, _, .node _ _, .node _ _, h, _ => by simp [checkSubtree13] at h
  | d + 1, _, .leaf _, .empty, h, _ => by simp [checkSubtree13] at h
  | d + 1, _, .leaf _, .leaf _, h, _ => by simp [checkSubtree13] at h
  | d + 1, _, .leaf _, .node _ _, h, _ => by simp [checkSubtree13] at h
  | d + 1, _, .node _ _, .empty, h, _ => by simp [checkSubtree13] at h
  | d + 1, _, .node _ _, .leaf _, h, _ => by simp [checkSubtree13] at h
  | d + 1, pref, .node l r, .node pl pr, h, hn => by
      unfold checkSubtree13 at h
      rw [Bool.and_eq_true] at h
      have hms := mod_split L d
      have hbt : ∀ t, PTree.get175.go L slot d (Nat.shiftRight (Nat.shiftLeft 1 (d + 1 - 1)) 1) t =
          PTree.get175.go L slot d (Nat.shiftLeft 1 (d - 1)) t := by
        intro t
        cases d with
        | zero => exact go_bit13 t
        | succ d => rw [Nat.add_sub_cancel, shr_bit, Nat.add_sub_cancel]
      unfold PTree.get175.go
      rw [Nat.add_sub_cancel] at hbt ⊢
      by_cases hb : L / 2 ^ d % 2 = 0
      · rw [ite_eq_left ((bit_step L d).mpr hb), hbt]
        have e : pref * 2 ^ (d + 1) + L % 2 ^ (d + 1) = Nat.mul 2 pref * 2 ^ d + L % 2 ^ d := by
          rw [hms, hb, Nat.pow_succ]
          change _ = 2 * pref * 2 ^ d + _
          rw [Nat.mul_zero, Nat.zero_add, Nat.mul_comm 2 pref, Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2]
        rw [e] at hn ⊢
        exact subtree_cov13 L slot hs d _ l pl h.1 hn
      · have hb1 : L / 2 ^ d % 2 = 1 := by omega
        rw [ite_eq_right (fun h => hb ((bit_step L d).mp h)), hbt]
        have e : pref * 2 ^ (d + 1) + L % 2 ^ (d + 1) = Nat.add (Nat.mul 2 pref) 1 * 2 ^ d + L % 2 ^ d := by
          rw [hms, hb1, Nat.pow_succ]
          change _ = (2 * pref + 1) * 2 ^ d + _
          rw [Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 pref, Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2, Nat.add_assoc]
        rw [e] at hn ⊢
        exact subtree_cov13 L slot hs d _ r pr h.2 hn

theorem all_cov13 {pt : PTree} (h : checkSubtree13 dag dag.stateDepth 0 dag.stateTree pt = true) {i : Nat} (hi : i < dag.numNodes) :
    PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree i = 0 ∨
    ∃ j ps ps', j < dag.numNodes ∧ check13Step dag j (PTree.get175 dag.chunkLog dag.stateDepth dag.stateTree i) ps = some ps' := by
  unfold PTree.get175
  dsimp only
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
  rcases subtree_cov13 (i / 2 ^ dag.chunkLog) (i % 2 ^ dag.chunkLog) hs _ _ _ _ h hle with h | ⟨ps, ps', h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, ps, ps', hle, h⟩

theorem dec_zero13 (c : Nat) : (dec175 0).h c = 0 ∧ (dec175 0).f c = 0 ∧ (dec175 0).m c = 0 := by
  have e : stateHF 0 = 0 := by decide
  have h0 : ∀ n, Nat.shiftRight 0 n = 0 := Nat.zero_shiftRight
  have h1 : ∀ n, Nat.land 0 n = 0 := Nat.zero_and
  unfold dec175 dec13
  rw [e]
  refine ⟨?_, ?_, rfl⟩
  · show colH 0 c = 0
    unfold colH; rw [h0, h1]
  · show colF 0 c = 0
    unfold colF; rw [h0, h1]

/-- 状态 0 只对应黑先走的局面。 -/
theorem zero_win13 (N : Nat) : WinN g13 N (dec175 0) := by
  intro k H b hH hM ht hnw hN
  exfalso
  have key : ∀ c : Fin 7, (b c).length % 2 = 0 := by
    intro c
    obtain ⟨e, fr, G0, M⟩ := hM c.val c.isLt
    obtain ⟨h1, h2, h3⟩ := dec_zero13 c.val
    rw [h1, h2, h3, colN_fin] at M
    have hG : G0 = 0 := by
      have : g13.R = 18 := rfl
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

theorem all_sound13 (hT : Tabs13 dag) {pt : PTree} (h : check13All dag pt = true) : ∀ N i, i < dag.numNodes → WinN g13 N (tab13 dag i) := by
  unfold check13All at h
  rw [Bool.and_eq_true] at h
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro i hi
    unfold tab13
    rcases all_cov13 h.2 hi with h0 | ⟨j, ps, ps', hj, h1⟩
    · rw [h0]; exact zero_win13 N
    · exact step_ok13 hT (Nat.le_of_lt hj) h1 ih (fun N' hN' => ih N' hN' i hi)

/-! ## 只查一列的根 -/

def rootShape13 (root : Nat) : Bool := valid13 (stateB root) (stateHF root)

theorem onlyRoot_sound13 (hT : Tabs13 dag) {pt : PTree} (hall : check13All dag pt = true) {root wm ps : Nat} (hv : rootShape13 root = true)
    (h : checkOnlyRoot13 dag root wm ps = true) :
    ∃ h7 : wm < 7, ∀ H b, H % 2 = 0 → 14 ≤ H → Matches g13 0 H (dec175 root) b → toMove b = .white →
      ¬ HasFour H (play b ⟨wm, h7⟩ .white) .white → Won H (play b ⟨wm, h7⟩ .white) := by
  have hTb := all_sound13 hT hall
  have hv := valid_ok13 hv
  unfold checkOnlyRoot13 at h
  dsimp only at h
  unfold dec175
  generalize stateB root = B at h hv ⊢
  generalize stateHF root = x at h hv ⊢
  split at h; · cases h
  rename_i h7
  have h7 : wm < 7 := by rw [ble_t] at h7; omega
  split at h; · cases h
  rename_i ha
  split at h
  case h_2 => cases h
  rename_i pn hr
  refine ⟨h7, fun H b H2 H14 hM ht hnw1 => ?_⟩
  have hna : ¬ Ans g13 (colH x wm) (colF x wm) := fun h => ha ((ans_ok13 hv h7).mpr h)
  have hO := open_act13 (N := empties H b) hv hT (Nat.le_refl _) (fun u hu => by
    rcases hu with hu | ⟨i', hi', hu | hu⟩
    · exact Or.inr hu
    · exact Or.inl fun N' _ => (hTb N' i' hi').cov hu.cov
    · exact Or.inl fun N' _ => ((hTb N' i' hi').cov hu.cov).of_mir) h7 hna hr
  obtain ⟨e, fr, G0, M⟩ := hM wm h7
  have S := sim13 M
  have f0 : colF x wm = 0 := Classical.byContradiction fun h => hna (Or.inl h)
  have hh : colH x wm < 12 := Nat.lt_of_not_le fun h => hna (Or.inr (Or.inl h))
  have hlen : (colN b wm).length = colH x wm := S.open_len f0 hh
  have hl : Legal H b ⟨wm, h7⟩ := by
    have := colN_fin b ⟨wm, h7⟩
    unfold Legal; rw [← this]; show (colN b wm).length < H; omega
  by_cases hnbk : HasFour H b .black
  · exact won_of_hasFour_black (hasFour_play_mono hnbk) hnw1
  · exact hO 0 H b h7 (g13_hok H2 H14) hM ht hl hnw1 hnbk (Nat.le_refl _)

end C4W7.Block
