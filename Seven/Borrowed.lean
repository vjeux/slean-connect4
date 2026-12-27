import Connect4.Stack
import C4W7.Game

/-!
# From wugang6812's board to ours

`C4W7` is taken from [wugang6812's proof](https://github.com/wugang6812/seven-column-connect-four) for seven columns. It has its own board, players
and lines of four. This file proves that they mean the same as ours: if Black has a forced win there (`C4W7.Won`), the first player has one here
(`forces_of_winFor`).
-/

namespace Connect4.Seven

/-- The first player is Black there. -/
def player : C4W7.Player → Player
  | .black => .first
  | .white => .second

theorem player_inj {p q : C4W7.Player} (h : player p = player q) : p = q := by
  cases p <;> cases q <;> first | rfl | cases h

theorem player_opponent (p : C4W7.Player) : player p.opponent = (player p).other := by cases p <;> rfl

/-- The same board, with our columns. -/
def board (b : C4W7.Board) : Board := fun c => if hc : c < 7 then (b ⟨c, hc⟩).map player else []

theorem board_lt (b : C4W7.Board) {c : Nat} (hc : c < 7) : board b c = (b ⟨c, hc⟩).map player := by simp [board, hc]

theorem board_ge (b : C4W7.Board) {c : Nat} (hc : 7 ≤ c) : board b c = [] := by
  simp [board, Nat.not_lt.2 hc]

/-- The same move. -/
theorem board_play (b : C4W7.Board) (c : Fin 7) (p : C4W7.Player) : board (C4W7.play b c p) = (board b).drop (player p) c.val := by
  funext x
  by_cases hx : x < 7
  · by_cases e : x = c.val
    · subst e
      rw [board_lt _ hx, Board.drop_same, board_lt _ hx]
      simp [C4W7.play]
    · have hne : (⟨x, hx⟩ : Fin 7) ≠ c := fun h => e (congrArg Fin.val h)
      rw [board_lt _ hx, Board.drop_ne _ _ e, board_lt _ hx, C4W7.play_ne _ _ _ _ hne]
  · have hc := c.isLt
    rw [board_ge _ (by omega), Board.drop_ne _ _ (by omega), board_ge _ (by omega)]

theorem legal_iff {H : Nat} {b : C4W7.Board} {c : Fin 7} : (board b).Legal 7 H c.val ↔ C4W7.Legal H b c := by
  unfold Board.Legal C4W7.Legal
  rw [board_lt _ c.isLt, List.length_map]
  exact ⟨fun h => h.2, fun h => ⟨c.isLt, h⟩⟩

theorem fits_board {H : Nat} {b : C4W7.Board} (hv : C4W7.Valid H b) : Fits 7 H (board b) where
  outside c hc := board_ge b hc
  height c := by
    by_cases hc : c < 7
    · rw [board_lt _ hc, List.length_map]; exact hv _
    · rw [board_ge _ (by omega)]; exact Nat.zero_le _

/-! ## Lines of four -/

theorem stone_eq : ∀ (l : List C4W7.Player) (r : Nat), C4W7.stone l r = l[r]?
  | [], _ => by simp [C4W7.stone]
  | _ :: _, 0 => by simp [C4W7.stone]
  | _ :: xs, r + 1 => by simp [C4W7.stone, stone_eq xs r]

theorem has_iff {b : C4W7.Board} {p : C4W7.Player} {c r : Nat} :
    (board b).Has (player p) c r ↔ ∃ hc : c < 7, C4W7.stone (b ⟨c, hc⟩) r = some p := by
  unfold Board.Has
  by_cases hc : c < 7
  · rw [board_lt _ hc, List.getElem?_map]
    constructor
    · intro h
      refine ⟨hc, ?_⟩
      rw [stone_eq]
      cases e : (b ⟨c, hc⟩)[r]? with
      | none => rw [e] at h; cases h
      | some q =>
        rw [e] at h
        exact congrArg some (player_inj (Option.some.inj h))
    · rintro ⟨_, h⟩
      rw [stone_eq] at h
      rw [h]
      rfl
  · rw [board_ge _ (by omega)]
    constructor
    · intro h; simp at h
    · rintro ⟨h, _⟩; exact absurd h hc

theorem cell_iff {H : Nat} {b : C4W7.Board} {p : C4W7.Player} {x y : Int} : C4W7.cellAtInt H b x y = some p ↔
    0 ≤ x ∧ 0 ≤ y ∧ y < H ∧ (board b).Has (player p) x.toNat y.toNat := by
  constructor
  · intro h
    obtain ⟨c, rfl, h1, h2, h3⟩ := C4W7.cellAtInt_some h
    refine ⟨by omega, h1, h2, has_iff.2 ⟨by have := c.isLt; omega, ?_⟩⟩
    have e : (⟨(c.val : Int).toNat, by have := c.isLt; omega⟩ : Fin 7) = c := Fin.ext (by simp)
    rw [e]
    exact h3
  · rintro ⟨hx, hy, hyH, h⟩
    obtain ⟨hc, h⟩ := has_iff.1 h
    have key := C4W7.cellAtInt_of_fin b ⟨x.toNat, hc⟩ y.toNat (H := H) (by omega)
    have e1 : (((⟨x.toNat, hc⟩ : Fin 7).val : Nat) : Int) = x := by
      show ((x.toNat : Nat) : Int) = x
      omega
    have e2 : ((y.toNat : Nat) : Int) = y := by omega
    rw [e1, e2] at key
    rw [key]
    exact h

theorem four_of_hasFour {H : Nat} {b : C4W7.Board} {p : C4W7.Player} (h : C4W7.HasFour H b p) : (board b).Four 7 H (player p) := by
  have cell : ∀ {x y dx dy : Int}, C4W7.HasFourDir H b p x y dx dy → ∀ i : Nat, i < 4 →
      0 ≤ x + i * dx ∧ 0 ≤ y + i * dy ∧ y + i * dy < H ∧ (board b).Has (player p) (x + i * dx).toNat (y + i * dy).toNat :=
    fun h i hi => cell_iff.1 (h ⟨i, hi⟩)
  have col : ∀ {c r : Nat}, (board b).Has (player p) c r → c < 7 := fun h => (has_iff.1 h).1
  rcases h with ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩
  · have h0 := cell h 0 (by omega)
    refine ⟨x.toNat, by have := col h0.2.2.2; omega, y.toNat, by omega, .inr (.inl fun i hi => ?_)⟩
    have hi := (cell h i hi).2.2.2
    rwa [show (x + i * 0).toNat = x.toNat by omega, show (y + i * 1).toNat = y.toNat + i by omega] at hi
  · have h0 := cell h 0 (by omega)
    refine ⟨x.toNat, by have := col h0.2.2.2; omega, y.toNat, by omega, .inl fun i hi => ?_⟩
    have hi := (cell h i hi).2.2.2
    rwa [show (x + i * 1).toNat = x.toNat + i by omega, show (y + i * 0).toNat = y.toNat by omega] at hi
  · have h0 := cell h 0 (by omega)
    refine ⟨x.toNat, by have := col h0.2.2.2; omega, y.toNat, by omega, .inr (.inr (.inl fun i hi => ?_))⟩
    have hi := (cell h i hi).2.2.2
    rwa [show (x + i * 1).toNat = x.toNat + i by omega, show (y + i * 1).toNat = y.toNat + i by omega] at hi
  · have h0 := cell h 0 (by omega)
    have h3 := cell h 3 (by omega)
    refine ⟨x.toNat, by have := col h0.2.2.2; omega, (y - 3).toNat, by omega, .inr (.inr (.inr fun i hi => ?_))⟩
    have hi' := (cell h i hi).2.2.2
    rwa [show (x + i * 1).toNat = x.toNat + i by omega, show (y + i * (-1)).toNat = (y - 3).toNat + 3 - i by omega] at hi'

theorem hasFour_of_four {H : Nat} {b : C4W7.Board} (hv : C4W7.Valid H b) {p : C4W7.Player} (h : (board b).Four 7 H (player p)) : C4W7.HasFour H b p := by
  have cell : ∀ {c r : Nat}, (board b).Has (player p) c r → C4W7.cellAtInt H b c r = some p := fun {c r} h =>
    cell_iff.2 ⟨by omega, by omega, by have := ((fits_board hv).has h).2; omega, by simpa using h⟩
  obtain ⟨c, _, r, _, h | h | h | h⟩ := h
  · refine .inr (.inl ⟨c, r, fun i => ?_⟩)
    have := cell (h i.val i.isLt)
    rwa [show (c : Int) + ((i.val : Nat) : Int) * 1 = ((c + i.val : Nat) : Int) by omega,
      show (r : Int) + ((i.val : Nat) : Int) * 0 = ((r : Nat) : Int) by omega]
  · refine .inl ⟨c, r, fun i => ?_⟩
    have := cell (h i.val i.isLt)
    rwa [show (c : Int) + ((i.val : Nat) : Int) * 0 = ((c : Nat) : Int) by omega,
      show (r : Int) + ((i.val : Nat) : Int) * 1 = ((r + i.val : Nat) : Int) by omega]
  · refine .inr (.inr (.inl ⟨c, r, fun i => ?_⟩))
    have := cell (h i.val i.isLt)
    rwa [show (c : Int) + ((i.val : Nat) : Int) * 1 = ((c + i.val : Nat) : Int) by omega,
      show (r : Int) + ((i.val : Nat) : Int) * 1 = ((r + i.val : Nat) : Int) by omega]
  · refine .inr (.inr (.inr ⟨c, (r + 3 : Nat), fun i => ?_⟩))
    have hi := i.isLt
    have := cell (h i.val i.isLt)
    rwa [show (c : Int) + ((i.val : Nat) : Int) * 1 = ((c + i.val : Nat) : Int) by omega,
      show ((r + 3 : Nat) : Int) + ((i.val : Nat) : Int) * (-1) = ((r + 3 - i.val : Nat) : Int) by omega]

/-! ## Forcing a win -/

theorem full_of_empties {h : Nat} {b : Board} {w : Nat} (h0 : empties h b w = 0) : ∀ c, c < w → h ≤ (b c).length := by
  induction w with
  | zero => intro c hc; omega
  | succ w ih =>
    intro c hc
    have h0 : empties h b w + (h - (b w).length) = 0 := h0
    by_cases e : c = w
    · subst e; omega
    · exact ih (by omega) c (by omega)

/-- **A forced win there is one here.** -/
theorem forces_of_winFor {H : Nat} : ∀ {k : Nat} {b : C4W7.Board}, C4W7.Valid H b → C4W7.WinFor H .black k b → ¬(board b).Four 7 H .first →
    Forces 7 H .first (empties H (board b) 7) (player (C4W7.toMove b)) (board b)
  | 0, _, _, hw, h4 => absurd (four_of_hasFour hw.1) h4
  | k + 1, b, hv, hw, h4 => by
    obtain ⟨_, hw | ⟨hfull, hw⟩⟩ := hw
    · exact absurd (four_of_hasFour hw) h4
    · obtain ⟨n, hn⟩ : ∃ n, empties H (board b) 7 = n + 1 := by
        refine ⟨empties H (board b) 7 - 1, ?_⟩
        have : empties H (board b) 7 ≠ 0 := fun h0 => hfull fun c => by
          have h1 := full_of_empties h0 c.val c.isLt
          have h2 := hv c
          rw [board_lt _ c.isLt, List.length_map] at h1
          exact Nat.le_antisymm h2 h1
        omega
      rw [hn, Forces]
      cases ht : C4W7.toMove b with
      | black =>
        rw [ht, ite_eq_left rfl] at hw
        obtain ⟨c, hc, hw⟩ := hw
        rw [ite_eq_left (show player .black = Player.first from rfl)]
        refine ⟨c.val, legal_iff.2 hc, ?_⟩
        by_cases h5 : ((board b).drop (player .black) c.val).Four 7 H (player .black)
        · exact .inl h5
        · refine .inr ?_
          have := forces_of_winFor (C4W7.valid_play hv hc) hw (by rw [board_play]; exact h5)
          rw [board_play, C4W7.toMove_play, ht, player_opponent] at this
          have e := empties_drop (p := player .black) (legal_iff.2 hc)
          rwa [show empties H ((board b).drop (player .black) c.val) 7 = n by omega] at this
      | white =>
        rw [ht, ite_eq_right (by simp)] at hw
        rw [ite_eq_right (show player .white ≠ Player.first by simp [player])]
        intro c hc
        have hc' : C4W7.Legal H b ⟨c, hc.1⟩ := legal_iff.1 hc
        have hw := hw _ hc'
        have hv' := C4W7.valid_play (p := .white) hv hc'
        have h6 : ¬C4W7.HasFour H (C4W7.play b ⟨c, hc.1⟩ .white) .white := by
          cases k with
          | zero => exact hw.2
          | succ k => exact hw.1
        have e1 : board (C4W7.play b ⟨c, hc.1⟩ .white) = (board b).drop (player .white) c := board_play b ⟨c, hc.1⟩ .white
        refine ⟨fun h7 => h6 (hasFour_of_four hv' (by rw [e1]; exact h7)), ?_⟩
        have := forces_of_winFor hv' hw (by rw [e1]; exact not_four_other (p := .second) h4)
        rw [e1, C4W7.toMove_play, ht, player_opponent] at this
        have e := empties_drop (p := player .white) hc
        rwa [show empties H ((board b).drop (player .white) c) 7 = n by omega] at this

/-! ## The stack in the middle -/

theorem towerCol_stack (n : Nat) : (C4W7.towerCol n).map player = stack .first 3 n 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [C4W7.towerCol, List.map_append, ih, stack, Board.drop_same]
    refine congrArg _ ?_
    unfold C4W7.turnPlayer
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn, ite_eq_left hn]; rfl
    · rw [ite_eq_right hn, ite_eq_right hn]; rfl

theorem board_tower (n : Nat) : board (C4W7.towerPos n) = stack .first 3 n := by
  funext c
  by_cases hc : c < 7
  · rw [board_lt _ hc]
    by_cases e : c = 3
    · subst e
      exact towerCol_stack n
    · have hne : (⟨c, hc⟩ : Fin 7) ≠ 3 := fun h => e (congrArg Fin.val h)
      rw [stack_ne e, C4W7.towerPos, ite_eq_right hne]
      rfl
  · rw [board_ge _ (by omega), stack_ne (by omega)]

theorem valid_tower {H n : Nat} (hn : n ≤ H) : C4W7.Valid H (C4W7.towerPos n) := by
  intro c
  unfold C4W7.towerPos
  split
  · rw [C4W7.towerCol_length]; exact hn
  · exact Nat.zero_le _

/-- One move of the first player, if it gives no line at once. -/
theorem first_moves {h : Nat} {b : Board} (hf : Forces 7 h .first (empties h b 7) .first b)
    (hno : ∀ d, b.Legal 7 h d → ¬(b.drop .first d).Four 7 h .first) : ∃ d, b.Legal 7 h d ∧ Holds 7 h true .first (b.drop .first d) := by
  cases hn : empties h b 7 with
  | zero => rw [hn] at hf; exact hf.elim
  | succ n =>
    rw [hn, Forces, ite_eq_left rfl] at hf
    obtain ⟨d, hd, hf⟩ := hf
    refine ⟨d, hd, ?_⟩
    have e := empties_drop (p := .first) hd
    rw [Holds, ite_eq_left rfl, show empties h (b.drop .first d) 7 = n by omega]
    exact hf.resolve_left (hno d hd)

/-- The second player leaves a stack of `n` discs for column `x`. -/
theorem leaves_of_won {h n x : Nat} (hn : n % 2 = 1) (hlt : n < h) (hx : x < 3) (hw : C4W7.Won h (C4W7.play (C4W7.towerPos n) ⟨x, by omega⟩ .white)) :
    ∃ d, ((stack .first 3 n).drop .second x).Legal 7 h d ∧ Holds 7 h true .first (((stack .first 3 n).drop .second x).drop .first d) := by
  obtain ⟨k, hw⟩ := hw
  have hleg : C4W7.Legal h (C4W7.towerPos n) ⟨x, by omega⟩ := by
    have hne : (⟨x, by omega⟩ : Fin 7) ≠ 3 := fun h => by have := congrArg Fin.val h; simp at this; omega
    unfold C4W7.Legal
    rw [C4W7.towerPos, ite_eq_right hne]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hv := C4W7.valid_play (p := .white) (valid_tower (Nat.le_of_lt hlt)) hleg
  have e1 : board (C4W7.play (C4W7.towerPos n) ⟨x, by omega⟩ .white) = (stack .first 3 n).drop .second x := by
    rw [board_play, board_tower]; rfl
  have ht : C4W7.toMove (C4W7.play (C4W7.towerPos n) ⟨x, by omega⟩ .white) = .black := by
    rw [C4W7.toMove_play, C4W7.toMove_towerPos, C4W7.turnPlayer, ite_eq_right (by omega)]; rfl
  have hfit := fits_board hv
  rw [e1] at hfit
  have h4 : ¬((stack .first 3 n).drop .second x).Four 7 h .first :=
    not_four_other (p := .second) (not_four_stack (by omega) (Nat.le_of_lt hlt))
  have hf := forces_of_winFor hv hw (by rw [e1]; exact h4)
  rw [e1, ht] at hf
  exact first_moves hf fun d hd => not_four_leave (p := .first) hn (by omega) (hfit.drop hd) _

/-- The column in the middle is full. -/
theorem full_of_won {h : Nat} (he : h % 2 = 0) (hw : C4W7.Won h (C4W7.towerPos h)) :
    ∃ d, (stack .first 3 h).Legal 7 h d ∧ Holds 7 h true .first ((stack .first 3 h).drop .first d) := by
  obtain ⟨k, hw⟩ := hw
  have hv := valid_tower (Nat.le_refl h)
  have hf := forces_of_winFor hv hw (by rw [board_tower]; exact not_four_stack (by omega) (Nat.le_refl h))
  rw [board_tower, C4W7.toMove_towerPos, C4W7.turnPlayer, ite_eq_left he] at hf
  refine first_moves hf fun d hd => not_four_full (p := .first) (fun e => ?_) ((fits_stack (by omega) (Nat.le_refl h)).drop hd) _
  have := hd.2
  rw [e, stack_length] at this
  omega

end Connect4.Seven
