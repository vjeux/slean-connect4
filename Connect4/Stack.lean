import Connect4.TallWins

/-!
# A stack in the middle

The first player starts in the middle column and stays there as long as the second player does. So the second player has to leave it
some time, after an odd number of discs, or the column gets full. This file says what's left to prove then (`firstWins_of_stacks`), and how a table
of `Connect4/TallWins.lean` proves it for all heights at once: for a low stack with `n` discs (`holds_low`), for every stack that ends above
row `k` (`holds_high`), and for a full column (`holds_full`).
-/

namespace Connect4

/-- A stack of `n` discs in column `c`: the players take turns, and `p` has the lowest one. -/
def stack (p : Player) (c : Nat) : Nat → Board
  | 0 => .empty
  | n + 1 => (stack p c n).drop (if n % 2 = 0 then p else p.other) c

section stack

variable {w h c n : Nat} {p : Player}

theorem stack_length (n : Nat) : (stack p c n c).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stack, Board.drop_same, List.length_append, ih]; rfl

theorem stack_ne {x : Nat} (hx : x ≠ c) (n : Nat) : stack p c n x = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stack, Board.drop_ne _ _ hx, ih]

theorem has_stack {q : Player} {x r : Nat} :
    (stack p c n).Has q x r ↔ x = c ∧ r < n ∧ q = if r % 2 = 0 then p else p.other := by
  induction n with
  | zero => simp [stack, Board.Has, Board.empty]
  | succ n ih =>
    rw [stack, has_drop, ih, stack_length]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega, h3⟩
      · subst h3; exact ⟨h2, by omega, h1⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases e : r = n
      · subst e; exact .inr ⟨h3, h1, rfl⟩
      · exact .inl ⟨h1, by omega, h3⟩

theorem fits_stack (hc : c < w) (hn : n ≤ h) : Fits w h (stack p c n) := by
  constructor
  · intro x hx
    exact stack_ne (by omega) n
  · intro x
    by_cases e : x = c
    · subst e; rw [stack_length]; exact hn
    · rw [stack_ne e]; exact Nat.zero_le _

/-- Nobody has a line there. -/
theorem not_four_stack (hc : c < w) (hn : n ≤ h) {q : Player} : ¬(stack p c n).Four w h q := by
  rw [four_iff_line (fits_stack hc hn)]
  rintro (⟨x, r, h4⟩ | ⟨s, x, r, h4⟩)
  · have h0 := (has_stack.1 (h4 0 (by omega))).2.2
    have h1 := (has_stack.1 (h4 1 (by omega))).2.2
    have hne := p.other_ne
    rcases Nat.mod_two_eq_zero_or_one r with e | e
    · rw [ite_eq_left (by omega)] at h0
      rw [ite_eq_right (by omega)] at h1
      exact hne (h1.symm.trans h0)
    · rw [ite_eq_right (by omega)] at h0
      rw [ite_eq_left (by omega)] at h1
      exact hne (h0.symm.trans h1)
  · have h0 := (has_stack.1 (h4 0 (by omega))).1
    have h1 := (has_stack.1 (h4 1 (by omega))).1
    omega

end stack

/-- **What's left to prove:** the first player wins if they do with an odd number of discs in the middle, whatever the second player answers in
another column, and with a full middle column. -/
theorem firstWins_of_stacks {w h c : Nat} (hc : c < w) (hh : h % 2 = 0)
    (hleave : ∀ n, n % 2 = 1 → n < h → ∀ x, x < w → x ≠ c →
      ∃ d, ((stack .first c n).drop .second x).Legal w h d ∧ Holds w h true .first (((stack .first c n).drop .second x).drop .first d))
    (hfull : ∃ d, (stack .first c h).Legal w h d ∧ Holds w h true .first ((stack .first c h).drop .first d)) (h2 : 2 ≤ h) :
    FirstWins w h := by
  -- the second player is to move, with an odd number of discs in the middle
  have key : ∀ m n, h - n = m → n % 2 = 1 → n < h → Holds w h true .first (stack .first c n) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro n hm hn hlt
      have hf := fits_stack (p := .first) hc (Nat.le_of_lt hlt)
      refine Holds.step (fun _ => ⟨c, hc, by rw [stack_length]; exact hlt⟩) fun x hx => ?_
      by_cases e : x = c
      · subst e
        have e1 : (stack .first x n).drop Player.first.other x = stack .first x (n + 1) := by
          rw [stack, ite_eq_right (by omega)]
        rw [e1]
        refine ⟨not_four_stack hc hlt, .inr ?_⟩
        by_cases e2 : n + 1 = h
        · rw [e2]
          obtain ⟨d, h3, h4⟩ := hfull
          exact ⟨d, h3, .inr h4⟩
        · have e3 : (stack .first x (n + 1)).drop .first x = stack .first x (n + 2) := by
            show _ = (stack .first x (n + 1)).drop (if (n + 1) % 2 = 0 then .first else Player.first.other) x
            rw [ite_eq_left (show (n + 1) % 2 = 0 by omega)]
          refine ⟨x, ⟨hc, by rw [stack_length]; omega⟩, .inr ?_⟩
          rw [e3]
          exact ih _ (by omega) (n + 2) rfl (by omega) (by omega)
      · obtain ⟨d, h3, h4⟩ := hleave n hn hlt x hx.1 e
        refine ⟨?_, .inr ⟨d, h3, .inr h4⟩⟩
        -- one disc in another column gives no line
        rw [four_iff_line (hf.drop hx)]
        have hdisc : ∀ {y r}, ((stack .first c n).drop Player.first.other x).Has Player.first.other y r → (y = c ∧ r % 2 = 1) ∨ (y = x ∧ r = 0) := by
          intro y r hr
          rcases has_drop.1 hr with hr | ⟨_, h1, h2⟩
          · obtain ⟨h1, _, h2⟩ := has_stack.1 hr
            refine .inl ⟨h1, ?_⟩
            apply Classical.byContradiction
            intro h3
            rw [ite_eq_left (by omega)] at h2
            exact Player.first.other_ne h2
          · rw [stack_ne e] at h2
            exact .inr ⟨h1, h2⟩
        rintro (⟨y, r, h5⟩ | ⟨s, y, r, h5⟩)
        · have k0 := hdisc (h5 0 (by omega))
          have k1 := hdisc (h5 1 (by omega))
          have k2 := hdisc (h5 2 (by omega))
          omega
        · have k0 := hdisc (h5 0 (by omega))
          have k1 := hdisc (h5 1 (by omega))
          have k2 := hdisc (h5 2 (by omega))
          omega
  rw [firstWins_iff]
  have hleg : Board.empty.Legal w h c := ⟨hc, by simp only [Board.empty, List.length_nil]; omega⟩
  have h1 := key (h - 1) 1 rfl rfl (by omega)
  have e1 : stack .first c 1 = Board.empty.drop .first c := rfl
  rw [e1] at h1
  have := empties_drop (p := .first) hleg
  rw [← empties_empty h w, ← this, Forces, ite_eq_left rfl]
  refine ⟨c, hleg, .inr ?_⟩
  have h2 := h1
  rw [Holds, ite_eq_left rfl] at h2
  exact h2

/-! ## The numbers for a stack -/

/-- One more move, in column `x`: `who` says if it's one of `p`. The three numbers are those of `Connect4/Towers.lean`. -/
noncomputable def oneMore (k H : Nat) (who : Bool) (x : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let m := Nat.land s.2.2 (column H k x)
  let next := move s.2.2 m (Nat.shiftLeft m 1)
  Bool.rec (s.1, Nat.lor s.2.1 m, next) (Nat.lor s.1 m, s.2.1, next) who

/-- Can this move be made? It has to be in one of the lowest `k` rows. The opponent's isn't in row `k - 1`: there `p` would answer on top. -/
noncomputable def playable (k H : Nat) (who : Bool) (x : Nat) (s : Nat × Nat × Nat) : Bool :=
  let m := Nat.land s.2.2 (column H k x)
  both (some? m) (Bool.or who (Nat.beq (Nat.land m (cell H (Nat.sub k 1) x)) 0))

/-- A stack of `n` discs in column `c`. -/
noncomputable def lowStack (w k H c : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, rows H 1 w)
  | n + 1 => oneMore k H (Nat.beq (Nat.mod n 2) 0) c (lowStack w k H c n)

/-- A stack of more than `k` discs, an odd number of them, that doesn't fill the column. -/
noncomputable def highStack (w k H c : Nat) : Nat × Nat × Nat :=
  let s := lowStack w k H c (k - 1)
  let m := Nat.land s.2.2 (column H k c)
  (s.1, Nat.lor s.2.1 m, move s.2.2 m (Nat.shiftLeft m 2))

/-- A full column. -/
noncomputable def fullStack (w k H c : Nat) : Nat × Nat × Nat :=
  let s := highStack w k H c
  let m := Nat.land s.2.2 (cell H (Nat.add k 1) c)
  (s.1, s.2.1, move s.2.2 m (Nat.shiftLeft m 1))

section numbers

variable {w k h c : Nat} {p : Player} {b : Board}

theorem Towers.oneMore {s : Nat × Nat × Nat} {who : Bool} {x : Nat} (hk : 1 ≤ k) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0)
    (ht : Towers w k h p b s.1 s.2.1 s.2.2) (hx : playable k (k + 3) who x s = true) :
    b.Legal w h x ∧ Towers w k h p (b.drop (if who = true then p else p.other) x) (oneMore k (k + 3) who x s).1 (oneMore k (k + 3) who x s).2.1
      (oneMore k (k + 3) who x s).2.2 := by
  obtain ⟨mine, opp, next⟩ := s
  have hx : both (some? (next &&& column (k + 3) k x)) (Bool.or who (Nat.beq ((next &&& column (k + 3) k x) &&& cell (k + 3) (k - 1) x) 0)) = true := hx
  rw [both_iff, some?_iff] at hx
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨hxw, hl, hm⟩ := ht.low_bit h1
  refine ⟨⟨hxw, by omega⟩, ?_⟩
  cases who with
  | true => exact ht.mine_drops hk hkh hpar hxw hl hm
  | false =>
    refine ht.opp_drops hkh hxw ?_ hm
    apply Classical.byContradiction
    intro hno
    have h2 : (next &&& column (k + 3) k x) &&& cell (k + 3) (k - 1) x = 0 := by
      have h2 : Nat.beq ((next &&& column (k + 3) k x) &&& cell (k + 3) (k - 1) x) 0 = true := h2
      rwa [beq_iff] at h2
    have h3 : ((next &&& column (k + 3) k x) &&& cell (k + 3) (k - 1) x).testBit (bit (k + 3) x (b x).length) = true := by
      rw [Nat.testBit_and, (hm _).2 rfl, testBit_cell.2 (by rw [show (b x).length = k - 1 by omega])]
      rfl
    rw [h2] at h3
    simp at h3

theorem towers_low (hk : 1 ≤ k) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0) (hc : c < w) : ∀ n, n < k →
    Towers w k h p (stack p c n) (lowStack w k (k + 3) c n).1 (lowStack w k (k + 3) c n).2.1 (lowStack w k (k + 3) c n).2.2
  | 0, _ => towers_empty hk
  | n + 1, hn => by
    have ht := towers_low hk hkh hpar hc n (by omega)
    have hb : Nat.beq (Nat.mod n 2) 0 = true ↔ n % 2 = 0 := beq_iff
    have h1 := ht.low_ne_zero hc (by rw [stack_length]; omega)
    obtain ⟨_, _, hm⟩ := ht.low_bit h1
    have := ht.oneMore (who := Nat.beq (Nat.mod n 2) 0) (x := c) hk hkh hpar (by
      show both (some? ((lowStack w k (k + 3) c n).2.2 &&& column (k + 3) k c)) (Bool.or _
        (Nat.beq (((lowStack w k (k + 3) c n).2.2 &&& column (k + 3) k c) &&& cell (k + 3) (k - 1) c) 0)) = true
      rw [both_iff, some?_iff]
      refine ⟨h1, ?_⟩
      have : Nat.beq (((lowStack w k (k + 3) c n).2.2 &&& column (k + 3) k c) &&& cell (k + 3) (k - 1) c) 0 = true := by
        rw [beq_iff]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
        by_cases e : i = bit (k + 3) c (stack p c n c).length
        · refine .inr ?_
          rw [Bool.eq_false_iff]
          intro hh
          have := testBit_cell.1 hh
          rw [e, bit_inj (by rw [stack_length]; omega) (by omega), stack_length] at this
          omega
        · refine .inl ?_
          rw [Bool.eq_false_iff]
          exact fun hh => e ((hm i).1 hh)
      rw [this]
      cases Nat.beq (Nat.mod n 2) 0 <;> rfl)
    have e : stack p c (n + 1) = (stack p c n).drop (if Nat.beq (Nat.mod n 2) 0 = true then p else p.other) c := by
      rw [stack]
      by_cases hn : n % 2 = 0
      · rw [ite_eq_left hn, ite_eq_left (hb.2 hn)]
      · rw [ite_eq_right hn, ite_eq_right (fun hh => hn (hb.1 hh))]
    rw [e]
    exact this.2

/-- Two more discs on a stack. -/
theorem stack_two {n : Nat} (hn : n % 2 = 1) : stack p c (n + 2) = ((stack p c n).drop p.other c).drop p c := by
  rw [stack, stack, ite_eq_right (by omega), ite_eq_left (by omega)]

theorem towers_high (hk : 2 ≤ k) (hke : k % 2 = 0) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0) (hc : c < w) : ∀ m n, n = k + 1 + 2 * m → n < h →
    Towers w k h p (stack p c n) (highStack w k (k + 3) c).1 (highStack w k (k + 3) c).2.1 (highStack w k (k + 3) c).2.2
  | 0, n, hn, _ => by
    have ht := towers_low (p := p) (c := c) (by omega) hkh hpar hc (k - 1) (by omega)
    obtain ⟨_, _, hm⟩ := ht.low_bit (ht.low_ne_zero hc (by rw [stack_length]; omega))
    have := ht.opp_top hkh hpar hc (by rw [stack_length]; omega) hm
    have e : n = k - 1 + 2 := by omega
    rw [e, stack_two (by omega)]
    exact this
  | m + 1, n, hn, hnh => by
    have ht := towers_high hk hke hkh hpar hc m (n - 2) (by omega) (by omega)
    have := ht.opp_above (by omega) hc (by rw [stack_length]; omega) (by rw [stack_length]; omega)
    have e : n = n - 2 + 2 := by omega
    rw [e, stack_two (by omega)]
    exact this

theorem towers_full (hk : 2 ≤ k) (hke : k % 2 = 0) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0) (hc : c < w) :
    Towers w k h p (stack p c h) (fullStack w k (k + 3) c).1 (fullStack w k (k + 3) c).2.1 (fullStack w k (k + 3) c).2.2 := by
  have ht := towers_high (p := p) hk hke hkh hpar hc ((h - k - 2) / 2) (h - 1) (by omega) (by omega)
  obtain ⟨_, _, _, hm⟩ := ht.high_bit (ht.high_ne_zero hc (by rw [stack_length]; omega) (by rw [stack_length]; omega))
  have := ht.opp_last hkh hc (by rw [stack_length]; omega) (by rw [stack_length]; omega) hm
  have e : stack p c h = (stack p c (h - 1)).drop p.other c := by
    have e1 : h = h - 1 + 1 := by omega
    conv => lhs; rw [e1]
    rw [stack, ite_eq_right (by omega)]
  rw [e]
  exact this

/-! ## No lines yet -/

/-- With discs in two columns only and never three on each other there's no line. -/
theorem not_four_two {q : Player} {x y : Nat} (hf : Fits w h b) (h2 : ∀ z r, b.Has q z r → z = x ∨ z = y)
    (h3 : ∀ z r, ¬(b.Has q z r ∧ b.Has q z (r + 1) ∧ b.Has q z (r + 2))) : ¬b.Four w h q := by
  rw [four_iff_line hf]
  rintro (⟨z, r, h4⟩ | ⟨s, z, r, h4⟩)
  · exact h3 z r ⟨h4 0 (by omega), h4 1 (by omega), h4 2 (by omega)⟩
  · have h0 := h2 _ _ (h4 0 (by omega))
    have h1 := h2 _ _ (h4 1 (by omega))
    have h2 := h2 _ _ (h4 2 (by omega))
    omega

/-- After an odd number of discs in column `c`, one of the opponent in another column, and one of `p`. -/
theorem not_four_leave {n x d : Nat} (hn : n % 2 = 1) (hx : x ≠ c) (hf : Fits w h (((stack p c n).drop p.other x).drop p d)) (q : Player) :
    ¬(((stack p c n).drop p.other x).drop p d).Four w h q := by
  have hlen : ((stack p c n).drop p.other x c).length = n := by rw [length_drop_ne _ _ hx.symm, stack_length]
  have hne := p.other_ne
  rcases Player.eq_or_eq_other p q with rfl | rfl
  · have key : ∀ z r, (((stack q c n).drop q.other x).drop q d).Has q z r → (z = c ∧ r < n ∧ r % 2 = 0) ∨ (z = d ∧ r = ((stack q c n).drop q.other x d).length) := by
      intro z r hh
      rcases has_drop.1 hh with hh | ⟨_, h1, h2⟩
      · obtain ⟨h1, h2, h3⟩ := has_stack.1 ((has_drop.1 hh).resolve_right fun k => hne k.1.symm)
        refine .inl ⟨h1, h2, ?_⟩
        apply Classical.byContradiction
        intro h4
        rw [ite_eq_right (by omega)] at h3
        exact hne h3.symm
      · exact .inr ⟨h1, h2⟩
    refine not_four_two (x := c) (y := d) hf (fun z r hh => (key z r hh).imp And.left And.left) fun z r ⟨h1, h2, h3⟩ => ?_
    have h1 := key _ _ h1
    have h2 := key _ _ h2
    have h3 := key _ _ h3
    by_cases e : d = c
    · subst e; rw [hlen] at h1 h2 h3; omega
    · omega
  · have key : ∀ z r, (((stack p c n).drop p.other x).drop p d).Has p.other z r → (z = c ∧ r % 2 = 1) ∨ (z = x ∧ r = 0) := by
      intro z r hh
      rcases has_drop.1 ((has_drop.1 hh).resolve_right fun k => hne k.1) with hh | ⟨_, h1, h2⟩
      · obtain ⟨h1, h2, h3⟩ := has_stack.1 hh
        refine .inl ⟨h1, ?_⟩
        apply Classical.byContradiction
        intro h4
        rw [ite_eq_left (by omega)] at h3
        exact hne h3
      · rw [stack_ne hx] at h2
        exact .inr ⟨h1, h2⟩
    refine not_four_two (x := c) (y := x) hf (fun z r hh => (key z r hh).imp And.left And.left) fun z r ⟨h1, h2, _⟩ => ?_
    have h1 := key _ _ h1
    have h2 := key _ _ h2
    omega

/-- After a full column, and one more disc of `p`. -/
theorem not_four_full {n d : Nat} (hd : d ≠ c) (hf : Fits w h ((stack p c n).drop p d)) (q : Player) : ¬((stack p c n).drop p d).Four w h q := by
  have hne := p.other_ne
  rcases Player.eq_or_eq_other p q with rfl | rfl
  · have key : ∀ z r, ((stack q c n).drop q d).Has q z r → (z = c ∧ r % 2 = 0) ∨ (z = d ∧ r = 0) := by
      intro z r hh
      rcases has_drop.1 hh with hh | ⟨_, h1, h2⟩
      · obtain ⟨h1, h2, h3⟩ := has_stack.1 hh
        refine .inl ⟨h1, ?_⟩
        apply Classical.byContradiction
        intro h4
        rw [ite_eq_right (by omega)] at h3
        exact hne h3.symm
      · rw [stack_ne hd] at h2
        exact .inr ⟨h1, h2⟩
    refine not_four_two (x := c) (y := d) hf (fun z r hh => (key z r hh).imp And.left And.left) fun z r ⟨h1, h2, _⟩ => ?_
    have h1 := key _ _ h1
    have h2 := key _ _ h2
    omega
  · have key : ∀ z r, ((stack p c n).drop p d).Has p.other z r → z = c ∧ r % 2 = 1 := by
      intro z r hh
      obtain ⟨h1, h2, h3⟩ := has_stack.1 ((has_drop.1 hh).resolve_right fun k => hne k.1)
      refine ⟨h1, ?_⟩
      apply Classical.byContradiction
      intro h4
      rw [ite_eq_left (by omega)] at h3
      exact hne h3
    refine not_four_two (x := c) (y := c) hf (fun z r hh => .inl (key z r hh).1) fun z r ⟨h1, h2, _⟩ => ?_
    have h1 := key _ _ h1
    have h2 := key _ _ h2
    omega

end numbers

/-! ## The tables -/

/-- The opponent moves in column `x`, `p` answers in column `d`, and the table has the position after that. `s` has the numbers for the stack. -/
noncomputable def Table.leave (w k H : Nat) (s : Nat × Nat × Nat) (c x d : Nat) (t : Table) : Bool :=
  let s₁ := oneMore k H false x s
  let s₂ := oneMore k H true d s₁
  both (Bool.not (Nat.beq x c)) <| both (playable k H false x s) <| both (playable k H true d s₁) <|
    t.find (Nat.mul w (Nat.add H 1)) (Nat.add s₂.1 s₂.2.2) s₂.1 s₂.2.1 s₂.2.2

/-- `p` moves in column `d` after the column in the middle is full, and the table has the position after that. -/
noncomputable def Table.full (w k H c d : Nat) (t : Table) : Bool :=
  let s := oneMore k H true d (fullStack w k H c)
  both (Bool.not (Nat.beq d c)) <| both (playable k H true d (fullStack w k H c)) <|
    t.find (Nat.mul w (Nat.add H 1)) (Nat.add s.1 s.2.2) s.1 s.2.1 s.2.2

section tables

variable {w k H h c x d n : Nat} {p : Player} {t : Table}

theorem holds_leave {s : Nat × Nat × Nat} (hH : k + 3 = H) (hk : 1 ≤ k) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0)
    (hs : Towers w k h p (stack p c n) s.1 s.2.1 s.2.2) (hn : n % 2 = 1) (hf : t.leave w k H s c x d = true) (ht : t.all (t.goodWin w k H) = true) :
    ∃ d, ((stack p c n).drop p.other x).Legal w h d ∧ Holds w h true p (((stack p c n).drop p.other x).drop p d) := by
  subst hH
  simp only [Table.leave, both_iff, Bool.not_eq_true'] at hf
  obtain ⟨hx, h1, h2, h3⟩ := hf
  have hx : x ≠ c := fun e => by rw [beq_iff.2 e] at hx; cases hx
  obtain ⟨hl1, ht1⟩ := hs.oneMore hk hkh hpar h1
  rw [ite_eq_right (by simp)] at ht1
  obtain ⟨hl2, ht2⟩ := ht1.oneMore hk hkh hpar h2
  rw [ite_eq_left rfl] at ht2
  exact ⟨d, hl2, towers_holds hk hpar hkh ht _ _ _ _ _ _ rfl h3 ht2 (not_four_leave hn hx ht2.fits _) (not_four_leave hn hx ht2.fits _)⟩

/-- **After `n` discs in the middle**, with `n < k`. -/
theorem holds_low (hf : t.leave w k H (lowStack w k H c n) c x d = true) (ht : t.all (t.goodWin w k H) = true) (hH : k + 3 = H) (hc : c < w)
    (hnk : n < k) (hn : n % 2 = 1) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0) :
    ∃ d, ((stack p c n).drop p.other x).Legal w h d ∧ Holds w h true p (((stack p c n).drop p.other x).drop p d) := by
  subst hH
  exact holds_leave rfl (by omega) hkh hpar (towers_low (by omega) hkh hpar hc n hnk) hn hf ht

/-- **After `n` discs in the middle**, for every odd `n` from `k + 1` on. -/
theorem holds_high (hf : t.leave w k H (highStack w k H c) c x d = true) (ht : t.all (t.goodWin w k H) = true) (hH : k + 3 = H) (hc : c < w)
    (hk : 2 ≤ k) (hke : k % 2 = 0) (hnk : k < n) (hnh : n < h) (hn : n % 2 = 1) (hpar : (h - k) % 2 = 0) :
    ∃ d, ((stack p c n).drop p.other x).Legal w h d ∧ Holds w h true p (((stack p c n).drop p.other x).drop p d) := by
  subst hH
  exact holds_leave rfl (by omega) (by omega) hpar (towers_high hk hke (by omega) hpar hc ((n - k - 1) / 2) n (by omega) hnh) hn hf ht

/-- **After a full column in the middle.** -/
theorem holds_full (hf : t.full w k H c d = true) (ht : t.all (t.goodWin w k H) = true) (hH : k + 3 = H) (hc : c < w)
    (hk : 2 ≤ k) (hke : k % 2 = 0) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0) :
    ∃ d, (stack p c h).Legal w h d ∧ Holds w h true p ((stack p c h).drop p d) := by
  subst hH
  simp only [Table.full, both_iff, Bool.not_eq_true'] at hf
  obtain ⟨hd, h1, h2⟩ := hf
  have hd : d ≠ c := fun e => by rw [beq_iff.2 e] at hd; cases hd
  obtain ⟨hl, ht'⟩ := (towers_full (p := p) hk hke hkh hpar hc).oneMore (by omega) hkh hpar h1
  rw [ite_eq_left rfl] at ht'
  exact ⟨d, hl, towers_holds (by omega) hpar hkh ht _ _ _ _ _ _ rfl h2 ht' (not_four_full hd ht'.fits _) (not_four_full hd ht'.fits _)⟩

/-- The same on the other side of the board. -/
theorem holds_mirrored (hc : c + 1 + c = w) (hx : x < w) (hxc : x ≠ c) (hn : n ≤ h) (hh0 : 0 < h)
    (hh : ∃ d, ((stack p c n).drop p.other x).Legal w h d ∧ Holds w h true p (((stack p c n).drop p.other x).drop p d)) :
    ∃ d, ((stack p c n).drop p.other (w - 1 - x)).Legal w h d ∧ Holds w h true p (((stack p c n).drop p.other (w - 1 - x)).drop p d) := by
  have hflip : flip w (stack p c n) = stack p c n := by
    funext y
    by_cases hy : y < w
    · rw [flip_lt _ hy]
      by_cases e : y = c
      · subst e; rw [show w - 1 - y = y by omega]
      · rw [stack_ne e, stack_ne (by omega)]
    · rw [flip_ge _ (by omega), stack_ne (by omega)]
  obtain ⟨d, h1, h2⟩ := hh
  have hd := h1.1
  have e1 : (stack p c n).drop p.other (w - 1 - x) = flip w ((stack p c n).drop p.other x) := by
    conv => lhs; rw [← hflip]
    rw [drop_flip (by omega), show w - 1 - (w - 1 - x) = x by omega]
  have e2 : (flip w ((stack p c n).drop p.other x)).drop p (w - 1 - d) = flip w (((stack p c n).drop p.other x).drop p d) := by
    rw [drop_flip (by omega), show w - 1 - (w - 1 - d) = d by omega]
  have hf1 : Fits w h ((stack p c n).drop p.other x) := (fits_stack (by omega) hn).drop ⟨hx, by rw [stack_ne hxc]; exact hh0⟩
  refine ⟨w - 1 - d, ?_, ?_⟩
  · rw [e1]
    refine ⟨by omega, ?_⟩
    rw [flip_lt _ (by omega), show w - 1 - (w - 1 - d) = d by omega]
    exact h1.2
  · rw [e1, e2, holds_flip (hf1.drop h1)]
    exact h2

end tables

end Connect4
