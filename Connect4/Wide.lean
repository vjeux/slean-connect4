import Connect4.Safe

/-!
# One fight decides every wide board

On a board with at most three rows all lines are horizontal. There, a player can win in a fight for a few
neighbouring columns, the *window*, however many columns there are besides. A disc of the opponent outside of
the window is answered at once, on top or in a partner column. So in each row the opponent has at most one of
the two cells of a pair of columns.

The window is at the left end of the board and has `m` columns. A line of the opponent that leaves it by two
cells or more has both cells of a pair in it, if the pairs are chosen well (`Pairs`). So only lines with a
single cell outside matter, and we can study the fight on a small board of `m + 3` columns:

* the columns `0` to `m - 1` are the window,
* column `m` is full of discs of the opponent: they stand for that single cell outside,
* column `m + 1` is full of discs of our own and keeps the last column apart,
* column `m + 2` stands for the *spare* column. Outside of the window there may be one column that has no
  partner and an odd number of free cells. Each player may take the odd one, once.

If `p` wins on the small board, or doesn't lose there, then also on the large one (`around_holds`).
-/

namespace Connect4

/-- What it means that `p` reaches the goal, one round at a time: the converse of `Holds.step`. If the goal is
only not to lose, `p` has an answer to every move as long as the number of empty cells is even. -/
theorem Holds.round {w h : Nat} {win : Bool} {p : Player} {b : Board} (hb : Holds w h win p b)
    (heven : win = false → empties h b w % 2 = 0) :
    (win = true → ∃ c, b.Legal w h c) ∧ ∀ c, b.Legal w h c → ¬(b.drop p.other c).Four w h p.other ∧
      ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
        Holds w h win p ((b.drop p.other c).drop p d)) := by
  cases win with
  | true =>
    rw [Holds, ite_eq_left rfl] at hb
    cases hn : empties h b w with
    | zero => rw [hn] at hb; exact hb.elim
    | succ n =>
      refine ⟨fun _ => Classical.byContradiction fun hno => ?_, fun c hc => ?_⟩
      · have := empties_eq_zero fun c hc => hno ⟨c, hc⟩
        omega
      · rw [hn, Forces, ite_eq_right p.other_ne] at hb
        obtain ⟨h4, hf⟩ := hb c hc
        refine ⟨h4, ?_⟩
        have e₁ := empties_drop (p := p.other) hc
        cases n with
        | zero => exact hf.elim
        | succ n =>
          rw [Player.other_other, Forces, ite_eq_left rfl] at hf
          obtain ⟨d, hd, hf⟩ := hf
          refine ⟨d, hd, hf.imp id fun hf => ?_⟩
          have e₂ := empties_drop (p := p) hd
          rw [Holds, ite_eq_left rfl, show empties h ((b.drop p.other c).drop p d) w = n by omega]
          exact hf
  | false =>
    have heven := heven rfl
    rw [Holds, ite_eq_right (by simp)] at hb
    refine ⟨fun k => by simp at k, fun c hc => ?_⟩
    have e₁ := empties_drop (p := p.other) hc
    obtain ⟨n, hn⟩ : ∃ n, empties h b w = n + 2 := ⟨empties h b w - 2, by omega⟩
    rw [hn, Forces, ite_eq_left rfl] at hb
    refine ⟨fun h4 => hb ⟨c, hc, .inl h4⟩, ?_⟩
    have hb : ¬Forces w h p.other (n + 1) p.other.other (b.drop p.other c) :=
      fun hf => hb ⟨c, hc, .inr hf⟩
    rw [Player.other_other, Forces, ite_eq_right p.ne_other] at hb
    apply Classical.byContradiction
    intro hno
    refine hb fun d hd => ?_
    have e₂ := empties_drop (p := p) hd
    have key : ¬(((b.drop p.other c).drop p d).Four w h p ∨
        Holds w h false p ((b.drop p.other c).drop p d)) := fun k => hno ⟨d, hd, k⟩
    refine ⟨fun k => key (.inl k), Classical.byContradiction fun k => key (.inr ?_)⟩
    rw [Holds, ite_eq_right (by simp), show empties h ((b.drop p.other c).drop p d) w = n by omega]
    exact k

/-- With at most three rows, all lines are horizontal. -/
theorem four_flat {w h : Nat} {b : Board} {p : Player} (h3 : h ≤ 3) (hb : Fits w h b) :
    b.Four w h p ↔ ∃ c r, ∀ i, i < 4 → b.Has p (c + i) r := by
  constructor
  · rintro ⟨c, _, r, _, h4 | h4 | h4 | h4⟩
    · exact ⟨c, r, h4⟩
    · have := (hb.has (h4 3 (by omega))).2
      omega
    · have := (hb.has (h4 3 (by omega))).2
      omega
    · have := (hb.has (h4 0 (by omega))).2
      omega
  · rintro ⟨c, r, h4⟩
    have := hb.has (h4 0 (by omega))
    exact ⟨c, this.1, r, this.2, .inl h4⟩

/-! ## The columns outside -/

/-- How `p` answers outside of the window, that is in the columns from `m` on. A disc in column `c` is
answered in column `pair c`, and that's the same column if the answer goes on top. Column `x` is the spare
one, if there is any. A line of four with two cells or more outside has both columns of a pair in it. -/
structure Pairs (w m x : Nat) (pair : Nat → Nat) : Prop where
  width : m ≤ w
  outside : m ≤ x
  partner : ∀ c, m ≤ c → c < w → c ≠ x →
    m ≤ pair c ∧ pair c < w ∧ pair c ≠ x ∧ pair (pair c) = c
  blocks : ∀ c, m ≤ c + 2 → c + 3 < w →
    ∃ i, i < 4 ∧ ∃ j, j < 4 ∧ i ≠ j ∧ m ≤ c + i ∧ c + i ≠ x ∧ pair (c + i) = c + j

/-- `v` is the small board for `b`. In each row, the opponent has at most one cell of a pair. -/
structure Near (w h m x : Nat) (pair : Nat → Nat) (p : Player) (v b : Board) : Prop where
  fits : Fits w h b
  small : Fits (m + 3) h v
  inside : ∀ c, c < m → b c = v c
  edge : ∀ r, r < h → v.Has p.other m r
  wall : ∀ r, r < h → v.Has p (m + 1) r
  apart : ∀ c r, m ≤ c → c < w → c ≠ x → pair c ≠ c → b.Has p.other c r → ¬b.Has p.other (pair c) r

/-- And the columns of a pair are equally high, a column that is answered on top has an even number of free
cells, and the last column of the small board has a free cell if the spare column has an odd number. -/
structure Around (w h m x : Nat) (pair : Nat → Nat) (p : Player) (v b : Board) : Prop
    extends Near w h m x pair p v b where
  level : ∀ c, m ≤ c → c < w → c ≠ x → (b (pair c)).length = (b c).length
  even : ∀ c, m ≤ c → c < w → c ≠ x → pair c = c → (h - (b c).length) % 2 = 0
  spare : x < w → (h - (b x).length) % 2 = h - (v (m + 2)).length
  used : w ≤ x → (v (m + 2)).length = h

/-! ### Neighbours as partners

The columns from `m` on, without column `x`, are numbered `0`, `1`, `2` and so on, and `0` goes with `1`, `2`
with `3`. If their number is odd, the last one has no partner: there, the answer goes on top. -/

/-- The number of column `d`. -/
def rank (m x d : Nat) : Nat := if d < x then d - m else d - m - 1

/-- The column with number `i`. -/
def place (m x i : Nat) : Nat := if m + i < x then m + i else m + i + 1

/-- The number that goes with `i`, if there are `n` of them. -/
def mate (n i : Nat) : Nat := if i % 2 = 1 then i - 1 else if i + 1 < n then i + 1 else i

/-- How many columns there are. -/
def outsiders (w m x : Nat) : Nat := if x < w then w - m - 1 else w - m

/-- The partner of column `d`. -/
def partner (w m x d : Nat) : Nat := place m x (mate (outsiders w m x) (rank m x d))

theorem place_rank {m x d : Nat} (hx : m ≤ x) (hd : m ≤ d) (hne : d ≠ x) : place m x (rank m x d) = d := by
  by_cases h : d < x
  · rw [rank, ite_eq_left h, place, ite_eq_left (by omega)]; omega
  · rw [rank, ite_eq_right h, place, ite_eq_right (by omega)]; omega

theorem rank_place {m x i : Nat} : rank m x (place m x i) = i := by
  by_cases h : m + i < x
  · rw [place, ite_eq_left h, rank, ite_eq_left h]; omega
  · rw [place, ite_eq_right h, rank, ite_eq_right (by omega)]; omega

theorem le_place {m x i : Nat} : m ≤ place m x i := by unfold place; split <;> omega

theorem place_ne {m x i : Nat} : place m x i ≠ x := by unfold place; split <;> omega

theorem place_lt {w m x i : Nat} (hi : i < outsiders w m x) : place m x i < w := by
  unfold outsiders at hi
  unfold place
  split at hi <;> split <;> omega

theorem rank_lt {w m x d : Nat} (hx : m ≤ x) (h1 : m ≤ d) (h2 : d < w) (h3 : d ≠ x) :
    rank m x d < outsiders w m x := by
  unfold rank outsiders
  split <;> split <;> omega

theorem mate_odd {n i : Nat} (h : i % 2 = 1) : mate n i = i - 1 := by rw [mate, ite_eq_left h]

theorem mate_even {n i : Nat} (h : i % 2 = 0) (hi : i + 1 < n) : mate n i = i + 1 := by
  rw [mate, ite_eq_right (by omega), ite_eq_left hi]

theorem mate_last {n i : Nat} (h : i % 2 = 0) (hi : ¬i + 1 < n) : mate n i = i := by
  rw [mate, ite_eq_right (by omega), ite_eq_right hi]

theorem mate_lt {n i : Nat} (hi : i < n) : mate n i < n := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · by_cases h' : i + 1 < n
    · rw [mate_even h h']; exact h'
    · rw [mate_last h h']; exact hi
  · rw [mate_odd h]; omega

theorem mate_mate {n i : Nat} (hi : i < n) : mate n (mate n i) = i := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · by_cases h' : i + 1 < n
    · rw [mate_even h h', mate_odd (by omega)]; omega
    · rw [mate_last h h', mate_last h h']
  · rw [mate_odd h, mate_even (by omega) (by omega)]; omega

/-- Two neighbours, not counting column `x`, are partners if the first one has an even number. -/
theorem partner_next {w m x a b : Nat} (hx : m ≤ x) (ha : m ≤ a) (hab : a < b) (hb : b < w) (hbx : b ≠ x)
    (hr : rank m x b = rank m x a + 1) (h2 : rank m x a % 2 = 0) : partner w m x a = b := by
  have hlt := rank_lt hx (Nat.le_trans ha (Nat.le_of_lt hab)) hb hbx
  rw [partner, mate_even h2 (by rw [← hr]; exact hlt), ← hr, place_rank hx (by omega) hbx]

/-- Neighbours are good partners, unless the spare column is right next to the window. -/
theorem pairs_partner {w m x : Nat} (hw : m ≤ w) (hx : m + 2 ≤ x) : Pairs w m x (partner w m x) where
  width := hw
  outside := by omega
  partner c h1 h2 h3 := by
    have hr := rank_lt (by omega) h1 h2 h3
    refine ⟨le_place, place_lt (mate_lt hr), place_ne, ?_⟩
    rw [partner, partner, rank_place, mate_mate hr, place_rank (by omega) h1 h3]
  blocks c h1 h2 := by
    have key : ∀ i j, i < j → j < 4 → m ≤ c + i → c + i ≠ x → c + j ≠ x →
        rank m x (c + j) = rank m x (c + i) + 1 → rank m x (c + i) % 2 = 0 →
        ∃ i, i < 4 ∧ ∃ j, j < 4 ∧ i ≠ j ∧ m ≤ c + i ∧ c + i ≠ x ∧ partner w m x (c + i) = c + j :=
      fun i j hij hj k1 k2 k3 k4 k5 => ⟨i, by omega, j, hj, by omega, k1, k2,
        partner_next (by omega) k1 (by omega) (by omega) k3 k4 k5⟩
    have lo : ∀ d, d < x → rank m x d = d - m := fun d hd => by rw [rank, ite_eq_left hd]
    have hi : ∀ d, ¬d < x → rank m x d = d - m - 1 := fun d hd => by rw [rank, ite_eq_right hd]
    by_cases e₂ : c + 2 = m
    · exact key 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [lo _ (by omega), lo _ (by omega)]; omega) (by rw [lo _ (by omega)]; omega)
    by_cases e₁ : c + 1 = m
    · exact key 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [lo _ (by omega), lo _ (by omega)]; omega) (by rw [lo _ (by omega)]; omega)
    -- three neighbours, not counting the spare column, have a pair among them
    by_cases k₁ : x < c
    · rcases Nat.mod_two_eq_zero_or_one (c - m - 1) with e | e
      · exact key 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hi _ (by omega), hi _ (by omega)]; omega) (by rw [hi _ (by omega)]; omega)
      · exact key 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hi _ (by omega), hi _ (by omega)]; omega) (by rw [hi _ (by omega)]; omega)
    by_cases k₂ : x = c
    · rcases Nat.mod_two_eq_zero_or_one (c - m) with e | e
      · exact key 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hi _ (by omega), hi _ (by omega)]; omega) (by rw [hi _ (by omega)]; omega)
      · exact key 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hi _ (by omega), hi _ (by omega)]; omega) (by rw [hi _ (by omega)]; omega)
    by_cases k₃ : x = c + 1
    · rcases Nat.mod_two_eq_zero_or_one (c - m) with e | e
      · exact key 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hi _ (by omega), lo _ (by omega)]; omega) (by rw [lo _ (by omega)]; omega)
      · exact key 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hi _ (by omega), hi _ (by omega)]; omega) (by rw [hi _ (by omega)]; omega)
    by_cases k₄ : x = c + 2
    · rcases Nat.mod_two_eq_zero_or_one (c - m) with e | e
      · exact key 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [lo _ (by omega), lo _ (by omega)]; omega) (by rw [lo _ (by omega)]; omega)
      · exact key 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hi _ (by omega), lo _ (by omega)]; omega) (by rw [lo _ (by omega)]; omega)
    rcases Nat.mod_two_eq_zero_or_one (c - m) with e | e
    · exact key 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [lo _ (by omega), lo _ (by omega)]; omega) (by rw [lo _ (by omega)]; omega)
    · exact key 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [lo _ (by omega), lo _ (by omega)]; omega) (by rw [lo _ (by omega)]; omega)

section

variable {w h m x : Nat} {pair : Nat → Nat} {p : Player} {v b : Board}

/-- A line of the opponent on the large board is one on the small board. -/
theorem Near.their_line (h3 : h ≤ 3) (hp : Pairs w m x pair) (hn : Near w h m x pair p v b)
    (h4 : b.Four w h p.other) : v.Four (m + 3) h p.other := by
  obtain ⟨c, r, h4⟩ := (four_flat h3 hn.fits).1 h4
  have hr := hn.fits.has (h4 3 (by omega))
  rcases Nat.lt_or_ge (c + 2) m with hc | hc
  · refine (four_flat h3 hn.small).2 ⟨c, r, fun i hi => ?_⟩
    rcases Nat.lt_or_ge (c + i) m with hi' | hi'
    · have := h4 i hi
      unfold Board.Has at this ⊢
      rwa [hn.inside _ hi'] at this
    · rw [show c + i = m by omega]
      exact hn.edge r hr.2
  · obtain ⟨i, hi, j, hj, hij, h1, h2, e⟩ := hp.blocks c hc hr.1
    have hi' := h4 i hi
    refine absurd (h4 j hj) ?_
    rw [← e]
    exact hn.apart _ _ h1 (hn.fits.has hi').1 h2 (by omega) hi'

/-- A line of `p` on the small board is one on the large board. -/
theorem Near.our_line (h3 : h ≤ 3) (hn : Near w h m x pair p v b) (h4 : v.Four (m + 3) h p) :
    b.Four w h p := by
  obtain ⟨c, r, h4⟩ := (four_flat h3 hn.small).1 h4
  have hr := hn.small.has (h4 3 (by omega))
  -- it can't go through the column that is full of discs of the opponent
  have hc : c + 3 < m := by
    apply Classical.byContradiction
    intro hc
    have := h4 (m - c) (by omega)
    rw [show c + (m - c) = m by omega] at this
    exact not_has_both this (hn.edge r hr.2)
  refine (four_flat h3 hn.fits).2 ⟨c, r, fun i hi => ?_⟩
  have := h4 i hi
  unfold Board.Has at this ⊢
  rwa [hn.inside _ (by omega)]

theorem Near.edge_length (hn : Near w h m x pair p v b) : (v m).length = h := by
  have := hn.small.height m
  cases h with
  | zero => omega
  | succ h => have := (hn.edge h (by omega)).lt; omega

theorem Near.wall_length (hn : Near w h m x pair p v b) : (v (m + 1)).length = h := by
  have := hn.small.height (m + 1)
  cases h with
  | zero => omega
  | succ h => have := (hn.wall h (by omega)).lt; omega

/-- A move in the window, or the use of the spare cell, happens on both boards. -/
theorem Around.move {q : Player} (ha : Around w h m x pair p v b) {c c' : Nat} (hc : b.Legal w h c)
    (hc' : v.Legal (m + 3) h c') (hcc : (c < m ∧ c' = c) ∨ (c = x ∧ c' = m + 2))
    (hp : Pairs w m x pair) : Around w h m x pair p (v.drop q c') (b.drop q c) := by
  have hout := hp.outside
  have hne : ∀ d, m ≤ d → d ≠ x → d ≠ c := by omega
  have key : ∀ d, d ≠ c' → ∀ (o : Player) r, (v.drop q c').Has o d r ↔ v.Has o d r := by
    intro d hd o r
    unfold Board.Has
    rw [Board.drop_ne _ _ hd]
  refine { fits := ha.fits.drop hc, small := ha.small.drop hc', inside := fun d hd => ?_,
           edge := fun r hr => ?_, wall := fun r hr => ?_, apart := fun d r h1 h2 h3 h4 => ?_,
           level := fun d h1 h2 h3 => ?_, even := fun d h1 h2 h3 => ?_, spare := fun hx => ?_,
           used := fun hx => ?_ }
  · have := ha.inside d hd
    by_cases e : d = c
    · subst e
      have : c' = d := by omega
      rw [this, Board.drop_same, Board.drop_same, ha.inside _ hd]
    · rw [Board.drop_ne _ _ e, Board.drop_ne _ _ (by omega)]
      exact this
  · exact (key m (by omega) _ _).2 (ha.edge r hr)
  · exact (key (m + 1) (by omega) _ _).2 (ha.wall r hr)
  · have hpd := hp.partner d h1 h2 h3
    have := ha.apart d r h1 h2 h3 h4
    unfold Board.Has at this ⊢
    rwa [Board.drop_ne _ _ (hne d h1 h3), Board.drop_ne _ _ (hne _ hpd.1 hpd.2.2.1)]
  · have hpd := hp.partner d h1 h2 h3
    rw [Board.drop_ne _ _ (hne d h1 h3), Board.drop_ne _ _ (hne _ hpd.1 hpd.2.2.1)]
    exact ha.level d h1 h2 h3
  · rw [Board.drop_ne _ _ (hne d h1 h3)]
    exact ha.even d h1 h2 h3
  · have hs := ha.spare hx
    by_cases e : x = c
    · subst e
      have : c' = m + 2 := by omega
      subst this
      have h1 := hc.2
      have h2 := hc'.2
      rw [length_drop_same, length_drop_same]
      omega
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ (by omega)]
      exact hs
  · have := hc.1
    rw [Board.drop_ne _ _ (by omega)]
    exact ha.used hx

/-- Every move on the small board can be made on the large one. -/
theorem Around.to_large (hp : Pairs w m x pair) (ha : Around w h m x pair p v b) {c' : Nat}
    (hc' : v.Legal (m + 3) h c') :
    ∃ c, b.Legal w h c ∧ ∀ q, Around w h m x pair p (v.drop q c') (b.drop q c) := by
  have hw := hp.width
  have h1 := hc'.1
  have h2 := hc'.2
  rcases Nat.lt_or_ge c' m with hlt | hge
  · have hl : b.Legal w h c' := ⟨by omega, by rw [ha.inside _ hlt]; exact h2⟩
    exact ⟨c', hl, fun q => ha.move hl hc' (.inl ⟨hlt, rfl⟩) hp⟩
  · have e₀ : c' ≠ m := by rintro rfl; rw [ha.edge_length] at h2; omega
    have e₁ : c' ≠ m + 1 := by rintro rfl; rw [ha.wall_length] at h2; omega
    have e : c' = m + 2 := by omega
    subst e
    have hx : x < w := by
      apply Classical.byContradiction
      intro hx
      have := ha.used (by omega)
      omega
    have hl : b.Legal w h x := ⟨hx, by have := ha.spare hx; omega⟩
    exact ⟨x, hl, fun q => ha.move hl hc' (.inr ⟨rfl, rfl⟩) hp⟩

/-- After a disc of the opponent in a column `c` outside that is answered in `pair c`. -/
theorem Around.theirs_outside (hp : Pairs w m x pair) (ha : Around w h m x pair p v b) {c : Nat}
    (hc : b.Legal w h c) (h1 : m ≤ c) (h2 : c ≠ x) : Near w h m x pair p v (b.drop p.other c) := by
  have hpc := hp.partner c h1 hc.1 h2
  refine { fits := ha.fits.drop hc, small := ha.small, inside := fun d hd => ?_,
           edge := ha.edge, wall := ha.wall, apart := fun d r k1 k2 k3 k4 hd => ?_ }
  · rw [Board.drop_ne _ _ (by omega)]; exact ha.inside d hd
  · have hpd := hp.partner d k1 k2 k3
    intro hd'
    rcases has_drop.1 hd with hd | ⟨_, rfl, rfl⟩
    · rcases has_drop.1 hd' with hd' | ⟨_, e, rfl⟩
      · exact ha.apart d r k1 k2 k3 k4 hd hd'
      · -- the disc is in the partner of `d`, on a level where `d` has nothing yet
        have := hd.lt
        have := ha.level d k1 k2 k3
        rw [e] at this
        omega
    · rcases has_drop.1 hd' with hd' | ⟨_, e, _⟩
      · have := hd'.lt
        have := ha.level d k1 k2 k3
        omega
      · exact k4 e

/-- And after the answer. -/
theorem Around.round_outside (hp : Pairs w m x pair) (ha : Around w h m x pair p v b) {c : Nat}
    (hc : b.Legal w h c) (h1 : m ≤ c) (h2 : c ≠ x) :
    (b.drop p.other c).Legal w h (pair c) ∧
      Around w h m x pair p v ((b.drop p.other c).drop p (pair c)) := by
  have hpc := hp.partner c h1 hc.1 h2
  have hn := ha.theirs_outside hp hc h1 h2
  have hcl := hc.2
  have hlv := ha.level c h1 hc.1 h2
  have hl : (b.drop p.other c).Legal w h (pair c) := by
    refine ⟨hpc.2.1, ?_⟩
    rw [length_drop]
    split
    · next e => have := ha.even c h1 hc.1 h2 e; omega
    · omega
  have hlen : ∀ d, (((b.drop p.other c).drop p (pair c)) d).length =
      (b d).length + (if d = c then 1 else 0) + (if d = pair c then 1 else 0) := by
    intro d
    by_cases e : d = c
    · subst e
      by_cases e' : d = pair d
      · rw [← e', length_drop_same, length_drop_same]; simp
      · rw [length_drop_ne _ _ e', length_drop_same]; simp [e']
    · by_cases e' : d = pair c
      · subst e'
        rw [length_drop_same, length_drop_ne _ _ e]; simp [e]
      · rw [length_drop_ne _ _ e', length_drop_ne _ _ e]; simp [e, e']
  refine ⟨hl, { fits := hn.fits.drop hl, small := hn.small, inside := fun d hd => ?_,
                edge := hn.edge, wall := hn.wall, apart := fun d r k1 k2 k3 k4 hd hd' => ?_,
                level := fun d k1 k2 k3 => ?_, even := fun d k1 k2 k3 k4 => ?_,
                spare := fun hx => ?_, used := ha.used }⟩
  · rw [Board.drop_ne _ _ (by omega)]; exact hn.inside d hd
  · exact hn.apart d r k1 k2 k3 k4 ((has_drop.1 hd).resolve_right fun k => p.other_ne k.1)
      ((has_drop.1 hd').resolve_right fun k => p.other_ne k.1)
  · have hpd := hp.partner d k1 k2 k3
    have e₁ : pair d = pair c ↔ d = c :=
      ⟨fun k => by rw [← hpd.2.2.2, k, hpc.2.2.2], fun k => by rw [k]⟩
    have e₂ : pair d = c ↔ d = pair c :=
      ⟨fun k => by rw [← k, hpd.2.2.2], fun k => by rw [k, hpc.2.2.2]⟩
    rw [hlen, hlen, ha.level d k1 k2 k3]
    simp only [e₁, e₂]
    omega
  · have hev := ha.even d k1 k2 k3 k4
    have hh := (hn.fits.drop (p := p) hl).height d
    rw [hlen] at hh ⊢
    have e : d = c ↔ d = pair c :=
      ⟨fun k => by rw [← k, k4], fun k => by rw [← hpc.2.2.2, ← k, k4]⟩
    by_cases k : d = c
    · rw [ite_eq_left k, ite_eq_left (e.1 k)] at hh ⊢
      omega
    · rw [ite_eq_right k, ite_eq_right fun k' => k (e.2 k')] at hh ⊢
      omega
  · rw [length_drop_ne _ _ (Ne.symm hpc.2.2.1), length_drop_ne _ _ (Ne.symm h2)]; exact ha.spare hx

/-- The spare cell is used up, and the opponent plays in the spare column again: the answer goes on top. -/
theorem Around.round_spare (hp : Pairs w m x pair) (ha : Around w h m x pair p v b)
    (hx : b.Legal w h x) (hs : ¬v.Legal (m + 3) h (m + 2)) :
    Near w h m x pair p v (b.drop p.other x) ∧ (b.drop p.other x).Legal w h x ∧
      Around w h m x pair p v ((b.drop p.other x).drop p x) := by
  have hout := hp.outside
  have h1 := ha.spare hx.1
  have h2 := hx.2
  have h3 : h - (v (m + 2)).length = 0 := by
    simp only [Board.Legal, not_and, Nat.not_lt] at hs
    have := hs (by omega)
    omega
  have hl : (b.drop p.other x).Legal w h x := ⟨hx.1, by rw [length_drop_same]; omega⟩
  have key : ∀ q₁ q₂ d, d ≠ x → ((b.drop q₁ x).drop q₂ x) d = b d := fun q₁ q₂ d hd => by
    rw [Board.drop_ne _ _ hd, Board.drop_ne _ _ hd]
  -- all other columns are as before
  have hap : ∀ (b' : Board), (∀ d, d ≠ x → b' d = b d) → ∀ d r, m ≤ d → d < w → d ≠ x → pair d ≠ d →
      b'.Has p.other d r → ¬b'.Has p.other (pair d) r := by
    intro b' hb' d r k1 k2 k3 k4
    unfold Board.Has
    rw [hb' d k3, hb' _ (hp.partner d k1 k2 k3).2.2.1]
    exact ha.apart d r k1 k2 k3 k4
  refine ⟨?_, hl, ?_⟩
  · exact { fits := ha.fits.drop hx, small := ha.small, edge := ha.edge, wall := ha.wall
            inside := fun d hd => by rw [Board.drop_ne _ _ (by omega)]; exact ha.inside d hd
            apart := hap _ fun d hd => Board.drop_ne _ _ hd }
  · exact { fits := (ha.fits.drop hx).drop hl, small := ha.small, used := ha.used, edge := ha.edge
            wall := ha.wall
            inside := fun d hd => by rw [key _ _ d (by omega)]; exact ha.inside d hd
            spare := fun _ => by rw [length_drop_same, length_drop_same]; omega
            apart := hap _ (key _ _)
            level := fun d k1 k2 k3 => by
              rw [key _ _ _ k3, key _ _ _ (hp.partner d k1 k2 k3).2.2.1]; exact ha.level d k1 k2 k3
            even := fun d k1 k2 k3 => by rw [key _ _ _ k3]; exact ha.even d k1 k2 k3 }

end

/-- **If `p` reaches the goal on the small board, then also on the large one.** If the goal is only not to
lose, the number of empty cells on the small board has to be even. -/
theorem around_holds {w h m x : Nat} {win : Bool} {pair : Nat → Nat} {p : Player} (h3 : h ≤ 3)
    (hp : Pairs w m x pair) : ∀ (n : Nat) (v b : Board), empties h b w = n → Around w h m x pair p v b →
      (win = false → empties h v (m + 3) % 2 = 0) → ¬v.Four (m + 3) h p.other →
      Holds (m + 3) h win p v → Holds w h win p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v b hn ha he h4 hv
    obtain ⟨hroom, hround⟩ := hv.round he
    refine Holds.step (fun hw => ?_) fun c hc => ?_
    · obtain ⟨c₀, h₀⟩ := hroom hw
      obtain ⟨d, hd, _⟩ := ha.to_large hp h₀
      exact ⟨d, hd⟩
    · have key : ∀ (v' : Board) (d : Nat), (b.drop p.other c).Legal w h d →
          Around w h m x pair p v' ((b.drop p.other c).drop p d) →
          (win = false → empties h v' (m + 3) % 2 = 0) → ¬v'.Four (m + 3) h p.other →
          (v'.Four (m + 3) h p ∨ Holds (m + 3) h win p v') →
          ((b.drop p.other c).drop p d).Four w h p ∨
            Holds w h win p ((b.drop p.other c).drop p d) := by
        intro v' d hd ha' he' k4 hw
        by_cases s4 : ((b.drop p.other c).drop p d).Four w h p
        · exact .inl s4
        · refine .inr (ih _ ?_ v' _ rfl ha' he' k4
            (hw.resolve_left fun k => s4 (ha'.toNear.our_line h3 k)))
          have := empties_drop (p := p.other) hc
          have := empties_drop (p := p) hd
          omega
      -- a move that happens on both boards
      have both_boards : ∀ c', v.Legal (m + 3) h c' →
          (∀ q, Around w h m x pair p (v.drop q c') (b.drop q c)) →
          ¬(b.drop p.other c).Four w h p.other ∧
            ((win = false ∧ ∀ d, ¬(b.drop p.other c).Legal w h d) ∨
              ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
                Holds w h win p ((b.drop p.other c).drop p d))) := by
        intro c' hc' hac
        obtain ⟨q4, d', hd', hw⟩ := hround c' hc'
        obtain ⟨d, hd, had⟩ := (hac p.other).to_large hp hd'
        have e₁ := empties_drop (p := p.other) hc'
        have e₂ := empties_drop (p := p) hd'
        exact ⟨fun k => q4 ((hac p.other).toNear.their_line h3 hp k), .inr ⟨d, hd,
          key _ d hd (had p) (fun k => by have := he k; omega) (not_four_other q4) hw⟩⟩
      by_cases hcm : c < m
      · -- a move in the window
        have hl : v.Legal (m + 3) h c := ⟨by omega, by rw [← ha.inside _ hcm]; exact hc.2⟩
        exact both_boards c hl fun q => ha.move hc hl (.inl ⟨hcm, rfl⟩) hp
      · by_cases hcx : c = x
        · subst hcx
          by_cases hs : v.Legal (m + 3) h (m + 2)
          · -- the spare cell
            exact both_boards _ hs fun q => ha.move hc hs (.inr ⟨rfl, rfl⟩) hp
          · obtain ⟨hn, hl, ha'⟩ := ha.round_spare hp hc hs
            exact ⟨fun k => h4 (hn.their_line h3 hp k), .inr ⟨c, hl, key v _ hl ha' he h4 (.inr hv)⟩⟩
        · -- an answer outside
          have hn := ha.theirs_outside hp hc (by omega) hcx
          obtain ⟨hl, ha'⟩ := ha.round_outside hp hc (by omega) hcx
          exact ⟨fun k => h4 (hn.their_line h3 hp k), .inr ⟨pair c, hl, key v _ hl ha' he h4 (.inr hv)⟩⟩

/-! ## A table for a position in the middle of a game -/

/-- Drop discs, one after the other. `true` stands for `p`, `false` for the opponent. -/
def Board.play (b : Board) (p : Player) : List (Bool × Nat) → Board
  | [] => b
  | d :: l => (b.drop (match d.1 with | true => p | false => p.other) d.2).play p l

/-- Does `f` hold for the three numbers of the position after these discs? -/
noncomputable def played (h : Nat) (f : Nat → Nat → Nat → Bool) (l : List (Bool × Nat)) :
    Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool) f
    (fun d _ more mine opp next =>
      let m := landing h next d.2
      both (some? m) (Bool.rec (more mine (Nat.lor opp m) (after next m))
        (more (Nat.lor mine m) opp (after next m)) d.1)) l

theorem played_sound {w h : Nat} {p : Player} {f : Nat → Nat → Nat → Bool} :
    ∀ (l : List (Bool × Nat)) (b : Board) (mine opp next : Nat), Shows w h p b mine opp next →
      played h f l mine opp next = true →
      ∃ mine' opp' next', Shows w h p (b.play p l) mine' opp' next' ∧ f mine' opp' next' = true := by
  intro l
  induction l with
  | nil => exact fun b mine opp next hs hf => ⟨mine, opp, next, hs, hf⟩
  | cons d l ih =>
    intro b mine opp next hs hf
    obtain ⟨who, c⟩ := d
    cases who with
    | true =>
      obtain ⟨hm, hf⟩ := both_iff.1 hf
      exact ih _ _ _ _ (hs.mine_moves ((landing_ne_zero hs).1 (some?_iff.1 hm))) hf
    | false =>
      obtain ⟨hm, hf⟩ := both_iff.1 hf
      exact ih _ _ _ _ (hs.opp_moves ((landing_ne_zero hs).1 (some?_iff.1 hm))) hf

/-- Does `t` have the position after the discs `l`, and does the opponent have no line there? -/
noncomputable def Table.position (w h : Nat) (l : List (Bool × Nat)) (t : Table) : Bool :=
  played h (fun mine opp next => both (Bool.not (four h opp)) 
    (t.find (Nat.mul w (Nat.add h 1)) (Nat.add mine next) mine opp next))
    l 0 0 (rows h 1 w)

theorem position_holds {w h : Nat} {win : Bool} {p : Player} {l : List (Bool × Nat)} {t : Table}
    (hf : t.position w h l = true) (ht : t.all (t.good w h win) = true) :
    ¬(Board.empty.play p l).Four w h p.other ∧ Holds w h win p (Board.empty.play p l) := by
  obtain ⟨mine, opp, next, hs, hf⟩ := played_sound _ _ _ _ _ (shows_empty w h p) hf
  obtain ⟨h4, hf⟩ := both_iff.1 hf
  have h4 : ¬(Board.empty.play p l).Four w h p.other := by
    rw [← hs.four_opp]
    simpa using h4
  exact ⟨h4, table_holds ht _ _ _ _ _ _ rfl hf hs h4⟩

/-! ## Two rows -/

/-- The small board after the first disc of each player. If the first player starts in column `x` of the
window, that's `some x`, and there's no spare cell. If they start outside, that's `none`. The second player
answers in column `c`. -/
def fightStart (m : Nat) (x : Option Nat) (c : Nat) : List (Bool × Nat) :=
  [(false, m), (false, m), (true, m + 1), (true, m + 1)] ++
    match x with
    | none => [(false, m + 2), (true, c)]
    | some x => [(false, m + 2), (true, m + 2), (false, x), (true, c)]

/-- With two rows, the second player wins the fight in a window of `m` columns at the left end of the board,
if the first discs are the ones in `fightStart`. -/
def Fight (m : Nat) (x : Option Nat) (c : Nat) : Prop :=
  ¬(Board.empty.play .second (fightStart m x c)).Four (m + 3) 2 .first ∧
    Holds (m + 3) 2 true .second (Board.empty.play .second (fightStart m x c))

theorem fight_of_table {m c w : Nat} {x : Option Nat} {t : Table} (hw : m + 3 = w)
    (hf : t.position w 2 (fightStart m x c) = true) (ht : t.all (t.good w 2 true) = true) :
    Fight m x c := by
  subst hw
  exact position_holds (p := .second) hf ht

theorem two_discs (x c d : Nat) : ((Board.empty.drop .first x).drop .second c) d =
    (if d = x then [.first] else []) ++ (if d = c then [.second] else []) := by
  by_cases e : d = c
  · subst e
    rw [Board.drop_same, ite_eq_left rfl]
    by_cases e' : d = x
    · subst e'
      rw [Board.drop_same, ite_eq_left rfl]
      rfl
    · rw [Board.drop_ne _ _ e', ite_eq_right e']
      rfl
  · rw [Board.drop_ne _ _ e, ite_eq_right e, List.append_nil]
    by_cases e' : d = x
    · subst e'
      rw [Board.drop_same, ite_eq_left rfl]
      rfl
    · rw [Board.drop_ne _ _ e', ite_eq_right e']
      rfl

/-- What the columns of the small board look like: the window as on the large one, and the three others. -/
theorem fight_columns {m c : Nat} {x : Option Nat} (hc : c < m) (hx : ∀ a, x = some a → a < m) :
    (∀ d, d < m → (Board.empty.play .second (fightStart m x c)) d =
      (if x = some d then [.first] else []) ++ (if d = c then [.second] else [])) ∧
    (Board.empty.play .second (fightStart m x c)) m = [.first, .first] ∧
    (Board.empty.play .second (fightStart m x c)) (m + 1) = [.second, .second] ∧
    ((Board.empty.play .second (fightStart m x c)) (m + 2)).length = (match x with | none => 1 | some _ => 2) ∧
    ∀ d, m + 3 ≤ d → (Board.empty.play .second (fightStart m x c)) d = [] := by
  cases x with
  | none =>
    simp only [fightStart, List.cons_append, List.nil_append, Board.play, Player.other, Board.drop, Board.empty]
    refine ⟨fun d hd => ?_, ?_, ?_, ?_, fun d hd => ?_⟩
    · have : d ≠ m ∧ d ≠ m + 1 ∧ d ≠ m + 2 ∧ c ≠ m ∧ c ≠ m + 1 ∧ c ≠ m + 2 := by omega
      by_cases e : d = c
      · subst e; simp [this]
      · simp [this, e]
    · have : m ≠ c := by omega
      simp [this]
    · have : m + 1 ≠ c := by omega
      simp [this]
    · have : m + 2 ≠ c := by omega
      simp [this]
    · have : d ≠ m ∧ d ≠ m + 1 ∧ d ≠ m + 2 ∧ d ≠ c := by omega
      simp [this]
  | some a =>
    have ha := hx a rfl
    simp only [fightStart, List.cons_append, List.nil_append, Board.play, Player.other, Board.drop, Board.empty]
    refine ⟨fun d hd => ?_, ?_, ?_, ?_, fun d hd => ?_⟩
    · have : d ≠ m ∧ d ≠ m + 1 ∧ d ≠ m + 2 ∧ c ≠ m ∧ c ≠ m + 1 ∧ c ≠ m + 2 ∧ a ≠ m ∧ a ≠ m + 1 ∧ a ≠ m + 2 := by
        omega
      by_cases e : d = c
      · subst e
        by_cases e' : d = a
        · subst e'; simp [this]
        · have : a ≠ d := Ne.symm e'
          simp [*]
      · by_cases e' : d = a
        · subst e'; simp [this, e]
        · have : a ≠ d := Ne.symm e'
          simp [*]
    · have : m ≠ c ∧ m ≠ a := by omega
      simp [this]
    · have : m + 1 ≠ c ∧ m + 1 ≠ a := by omega
      simp [this]
    · have : m + 2 ≠ c ∧ m + 2 ≠ a := by omega
      simp [this]
    · have : d ≠ m ∧ d ≠ m + 1 ∧ d ≠ m + 2 ∧ d ≠ c ∧ d ≠ a := by omega
      simp [this]

/-- The first player has started in column `a`, and the second player answers in column `c` of the window.
`x` is the spare column, or it's `w` if there's none. -/
theorem fight_around {m c w a x : Nat} {o : Option Nat} (hc : c < m) (ha : a < w) (hw : m + 2 ≤ w)
    (h : (o = none ∧ x = a ∧ m + 2 ≤ a) ∨ (o = some a ∧ x = w ∧ a < m)) :
    Around w 2 m x (partner w m x) .second (Board.empty.play .second (fightStart m o c))
      ((Board.empty.drop .first a).drop .second c) := by
  obtain ⟨win, edge, wall, last, more⟩ := fight_columns (x := o) hc (by
    rintro b rfl
    rcases h with ⟨h, _⟩ | ⟨h, _, h'⟩
    · simp at h
    · simp only [Option.some.injEq] at h
      omega)
  have hx : m + 2 ≤ x := by rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hp := pairs_partner (by omega) hx (w := w)
  -- there's nothing outside but the disc in the spare column
  have out : ∀ d, m ≤ d → d ≠ x → ((Board.empty.drop .first a).drop .second c) d = [] := by
    intro d hd hdx
    have h1 : d ≠ c := by omega
    have h2 : d ≠ a := by rcases h with ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> omega
    rw [two_discs, ite_eq_right h1, ite_eq_right h2]
    rfl
  have hla : Board.empty.Legal w 2 a := ⟨ha, by simp [Board.empty]⟩
  have hlc : (Board.empty.drop .first a).Legal w 2 c := by
    refine ⟨by omega, ?_⟩
    rw [length_drop]
    split <;> simp [Board.empty]
  refine { fits := ((fits_empty w 2).drop hla).drop hlc, small := ⟨more, fun d => ?_⟩,
           inside := fun d hd => ?_, edge := fun r hr => ?_, wall := fun r hr => ?_,
           apart := fun d r h1 _ h3 _ h5 => ?_, level := fun d h1 h2 h3 => ?_,
           even := fun d h1 _ h3 _ => ?_, spare := fun hxw => ?_, used := fun hxw => ?_ }
  · rcases Nat.lt_or_ge d m with hd | hd
    · rw [win d hd]
      split <;> split <;> simp
    · by_cases e₀ : d = m
      · rw [e₀, edge]; simp
      · by_cases e₁ : d = m + 1
        · rw [e₁, wall]; simp
        · by_cases e₂ : d = m + 2
          · rw [e₂, last]; split <;> simp
          · rw [more d (by omega)]; simp
  · rw [win d hd, two_discs]
    congr 1
    rcases h with ⟨rfl, _, h⟩ | ⟨rfl, _, _⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by simp)]
    · by_cases e : d = a
      · rw [ite_eq_left e, ite_eq_left (by rw [e])]
      · rw [ite_eq_right e, ite_eq_right (by simpa using Ne.symm e)]
  · unfold Board.Has
    rw [edge]
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
  · unfold Board.Has
    rw [wall]
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
  · unfold Board.Has at h5
    rw [out d h1 h3] at h5
    simp at h5
  · have hpd := hp.partner d h1 h2 h3
    rw [out d h1 h3, out _ hpd.1 hpd.2.2.1]
  · rw [out d h1 h3]
    rfl
  · rcases h with ⟨rfl, rfl, h⟩ | ⟨_, h, _⟩
    · rw [last, two_discs, ite_eq_left rfl, ite_eq_right (by omega)]
      rfl
    · omega
  · rcases h with ⟨_, h, _⟩ | ⟨rfl, _, _⟩
    · omega
    · rw [last]

/-- **The second player's answer in a window decides the game,** however wide the board is. -/
theorem fight_holds {m c w a : Nat} {o : Option Nat} (hf : Fight m o c) (hc : c < m) (ha : a < w)
    (hw : m + 2 ≤ w) (h : (o = none ∧ m + 2 ≤ a) ∨ (o = some a ∧ a < m)) :
    Holds w 2 true .second ((Board.empty.drop .first a).drop .second c) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact around_holds (by omega) (pairs_partner (by omega) h) _ _ _ rfl
      (fight_around hc ha hw (.inl ⟨rfl, rfl, h⟩)) (by simp) hf.1 hf.2
  · exact around_holds (by omega) (pairs_partner (by omega) hw) _ _ _ rfl
      (fight_around hc ha hw (.inr ⟨rfl, rfl, h⟩)) (by simp) hf.1 hf.2

/-- The second player wins if they have a good answer to every first disc on one half of the board. -/
theorem second_wins_of_answers {w : Nat} (hw : 0 < w)
    (H : ∀ a, a < w → w ≤ 2 * a + 1 → ∃ c, c < w ∧
      Holds w 2 true .second ((Board.empty.drop .first a).drop .second c)) : SecondWins w 2 := by
  have legal : ∀ a c, a < w → c < w → (Board.empty.drop .first a).Legal w 2 c := by
    intro a c _ hc
    refine ⟨hc, ?_⟩
    rw [length_drop]
    split <;> simp [Board.empty]
  have h0 : ∀ a, a < w → Board.empty.Legal w 2 a := fun a ha => ⟨ha, by simp [Board.empty]⟩
  have hh : Holds w 2 true .second .empty := by
    refine Holds.step (fun _ => ⟨0, h0 0 hw⟩) fun a ha => ⟨?_, .inr ?_⟩
    · show ¬(Board.empty.drop .first a).Four w 2 .first
      rw [four_flat (by omega) ((fits_empty w 2).drop ha)]
      rintro ⟨c, r, h4⟩
      have h1 := (has_drop.1 (h4 0 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      have h2 := (has_drop.1 (h4 1 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      omega
    · show ∃ d, (Board.empty.drop .first a).Legal w 2 d ∧ _
      have haw := ha.1
      by_cases hhalf : w ≤ 2 * a + 1
      · obtain ⟨c, hc, hw⟩ := H a haw hhalf
        exact ⟨c, legal a c haw hc, .inr hw⟩
      · -- the mirror image
        obtain ⟨c, hc, hw'⟩ := H (w - 1 - a) (by omega) (by omega)
        refine ⟨w - 1 - c, legal a _ haw (by omega), .inr ?_⟩
        have hl := legal (w - 1 - a) c (by omega) hc
        have e : (Board.empty.drop .first a).drop .second (w - 1 - c) =
            flip w ((Board.empty.drop .first (w - 1 - a)).drop .second c) := by
          have e1 : Board.empty.drop .first a = flip w (Board.empty.drop .first (w - 1 - a)) := by
            have : Board.empty = flip w Board.empty := by
              funext d
              unfold flip Board.empty
              split <;> rfl
            conv => lhs; rw [this]
            rw [drop_flip haw]
          rw [e1, drop_flip (by omega), show w - 1 - (w - 1 - c) = c by omega]
        rw [show ((Board.empty.drop Player.second.other a).drop .second (w - 1 - c)) =
          (Board.empty.drop .first a).drop .second (w - 1 - c) from rfl, e,
          holds_flip (((fits_empty w 2).drop (h0 _ (by omega))).drop hl)]
        exact hw'
  rw [secondWins_iff, ← empties_empty 2 w]
  exact hh

/-- **On a board with two rows and 22 columns or more, the second player wins,** if they win three fights:
in a window of 11 columns with the first disc of the game outside, and in windows of 12 and of 13 columns with
the first disc in the last column. -/
theorem second_wins_of_fights {w c₁ c₂ c₃ : Nat} (hw : 22 ≤ w) (h₁ : c₁ < 11) (h₂ : c₂ < 12) (h₃ : c₃ < 13)
    (f₁ : Fight 11 none c₁) (f₂ : Fight 12 (some 11) c₂) (f₃ : Fight 13 (some 12) c₃) : SecondWins w 2 := by
  refine second_wins_of_answers (by omega) fun a ha hhalf => ?_
  by_cases e₁ : a = 11
  · subst e₁
    exact ⟨c₂, by omega, fight_holds f₂ h₂ ha (by omega) (.inr ⟨rfl, by omega⟩)⟩
  · by_cases e₂ : a = 12
    · subst e₂
      exact ⟨c₃, by omega, fight_holds f₃ h₃ ha (by omega) (.inr ⟨rfl, by omega⟩)⟩
    · exact ⟨c₁, by omega, fight_holds f₁ h₁ ha (by omega) (.inl ⟨rfl, by omega⟩)⟩

end Connect4
