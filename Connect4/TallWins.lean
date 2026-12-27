import Connect4.Towers

/-!
# Wins for all heights at once: the checker

A table has the positions of `Connect4/Towers.lean` with the opponent to move, and `p`'s answers. If the checker says yes to every entry (`Table.goodWin`),
`p` wins from there at every height (`towers_holds`).
-/

namespace Connect4

local infixl:60 " &. " => Nat.land
local infixl:55 " |. " => Nat.lor
local infixl:58 " ^. " => Nat.xor
local infixl:75 " <<. " => Nat.shiftLeft
local infixl:75 " >>. " => Nat.shiftRight

/-! ## The checker -/

/-- Is this position, with the opponent to move, won for `p`? Of the kinds, `0` means that it's in the table, `1` that its mirror image is, and
from `2` on that `p` answers on top from here on, with the steady columns `kind - 2`. -/
noncomputable def settledWin (w k H : Nat) (t : Table) (kind mine opp next : Nat) : Bool :=
  let n := Nat.mul w (Nat.add H 1)
  Nat.rec (motive := fun _ => Bool) (t.find n (Nat.add mine next) mine opp next)
    (fun kind _ => Nat.rec (motive := fun _ => Bool)
      (let mm := mirror H w mine
       let mn := mirror H w next
       t.find n (Nat.add mm mn) mm (mirror H w opp) mn)
      (fun c _ => steadyTall w k H mine opp next c) kind) kind

/-- Is the reply `q` good? It's `p`'s turn. `q` has 5 bits for the column, and the rest is the kind of position it leads to. If the lowest `k`
cells of the column are taken, `p` drops a disc somewhere above them, which needs an odd number of empty cells there. -/
noncomputable def replyWin (w k H : Nat) (t : Table) (mine opp next q : Nat) : Bool :=
  let d := Nat.mod q 32
  let kind := Nat.div q 32
  let m := next &. column H k d
  pick (some? m) (settledWin w k H t kind (mine |. m) opp (move next m (m <<. 1))) <|
  let m := next &. cell H (Nat.add k 1) d
  both (some? m) (settledWin w k H t kind mine opp (move next m (m >>. 1)))

/-- Check one position of the table. In the replies, the first 16 bits say how many bits each of them takes. If the opponent moves into row
`k - 1`, `p` answers on top. -/
noncomputable def entryWin (w k H : Nat) (t : Table) (mine opp next replies : Nat) : Bool :=
  let wins := winning H mine &. rows H k w
  let size := Nat.mod replies 65536
  let replies := Nat.div replies 65536
  both (quietTall w k H mine opp) <|
  both (some? (next &. (rows H k w |. ((rows H (Nat.add k 1) w ^. rows H k w) <<. 1)))) <|
  columns (fun c =>
    let q := Nat.mod (replies >>. (Nat.mul size c)) (Nat.pow 2 size)
    let m := next &. column H k c
    pick (some? m)
      (let opp' := opp |. m
       both (quietTall w k H mine opp') <|
       pick (some? (m &. cell H (Nat.sub k 1) c))
         (pick (some? (wins &. (next ^. m))) true (settledWin w k H t q mine opp' (move next m (m <<. 2))))
         (let next' := move next m (m <<. 1)
          pick (some? (wins &. next')) true (replyWin w k H t mine opp' next' q)))
      (let m := next &. cell H (Nat.add k 1) c
       pick (some? m)
         (pick (some? (wins &. next)) true (replyWin w k H t mine opp (move next m (m <<. 1)) q)) true)) w

/-- Check one entry of the table `t`. `H` has to be `k + 3`. -/
noncomputable def Table.goodWin (w k H : Nat) (t : Table) (x : Nat) : Bool :=
  let n := Nat.mul w (Nat.add H 1)
  entryWin w k H t (field n x 0) (field n x 1) (field n x 2) (x >>. Nat.mul n 3)

/-! ## Moves -/

section moves

variable {w k h : Nat} {p : Player} {b : Board} {mine opp next c m : Nat}

/-- How the columns stand after a disc of `p`. -/
theorem stand_mine {c x : Nat} (hc : (b c).length < h) :
    stand k h p (b.drop p c) x = if x = c then
      (if (b c).length + 1 < k then (b c).length + 1 else if (b c).length + 1 < h then k + (h - (b c).length - 1) % 2 else k)
      else stand k h p b x := by
  by_cases e : x = c
  · subst e
    rw [ite_eq_left rfl]
    unfold stand
    rw [length_drop_same]
    by_cases h1 : (b x).length + 1 < k
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (b x).length + 1 < h
      · rw [ite_eq_left h2, ite_eq_left h2, Nat.sub_sub]
      · have : ¬(b.drop p x).Has p.other x (h - 1) := fun hh => by
          rcases has_drop.1 hh with hh | ⟨h3, _⟩
          · have := hh.lt; omega
          · exact p.other_ne h3
        rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right this]
  · rw [ite_eq_right e]
    exact stand_congr (Board.drop_ne _ _ e)

/-- How the columns stand after a disc of the opponent. -/
theorem stand_theirs {c x : Nat} (hc : (b c).length < h) :
    stand k h p (b.drop p.other c) x = if x = c then
      (if (b c).length + 1 < k then (b c).length + 1 else if (b c).length + 1 < h then k + (h - (b c).length - 1) % 2 else k + 2)
      else stand k h p b x := by
  by_cases e : x = c
  · subst e
    rw [ite_eq_left rfl]
    unfold stand
    rw [length_drop_same]
    by_cases h1 : (b x).length + 1 < k
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (b x).length + 1 < h
      · rw [ite_eq_left h2, ite_eq_left h2, Nat.sub_sub]
      · have : (b.drop p.other x).Has p.other x (h - 1) := has_drop.2 (.inr ⟨rfl, rfl, by omega⟩)
        rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left this]
  · rw [ite_eq_right e]
    exact stand_congr (Board.drop_ne _ _ e)

theorem has_top_drop {q q' : Player} {c x : Nat} (hx : k ≤ (b x).length) (hk : 1 ≤ k) :
    (b.drop q c).Has q' x (k - 1) ↔ b.Has q' x (k - 1) := by
  rw [has_drop]
  refine ⟨fun h => h.resolve_right fun ⟨_, h1, h2⟩ => ?_, .inl⟩
  subst h1
  omega

/-- `p` drops a disc in the lowest `k` rows. -/
theorem Towers.mine_drops (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0)
    (hc : c < w) (hl : (b c).length < k) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Towers w k h p (b.drop p c) (mine ||| m) opp (move next m (m <<< 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine x r hr := by
    rw [Nat.testBit_or, Bool.or_eq_true, ht.mine x r hr, hm, bit_inj hr (by omega), has_drop]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h1, .inl h2⟩
      · exact ⟨hl, .inr ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr h2
  opp x r hr := by
    rw [ht.opp x r hr, has_drop]
    simp [p.other_ne]
  next := by
    refine testBit_move (r := (b c).length + 1) (l := stand k h p b) ht.next (by rw [stand_low hl]; exact hm) (testBit_shl_one_bit hm) hc
      (by have := stand_le (k := k) (h := h) (p := p) (b := b) (c := c); omega) (by omega) (by rw [stand_low hl]; omega)
      (fun x hx => by rw [stand_mine (by omega), ite_eq_right hx]) ?_
    rw [stand_mine (by omega), ite_eq_left rfl]
    split
    · rfl
    · rw [ite_eq_left (by omega)]; omega
  above x r hr hx := by
    obtain ⟨s, hs, hh⟩ := ht.above x r hr ((has_drop.1 hx).resolve_right fun h => p.other_ne h.1)
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  even x h1 := by
    by_cases e : x = c
    · subst e
      have hlen := h1.lt
      rw [length_drop_same] at hlen ⊢
      refine ⟨by omega, fun h2 => ?_⟩
      have := h2.lt
      rw [length_drop_same] at this
      omega
    · rw [length_drop_ne _ _ e]
      have h1 := (has_drop.1 h1).resolve_right fun h => e h.2.1
      exact ⟨(ht.even x h1).1, fun h2 => (ht.even x h1).2 ((has_drop.1 h2).resolve_right fun h => e h.2.1)⟩

/-- The opponent drops a disc in the lowest `k` rows, and there is room for a disc on it below row `k`. -/
theorem Towers.opp_drops (ht : Towers w k h p b mine opp next) (hkh : k + 2 ≤ h) (hc : c < w) (hl : (b c).length + 1 < k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Towers w k h p (b.drop p.other c) mine (opp ||| m) (move next m (m <<< 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_drop]
    simp [p.ne_other]
  opp x r hr := by
    rw [Nat.testBit_or, Bool.or_eq_true, ht.opp x r hr, hm, bit_inj hr (by omega), has_drop]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h1, .inl h2⟩
      · exact ⟨by omega, .inr ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr h2
  next := by
    refine testBit_move (r := (b c).length + 1) (l := stand k h p b) ht.next (by rw [stand_low (by omega)]; exact hm) (testBit_shl_one_bit hm) hc
      (by have := stand_le (k := k) (h := h) (p := p) (b := b) (c := c); omega) (by omega) (by rw [stand_low (by omega)]; omega)
      (fun x hx => by rw [stand_theirs (by omega), ite_eq_right hx]) ?_
    rw [stand_theirs (by omega), ite_eq_left rfl, ite_eq_left hl]
  above x r hr hx := by
    rcases has_drop.1 hx with hx | ⟨_, rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
    · omega
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      rw [length_drop_same] at h1
      omega
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  even x h1 := by
    have h1 := (has_drop.1 h1).resolve_right fun h => p.ne_other h.1
    have hne : x ≠ c := fun e => by have := h1.lt; rw [e] at this; omega
    rw [length_drop_ne _ _ hne]
    exact ⟨(ht.even x h1).1, fun h2 => (ht.even x h1).2 ((has_drop.1 h2).resolve_right fun h => p.ne_other h.1)⟩

/-- The opponent drops a disc into row `k - 1`, and `p` answers on top. -/
theorem Towers.opp_top (ht : Towers w k h p b mine opp next) (hkh : k + 2 ≤ h) (hpar : (h - k) % 2 = 0)
    (hc : c < w) (hl : (b c).length + 1 = k) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) :
    Towers w k h p ((b.drop p.other c).drop p c) mine (opp ||| m) (move next m (m <<< 2)) where
  fits := (ht.fits.drop ⟨hc, by omega⟩).drop ⟨hc, by rw [length_drop_same]; omega⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_mine]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
      · exact ⟨h1, h2⟩
      · rw [length_drop_same] at h2
        omega
  opp x r hr := by
    rw [Nat.testBit_or, Bool.or_eq_true, ht.opp x r hr, hm, bit_inj hr (by omega), has_theirs]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h1, .inl h2⟩
      · exact ⟨by omega, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr h2
  next := by
    refine testBit_move (r := (b c).length + 2) (l := stand k h p b) ht.next (by rw [stand_low (by omega)]; exact hm) (testBit_shl_one_bit hm) hc
      (by have := stand_le (k := k) (h := h) (p := p) (b := b) (c := c); omega) (by omega) (by rw [stand_low (by omega)]; omega)
      (fun x hx => by rw [stand_mine (by rw [length_drop_same]; omega), ite_eq_right hx, stand_theirs (by omega), ite_eq_right hx]) ?_
    rw [stand_mine (by rw [length_drop_same]; omega), ite_eq_left rfl, length_drop_same, ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  above x r hr hx := by
    rcases has_theirs.1 hx with hx | ⟨rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
    · omega
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
  even x h1 := by
    have hne : x ≠ c := by
      rintro rfl
      rcases has_mine.1 h1 with h1 | ⟨_, h1⟩
      · have := h1.lt; omega
      · rw [length_drop_same] at h1; omega
    rw [length_drop_ne _ _ hne, length_drop_ne _ _ hne]
    have h1 := (has_mine.1 h1).resolve_right fun h => hne h.1
    exact ⟨(ht.even x h1).1, fun h2 => (ht.even x h1).2 ((has_mine.1 h2).resolve_right fun h => hne h.1)⟩

/-- The opponent drops a disc above row `k`, and `p` answers on top: nothing changes. -/
theorem Towers.opp_above (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) (hc : c < w)
    (hl : k ≤ (b c).length) (hh : (b c).length + 1 < h) :
    Towers w k h p ((b.drop p.other c).drop p c) mine opp next where
  fits := (ht.fits.drop ⟨hc, by omega⟩).drop ⟨hc, by rwa [length_drop_same]⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_mine]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
      · exact ⟨h1, h2⟩
      · rw [length_drop_same] at h2
        omega
  opp x r hr := by
    rw [ht.opp x r hr, has_theirs]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨rfl, h2⟩⟩
      · exact ⟨h1, h2⟩
      · omega
  next x r hr := by
    rw [ht.next x r hr, stand_mine (by rw [length_drop_same]; omega)]
    by_cases e : x = c
    · subst e
      rw [ite_eq_left rfl, stand_high hl (by omega), length_drop_same, ite_eq_right (by omega)]
      split <;> omega
    · rw [ite_eq_right e, stand_theirs (by omega), ite_eq_right e]
  above x r hr hx := by
    rcases has_theirs.1 hx with hx | ⟨rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
    · obtain ⟨s, hs, hh⟩ := ht.top x hl (by omega)
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_mine.2 (.inl hh)⟩
  even x h1 := by
    have h1 : b.Has p x (k - 1) := (has_mine.1 h1).resolve_right fun ⟨_, h⟩ => by rw [length_drop_same] at h; omega
    have h2 := ht.even x h1
    by_cases e : x = c
    · subst e
      rw [length_drop_same, length_drop_same]
      exact ⟨by omega, fun h3 => h2.2 ((has_mine.1 h3).resolve_right fun ⟨_, h⟩ => by rw [length_drop_same] at h; omega)⟩
    · rw [length_drop_ne _ _ e, length_drop_ne _ _ e]
      exact ⟨h2.1, fun h3 => h2.2 ((has_mine.1 h3).resolve_right fun h => e h.1)⟩

/-- The opponent takes the last cell of a column. -/
theorem Towers.opp_last (ht : Towers w k h p b mine opp next) (hkh : k + 2 ≤ h) (hc : c < w) (hl : k ≤ (b c).length)
    (hh : (b c).length + 1 = h) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (k + 1)) :
    Towers w k h p (b.drop p.other c) mine opp (move next m (m <<< 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_drop]
    simp [p.ne_other]
  opp x r hr := by
    rw [ht.opp x r hr, has_drop]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨_, rfl, h2⟩⟩
      · exact ⟨h1, h2⟩
      · omega
  next := by
    have e : stand k h p b c = k + 1 := by rw [stand_high hl (by omega)]; omega
    refine testBit_move (r := k + 2) (l := stand k h p b) ht.next (by rw [e]; exact hm) (testBit_shl_one_bit hm) hc
      (by omega) (by omega) (by rw [e]; omega) (fun x hx => by rw [stand_theirs (by omega), ite_eq_right hx]) ?_
    rw [stand_theirs (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
  above x r hr hx := by
    rcases has_drop.1 hx with hx | ⟨_, rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
    · obtain ⟨s, hs, hh⟩ := ht.top x hl (by omega)
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      rw [length_drop_same] at h2
      omega
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  even x h1 := by
    have h1 := (has_drop.1 h1).resolve_right fun h => p.ne_other h.1
    have h2 := ht.even x h1
    have hne : x ≠ c := by rintro rfl; omega
    rw [length_drop_ne _ _ hne]
    exact ⟨h2.1, fun h3 => h2.2 ((has_drop.1 h3).resolve_right fun h => p.ne_other h.1)⟩

/-- `p` drops a disc above row `k` in a column with an odd number of empty cells. -/
theorem Towers.mine_above (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) (hc : c < w)
    (hl : k ≤ (b c).length) (hh : (h - (b c).length) % 2 = 1) (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (k + 1)) :
    Towers w k h p (b.drop p c) mine opp (move next m (m >>> 1)) where
  fits := ht.fits.drop ⟨hc, by omega⟩
  mine x r hr := by
    rw [ht.mine x r hr, has_drop]
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | ⟨_, rfl, h2⟩⟩
      · exact ⟨h1, h2⟩
      · omega
  opp x r hr := by
    rw [ht.opp x r hr, has_drop]
    simp [p.other_ne]
  next := by
    have e : stand k h p b c = k + 1 := by rw [stand_high hl (by omega)]; omega
    refine testBit_move (r := k) (l := stand k h p b) ht.next (by rw [e]; exact hm) (testBit_shr_one_bit hm) hc
      (by omega) (by omega) (by rw [e]; omega) (fun x hx => by rw [stand_mine (by omega), ite_eq_right hx]) ?_
    rw [stand_mine (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
    split <;> omega
  above x r hr hx := by
    obtain ⟨s, hs, hh⟩ := ht.above x r hr ((has_drop.1 hx).resolve_right fun h => p.other_ne h.1)
    exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  top x h1 h2 := by
    by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [length_drop_ne _ _ e] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top x h1 h2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  even x h1 := by
    have h1 : b.Has p x (k - 1) := (has_drop.1 h1).resolve_right fun ⟨_, h, h'⟩ => by subst h; omega
    have h2 := ht.even x h1
    have hne : x ≠ c := by rintro rfl; omega
    rw [length_drop_ne _ _ hne]
    exact ⟨h2.1, fun h3 => h2.2 ((has_drop.1 h3).resolve_right fun h => hne h.2.1)⟩

/-- The mirror image. -/
theorem Towers.flip (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) :
    Towers w k h p (Connect4.flip w b) (mirror (k + 3) w mine) (mirror (k + 3) w opp) (mirror (k + 3) w next) where
  fits := fits_flip ht.fits
  mine x r hr := by
    rw [testBit_mirror hr, ht.mine _ _ hr, has_flip]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  opp x r hr := by
    rw [testBit_mirror hr, ht.opp _ _ hr, has_flip]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  next x r hr := by
    rw [testBit_mirror hr, ht.next _ _ hr]
    have key : ∀ x, x < w → stand k h p (Connect4.flip w b) x = stand k h p b (w - 1 - x) := fun x hx =>
      stand_congr (flip_lt b hx)
    constructor
    · rintro ⟨hc, _, e⟩
      exact ⟨hc, by rw [key x hc]; exact e⟩
    · rintro ⟨hc, e⟩
      exact ⟨hc, by omega, by rwa [key x hc] at e⟩
  above x r hr hx := by
    obtain ⟨h1, h2⟩ := has_flip.1 hx
    obtain ⟨s, hs, hh⟩ := ht.above _ _ hr h2
    exact ⟨s, hs, has_flip.2 ⟨h1, hh⟩⟩
  top x h1 h2 := by
    by_cases hx : x < w
    · rw [flip_lt _ hx] at h1 h2 ⊢
      obtain ⟨s, hs, hh⟩ := ht.top _ h1 h2
      exact ⟨s, hs, has_flip.2 ⟨hx, hh⟩⟩
    · rw [flip_ge b (by omega)] at h1
      simp only [List.length_nil] at h1
      omega
  even x h1 := by
    obtain ⟨hx, h1⟩ := has_flip.1 h1
    rw [flip_lt _ hx]
    exact ⟨(ht.even _ h1).1, fun h2 => (ht.even _ h1).2 (has_flip.1 h2).2⟩

end moves

/-! ## The checker is right -/

section sound

variable {w k h : Nat} {p : Player} {b : Board} {mine opp next c m : Nat}

/-- A free cell below row `k`. -/
theorem Towers.low_bit (ht : Towers w k h p b mine opp next) (hm : next &&& column (k + 3) k c ≠ 0) :
    c < w ∧ (b c).length < k ∧ ∀ i, (next &&& column (k + 3) k c).testBit i = true ↔ i = bit (k + 3) c (b c).length := by
  have key : ∀ x r, r ≤ k + 3 → ((next &&& column (k + 3) k c).testBit (bit (k + 3) x r) = true ↔
      x = c ∧ r = (b c).length ∧ c < w ∧ (b c).length < k) := by
    intro x r hr
    rw [Nat.testBit_and, Bool.and_eq_true, ht.next x r hr, testBit_column (by omega) hr]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl, h3⟩
      by_cases hl : (b x).length < k
      · exact ⟨rfl, by rwa [stand_low hl] at h2, h1, hl⟩
      · have := stand_ge (h := h) (p := p) (Nat.not_lt.1 hl)
        omega
    · rintro ⟨rfl, h1, h2, h3⟩
      exact ⟨⟨h2, by rw [stand_low h3]; exact h1⟩, rfl, by omega⟩
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hm
  obtain ⟨x, r, hr, rfl⟩ := exists_bit (k + 3) i
  obtain ⟨_, _, h1, h2⟩ := (key x r hr).1 hi
  refine ⟨h1, h2, fun i => ?_⟩
  obtain ⟨x, r, hr, rfl⟩ := exists_bit (k + 3) i
  rw [key x r hr, bit_inj hr (by omega)]
  simp [h1, h2]

theorem Towers.low_ne_zero (ht : Towers w k h p b mine opp next) (hc : c < w) (hl : (b c).length < k) :
    next &&& column (k + 3) k c ≠ 0 := by
  rw [ne_zero_iff]
  refine ⟨bit (k + 3) c (b c).length, ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, ht.next _ _ (by omega), testBit_column (by omega) (by omega), stand_low hl]
  exact ⟨⟨hc, rfl⟩, rfl, hl⟩

/-- A full column has row `k` or `k + 2`. -/
theorem stand_full (hl : k ≤ (b c).length) (hh : h ≤ (b c).length) : stand k h p b c = k ∨ stand k h p b c = k + 2 := by
  unfold stand
  rw [ite_eq_right (Nat.not_lt.2 hl), ite_eq_right (Nat.not_lt.2 hh)]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- An odd number of empty cells above row `k`. -/
theorem Towers.high_bit (ht : Towers w k h p b mine opp next) (hm : next &&& cell (k + 3) (k + 1) c ≠ 0) :
    c < w ∧ k ≤ (b c).length ∧ (h - (b c).length) % 2 = 1 ∧
      ∀ i, (next &&& cell (k + 3) (k + 1) c).testBit i = true ↔ i = bit (k + 3) c (k + 1) := by
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hm
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_cell] at hi
  obtain ⟨h1, rfl⟩ := hi
  have h2 := (ht.next c (k + 1) (by omega)).1 h1
  have h3 : k ≤ (b c).length := Nat.le_of_not_lt fun h => by rw [stand_low h] at h2; omega
  have h4 : (b c).length < h := Nat.lt_of_not_le fun h => by have := stand_full (p := p) h3 h; omega
  rw [stand_high h3 h4] at h2
  refine ⟨h2.1, h3, by omega, fun i => ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_cell]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨h1, rfl⟩

theorem Towers.high_ne_zero (ht : Towers w k h p b mine opp next) (hc : c < w) (hl : k ≤ (b c).length)
    (hh : (h - (b c).length) % 2 = 1) : next &&& cell (k + 3) (k + 1) c ≠ 0 := by
  rw [ne_zero_iff]
  refine ⟨bit (k + 3) c (k + 1), ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, ht.next _ _ (by omega), testBit_cell, stand_high hl (by omega)]
  exact ⟨⟨hc, by omega⟩, rfl⟩

/-- The numbers for a board on which it's `p`'s turn. -/
theorem Towers.mine_bits (ht : Towers w k h p b mine opp next) (c : Nat) : ∀ x r, r ≤ k + 3 →
    (mine.testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p x r) := by
  intro x r hr
  rw [ht.mine x r hr, has_drop]
  simp [p.ne_other]

theorem Towers.opp_bits_low (ht : Towers w k h p b mine opp next) (hl : (b c).length < k)
    (hm : ∀ i, m.testBit i = true ↔ i = bit (k + 3) c (b c).length) : ∀ x r, r ≤ k + 3 →
    ((opp ||| m).testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p.other x r) := by
  intro x r hr
  rw [Nat.testBit_or, Bool.or_eq_true, ht.opp x r hr, hm, bit_inj hr (by omega), has_drop]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h1, .inl h2⟩
    · exact ⟨hl, .inr ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨h1, h2 | ⟨_, h2⟩⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr h2

theorem Towers.opp_bits_high (ht : Towers w k h p b mine opp next) (hl : k ≤ (b c).length) : ∀ x r, r ≤ k + 3 →
    (opp.testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p.other x r) := by
  intro x r hr
  rw [ht.opp x r hr, has_drop]
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
  · rintro ⟨h1, h2 | ⟨_, rfl, h2⟩⟩
    · exact ⟨h1, h2⟩
    · omega

/-- The opponent's disc has completed no line, if `quietTall` says so for the new numbers. -/
theorem Towers.quiet (ht : Towers w k h p b mine opp next) (hk : 1 ≤ k) (hc : b.Legal w h c) {opp' : Nat}
    (hopp : ∀ x r, r ≤ k + 3 → (opp'.testBit (bit (k + 3) x r) = true ↔ r < k ∧ (b.drop p.other c).Has p.other x r))
    (hp : ¬(b.drop p.other c).Four w h p) (hq : quietTall w k (k + 3) mine opp' = true) : ¬(b.drop p.other c).Four w h p.other := by
  refine quietTall_sound hk (ht.fits.drop hc) (ht.mine_bits c) hopp (fun x r hr hx => ?_) (fun x h1 h2 => ?_) hp hq
  · rcases has_drop.1 hx with hx | ⟨_, rfl, rfl⟩
    · obtain ⟨s, hs, hh⟩ := ht.above x r hr hx
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
    · obtain ⟨s, hs, hh⟩ := ht.top x hr hc.2
      exact ⟨s, hs, has_drop.2 (.inl hh)⟩
  · exact (ht.even x ((has_drop.1 h1).resolve_right fun h => p.ne_other h.1)).2 ((has_drop.1 h2).resolve_right fun h => p.ne_other h.1)

/-- What `settledWin` says is true, if the table is good for boards with fewer empty cells. -/
theorem settledWin_sound {t : Table} {kind n : Nat} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
      Towers w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h true p b')
    (hn : empties h b w < n) (ht : Towers w k h p b mine opp next) (hp : ¬b.Four w h p) (hq : ¬b.Four w h p.other)
    (hs : settledWin w k (k + 3) t kind mine opp next = true) : Holds w h true p b := by
  match kind with
  | 0 => exact hrec b _ _ _ _ hn hs ht hp hq
  | 1 =>
    refine (holds_flip ht.fits).1 (hrec _ _ _ _ _ (by rwa [empties_flip]) hs (ht.flip hk) ?_ ?_)
    · exact fun h4 => hp h4.flip
    · exact fun h4 => hq h4.flip
  | kind + 2 => exact steadyTall_holds hk hpar hkh ht hs hp hq

/-- A good reply is one after which `p` has won, or wins. -/
theorem replyWin_sound {t : Table} {q n : Nat} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
      Towers w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h true p b')
    (hn : empties h b w ≤ n) (ht : Towers w k h p b mine opp next) (hq : ¬b.Four w h p.other)
    (hr : replyWin w k (k + 3) t mine opp next q = true) :
    ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h true p (b.drop p d)) := by
  have fin : ∀ d mine' next', b.Legal w h d → Towers w k h p (b.drop p d) mine' opp next' →
      settledWin w k (k + 3) t (Nat.div q 32) mine' opp next' = true →
      ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h true p (b.drop p d)) := by
    intro d mine' next' hd ht' hs
    refine ⟨d, hd, ?_⟩
    by_cases h4 : (b.drop p d).Four w h p
    · exact .inl h4
    · have := empties_drop (p := p) hd
      exact .inr (settledWin_sound hk hpar hkh hrec (by omega) ht' h4 (not_four_other hq) hs)
  simp only [replyWin, pick_iff, both_iff, some?_iff, land_eq, lor_eq, shl_eq, shr_eq, Nat.add_eq] at hr
  rcases hr with ⟨hm, hs⟩ | ⟨_, hm, hs⟩
  · obtain ⟨hd, hl, hbit⟩ := ht.low_bit hm
    exact fin _ _ _ ⟨hd, by omega⟩ (ht.mine_drops hk hkh hpar hd hl hbit) hs
  · obtain ⟨hd, hl, hodd, hbit⟩ := ht.high_bit hm
    exact fin _ _ _ ⟨hd, by omega⟩ (ht.mine_above hk hd hl hodd hbit) hs

/-- The cells that show that the opponent has a move. -/
theorem testBit_moves {c r : Nat} (hr : r ≤ k + 3)
    (hi : (rows (k + 3) k w ||| ((rows (k + 3) (k + 1) w ^^^ rows (k + 3) k w) <<< 1)).testBit (bit (k + 3) c r) = true) :
    r < k ∨ r = k + 1 := by
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_rows (by omega) hr, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | ⟨h1, hi⟩
  · exact .inl hi.2
  · obtain ⟨c', r', hr', e⟩ := exists_bit (k + 3) (bit (k + 3) c r - 1)
    rw [e, testBit_between (by omega) (by omega) hr'] at hi
    have : bit (k + 3) c r = bit (k + 3) c' (r' + 1) := by rw [bit_up]; omega
    have := ((bit_inj hr (by omega)).1 this).2
    omega

/-- **The checker is right:** with a table that it accepts, `p` wins on every board that's higher than `k` by 2, 4, 6 rows and so on. -/
theorem towers_holds {t : Table} (hk : 1 ≤ k) (hpar : (h - k) % 2 = 0) (hkh : k + 2 ≤ h)
    (ht : t.all (t.goodWin w k (k + 3)) = true) : ∀ (n : Nat) (b : Board) (key mine opp next : Nat), empties h b w = n →
      t.find (w * (k + 3 + 1)) key mine opp next = true → Towers w k h p b mine opp next → ¬b.Four w h p → ¬b.Four w h p.other →
      Holds w h true p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b key mine opp next hn hf hs hp hq
    obtain ⟨x, he, rfl, rfl, rfl⟩ := Table.find_all hf ht
    simp only [Table.goodWin, entryWin, both_iff, columns_iff, land_eq, lor_eq, xor_eq, shl_eq, shr_eq, Nat.mul_eq, Nat.add_eq,
      Nat.sub_eq, some?_iff] at he
    obtain ⟨hquiet, hmove, hcols⟩ := he
    have hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
        Towers w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h true p b' :=
      fun b' key m o x h1 h2 h3 h4 h5 => ih _ h1 b' key m o x rfl h2 h3 h4 h5
    refine Holds.step (fun _ => ?_) fun c hc => ?_
    · -- the opponent has a move
      obtain ⟨i, hi⟩ := ne_zero_iff.1 hmove
      obtain ⟨c, r, hr, rfl⟩ := exists_bit (k + 3) i
      rw [Nat.testBit_and, Bool.and_eq_true, hs.next c r hr] at hi
      obtain ⟨⟨hc, hr'⟩, hi⟩ := hi
      have h1 := testBit_moves hr hi
      refine ⟨c, hc, Nat.lt_of_not_le fun hfull => ?_⟩
      have := stand_full (k := k) (p := p) (by omega) hfull
      omega
    have hempty := empties_drop (p := p.other) hc
    have hp' : ¬(b.drop p.other c).Four w h p := by
      have := not_four_other (p := p.other) (d := c) (b := b) (w := w) (h := h)
      rw [Player.other_other] at this
      exact this hp
    have hb' := hs.fits.drop (p := p.other) hc
    have hcol := hcols c hc.1
    simp only [pick_iff, both_iff, some?_iff, some?_eq_false] at hcol
    -- `p` wins at once
    have atonce : ∀ (wins : Nat) (P : Nat → Nat → Prop), (∀ d r, r < k → P d r → d < w ∧ r = ((b.drop p.other c) d).length) →
        (∀ d r, r ≤ k + 3 → wins.testBit (bit (k + 3) d r) = true → r < k → P d r) →
        (winning (k + 3) (field (w * (k + 3 + 1)) x 0) &&& rows (k + 3) k w) &&& wins ≠ 0 →
        ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨ Holds w h true p ((b.drop p.other c).drop p d)) := by
      intro wins P h1 h2 h3
      obtain ⟨i, hi⟩ := ne_zero_iff.1 h3
      obtain ⟨d, r, hr, rfl⟩ := exists_bit (k + 3) i
      rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, testBit_rows (by omega) hr] at hi
      obtain ⟨⟨hw, hd, hrk⟩, hi⟩ := hi
      have hrd := (h1 d r hrk (h2 d r hr hi hrk)).2
      have hld : (b.drop p.other c).Legal w h d := ⟨hd, by omega⟩
      exact ⟨d, hld, .inl (win_low hb' (hs.mine_bits c) hld hrd hrk hw)⟩
    -- the free cells below row `k` in the other columns
    have others : ∀ d r, r < k → d ≠ c → r = stand k h p b d → r = ((b.drop p.other c) d).length := by
      intro d r hr hd e
      rw [length_drop_ne _ _ hd]
      by_cases hl : (b d).length < k
      · rwa [stand_low hl] at e
      · have := stand_ge (h := h) (p := p) (Nat.not_lt.1 hl)
        omega
    by_cases hl : (b c).length < k
    · -- a move below row `k`
      have hm := hs.low_ne_zero hc.1 hl
      obtain ⟨_, _, hbit⟩ := hs.low_bit hm
      simp only [hm, false_and, or_false, ne_eq, not_false_eq_true, true_and] at hcol
      obtain ⟨hquiet', hcol⟩ := hcol
      have hq' := hs.quiet hk hc (hs.opp_bits_low hl hbit) hp' hquiet'
      refine ⟨hq', .inr ?_⟩
      by_cases hlk : (b c).length + 1 = k
      · -- into row `k - 1`
        have hcell : (field (w * (k + 3 + 1)) x 2 &&& column (k + 3) k c) &&& cell (k + 3) (k - 1) c ≠ 0 := by
          rw [ne_zero_iff]
          refine ⟨bit (k + 3) c (b c).length, ?_⟩
          rw [Nat.testBit_and, (hbit _).2 rfl, testBit_cell.2 (by rw [show k - 1 = (b c).length by omega])]
          rfl
        simp only [hcell, false_and, or_false, not_false_eq_true, true_and] at hcol
        rcases hcol with ⟨hwin, _⟩ | ⟨_, hsettled⟩
        · refine atonce _ (fun d r => d < w ∧ r = ((b.drop p.other c) d).length) (fun d r _ h => h) (fun d r hr hi hrk => ?_) hwin
          have hx : ∀ x y : Bool, Bool.xor x y = true → (x = true ∧ y = false) ∨ (x = false ∧ y = true) := by decide
          rw [Nat.testBit_xor] at hi
          have hi := hx _ _ hi
          have h1 := hs.next d r hr
          have h2 := hbit (bit (k + 3) d r)
          rw [bit_inj hr (by omega)] at h2
          by_cases e : d = c
          · subst e
            rw [stand_low hl] at h1
            rcases hi with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact absurd (h2.2 ⟨rfl, (h1.1 h3).2⟩) (by simp [h4])
            · exact absurd (h1.2 ⟨hc.1, (h2.1 h4).2⟩) (by simp [h3])
          · rcases hi with ⟨h3, _⟩ | ⟨_, h4⟩
            · exact ⟨(h1.1 h3).1, others d r hrk e (h1.1 h3).2⟩
            · exact absurd (h2.1 h4).1 e
        · have hleg : (b.drop p.other c).Legal w h c := ⟨hc.1, by rw [length_drop_same]; omega⟩
          refine ⟨c, hleg, ?_⟩
          by_cases h4 : ((b.drop p.other c).drop p c).Four w h p
          · exact .inl h4
          · have := empties_drop (p := p) hleg
            exact .inr (settledWin_sound hk hpar hkh hrec (by omega) (hs.opp_top hkh hpar hc.1 hlk hbit) h4 (not_four_other hq') hsettled)
      · -- lower
        have hcell : (field (w * (k + 3 + 1)) x 2 &&& column (k + 3) k c) &&& cell (k + 3) (k - 1) c = 0 := by
          apply Classical.byContradiction
          intro h0
          obtain ⟨i, hi⟩ := ne_zero_iff.1 h0
          rw [Nat.testBit_and, Bool.and_eq_true, hbit, testBit_cell] at hi
          have := ((bit_inj (h := k + 3) (by omega) (by omega)).1 (hi.1.symm.trans hi.2)).2
          omega
        simp only [hcell, not_true_eq_false, false_and, false_or, true_and] at hcol
        have ht' := hs.opp_drops hkh hc.1 (by omega) hbit
        rcases hcol with ⟨hwin, _⟩ | ⟨_, hreply⟩
        · refine atonce _ (fun d r => d < w ∧ r = ((b.drop p.other c) d).length) (fun d r _ h => h) (fun d r hr hi hrk => ?_) hwin
          have h1 := (ht'.next d r hr).1 hi
          refine ⟨h1.1, ?_⟩
          by_cases hl' : ((b.drop p.other c) d).length < k
          · rw [stand_low hl'] at h1; exact h1.2
          · have := stand_ge (h := h) (p := p) (Nat.not_lt.1 hl')
            omega
        · exact replyWin_sound hk hpar hkh hrec (by omega) ht' hq' hreply
    · -- a move above row `k`
      have hl : k ≤ (b c).length := by omega
      have hlt := hc.2
      have hq' := hs.quiet hk hc (hs.opp_bits_high hl) hp' hquiet
      refine ⟨hq', .inr ?_⟩
      by_cases hroom : (b c).length + 1 < h
      · -- `p` answers on top, and the position is the same
        have hleg : (b.drop p.other c).Legal w h c := ⟨hc.1, by rwa [length_drop_same]⟩
        refine ⟨c, hleg, ?_⟩
        by_cases h4 : ((b.drop p.other c).drop p c).Four w h p
        · exact .inl h4
        · have := empties_drop (p := p) hleg
          exact .inr (hrec _ _ _ _ _ (by omega) hf (hs.opp_above hk hc.1 hl hroom) h4 (not_four_other hq'))
      · -- the last cell of the column
        have hlow : field (w * (k + 3 + 1)) x 2 &&& column (k + 3) k c = 0 := by
          apply Classical.byContradiction
          intro h0
          have := (hs.low_bit h0).2.1
          omega
        have hm := hs.high_ne_zero hc.1 hl (by omega)
        obtain ⟨_, _, _, hbit⟩ := hs.high_bit hm
        simp only [hlow, not_true_eq_false, false_and, false_or, ne_eq, hm, not_false_eq_true, true_and, or_false] at hcol
        rcases hcol with ⟨hwin, _⟩ | ⟨_, hreply⟩
        · refine atonce _ (fun d r => d < w ∧ r = ((b.drop p.other c) d).length) (fun d r _ h => h) (fun d r hr hi hrk => ?_) hwin
          have h1 := (hs.next d r hr).1 hi
          refine ⟨h1.1, others d r hrk ?_ h1.2⟩
          rintro rfl
          have := stand_ge (h := h) (p := p) hl
          omega
        · exact replyWin_sound hk hpar hkh hrec (by omega) (hs.opp_last hkh hc.1 hl (by omega) hbit) hq' hreply

/-- The start of the game. -/
theorem towers_empty (hk : 1 ≤ k) : Towers w k h p .empty 0 0 (rows (k + 3) 1 w) where
  fits := fits_empty w h
  mine c r _ := by simp [Board.Has, Board.empty]
  opp c r _ := by simp [Board.Has, Board.empty]
  next c r hr := by
    have e : stand k h p .empty c = 0 := stand_low (b := .empty) (c := c) (by simp only [Board.empty, List.length_nil]; omega)
    rw [testBit_rows (by omega) hr, e]
    omega
  above c r _ hx := by simp [Board.Has, Board.empty] at hx
  top c h1 _ := by
    simp only [Board.empty, List.length_nil] at h1
    omega
  even c hx := by simp [Board.Has, Board.empty] at hx

end sound

/-- **For all heights:** the second player wins on a board with `K + 2 * j` rows, if a table says so for the lowest `k = K - 2` rows. -/
theorem secondWins_of_towers {w k K H : Nat} {t : Table} (hK : k + 2 = K) (hH : k + 3 = H) (hk : 1 ≤ k)
    (hf : t.secondTall w H = true) (ht : t.all (t.goodWin w k H) = true) (j : Nat) : SecondWins w (K + 2 * j) := by
  subst hH hK
  have hh := towers_holds (h := k + 2 + 2 * j) (p := .second) hk (by omega) (by omega) ht _ _ _ _ _ _ rfl hf
    (towers_empty hk) not_four_empty not_four_empty
  rw [secondWins_iff, ← empties_empty (k + 2 + 2 * j) w]
  exact hh

/-- **For all heights:** the first player wins on a board with `K + 2 * j` rows, if a table says so for the lowest `k = K - 2` rows. -/
theorem firstWins_of_towers {w k K H c : Nat} {t : Table} (hK : k + 2 = K) (hH : k + 3 = H) (hk : 1 ≤ k)
    (hf : t.firstTall w k H c = true) (ht : t.all (t.goodWin w k H) = true) (j : Nat) : FirstWins w (K + 2 * j) := by
  subst hH hK
  obtain ⟨hm, hf⟩ := both_iff.1 hf
  have hs := towers_empty (w := w) (h := k + 2 + 2 * j) (p := .first) hk
  obtain ⟨hc, hl, hbit⟩ := hs.low_bit (some?_iff.1 hm)
  have hleg : Board.empty.Legal w (k + 2 + 2 * j) c := ⟨hc, by simp only [Board.empty, List.length_nil]; omega⟩
  have hs' := hs.mine_drops hk (by omega) (by omega) hc hl hbit
  rw [Nat.zero_or] at hs'
  have h4 : ¬(Board.empty.drop .first c).Four w (k + 2 + 2 * j) .first := by
    rw [four_iff_line hs'.fits]
    rintro (⟨x, r, h4⟩ | ⟨s, x, r, h4⟩)
    · have h1 := (has_drop.1 (h4 1 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      have := h1.2.2
      simp [Board.empty] at this
    · have h0 := (has_drop.1 (h4 0 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      have h1 := (has_drop.1 (h4 1 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      omega
  have hh := towers_holds (h := k + 2 + 2 * j) (p := .first) hk (by omega) (by omega) ht _ _ _ _ _ _ rfl hf hs' h4
    (not_four_other not_four_empty)
  rw [firstWins_iff, ← empties_empty (k + 2 + 2 * j) w, ← empties_drop (p := .first) hleg, Forces, ite_eq_left rfl]
  exact ⟨c, hleg, .inr hh⟩

end Connect4
