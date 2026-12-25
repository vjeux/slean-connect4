import Connect4.Tall

/-!
# The checker for all heights

The numbers that the checker computes with, what they mean, and why a table that it accepts keeps `p` from
losing on every board with `k + 2 * j` rows.
-/

namespace Connect4

local infixl:60 " &. " => Nat.land
local infixl:55 " |. " => Nat.lor
local infixl:58 " ^. " => Nat.xor
local infixl:75 " <<. " => Nat.shiftLeft
local infixl:75 " >>. " => Nat.shiftRight

/-! ## Lines through given cells -/

/-- Are there four bits of `n`, each `d` after the one before, with a bit of `v` among them? -/
noncomputable def through (d n v : Nat) : Bool :=
  let n₂ := n &. (n >>. d)
  let v₂ := v |. (v >>. d)
  some? (n₂ &. (n₂ >>. Nat.add d d) &. (v₂ |. (v₂ >>. Nat.add d d)))

theorem through_iff {d n v : Nat} : through d n v = true ↔
    ∃ i, (∀ j, j < 4 → n.testBit (i + j * d) = true) ∧ ∃ j, j < 4 ∧ v.testBit (i + j * d) = true := by
  have : through d n v = true ↔ (n &&& (n >>> d)) &&& ((n &&& (n >>> d)) >>> (d + d)) &&&
      ((v ||| (v >>> d)) ||| ((v ||| (v >>> d)) >>> (d + d))) ≠ 0 := some?_iff
  rw [this, ne_zero_iff]
  have e0 : ∀ i, i + 0 * d = i := by intro i; omega
  have e1 : ∀ i, i + 1 * d = d + i := by intro i; omega
  have e2 : ∀ i, i + 2 * d = d + d + i := by intro i; omega
  have e3 : ∀ i, i + 3 * d = d + (d + d + i) := by intro i; omega
  constructor
  · rintro ⟨i, hi⟩
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true,
      Bool.or_eq_true] at hi
    obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, hv⟩ := hi
    refine ⟨i, fun j hj => ?_, ?_⟩
    · match j, hj with
      | 0, _ => rw [e0]; exact h0
      | 1, _ => rw [e1]; exact h1
      | 2, _ => rw [e2]; exact h2
      | 3, _ => rw [e3]; exact h3
    · rcases hv with (h | h) | (h | h)
      · exact ⟨0, by omega, by rw [e0]; exact h⟩
      · exact ⟨1, by omega, by rw [e1]; exact h⟩
      · exact ⟨2, by omega, by rw [e2]; exact h⟩
      · exact ⟨3, by omega, by rw [e3]; exact h⟩
  · rintro ⟨i, hn, j, hj, hv⟩
    refine ⟨i, ?_⟩
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true,
      Bool.or_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · have := hn 0 (by omega); rwa [e0] at this
    · have := hn 1 (by omega); rwa [e1] at this
    · have := hn 2 (by omega); rwa [e2] at this
    · have := hn 3 (by omega); rwa [e3] at this
    · match j, hj, hv with
      | 0, _, hv => rw [e0] at hv; exact .inl (.inl hv)
      | 1, _, hv => rw [e1] at hv; exact .inl (.inr hv)
      | 2, _, hv => rw [e2] at hv; exact .inr (.inl hv)
      | 3, _, hv => rw [e3] at hv; exact .inr (.inr hv)

/-- The distance between neighbours on a line. -/
def Slope.step (s : Slope) (n : Nat) : Nat :=
  match s with
  | flat => n + 1
  | up => n + 2
  | down => n

theorem bit_line {n c r i : Nat} (s : Slope) (hi : i < 4) :
    bit n (c + i) (s.row r i) = bit n c (s.row r 0) + i * s.step n := by
  match i, hi with
  | 0, _ => simp
  | 1, _ => cases s <;> simp only [Slope.row, Slope.step, bit, Nat.add_mul] <;> omega
  | 2, _ => cases s <;> simp only [Slope.row, Slope.step, bit, Nat.add_mul] <;> omega
  | 3, _ => cases s <;> simp only [Slope.row, Slope.step, bit, Nat.add_mul] <;> omega

theorem Slope.row_le (s : Slope) {r i j : Nat} (hi : i < 4) (hj : j < 4) :
    s.row r i ≤ s.row r j + 3 := by
  cases s <;> simp only [Slope.row] <;> omega

/-- If all cells of a line are in `n` and one is in `v`, `through` finds it. -/
theorem through_line {H n v c r : Nat} (s : Slope)
    (hn : ∀ i, i < 4 → n.testBit (bit H (c + i) (s.row r i)) = true)
    (hv : ∃ i, i < 4 ∧ v.testBit (bit H (c + i) (s.row r i)) = true) :
    through (s.step H) n v = true := by
  rw [through_iff]
  refine ⟨bit H c (s.row r 0), fun j hj => ?_, ?_⟩
  · rw [← bit_line s hj]; exact hn j hj
  · obtain ⟨j, hj, h⟩ := hv
    exact ⟨j, hj, by rw [← bit_line s hj]; exact h⟩

/-! ## Has the opponent a line? -/

/-- The discs of the opponent that aren't on a disc of `p`. -/
def unsupported (w H opp : Nat) : Nat := opp &. ((opp <<. 1) |. rows H 1 w)

/-- The cells in the three rows from row `k` on that the opponent may get. On a disc of the opponent in row
`k - 1` there's one of `p`. And if `p` has the disc in row `k - 1`, the opponent gets row `k` and `p` gets
row `k + 1`. -/
def highs (w k H mine opp : Nat) : Nat :=
  let row := rows H k w ^. rows H (Nat.sub k 1) w
  (rows H (Nat.add k 3) w ^. rows H k w) ^. ((opp &. row) <<. 1) ^. ((mine &. row) <<. 2)

/-- Neither do four discs of the opponent lie on top of each other, nor is there any other line through an
unsupported one, even if the opponent gets all cells above row `k` that they may get. -/
noncomputable def quiet (w k H mine opp : Nat) : Bool :=
  let v := unsupported w H opp
  let n := opp |. highs w k H mine opp
  both (Bool.not (hit 1 opp)) <|
  both (Bool.not (through (Nat.add H 1) n v)) <|
  both (Bool.not (through (Nat.add H 2) n v)) (Bool.not (through H n v))

/-- The rows from `k₁` to `k₂`. -/
theorem testBit_between {w k k₁ k₂ c r : Nat} (hk : k₁ ≤ k₂) (h₂ : k₂ ≤ k + 3) (hr : r ≤ k + 3) :
    (rows (k + 3) k₂ w ^^^ rows (k + 3) k₁ w).testBit (bit (k + 3) c r) = true ↔
      c < w ∧ k₁ ≤ r ∧ r < k₂ := by
  rw [Nat.testBit_xor]
  have h1 := testBit_rows (h := k + 3) (k := k₂) (w := w) (c := c) (by omega) hr
  have h2 := testBit_rows (h := k + 3) (k := k₁) (w := w) (c := c) (by omega) hr
  cases h3 : (rows (k + 3) k₂ w).testBit (bit (k + 3) c r) <;>
    cases h4 : (rows (k + 3) k₁ w).testBit (bit (k + 3) c r) <;>
    simp only [h3, h4, Bool.false_eq_true, false_iff, true_iff, Bool.xor_self, Bool.xor_false,
      Bool.false_xor] at h1 h2 ⊢ <;> omega

theorem testBit_highs {w k c r mine opp : Nat} (hk : 2 ≤ k) (hc : c < w) (h1 : k ≤ r) (h2 : r < k + 3)
    (ho : r = k → opp.testBit (bit (k + 3) c (k - 1)) = false)
    (hm : r = k + 1 → mine.testBit (bit (k + 3) c (k - 1)) = false) :
    (highs w k (k + 3) mine opp).testBit (bit (k + 3) c r) = true := by
  have e : highs w k (k + 3) mine opp = (rows (k + 3) (k + 3) w ^^^ rows (k + 3) k w) ^^^
      ((opp &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 1) ^^^
      ((mine &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 2) := rfl
  have a1 := (testBit_between (w := w) (c := c) (r := r) (k := k) (k₁ := k) (k₂ := k + 3) (by omega)
    (by omega) (by omega)).2 ⟨hc, h1, h2⟩
  have a2 : ((opp &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 1).testBit (bit (k + 3) c r)
      = false := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Bool.eq_false_iff, Nat.testBit_shiftLeft, bit_up, Nat.add_sub_cancel, Nat.testBit_and]
    intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h3, h4⟩ := h
    have := (testBit_between (by omega) (by omega) (by omega)).1 h4
    have hs : s = k - 1 := by omega
    rw [hs, ho (by omega)] at h3
    simp at h3
  have a3 : ((mine &&& (rows (k + 3) k w ^^^ rows (k + 3) (k - 1) w)) <<< 2).testBit (bit (k + 3) c r)
      = false := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    rw [Bool.eq_false_iff, Nat.testBit_shiftLeft,
      show bit (k + 3) c (s + 2) = bit (k + 3) c s + 2 from rfl, Nat.add_sub_cancel, Nat.testBit_and]
    intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h3, h4⟩ := h
    have := (testBit_between (by omega) (by omega) (by omega)).1 h4
    have hs : s = k - 1 := by omega
    rw [hs, hm (by omega)] at h3
    simp at h3
  rw [e, Nat.testBit_xor, Nat.testBit_xor, a1, a2, a3]
  rfl

theorem testBit_unsupported {w k c r : Nat} {b : Board} {p : Player} {opp : Nat} (hb : Fits w h b)
    (hopp : ∀ x r, r ≤ k + 3 →
      (opp.testBit (bit (k + 3) x r) = true ↔ r < k ∧ b.Has p.other x r))
    (hr : r < k) (h1 : b.Has p.other c r) (h2 : ∀ s, r = s + 1 → ¬b.Has p c s) :
    (unsupported w (k + 3) opp).testBit (bit (k + 3) c r) = true := by
  rw [unsupported, land_eq, lor_eq, shl_eq, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true,
    Bool.or_eq_true, testBit_rows (by omega) (by omega), hopp c r (by omega)]
  refine ⟨⟨hr, h1⟩, ?_⟩
  cases r with
  | zero => exact .inr ⟨(hb.has h1).1, by omega⟩
  | succ s =>
    refine .inl ?_
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bit_up, Nat.add_sub_cancel,
      hopp c s (by omega)]
    refine ⟨by omega, by omega, ?_⟩
    -- the cell below is taken, and not by `p`
    have hlen := h1.lt
    obtain ⟨q, hq⟩ : ∃ q, b.Has q c s :=
      ⟨(b c)[s]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    rcases Player.eq_or_eq_other p q with rfl | rfl
    · exact absurd hq (h2 s rfl)
    · exact hq

theorem quiet_sound {w k h : Nat} {p : Player} {b : Board} {mine opp : Nat} (hk : 2 ≤ k)
    (hb : Fits w h b)
    (hmine : ∀ x r, r ≤ k + 3 → (mine.testBit (bit (k + 3) x r) = true ↔ r < k ∧ b.Has p x r))
    (hopp : ∀ x r, r ≤ k + 3 →
      (opp.testBit (bit (k + 3) x r) = true ↔ r < k ∧ b.Has p.other x r))
    (habove : ∀ x r, k ≤ r → b.Has p.other x r → ∃ s, r = s + 1 ∧ b.Has p x s)
    (hanswers : ∀ c s, k = s + 1 → b.Has p c s → ¬b.Has p c k)
    (hp : ¬b.Four w h p) (hq : quiet w k (k + 3) mine opp = true) : ¬b.Four w h p.other := by
  have hq : hit 1 opp = false ∧ ∀ s : Slope, through (s.step (k + 3))
      (opp ||| highs w k (k + 3) mine opp) (unsupported w (k + 3) opp) = false := by
    simp only [quiet, both_iff, Bool.not_eq_true'] at hq
    exact ⟨hq.1, fun | .flat => hq.2.1 | .up => hq.2.2.1 | .down => hq.2.2.2⟩
  rw [four_iff_line hb]
  rintro (⟨x, r, h4⟩ | ⟨s, x, r, h4⟩)
  · have hr : r + 3 < k := by
      apply Classical.byContradiction
      intro hr
      obtain ⟨t, ht, hh⟩ := habove x (r + 3) (by omega) (h4 3 (by omega))
      have : t = r + 2 := by omega
      subst this
      exact not_has_both hh (h4 2 (by omega))
    have : hit 1 opp = true := hit_iff.2 ⟨bit (k + 3) x r,
      (hopp x r (by omega)).2 ⟨by omega, h4 0 (by omega)⟩,
      (hopp x (r + 1) (by omega)).2 ⟨by omega, h4 1 (by omega)⟩,
      (hopp x (r + 2) (by omega)).2 ⟨by omega, h4 2 (by omega)⟩,
      (hopp x (r + 3) (by omega)).2 ⟨by omega, h4 3 (by omega)⟩⟩
    simp [hq.1] at this
  · by_cases hl : ∀ i, i < 4 → ∃ t, s.row r i = t + 1 ∧ b.Has p (x + i) t
    · obtain ⟨r', h'⟩ := line_below hl
      exact hp ((four_iff_line hb).2 (.inr ⟨s, x, r', h'⟩))
    · obtain ⟨i, hi, hno⟩ : ∃ i, i < 4 ∧ ¬∃ t, s.row r i = t + 1 ∧ b.Has p (x + i) t := by
        apply Classical.byContradiction
        intro H
        exact hl fun i hi => Classical.byContradiction fun h => H ⟨i, hi, h⟩
      have hr : s.row r i < k := by
        apply Classical.byContradiction
        intro hr
        exact hno (habove _ _ (by omega) (h4 i hi))
      have := through_line (H := k + 3) (c := x) (r := r)
        (n := opp ||| highs w k (k + 3) mine opp)
        (v := unsupported w (k + 3) opp) s (fun j hj => by
          have h5 := s.row_le (r := r) hj hi
          rw [Nat.testBit_or, Bool.or_eq_true, hopp _ _ (by omega)]
          by_cases h6 : s.row r j < k
          · exact .inl ⟨h6, h4 j hj⟩
          · obtain ⟨t, ht, hh⟩ := habove _ _ (by omega) (h4 j hj)
            refine .inr (testBit_highs hk (hb.has (h4 j hj)).1 (by omega) (by omega) (fun h7 => ?_)
              fun h7 => ?_)
            · rw [Bool.eq_false_iff]
              intro h8
              have : t = k - 1 := by omega
              subst this
              exact not_has_both hh ((hopp _ _ (by omega)).1 h8).2
            · rw [Bool.eq_false_iff]
              intro h8
              have : t = k := by omega
              subst this
              exact hanswers _ _ (by omega) ((hmine _ _ (by omega)).1 h8).2 hh)
        ⟨i, hi, testBit_unsupported hb hopp hr (h4 i hi) fun t ht hh => hno ⟨t, ht, hh⟩⟩
      simp [hq.2 s] at this

/-! ## Is the position safe? -/

/-- The opponent doesn't have three discs on top of each other with a free cell above them, and there's no
other line without a disc of `p` through a disc of the opponent that isn't on one of `p`, or through a free
cell that isn't. -/
noncomputable def safeNow (w k H mine opp next : Nat) : Bool :=
  let low := rows H k w
  let room := next &. low
  let v := unsupported w H opp |. (room ^. (room &. (mine <<. 1)))
  let n := (low ^. (low &. mine)) |. highs w k H 0 opp
  both (Nat.beq (room &. (opp <<. 1) &. (opp <<. 2) &. (opp <<. 3)) 0) <|
  both (Bool.not (through (Nat.add H 1) n v)) <|
  both (Bool.not (through (Nat.add H 2) n v)) (Bool.not (through H n v))

theorem safeNow_sound {w k h : Nat} {p : Player} {b : Board} {mine opp next : Nat} (hk : 2 ≤ k)
    (ht : Tall w k h p b mine opp next) (hs : safeNow w k (k + 3) mine opp next = true) :
    Safe w h p b := by
  have hs : (next &&& rows (k + 3) k w) &&& (opp <<< 1) &&& (opp <<< 2) &&& (opp <<< 3) = 0 ∧
      ∀ s : Slope, through (s.step (k + 3)) ((rows (k + 3) k w ^^^ (rows (k + 3) k w &&& mine)) |||
        highs w k (k + 3) 0 opp) (unsupported w (k + 3) opp |||
          ((next &&& rows (k + 3) k w) ^^^ ((next &&& rows (k + 3) k w) &&& (mine <<< 1)))) = false := by
    simp only [safeNow, both_iff, Bool.not_eq_true', beq_iff] at hs
    exact ⟨hs.1, fun | .flat => hs.2.1 | .up => hs.2.2.1 | .down => hs.2.2.2⟩
  obtain ⟨hcalm, hlines⟩ := hs
  have hb := ht.fits
  -- the free cell of a column that isn't filled up to row `k`
  have hroom : ∀ c, c < w → (b c).length < k →
      (next &&& rows (k + 3) k w).testBit (bit (k + 3) c (b c).length) = true := by
    intro c hc hl
    rw [Nat.testBit_and, Bool.and_eq_true, ht.next _ _ (by omega), testBit_rows (by omega) (by omega),
      level_low hl]
    exact ⟨⟨hc, rfl⟩, hc, hl⟩
  refine ⟨hb, fun c r hc hr h3 => ?_, fun s c r hin => ?_⟩
  · by_cases hl : (b c).length < k
    · -- three discs of the opponent on top of each other
      have hi : ((next &&& rows (k + 3) k w) &&& (opp <<< 1) &&& (opp <<< 2) &&& (opp <<< 3)).testBit
          (bit (k + 3) c (b c).length) = true := by
        have h0 := (ht.opp c r (by omega)).2 ⟨by omega, h3 0 (by omega)⟩
        have h1 := (ht.opp c (r + 1) (by omega)).2 ⟨by omega, h3 1 (by omega)⟩
        have h2 := (ht.opp c (r + 2) (by omega)).2 ⟨by omega, h3 2 (by omega)⟩
        have e : bit (k + 3) c (b c).length = bit (k + 3) c r + 3 := by rw [hr]; rfl
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, hroom c hc.1 hl, e,
          Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
          show bit (k + 3) c r + 3 - 1 = bit (k + 3) c (r + 2) from rfl,
          show bit (k + 3) c r + 3 - 2 = bit (k + 3) c (r + 1) from rfl,
          show bit (k + 3) c r + 3 - 3 = bit (k + 3) c r from rfl, h0, h1, h2]
        simp
      rw [hcalm] at hi
      simp at hi
    · obtain ⟨t, ht', hh⟩ := ht.top c (by omega) hc.2
      have : t = r + 2 := by omega
      subst this
      exact not_has_both hh (h3 2 (by omega))
  · rintro ⟨i, hi, hl, hon⟩
    rw [Player.other_other] at hon
    apply Classical.byContradiction
    intro hno
    -- the loose cell is below row `k`
    have hr : s.row r i < k := by
      apply Classical.byContradiction
      intro hr
      rcases hl with h1 | ⟨h1, e⟩
      · obtain ⟨t, ht', hh⟩ := ht.above _ _ (by omega) h1
        exact hon t ht' hh
      · obtain ⟨t, ht', hh⟩ := ht.top _ (by omega) h1.2
        exact hon t (e.trans ht') hh
    have := through_line (H := k + 3) (c := c) (r := r)
      (n := (rows (k + 3) k w ^^^ (rows (k + 3) k w &&& mine)) ||| highs w k (k + 3) 0 opp)
      (v := unsupported w (k + 3) opp |||
          ((next &&& rows (k + 3) k w) ^^^ ((next &&& rows (k + 3) k w) &&& (mine <<< 1)))) s
      (fun j hj => by
        have h5 := s.row_le (r := r) hj hi
        rw [Nat.testBit_or, Bool.or_eq_true]
        by_cases h6 : s.row r j < k
        · refine .inl ?_
          have h7 : (rows (k + 3) k w).testBit (bit (k + 3) (c + j) (s.row r j)) = true :=
            (testBit_rows (by omega) (by omega)).2 ⟨(hin j hj).1, h6⟩
          have h8 : mine.testBit (bit (k + 3) (c + j) (s.row r j)) = false := by
            rw [Bool.eq_false_iff]
            intro h
            exact hno ⟨j, hj, ((ht.mine _ _ (by omega)).1 h).2⟩
          rw [Nat.testBit_xor, Nat.testBit_and, h7, h8]
          rfl
        · refine .inr (testBit_highs hk (hin j hj).1 (by omega) (by omega) (fun h7 => ?_) (by simp))
          -- on a disc of the opponent in row `k - 1`, there's one of `p`
          rw [Bool.eq_false_iff]
          intro h8
          have h9 := ((ht.opp _ _ (by omega)).1 h8).2
          have h10 := h9.lt
          have h11 := (hin j hj).2
          have h12 : k < (b (c + j)).length := by
            apply Classical.byContradiction
            intro h12
            obtain ⟨t, ht', hh⟩ := ht.top (c + j) (by omega) (by omega)
            have : t = k - 1 := by omega
            subst this
            exact not_has_both hh h9
          obtain ⟨q, hq⟩ : ∃ q, b.Has q (c + j) k :=
            ⟨(b (c + j))[k], List.getElem?_eq_getElem h12⟩
          rcases Player.eq_or_eq_other p q with rfl | rfl
          · exact hno ⟨j, hj, by rw [h7]; exact hq⟩
          · obtain ⟨t, ht', hh⟩ := ht.above _ _ (Nat.le_refl k) hq
            have : t = k - 1 := by omega
            subst this
            exact not_has_both hh h9)
      ⟨i, hi, by
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases hl with h1 | ⟨h1, e⟩
        · exact .inl (testBit_unsupported hb ht.opp hr h1 hon)
        · refine .inr ?_
          have h2 : (mine <<< 1).testBit (bit (k + 3) (c + i) (s.row r i)) = false := by
            rw [Bool.eq_false_iff, Nat.testBit_shiftLeft]
            intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            cases h0 : s.row r i with
            | zero =>
              -- the last bit of the column to the left is a spare one
              rw [h0] at h
              obtain ⟨h, hm⟩ := h
              cases hx : c + i with
              | zero => rw [hx, bit] at h; omega
              | succ x =>
                rw [hx, show bit (k + 3) (x + 1) 0 - 1 = bit (k + 3) x (k + 3) by
                  simp only [bit, Nat.add_mul]; omega] at hm
                have := ((ht.mine _ _ (by omega)).1 hm).1
                omega
            | succ t =>
              rw [h0, bit_up, Nat.add_sub_cancel] at h
              exact hon t h0 ((ht.mine _ _ (by omega)).1 h.2).2
          have h3 := hroom _ h1.1 (by omega)
          rw [← e] at h3
          rw [Nat.testBit_xor, Nat.testBit_and (x := next &&& rows (k + 3) k w), h3, h2]
          rfl⟩
    simp [hlines s] at this

/-! ## The checker -/

/-- The cell in column `c`, row `r`. -/
def cell (H r c : Nat) : Nat := Nat.shiftLeft 1 (Nat.add (Nat.mul c (Nat.add H 1)) r)

/-- Is this position, with the opponent to move, good for `p`? Of the kinds, `0` means that it's in the
table, `1` that its mirror image is, and `2` that it's safe. -/
noncomputable def settledTall (w k H : Nat) (t : Table) (kind mine opp next : Nat) : Bool :=
  let n := Nat.mul w (Nat.add H 1)
  Nat.rec (motive := fun _ => Bool) (t.find n (Nat.add mine next) mine opp next)
    (fun kind _ => Nat.rec (motive := fun _ => Bool)
      (let mm := mirror H w mine
       let mn := mirror H w next
       t.find n (Nat.add mm mn) mm (mirror H w opp) mn)
      (fun _ _ => safeNow w k H mine opp next) kind) kind

/-- Is the reply `q` good? It's `p`'s turn. `q` has 5 bits for the column and 3 for the kind of position it
leads to, as in `settledTall`. The kind `3` is for a position that's safe as it is: then `p` can do
anything. If the lowest `k` cells of the column are taken, `p` drops a disc somewhere above them, which
needs an odd number of empty cells there. -/
noncomputable def replyTall (w k H : Nat) (t : Table) (mine opp next q : Nat) : Bool :=
  let d := Nat.mod q 32
  let kind := Nat.mod (Nat.div q 32) 8
  pick (Nat.beq kind 3) (safeNow w k H mine opp next) <|
  let m := next &. column H k d
  pick (some? m) (settledTall w k H t kind (mine |. m) opp (move next m (m <<. 1))) <|
  let m := next &. cell H (Nat.add k 1) d
  both (some? m) (settledTall w k H t kind mine opp (move next m (m >>. 1)))

/-- Check one position of the table. A move of the opponent into row `k - 1` is checked twice: for the
board that ends there, and for the higher ones, where `p` answers on top. The highest bits of the reply say
what kind of position that leads to. -/
noncomputable def entryTall (w k H : Nat) (t : Table) (mine opp next replies : Nat) : Bool :=
  let wins := winning H mine &. rows H k w
  both (quiet w k H mine opp) <|
  columns (fun c =>
    let q := Nat.mod (replies >>. (Nat.mul 18 c)) 262144
    let m := next &. column H k c
    pick (some? m)
      (let opp' := opp |. m
       let next' := move next m (m <<. 1)
       both (quiet w k H mine opp') <|
       pick (some? (wins &. next')) true <|
       both (replyTall w k H t mine opp' next' q) <|
       pick (some? (m &. cell H (Nat.sub k 1) c))
         (settledTall w k H t (Nat.div q 256) mine opp' (move next m (m <<. 2))) true)
      (let m := next &. cell H (Nat.add k 1) c
       pick (some? m)
         (pick (some? (wins &. next)) true
           (replyTall w k H t mine opp (move next m (m >>. 1)) q)) true)) w

/-- Check one entry of the table `t`. `H` has to be `k + 3`. -/
noncomputable def Table.goodTall (w k H : Nat) (t : Table) (x : Nat) : Bool :=
  let n := Nat.mul w (Nat.add H 1)
  entryTall w k H t (field n x 0) (field n x 1) (field n x 2) (x >>. Nat.mul n 3)

/-- Does `t` have the empty board, for the second player? -/
noncomputable def Table.secondTall (w H : Nat) (t : Table) : Bool :=
  let next := rows H 1 w
  t.find (Nat.mul w (Nat.add H 1)) next 0 0 next

/-- Does `t` have the position after the first player's disc in column `c`? -/
noncomputable def Table.firstTall (w k H c : Nat) (t : Table) : Bool :=
  let next := rows H 1 w
  let m := next &. column H k c
  let next := move next m (m <<. 1)
  both (some? m) (t.find (Nat.mul w (Nat.add H 1)) (Nat.add m next) m 0 next)

/-! ## The checker is right -/

theorem testBit_cell {H r c i : Nat} : (cell H r c).testBit i = true ↔ i = bit H c r := by
  have : cell H r c = 1 <<< (c * (H + 1) + r) := rfl
  rw [this, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bit]
  constructor
  · rintro ⟨h1, h2⟩
    have : i - (c * (H + 1) + r) = 0 := by
      apply Classical.byContradiction
      intro h
      have h3 : Nat.testBit 1 (i - (c * (H + 1) + r)) = false := by
        obtain ⟨n, hn⟩ : ∃ n, i - (c * (H + 1) + r) = n + 1 := ⟨_, (Nat.succ_pred h).symm⟩
        rw [hn, Nat.testBit_succ]
        simp
      simp [h3] at h2
    omega
  · rintro rfl
    exact ⟨Nat.le_refl _, by simp⟩

section sound

variable {w k h : Nat} {p : Player} {b : Board} {mine opp next : Nat}

/-- A free cell below row `k`. -/
theorem Tall.low_bit (ht : Tall w k h p b mine opp next) {c : Nat}
    (hm : next &&& column (k + 3) k c ≠ 0) : c < w ∧ (b c).length < k ∧
      ∀ i, (next &&& column (k + 3) k c).testBit i = true ↔ i = bit (k + 3) c (b c).length := by
  have key : ∀ x r, r ≤ k + 3 → ((next &&& column (k + 3) k c).testBit (bit (k + 3) x r) = true ↔
      x = c ∧ r = (b c).length ∧ c < w ∧ (b c).length < k) := by
    intro x r hr
    rw [Nat.testBit_and, Bool.and_eq_true, ht.next x r hr, testBit_column (by omega) hr]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl, h3⟩
      by_cases hl : (b x).length < k
      · exact ⟨rfl, by rwa [level_low hl] at h2, h1, hl⟩
      · rw [level_high (by omega)] at h2
        omega
    · rintro ⟨rfl, h1, h2, h3⟩
      exact ⟨⟨h2, by rw [level_low h3]; exact h1⟩, rfl, by omega⟩
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hm
  obtain ⟨x, r, hr, rfl⟩ := exists_bit (k + 3) i
  obtain ⟨_, _, h1, h2⟩ := (key x r hr).1 hi
  refine ⟨h1, h2, fun i => ?_⟩
  obtain ⟨x, r, hr, rfl⟩ := exists_bit (k + 3) i
  rw [key x r hr, bit_inj hr (by omega)]
  simp [h1, h2]

theorem Tall.low_ne_zero (ht : Tall w k h p b mine opp next) {c : Nat} (hc : c < w)
    (hl : (b c).length < k) : next &&& column (k + 3) k c ≠ 0 := by
  rw [ne_zero_iff]
  refine ⟨bit (k + 3) c (b c).length, ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, ht.next _ _ (by omega), testBit_column (by omega) (by omega),
    level_low hl]
  exact ⟨⟨hc, rfl⟩, rfl, hl⟩

/-- An odd number of empty cells above row `k`. -/
theorem Tall.high_bit (ht : Tall w k h p b mine opp next) {c : Nat}
    (hm : next &&& cell (k + 3) (k + 1) c ≠ 0) : c < w ∧ k ≤ (b c).length ∧
      (h - (b c).length) % 2 = 1 ∧
      ∀ i, (next &&& cell (k + 3) (k + 1) c).testBit i = true ↔ i = bit (k + 3) c (k + 1) := by
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hm
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_cell] at hi
  obtain ⟨h1, rfl⟩ := hi
  have h2 := (ht.next c (k + 1) (by omega)).1 h1
  have h3 : k ≤ (b c).length := by
    apply Classical.byContradiction
    intro h
    rw [level_low (by omega)] at h2
    omega
  rw [level_high h3] at h2
  refine ⟨h2.1, h3, by omega, fun i => ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_cell]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨h1, rfl⟩

theorem Tall.high_ne_zero (ht : Tall w k h p b mine opp next) {c : Nat} (hc : c < w)
    (hl : k ≤ (b c).length) (hh : (h - (b c).length) % 2 = 1) :
    next &&& cell (k + 3) (k + 1) c ≠ 0 := by
  rw [ne_zero_iff]
  refine ⟨bit (k + 3) c (k + 1), ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, ht.next _ _ (by omega), testBit_cell, level_high hl]
  exact ⟨⟨hc, by omega⟩, rfl⟩

/-- `p` completes a line below row `k`. -/
theorem win_low {d r : Nat} (hb : Fits w h b)
    (hmine : ∀ x r, r ≤ k + 3 → (mine.testBit (bit (k + 3) x r) = true ↔ r < k ∧ b.Has p x r))
    (hd : b.Legal w h d) (hr : r = (b d).length) (hk : r < k)
    (hw : (winning (k + 3) mine).testBit (bit (k + 3) d r) = true) : (b.drop p d).Four w h p := by
  have key : ∀ i, (mine ||| 2 ^ bit (k + 3) d r).testBit i = true ↔
      mine.testBit i = true ∨ i = bit (k + 3) d r := by
    intro i
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
    exact or_congr Iff.rfl eq_comm
  refine board_of_four' (n := k + 3) (x := mine ||| 2 ^ bit (k + 3) d r) (hb.drop hd) ?_
    (four_of_winning hw (fun i hi => (key i).2 (.inl hi)) ((key _).2 (.inr rfl)))
  intro x y hy hi
  rcases (key _).1 hi with hi | hi
  · obtain ⟨h1, h2⟩ := (hmine x y hy).1 hi
    exact ⟨by omega, has_drop.2 (.inl h2)⟩
  · obtain ⟨rfl, rfl⟩ := (bit_inj hy (by omega)).1 hi
    exact ⟨by omega, has_drop.2 (.inr ⟨rfl, rfl, hr⟩)⟩

/-- What `settledTall` says is true, if the table is good for boards with fewer empty cells. -/
theorem settledTall_sound {t : Table} {kind n : Nat} (hk : 2 ≤ k)
    (hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
      Tall w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h false p b')
    (hn : empties h b w < n) (ht : Tall w k h p b mine opp next) (hp : ¬b.Four w h p)
    (hq : ¬b.Four w h p.other) (hs : settledTall w k (k + 3) t kind mine opp next = true) :
    Holds w h false p b := by
  match kind with
  | 0 => exact hrec b _ _ _ _ hn hs ht hp hq
  | 1 =>
    refine (holds_flip ht.fits).1 (hrec _ _ _ _ _ (by rwa [empties_flip]) hs ht.flip ?_ ?_)
    · exact fun h4 => hp h4.flip
    · exact fun h4 => hq h4.flip
  | kind + 2 => exact safe_holds _ _ rfl (safeNow_sound hk ht hs) hp hq

/-- A good reply is one after which `p` has won or can't lose. -/
theorem replyTall_sound {t : Table} {q n : Nat} (hk : 2 ≤ k) (hh : k ≤ h) (hpar : (h - k) % 2 = 0)
    (hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
      Tall w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h false p b')
    (hn : empties h b w ≤ n) (ht : Tall w k h p b mine opp next)
    (hq : ¬b.Four w h p.other) (hr : replyTall w k (k + 3) t mine opp next q = true) :
    (∀ d, ¬b.Legal w h d) ∨
      ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h false p (b.drop p d)) := by
  have fin : ∀ d mine' next', b.Legal w h d → Tall w k h p (b.drop p d) mine' opp next' →
      settledTall w k (k + 3) t (Nat.mod (Nat.div q 32) 8) mine' opp next' = true →
      ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h false p (b.drop p d)) := by
    intro d mine' next' hd ht' hs
    refine ⟨d, hd, ?_⟩
    by_cases h4 : (b.drop p d).Four w h p
    · exact .inl h4
    · have := empties_drop (p := p) hd
      exact .inr (settledTall_sound hk hrec (by omega) ht' h4 (not_four_other hq) hs)
  simp only [replyTall, pick_iff, both_iff, some?_iff, beq_iff, land_eq, lor_eq, shl_eq, shr_eq,
    Nat.add_eq] at hr
  rcases hr with ⟨_, hs⟩ | ⟨_, ⟨hm, hs⟩ | ⟨_, hm, hs⟩⟩
  · -- the position is safe already
    have hs := safeNow_sound hk ht hs
    by_cases hd : ∃ d, b.Legal w h d
    · obtain ⟨d, hd⟩ := hd
      refine .inr ⟨d, hd, ?_⟩
      by_cases h4 : (b.drop p d).Four w h p
      · exact .inl h4
      · exact .inr (safe_holds _ _ rfl (hs.mine_moves hd) h4 (not_four_other hq))
    · exact .inl fun d h => hd ⟨d, h⟩
  · obtain ⟨hd, hl, hbit⟩ := ht.low_bit hm
    exact .inr (fin _ _ _ ⟨hd, by omega⟩ (ht.mine_drops hh hpar hd hl hbit) hs)
  · obtain ⟨hd, hl, hodd, hbit⟩ := ht.high_bit hm
    exact .inr (fin _ _ _ ⟨hd, by omega⟩ (ht.mine_above hpar hd hl hodd hbit) hs)

/-- **The checker is right:** a table that it accepts keeps `p` from losing, on every board whose height is
`k` or an even number more. -/
theorem tall_holds {t : Table} (hk : 2 ≤ k) (hh : k ≤ h) (hpar : (h - k) % 2 = 0)
    (ht : t.all (t.goodTall w k (k + 3)) = true) : ∀ (n : Nat) (b : Board) (key mine opp next : Nat),
      empties h b w = n → t.find (w * (k + 3 + 1)) key mine opp next = true → Tall w k h p b mine opp next →
      ¬b.Four w h p → ¬b.Four w h p.other → Holds w h false p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b key mine opp next hn hf hs hp hq
    obtain ⟨x, he, rfl, rfl, rfl⟩ := Table.find_all hf ht
    simp only [Table.goodTall, entryTall, both_iff, columns_iff, land_eq, lor_eq, shl_eq, shr_eq, Nat.mul_eq,
      Nat.add_eq, Nat.sub_eq] at he
    obtain ⟨hquiet, hcols⟩ := he
    have hrec : ∀ (b' : Board) (key m o x : Nat), empties h b' w < n → t.find (w * (k + 3 + 1)) key m o x = true →
        Tall w k h p b' m o x → ¬b'.Four w h p → ¬b'.Four w h p.other → Holds w h false p b' :=
      fun b' key m o x h1 h2 h3 h4 h5 => ih _ h1 b' key m o x rfl h2 h3 h4 h5
    refine Holds.step (by simp) fun c hc => ?_
    have hempty := empties_drop (p := p.other) hc
    have hp' : ¬(b.drop p.other c).Four w h p := by
      have := not_four_other (p := p.other) (d := c) (b := b) (w := w) (h := h)
      rw [Player.other_other] at this
      exact this hp
    have hcol := hcols c hc.1
    simp only [pick_iff, both_iff, some?_iff, some?_eq_false] at hcol
    -- `p` answers on top
    have ontop : ∀ mine' opp' next' kind, (b.drop p.other c).Legal w h c →
        ¬(b.drop p.other c).Four w h p.other →
        Tall w k h p ((b.drop p.other c).drop p c) mine' opp' next' →
        settledTall w k (k + 3) t kind mine' opp' next' = true →
        ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
          Holds w h false p ((b.drop p.other c).drop p d)) := by
      intro mine' opp' next' kind hl hq' ht' hs'
      refine ⟨c, hl, ?_⟩
      by_cases h4 : ((b.drop p.other c).drop p c).Four w h p
      · exact .inl h4
      · have := empties_drop (p := p) hl
        exact .inr (settledTall_sound hk hrec (by omega) ht' h4 (not_four_other hq') hs')
    by_cases hl : (b c).length < k
    · -- a move below row `k`
      have hm := hs.low_ne_zero hc.1 hl
      obtain ⟨_, _, hbit⟩ := hs.low_bit hm
      simp only [hm, false_and, or_false, ne_eq, not_false_eq_true, true_and] at hcol
      obtain ⟨hquiet', hcol⟩ := hcol
      have hb' := hs.fits.drop (p := p.other) hc
      have hanswers : ∀ x s, k = s + 1 → (b.drop p.other c).Has p x s →
          ¬(b.drop p.other c).Has p x k := fun x s hs' h1 h2 => hs.answers x s hs'
        ((has_drop.1 h1).resolve_right fun h => p.ne_other h.1)
        ((has_drop.1 h2).resolve_right fun h => p.ne_other h.1)
      have hq' := quiet_sound hk hb' hs.mine_bits_opp (hs.opp_bits hl hbit) (hs.above_low hl) hanswers
        hp' hquiet'
      refine ⟨hq', ?_⟩
      rcases hcol with ⟨hwin, _⟩ | ⟨_, hreply, htop⟩
      · -- `p` wins at once
        obtain ⟨i, hi⟩ := ne_zero_iff.1 hwin
        obtain ⟨d, r, hr, rfl⟩ := exists_bit (k + 3) i
        rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
          testBit_rows (by omega) hr] at hi
        obtain ⟨⟨hw, hd, hrk⟩, hi⟩ := hi
        have hrd := ((hs.next_bits hc.1 hl hbit d r hrk).1 hi).2
        have hld : (b.drop p.other c).Legal w h d := ⟨hd, by omega⟩
        exact .inr ⟨d, hld, .inl (win_low hb' hs.mine_bits_opp hld hrd hrk hw)⟩
      · by_cases hlow : (b c).length + 1 < k ∨ h = k
        · exact (replyTall_sound hk hh hpar hrec (by omega) (hs.opp_drops hh hc.1 hl hlow hbit) hq'
            hreply).imp (fun H => ⟨rfl, H⟩) id
        · -- row `k - 1`, and there's more above
          have hlk : (b c).length + 1 = k := by omega
          have hcell : (field (w * (k + 3 + 1)) x 2 &&& column (k + 3) k c) &&& cell (k + 3) (k - 1) c ≠ 0 := by
            rw [ne_zero_iff]
            refine ⟨bit (k + 3) c (b c).length, ?_⟩
            rw [Nat.testBit_and, (hbit _).2 rfl, testBit_cell.2 (by
              rw [show k - 1 = (b c).length by omega])]
            rfl
          simp only [hcell, false_and, or_false, not_false_eq_true, true_and] at htop
          exact .inr (ontop _ _ _ _ ⟨hc.1, by rw [length_drop_same]; omega⟩ hq'
            (hs.opp_top (by omega) hpar hc.1 hlk hbit) htop)
    · -- a move above row `k`
      have hl : k ≤ (b c).length := by omega
      have hlt := hc.2
      have hanswers : ∀ x s, k = s + 1 → (b.drop p.other c).Has p x s →
          ¬(b.drop p.other c).Has p x k := fun x s hs' h1 h2 => hs.answers x s hs'
        ((has_drop.1 h1).resolve_right fun h => p.ne_other h.1)
        ((has_drop.1 h2).resolve_right fun h => p.ne_other h.1)
      have hq' := quiet_sound hk (hs.fits.drop (p := p.other) hc) hs.mine_bits_opp
        (hs.opp_bits_high hl) (hs.above_high hl hc.2) hanswers hp' hquiet
      refine ⟨hq', ?_⟩
      by_cases hroom : (b c).length + 1 < h
      · -- `p` answers on top, and the position is the same
        refine .inr ⟨c, ⟨hc.1, by rwa [length_drop_same]⟩, ?_⟩
        by_cases h4 : ((b.drop p.other c).drop p c).Four w h p
        · exact .inl h4
        · have := empties_drop (p := p) (b := b.drop p.other c) (c := c) (w := w) (h := h)
            ⟨hc.1, by rwa [length_drop_same]⟩
          exact .inr (hrec _ _ _ _ _ (by omega) hf (hs.opp_above hc.1 hl hroom) h4
            (not_four_other hq'))
      · -- the last cell of the column
        have hlow : field (w * (k + 3 + 1)) x 2 &&& column (k + 3) k c = 0 := by
          apply Classical.byContradiction
          intro h0
          have := (hs.low_bit h0).2.1
          omega
        have hm := hs.high_ne_zero hc.1 hl (by omega)
        obtain ⟨_, _, _, hbit⟩ := hs.high_bit hm
        simp only [hlow, not_true_eq_false, false_and, false_or, ne_eq, hm, not_false_eq_true,
          true_and, or_false] at hcol
        rcases hcol with ⟨hwin, _⟩ | ⟨_, hreply⟩
        · obtain ⟨i, hi⟩ := ne_zero_iff.1 hwin
          obtain ⟨d, r, hr, rfl⟩ := exists_bit (k + 3) i
          rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
            testBit_rows (by omega) hr, hs.next d r hr] at hi
          obtain ⟨⟨hw, hd, hrk⟩, _, hrd⟩ := hi
          have hld : (b d).length < k := by
            apply Classical.byContradiction
            intro h
            rw [level_high (by omega)] at hrd
            omega
          rw [level_low hld] at hrd
          have hdc : d ≠ c := by rintro rfl; omega
          have hrd' : r = ((b.drop p.other c) d).length := by rw [length_drop_ne _ _ hdc]; exact hrd
          have hld : (b.drop p.other c).Legal w h d := ⟨hd, by omega⟩
          exact .inr ⟨d, hld, .inl (win_low (hs.fits.drop hc) hs.mine_bits_opp hld hrd' hrk hw)⟩
        · exact (replyTall_sound hk hh hpar hrec (by omega) (hs.opp_last hc.1 hl (by omega) hbit) hq'
            hreply).imp (fun H => ⟨rfl, H⟩) id

/-- The start of the game. -/
theorem tall_empty (hk : 2 ≤ k) : Tall w k h p .empty 0 0 (rows (k + 3) 1 w) where
  fits := fits_empty w h
  mine c r _ := by simp [Board.Has, Board.empty]
  opp c r _ := by simp [Board.Has, Board.empty]
  next c r hr := by
    rw [testBit_rows (by omega) hr]
    simp only [Board.empty, List.length_nil]
    rw [level_low (by omega)]
    omega
  above c r _ hx := by simp [Board.Has, Board.empty] at hx
  top c h1 _ := by
    simp only [Board.empty, List.length_nil] at h1
    omega
  answers c s _ hx := by simp [Board.Has, Board.empty] at hx

end sound

/-- **For all heights:** the first player can't force a win on a board with `k + 2 * j` rows, if a table
says so for `k`. -/
theorem not_firstWins_of_tall {w k H : Nat} {t : Table} (hH : k + 3 = H) (hk : 2 ≤ k)
    (hf : t.secondTall w H = true) (ht : t.all (t.goodTall w k H) = true) (j : Nat) :
    ¬FirstWins w (k + 2 * j) := by
  subst hH
  have hh := tall_holds (h := k + 2 * j) (p := .second) hk (by omega) (by omega) ht _ _ _ _ _ _ rfl hf
    (tall_empty hk) not_four_empty not_four_empty
  rw [firstWins_iff, ← empties_empty (k + 2 * j) w]
  exact hh

/-- **For all heights:** the second player can't force a win on a board with `k + 2 * j` rows, if a table
says so for `k`. -/
theorem not_secondWins_of_tall {w k H c : Nat} {t : Table} (hH : k + 3 = H) (hk : 2 ≤ k)
    (hf : t.firstTall w k H c = true) (ht : t.all (t.goodTall w k H) = true) (j : Nat) :
    ¬SecondWins w (k + 2 * j) := by
  subst hH
  obtain ⟨hm, hf⟩ := both_iff.1 hf
  have hs := tall_empty (w := w) (h := k + 2 * j) (p := .first) hk
  obtain ⟨hc, hl, hbit⟩ := hs.low_bit (some?_iff.1 hm)
  have hleg : Board.empty.Legal w (k + 2 * j) c := ⟨hc, by simp only [Board.empty, List.length_nil]; omega⟩
  have hs' := hs.mine_drops (by omega) (by omega) hc hl hbit
  rw [Nat.zero_or] at hs'
  have h4 : ¬(Board.empty.drop .first c).Four w (k + 2 * j) .first := by
    rw [four_iff_line hs'.fits]
    rintro (⟨x, r, h4⟩ | ⟨s, x, r, h4⟩)
    · have h1 := (has_drop.1 (h4 1 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      have := h1.2.2
      simp [Board.empty] at this
    · have h0 := (has_drop.1 (h4 0 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      have h1 := (has_drop.1 (h4 1 (by omega))).resolve_left (by simp [Board.Has, Board.empty])
      omega
  have hh := tall_holds (h := k + 2 * j) (p := .first) hk (by omega) (by omega) ht _ _ _ _ _ _ rfl hf
    hs' h4 (not_four_other not_four_empty)
  rw [secondWins_iff, ← empties_empty (k + 2 * j) w, ← empties_drop (p := .first) hleg, Forces,
    ite_eq_right (by simp)]
  exact fun H => hh (H c hleg).2

end Connect4
