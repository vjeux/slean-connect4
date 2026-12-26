import Connect4.Switch

/-!
# Groups of columns with a game of their own

Take up to three columns. Whenever the opponent drops a disc into one of them, `p` answers in one of them, too. `duel` plays
all these games out: `p` has an answer to every move, and the opponent never completes the part of a line that lies in the
group. This file proves what one round of such a game does to the board.
-/

namespace Connect4

/-! ## Single cells -/

/-- `y` has just the cell in column `d`, row `r`. -/
def IsCell (h y d r₀ : Nat) : Prop := ∀ x r, r ≤ h → (y.testBit (bit h x r) = true ↔ x = d ∧ r = r₀)

/-- `nx` has the landing cells of the columns in `G` that aren't full. -/
def Lands (w h : Nat) (G : Nat → Prop) (b : Board) (nx : Nat) : Prop :=
  ∀ x r, r ≤ h → (nx.testBit (bit h x r) = true ↔ (G x ∧ x < w) ∧ r = (b x).length ∧ r < h)

variable {w h : Nat} {p : Player} {b : Board} {G : Nat → Prop}

theorem Lands.cell {nx d : Nat} (hn : Lands w h G b nx) (hy : nx &&& column h h d ≠ 0) :
    G d ∧ b.Legal w h d ∧ IsCell h (nx &&& column h h d) d (b d).length := by
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hy
  obtain ⟨x, r, hr, rfl⟩ := exists_bit h i
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_column (by omega) hr, hn x r hr] at hi
  obtain ⟨⟨⟨hG, hw⟩, e, hlt⟩, rfl, _⟩ := hi
  refine ⟨hG, ⟨hw, by omega⟩, fun x' r' hr' => ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_column (by omega) hr', hn x' r' hr']
  constructor
  · rintro ⟨⟨_, h1, _⟩, rfl, _⟩; exact ⟨rfl, h1⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨hG, hw⟩, rfl, by omega⟩, rfl, by omega⟩

theorem Lands.ne_zero {nx d : Nat} (hn : Lands w h G b nx) (hd : b.Legal w h d) (hG : G d) :
    nx &&& column h h d ≠ 0 := by
  refine ne_zero_iff.2 ⟨bit h d (b d).length, ?_⟩
  have hle := Nat.le_of_lt hd.2
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_column (by omega) hle, hn _ _ hle]
  exact ⟨⟨⟨hG, hd.1⟩, rfl, hd.2⟩, rfl, hd.2⟩

/-- The cell above. -/
theorem testBit_up {y d r₀ : Nat} (hy : IsCell h y d r₀) (h0 : r₀ < h) (x r : Nat) (hr : r ≤ h) :
    ((y <<< 1) &&& column h h d).testBit (bit h x r) = true ↔ x = d ∧ r = r₀ + 1 ∧ r < h := by
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_column (by omega) hr, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl, h3⟩
    obtain ⟨x', r', hr', e⟩ := exists_bit h (bit h x r - 1)
    rw [e, hy x' r' hr'] at h2
    have : bit h x r = bit h x' (r' + 1) := by rw [bit_up]; omega
    have := (bit_inj hr (by omega)).1 this
    exact ⟨rfl, by omega, h3⟩
  · rintro ⟨rfl, rfl, h3⟩
    refine ⟨⟨by rw [bit_up]; omega, ?_⟩, rfl, h3⟩
    rw [bit_up, Nat.add_sub_cancel, hy _ _ (by omega)]
    exact ⟨rfl, rfl⟩

/-- The landing cells after a disc. -/
theorem Lands.drop {nx d y : Nat} {q : Player} (hn : Lands w h G b nx) (hG : G d) (hd : b.Legal w h d)
    (hy : IsCell h y d (b d).length) : Lands w h G (b.drop q d) ((nx ^^^ y) ||| ((y <<< 1) &&& column h h d)) := by
  intro x r hr
  have hu := testBit_up hy hd.2 x r hr
  have hc := hy x r hr
  have hx := hn x r hr
  rw [Nat.testBit_or, Bool.or_eq_true, hu, Nat.testBit_xor, length_drop]
  by_cases e : x = d
  · subst e
    simp only [ite_true, true_and]
    by_cases e' : r = (b x).length
    · rw [hx.2 ⟨⟨hG, hd.1⟩, e', by have := hd.2; omega⟩, hc.2 ⟨rfl, e'⟩]
      simp only [Bool.xor_self, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨k, _⟩; omega
      · rintro ⟨_, k, _⟩; omega
    · have h1 : nx.testBit (bit h x r) = false := by
        rw [Bool.eq_false_iff]; intro k; exact e' (hx.1 k).2.1
      have h2 : y.testBit (bit h x r) = false := by
        rw [Bool.eq_false_iff]; intro k; exact e' (hc.1 k).2
      rw [h1, h2]
      simp only [Bool.xor_self, Bool.false_eq_true, false_or]
      exact ⟨fun k => ⟨⟨hG, hd.1⟩, k⟩, fun k => k.2⟩
  · have h2 : y.testBit (bit h x r) = false := by
      rw [Bool.eq_false_iff]; intro k; exact e (hc.1 k).1
    rw [h2, Bool.xor_false, hx, ite_eq_right e]
    constructor
    · rintro (k | k)
      · exact k
      · exact (e k.1).elim
    · exact .inl

/-! ## Answers on top -/

/-- No two cells of `low` are on top of each other: each column has one cell to start from, and it goes up in steps of two. -/
theorem apart_of {go n start low : Nat} (hlow : lowers go n start = low)
    (hgo : ∀ c r, r ≤ h → go.testBit (bit h c r) = true → r + 2 < h)
    (hroom : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → r + 1 < h)
    (f : Nat → Nat) (hone : ∀ c r, r ≤ h → start.testBit (bit h c r) = true → r = f c) : low &&& (low <<< 1) = 0 := by
  have par : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → (r + f c) % 2 = 0 := by
    intro c r hr hi
    rw [← hlow] at hi
    refine lowers_ind (P := fun c r => (r + f c) % 2 = 0) hgo (fun c r _ hh => ?_) n start (fun c r hr hi => ?_) c r hr hi
    · have hh : (r + f c) % 2 = 0 := hh
      show (r + 2 + f c) % 2 = 0
      omega
    · have := hone c r hr hi
      show (r + f c) % 2 = 0
      omega
  apply Classical.byContradiction
  intro hne
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hne
  obtain ⟨c, r, hr, rfl⟩ := exists_bit h i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨h1, h2, h3⟩ := hi
  obtain ⟨c', r', hr', e⟩ := exists_bit h (bit h c r - 1)
  rw [e] at h3
  have h4 := hroom c' r' hr' h3
  have k : bit h c r = bit h c' (r' + 1) := by rw [bit_up]; omega
  obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 k
  have := par _ _ hr h1
  have := par _ _ hr' h3
  omega

/-- What `onTop` is. -/
theorem onTop_lows {X : Nat → Prop} {mine start low : Nat} (hlow : onTop w h (winning h mine) start = low)
    (htop : low ||| rows h (h - 1) w = rows h (h - 1) w)
    (start_iff : ∀ c r, r ≤ h → (start.testBit (bit h c r) = true ↔ ((c < w ∧ r = (b c).length) ∧ r < h) ∧ ¬X c)) :
    Lows w h b X [] mine start low := by
  have hlow : lowers (rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1))) ((h - 1) / 2) start = low := hlow
  refine lows hlow htop (apart_of hlow (fun c r hr hi => ?_) (fun c r hr hi => ?_) (fun c => (b c).length)
    fun c r hr hi => ((start_iff c r hr).1 hi).1.1.2) fun c r hr => by simpa using start_iff c r hr
  · rw [testBit_diff, testBit_rows (by omega) hr] at hi
    omega
  · have : (rows h (h - 1) w).testBit (bit h c r) = true := by rw [← htop, Nat.testBit_or, hi, Bool.true_or]
    have := (testBit_rows (by omega) hr).1 this
    omega

/-- From here on, `p` answers on top in the columns `G`: the opponent gets the cells `l`, and `p` those above them. -/
def OnTop (w h : Nat) (p : Player) (old mine : Nat) (clear last : Nat → Bool) (G : Nat → Prop) (s : Board) : Prop :=
  ∃ ob pb l y, clear (ob ||| l) = true ∧ last (pb ||| (l <<< 1)) = true ∧
    (∀ x r, G x → s.Has p.other x r → (old ||| (ob ||| l)).testBit (bit h x r) = true) ∧
    (∀ x r, r ≤ h → (mine ||| pb).testBit (bit h x r) = true → s.Has p x r) ∧
    (∀ x r, r ≤ h → y.testBit (bit h x r) = true → s.Has p x r) ∧
    (∀ x r, r ≤ h → l.testBit (bit h x r) = true → (G x ∧ x < w ∧ r + 1 < h) ∧ ¬l.testBit (bit h x (r + 1)) = true ∧
      (r + 2 < h → (winning h y).testBit (bit h x (r + 1)) = true ∨ l.testBit (bit h x (r + 2)) = true) ∧
      (s.Has p x (r + 1) ∨ (s x).length ≤ r)) ∧
    ∀ x, G x → s.Legal w h x → l.testBit (bit h x (s x).length) = true

variable {old mine : Nat} {clear last : Nat → Bool} {s : Board}

theorem OnTop.start {ob pb nx y l : Nat} (hn : Lands w h G s nx) (hl : onTop w h (winning h y) nx = l)
    (htop : l ||| rows h (h - 1) w = rows h (h - 1) w) (hclear : clear (ob ||| l) = true) (hlast : last (pb ||| (l <<< 1)) = true)
    (his : ∀ x r, G x → s.Has p.other x r → (old ||| ob).testBit (bit h x r) = true)
    (our : ∀ x r, r ≤ h → (mine ||| pb).testBit (bit h x r) = true → s.Has p x r)
    (hy : ∀ x r, r ≤ h → y.testBit (bit h x r) = true → s.Has p x r) : OnTop w h p old mine clear last G s := by
  have hlow := onTop_lows (b := s) (X := fun c => ¬G c) hl htop fun c r hr => by
    rw [hn c r hr, Classical.not_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h2, h3⟩, h4⟩, h1⟩
    · rintro ⟨⟨⟨h2, h3⟩, h4⟩, h1⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨ob, pb, l, y, hclear, hlast, fun x r hg hh => ?_, our, hy, fun x r hr hi => ?_, fun x hg hx => ?_⟩
  · rw [← Nat.or_assoc, Nat.testBit_or, his x r hg hh, Bool.true_or]
  · have k := hlow.room x r hr hi
    exact ⟨⟨Classical.not_not.1 (hlow.out x r hr hi), k⟩, hlow.apart x r (by omega) hi, fun hlt => hlow.goes_on x r hlt hi,
      .inr (by simpa using hlow.above x r hr hi)⟩
  · have := Nat.le_of_lt hx.2
    exact hlow.start_low _ ((hn x _ this).2 ⟨⟨hg, hx.1⟩, rfl, hx.2⟩)

/-- One round of answering on top. -/
theorem OnTop.move (hs : OnTop w h p old mine clear last G s) (hf : Fits w h s) {c : Nat} (hc : s.Legal w h c) (hG : G c) :
    (∃ ob, clear ob = true ∧ ∀ x r, G x → (s.drop p.other c).Has p.other x r → (old ||| ob).testBit (bit h x r) = true) ∧
    (s.drop p.other c).Legal w h c ∧
      (((s.drop p.other c).drop p c).Four w h p ∨ OnTop w h p old mine clear last G ((s.drop p.other c).drop p c)) := by
  obtain ⟨ob, pb, l, y, hcl, hla, his, our, hy, hl, hleg⟩ := hs
  have hlow := hleg c hG hc
  have hr := hf.height c
  obtain ⟨⟨_, _, room⟩, _, goes_on, _⟩ := hl c _ hr hlow
  have hd : (s.drop p.other c).Legal w h c := ⟨hc.1, by rw [length_drop_same]; exact room⟩
  have hf' := (hf.drop (p := p.other) hc).drop (p := p) hd
  have keep : ∀ {x r}, s.Has p x r → ((s.drop p.other c).drop p c).Has p x r := fun hh => has_mine.2 (.inl hh)
  have hnew : ((s.drop p.other c).drop p c).Has p c ((s c).length + 1) := has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩)
  have his' : ∀ x r, G x → (s.drop p.other c).Has p.other x r → (old ||| (ob ||| l)).testBit (bit h x r) = true := by
    intro x r hg hh
    rcases has_drop.1 hh with hh | ⟨_, rfl, rfl⟩
    · exact his x r hg hh
    · rw [Nat.testBit_or, Nat.testBit_or, hlow]; simp
  refine ⟨⟨_, hcl, his'⟩, hd, ?_⟩
  by_cases hw : (winning h y).testBit (bit h c ((s c).length + 1)) = true
  · exact .inl (four_of_disc hf' (fun x r hr hi => keep (hy x r hr hi)) (by omega) hw hnew)
  · right
    refine ⟨ob, pb, l, y, hcl, hla, fun x r hg hh => his' x r hg ((has_drop.1 hh).resolve_right fun k => p.other_ne k.1),
      fun x r hr hi => keep (our x r hr hi), fun x r hr hi => keep (hy x r hr hi), fun x r hr hi => ?_, fun x hg hx => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hl x r hr hi
      refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with h4 | h4
      · exact .inl (keep h4)
      · by_cases e : x = c
        · subst e
          by_cases e₁ : r = (s x).length
          · subst e₁; exact .inl hnew
          · have : r ≠ (s x).length + 1 := by
              rintro rfl
              exact (hl x _ (Nat.le_of_lt hc.2) hlow).2.1 hi
            right
            rw [length_drop_same, length_drop_same]; omega
        · right; rw [length_drop_ne _ _ e, length_drop_ne _ _ e]; exact h4
    · by_cases e : x = c
      · subst e
        have hlt := hx.2
        rw [length_drop_same, length_drop_same] at hlt ⊢
        exact (goes_on (by omega)).resolve_left hw
      · have e' : ((s.drop p.other c).drop p c) x = s x := by rw [Board.drop_ne _ _ e, Board.drop_ne _ _ e]
        rw [e']
        exact hleg x hg ⟨hx.1, by have := hx.2; rwa [e'] at this⟩

theorem OnTop.congr {s' : Board} (hs : OnTop w h p old mine clear last G s) (hsame : ∀ x, G x → s' x = s x)
    (hmore : ∀ x r, s.Has p x r → s'.Has p x r) : OnTop w h p old mine clear last G s' := by
  obtain ⟨ob, pb, l, y, hcl, hla, his, our, hy, hl, hleg⟩ := hs
  refine ⟨ob, pb, l, y, hcl, hla, fun x r hg hh => his x r hg ?_, fun x r hr hi => hmore _ _ (our x r hr hi),
    fun x r hr hi => hmore _ _ (hy x r hr hi), fun x r hr hi => ?_, fun x hg hx => ?_⟩
  · unfold Board.Has at hh ⊢; rwa [hsame x hg] at hh
  · obtain ⟨h1, h2, h3, h4⟩ := hl x r hr hi
    exact ⟨h1, h2, h3, h4.imp (hmore _ _) fun k => by rw [hsame x h1.1]; exact k⟩
  · unfold Board.Legal at hx
    rw [hsame x hg] at hx ⊢
    exact hleg x hg hx

theorem OnTop.full (hs : OnTop w h p old mine clear last G s) (hfull : ∀ x, x < w → h ≤ (s x).length) :
    ∃ pb, last pb = true ∧ ∀ x r, r ≤ h → (mine ||| pb).testBit (bit h x r) = true → s.Has p x r := by
  obtain ⟨ob, pb, l, y, _, hla, _, our, _, hl, _⟩ := hs
  refine ⟨_, hla, fun x r hr hi => ?_⟩
  rw [← Nat.or_assoc, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | ⟨h1, hi⟩
  · exact our x r hr hi
  · obtain ⟨x', r', hr', e⟩ := exists_bit h (bit h x r - 1)
    rw [e] at hi
    obtain ⟨⟨_, k1, k2⟩, _, _, k3⟩ := hl x' r' hr' hi
    have : bit h x r = bit h x' (r' + 1) := by rw [bit_up]; omega
    obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
    refine k3.resolve_right fun k => ?_
    have := hfull x k1
    omega

/-! ## The game goes on -/

theorem pickNat_ne {c : Bool} {t e : Nat} : pickNat c t e ≠ 0 ↔ (c = true ∧ t ≠ 0) ∨ (c = false ∧ e ≠ 0) := by
  cases c <;> simp [pickNat]

theorem andThen_ne {r : Nat} {f : Nat → Nat} (hh : andThen r f ≠ 0) : r ≠ 0 ∧ ∃ t, f t ≠ 0 := by
  cases r with
  | zero => exact (hh rfl).elim
  | succ t => exact ⟨by omega, t, hh⟩

theorem oneOf_is {a b c k : Nat} : oneOf a b c k = a ∨ oneOf a b c k = b ∨ oneOf a b c k = c := by
  match k with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | k + 2 => exact .inr (.inr rfl)

/-- The landing cells after a disc on `y` in column `d`. -/
def nextOf (h nx y d : Nat) : Nat := (nx ^^^ y) ||| ((y <<< 1) &&& column h h d)

variable {a₀ b₀ c₀ : Nat} {win : Nat → Nat → Nat}

/-- What `duel` has made sure of: `p` can answer on top from here on, or there's an answer to each move. -/
theorem duel_cases {n ob pb nx W t : Nat}
    (hd : duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) (n + 1) ob pb nx W t ≠ 0) :
    (onTop w h W nx ||| rows h (h - 1) w = rows h (h - 1) w ∧ clear (ob ||| onTop w h W nx) = true ∧
      last (pb ||| (onTop w h W nx <<< 1)) = true) ∨
    (nx ≠ 0 ∧ ∀ c, (c = a₀ ∨ c = b₀ ∨ c = c₀) → ∀ m, nx &&& column h h c = m → m ≠ 0 →
      ((W &&& ((m <<< 1) &&& column h h c) ≠ 0 ∧ clear (ob ||| m) = true) ∨
      ∃ d, (d = a₀ ∨ d = b₀ ∨ d = c₀) ∧ ∀ y, nextOf h nx m c &&& column h h d = y → y ≠ 0 ∧
        ((W &&& y ≠ 0 ∧ clear (ob ||| m) = true) ∨
        ∃ t', duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) n (ob ||| m) (pb ||| y)
          (nextOf h (nextOf h nx m c) y d) (win (pb ||| y) W) t' ≠ 0))) := by
  generalize hans : (fun o nx t => answerIn (clear o) (fun pb' nx' t => duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) n o pb' nx' (win pb' W) t)
    W pb nx (t / 4) (oneOf (column h h a₀) (column h h b₀) (column h h c₀) (t % 4))) = answer
  have e : duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) (n + 1) ob pb nx W t =
      pickNat (Nat.beq (t % 2) 1) (pickNat (both (Nat.beq (onTop w h W nx ||| rows h (h - 1) w) (rows h (h - 1) w))
        (both (clear (ob ||| onTop w h W nx)) (last (pb ||| (onTop w h W nx <<< 1))))) (t / 2 + 1) 0) (
      pickNat (Nat.beq nx 0) 0 (
      andThen (moveIn clear answer W ob nx (column h h a₀) (t / 2)) fun t =>
      andThen (moveIn clear answer W ob nx (column h h b₀) t) fun t => moveIn clear answer W ob nx (column h h c₀) t)) := by subst hans; rfl
  rw [e] at hd
  rcases pickNat_ne.1 hd with ⟨_, hd⟩ | ⟨_, hd⟩
  · rcases pickNat_ne.1 hd with ⟨hs, _⟩ | ⟨_, hd⟩
    · simp only [both_iff, beq_iff] at hs; exact .inl hs
    · exact (hd rfl).elim
  rcases pickNat_ne.1 hd with ⟨_, k⟩ | ⟨h0, hd⟩
  · exact (k rfl).elim
  refine .inr ⟨Nat.ne_of_beq_eq_false h0, ?_⟩
  obtain ⟨h1, t₂, hd⟩ := andThen_ne hd
  obtain ⟨h2, t₃, h3⟩ := andThen_ne hd
  have main : ∀ c t, moveIn clear answer W ob nx (column h h c) t ≠ 0 → ∀ m, nx &&& column h h c = m → m ≠ 0 →
      ((W &&& ((m <<< 1) &&& column h h c) ≠ 0 ∧ clear (ob ||| m) = true) ∨
      ∃ d, (d = a₀ ∨ d = b₀ ∨ d = c₀) ∧ ∀ y, nextOf h nx m c &&& column h h d = y → y ≠ 0 ∧
        ((W &&& y ≠ 0 ∧ clear (ob ||| m) = true) ∨
        ∃ t', duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) n (ob ||| m) (pb ||| y)
          (nextOf h (nextOf h nx m c) y d) (win (pb ||| y) W) t' ≠ 0)) := by
    rintro c t hm m rfl hne
    have em : moveIn clear answer W ob nx (column h h c) t = pickNat (Nat.beq (nx &&& column h h c) 0) (t + 1)
        (pickNat (some? (W &&& (((nx &&& column h h c) <<< 1) &&& column h h c))) (pickNat (clear (ob ||| (nx &&& column h h c))) (t + 1) 0)
          (answer (ob ||| (nx &&& column h h c)) (nextOf h nx (nx &&& column h h c) c) t)) := rfl
    rw [em] at hm
    generalize nx &&& column h h c = m at *
    rcases pickNat_ne.1 hm with ⟨k, _⟩ | ⟨_, hm⟩
    · exact (hne (beq_iff.1 k)).elim
    rcases pickNat_ne.1 hm with ⟨hw, hm⟩ | ⟨_, hm⟩
    · rcases pickNat_ne.1 hm with ⟨hcl, _⟩ | ⟨_, k⟩
      · exact .inl ⟨some?_iff.1 hw, hcl⟩
      · exact (k rfl).elim
    right
    have ans : ∀ d, answerIn (clear (ob ||| m)) (fun pb' nx' t => duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) n (ob ||| m) pb' nx' (win pb' W) t)
          W pb (nextOf h nx m c) (t / 4) (column h h d) ≠ 0 →
        ∀ y, nextOf h nx m c &&& column h h d = y → y ≠ 0 ∧ ((W &&& y ≠ 0 ∧ clear (ob ||| m) = true) ∨
        ∃ t', duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) n (ob ||| m) (pb ||| y)
          (nextOf h (nextOf h nx m c) y d) (win (pb ||| y) W) t' ≠ 0) := by
      rintro d ha y rfl
      have ea : ∀ g t, answerIn (clear (ob ||| m)) g W pb (nextOf h nx m c) t (column h h d) = pickNat (Nat.beq (nextOf h nx m c &&& column h h d) 0) 0
          (pickNat (some? (W &&& (nextOf h nx m c &&& column h h d))) (pickNat (clear (ob ||| m)) (t + 1) 0) (g (pb ||| (nextOf h nx m c &&& column h h d))
            (nextOf h (nextOf h nx m c) (nextOf h nx m c &&& column h h d) d) t)) := fun _ _ => rfl
      rw [ea] at ha
      rcases pickNat_ne.1 ha with ⟨_, k⟩ | ⟨hy, ha⟩
      · exact (k rfl).elim
      refine ⟨Nat.ne_of_beq_eq_false hy, ?_⟩
      rcases pickNat_ne.1 ha with ⟨hw, ha⟩ | ⟨_, ha⟩
      · rcases pickNat_ne.1 ha with ⟨hcl, _⟩ | ⟨_, k⟩
        · exact .inl ⟨some?_iff.1 hw, hcl⟩
        · exact (k rfl).elim
      · exact .inr ⟨_, ha⟩
    subst hans
    have hm : answerIn (clear (ob ||| m)) (fun pb' nx' t => duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) n (ob ||| m) pb' nx' (win pb' W) t)
        W pb (nextOf h nx m c) (t / 4) (oneOf (column h h a₀) (column h h b₀) (column h h c₀) (t % 4)) ≠ 0 := hm
    rcases oneOf_is (a := column h h a₀) (b := column h h b₀) (c := column h h c₀) (k := t % 4) with e | e | e <;> rw [e] at hm
    · exact ⟨_, .inl rfl, ans _ hm⟩
    · exact ⟨_, .inr (.inl rfl), ans _ hm⟩
    · exact ⟨_, .inr (.inr rfl), ans _ hm⟩
  rintro c (rfl | rfl | rfl)
  · exact main _ _ h1
  · exact main _ _ h2
  · exact main _ _ h3

/-- The opponent's discs satisfy `clear` at any time, because they do at the end. -/
theorem duel_clear (hmono : ∀ x y, Sub x y → clear y = true → clear x = true) :
    ∀ (n ob pb nx W t : Nat) (s : Board), Lands w h (fun x => x = a₀ ∨ x = b₀ ∨ x = c₀) s nx →
      duel w h clear last win (column h h a₀) (column h h b₀) (column h h c₀) n ob pb nx W t ≠ 0 → clear ob = true := by
  intro n
  induction n with
  | zero => intro ob pb nx W t s _ hd; exact (hd rfl).elim
  | succ n ih =>
    intro ob pb nx W t s hn hd
    have sub : ∀ m, Sub ob (ob ||| m) := fun m i hi => by rw [Nat.testBit_or, hi, Bool.true_or]
    rcases duel_cases hd with ⟨_, hcl, _⟩ | ⟨hne, hall⟩
    · exact hmono _ _ (sub _) hcl
    · obtain ⟨i, hi⟩ := ne_zero_iff.1 hne
      obtain ⟨x, r, hr, rfl⟩ := exists_bit h i
      obtain ⟨⟨hG, hw⟩, rfl, hlt⟩ := (hn x r hr).1 hi
      have hm := hn.ne_zero ⟨hw, hlt⟩ hG
      refine hmono _ (ob ||| (nx &&& column h h x)) (sub _) ?_
      rcases hall x hG _ rfl hm with ⟨_, k⟩ | ⟨d, hd, hy⟩
      · exact k
      · obtain ⟨hy0, ⟨_, k⟩ | ⟨t', ht⟩⟩ := hy _ rfl
        · exact k
        · have h1 := hn.drop (q := .first) hG ⟨hw, hlt⟩ (hn.cell hm).2.2
          have h2 := h1.drop (q := .first) hd (h1.cell hy0).2.1 (h1.cell hy0).2.2
          exact ih _ _ _ _ _ _ h2 ht

/-- What holds for a group before each move of the opponent: the game goes on, or answering on top does the rest. `old` has the opponent's discs from
before. -/
def InDuel (w h : Nat) (p : Player) (old mine : Nat) (clear last : Nat → Bool) (win : Nat → Nat → Nat)
    (a b c : Nat) (s : Board) : Prop :=
  (∃ n ob pb nx W t, duel w h clear last win (column h h a) (column h h b) (column h h c) n ob pb nx W t ≠ 0 ∧
    (∀ x r, (x = a ∨ x = b ∨ x = c) → s.Has p.other x r → (old ||| ob).testBit (bit h x r) = true) ∧
    (∀ x r, r ≤ h → (mine ||| pb).testBit (bit h x r) = true → s.Has p x r) ∧
    Lands w h (fun x => x = a ∨ x = b ∨ x = c) s nx ∧
    ∃ y, W = winning h y ∧ ∀ x r, r ≤ h → y.testBit (bit h x r) = true → s.Has p x r) ∨
  OnTop w h p old mine clear last (fun x => x = a ∨ x = b ∨ x = c) s

/-- A cell where `p` wins. -/
theorem wins_at {W y d r : Nat} (hf : Fits w h s) (hy : IsCell h y d r) (hr : r ≤ h)
    (hW : ∃ z, W = winning h z ∧ ∀ x r, r ≤ h → z.testBit (bit h x r) = true → s.Has p x r)
    (hne : W &&& y ≠ 0) (hd : s.Has p d r) : s.Four w h p := by
  obtain ⟨z, rfl, hz⟩ := hW
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hne
  obtain ⟨x, r', hr', rfl⟩ := exists_bit h i
  rw [Nat.testBit_and, Bool.and_eq_true, hy x r' hr'] at hi
  obtain ⟨hi, rfl, rfl⟩ := hi
  exact four_of_disc hf hz hr hi hd

/-- What the opponent's discs in the group satisfy. -/
theorem InDuel.their_discs (hmono : ∀ x y, Sub x y → clear y = true → clear x = true)
    (hs : InDuel w h p old mine clear last win a₀ b₀ c₀ s) :
    ∃ ob, clear ob = true ∧ ∀ x r, (x = a₀ ∨ x = b₀ ∨ x = c₀) → s.Has p.other x r → (old ||| ob).testBit (bit h x r) = true := by
  rcases hs with ⟨n, ob, pb, nx, W, t, hd, his, _, hn, _⟩ | ⟨ob, _, l, _, hcl, _, his, _⟩
  · exact ⟨ob, duel_clear hmono _ _ _ _ _ _ _ hn hd, his⟩
  · exact ⟨_, hcl, his⟩

/-- **One round.** The opponent drops a disc into column `c` of the group. Their discs still satisfy `clear`, and `p` has an answer in the
group that wins or lets the game go on. -/
theorem InDuel.move (hmono : ∀ x y, Sub x y → clear y = true → clear x = true)
    (hwin : ∀ pb W, win pb W = W ∨ win pb W = winning h (mine ||| pb))
    (hs : InDuel w h p old mine clear last win a₀ b₀ c₀ s) (hf : Fits w h s) {c : Nat} (hc : s.Legal w h c)
    (hx : c = a₀ ∨ c = b₀ ∨ c = c₀) :
    (∃ ob, clear ob = true ∧ ∀ x r, (x = a₀ ∨ x = b₀ ∨ x = c₀) → (s.drop p.other c).Has p.other x r →
      (old ||| ob).testBit (bit h x r) = true) ∧
    ∃ d, (d = a₀ ∨ d = b₀ ∨ d = c₀) ∧ (s.drop p.other c).Legal w h d ∧
      (((s.drop p.other c).drop p d).Four w h p ∨
        InDuel w h p old mine clear last win a₀ b₀ c₀ ((s.drop p.other c).drop p d)) := by
  have top : OnTop w h p old mine clear last (fun x => x = a₀ ∨ x = b₀ ∨ x = c₀) s →
      (∃ ob, clear ob = true ∧ ∀ x r, (x = a₀ ∨ x = b₀ ∨ x = c₀) → (s.drop p.other c).Has p.other x r →
        (old ||| ob).testBit (bit h x r) = true) ∧
      ∃ d, (d = a₀ ∨ d = b₀ ∨ d = c₀) ∧ (s.drop p.other c).Legal w h d ∧
        (((s.drop p.other c).drop p d).Four w h p ∨
          InDuel w h p old mine clear last win a₀ b₀ c₀ ((s.drop p.other c).drop p d)) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := hs.move hf hc hx
    exact ⟨h1, c, hx, h2, h3.imp id .inr⟩
  rcases hs with ⟨n, ob, pb, nx, W, t, hd, his, our, hn, hW⟩ | hs
  rotate_left
  · exact top hs
  cases n with
  | zero => exact (hd rfl).elim
  | succ n =>
  rcases duel_cases hd with ⟨htop, hcl, hla⟩ | ⟨_, hall⟩
  · obtain ⟨y, rfl, hy⟩ := hW
    exact top (.start hn rfl htop hcl hla his our hy)
  have hne := hn.ne_zero hc hx
  obtain ⟨_, _, hcell⟩ := hn.cell hne
  have hall := hall c hx _ rfl hne
  generalize nx &&& column h h c = m at *
  have hf' := hf.drop (p := p.other) hc
  have his' : ∀ x r, (x = a₀ ∨ x = b₀ ∨ x = c₀) → (s.drop p.other c).Has p.other x r →
      (old ||| (ob ||| m)).testBit (bit h x r) = true := by
    intro x r hg hh
    rw [← Nat.or_assoc, Nat.testBit_or, Bool.or_eq_true]
    rcases has_drop.1 hh with hh | ⟨_, rfl, rfl⟩
    · exact .inl (his x r hg hh)
    · exact .inr ((hcell _ _ (hf.height _)).2 ⟨rfl, rfl⟩)
  have keep : ∀ {d x r}, s.Has p x r → ((s.drop p.other c).drop p d).Has p x r := fun hh => has_mine.2 (.inl hh)
  have hW' : ∀ d, ∃ z, W = winning h z ∧ ∀ x r, r ≤ h → z.testBit (bit h x r) = true →
      ((s.drop p.other c).drop p d).Has p x r := fun d => by
    obtain ⟨z, e, hz⟩ := hW
    exact ⟨z, e, fun x r hr hi => keep (hz x r hr hi)⟩
  rcases hall with ⟨hw, hcl⟩ | ⟨d, hg, hy⟩
  · -- `p` wins right on top
    refine ⟨⟨_, hcl, his'⟩, ?_⟩
    obtain ⟨i, hi⟩ := ne_zero_iff.1 hw
    obtain ⟨x', r', hr', rfl⟩ := exists_bit h i
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_up hcell hc.2 x' r' hr'] at hi
    obtain ⟨hi, rfl, rfl, hlt⟩ := hi
    have hl : (s.drop p.other x').Legal w h x' := ⟨hc.1, by rw [length_drop_same]; exact hlt⟩
    refine ⟨x', hx, hl, .inl ?_⟩
    obtain ⟨z, rfl, hz⟩ := hW' x'
    exact four_of_disc (hf'.drop hl) hz hr' hi (has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩))
  · -- an answer in column `d`
    have hn' : Lands w h _ _ (nextOf h nx m c) := hn.drop (q := p.other) hx hc hcell
    obtain ⟨hne', hy⟩ := hy _ rfl
    obtain ⟨_, hl, hcell'⟩ := hn'.cell hne'
    generalize nextOf h nx m c &&& column h h d = y at *
    have hnew : ((s.drop p.other c).drop p d).Has p d ((s.drop p.other c) d).length := has_mine.2 (.inr ⟨rfl, rfl⟩)
    rcases hy with ⟨hw, hcl⟩ | ⟨t', ht⟩
    · exact ⟨⟨_, hcl, his'⟩, d, hg, hl, .inl (wins_at (hf'.drop hl) hcell' (Nat.le_of_lt hl.2) (hW' d) hw hnew)⟩
    · have hn'' : Lands w h _ _ (nextOf h (nextOf h nx m c) y d) := hn'.drop (q := p) hg hl hcell'
      refine ⟨⟨_, duel_clear hmono _ _ _ _ _ _ _ hn'' ht, his'⟩, d, hg, hl, .inr (.inl ?_)⟩
      have our' : ∀ x r, r ≤ h → (mine ||| (pb ||| y)).testBit (bit h x r) = true →
          ((s.drop p.other c).drop p d).Has p x r := by
        intro x r hr hi
        rw [← Nat.or_assoc, Nat.testBit_or, Bool.or_eq_true] at hi
        rcases hi with hi | hi
        · exact keep (our x r hr hi)
        · obtain ⟨rfl, rfl⟩ := (hcell' x r hr).1 hi
          exact hnew
      refine ⟨n, ob ||| m, pb ||| y, _, _, _, ht, fun x r hg' hh => his' x r hg' ?_, our', hn'', ?_⟩
      · exact (has_drop.1 hh).resolve_right fun k => p.other_ne k.1
      · rcases hwin (pb ||| y) W with e | e
        · rw [e]; exact hW' d
        · exact ⟨_, e, our'⟩

/-- Discs in other columns change nothing. -/
theorem InDuel.congr {s' : Board} (hs : InDuel w h p old mine clear last win a₀ b₀ c₀ s)
    (hsame : ∀ x, (x = a₀ ∨ x = b₀ ∨ x = c₀) → s' x = s x) (hmore : ∀ x r, s.Has p x r → s'.Has p x r) :
    InDuel w h p old mine clear last win a₀ b₀ c₀ s' := by
  rcases hs with ⟨n, ob, pb, nx, W, t, hd, his, our, hn, z, e, hz⟩ | hs
  · refine .inl ⟨n, ob, pb, nx, W, t, hd, fun x r hg hh => his x r hg ?_, fun x r hr hi => hmore _ _ (our x r hr hi),
      fun x r hr => ?_, z, e, fun x r hr hi => hmore _ _ (hz x r hr hi)⟩
    · unfold Board.Has at hh ⊢; rwa [hsame x hg] at hh
    · rw [hn x r hr]
      by_cases hg : x = a₀ ∨ x = b₀ ∨ x = c₀
      · rw [hsame x hg]
      · exact ⟨fun k => (hg k.1.1).elim, fun k => (hg k.1.1).elim⟩
  · exact .inr (hs.congr hsame hmore)

/-- When the columns are full, `last` holds. -/
theorem InDuel.full (hs : InDuel w h p old mine clear last win a₀ b₀ c₀ s) (hfull : ∀ x, x < w → h ≤ (s x).length) :
    ∃ pb, last pb = true ∧ ∀ x r, r ≤ h → (mine ||| pb).testBit (bit h x r) = true → s.Has p x r := by
  rcases hs with ⟨n, ob, pb, nx, W, t, hd, his, our, hn, y, rfl, hy⟩ | hs
  rotate_left
  · exact hs.full hfull
  cases n with
  | zero => exact (hd rfl).elim
  | succ n =>
    rcases duel_cases hd with ⟨htop, hcl, hla⟩ | ⟨hne, _⟩
    · exact OnTop.full (.start hn rfl htop hcl hla his our hy) hfull
    · obtain ⟨i, hi⟩ := ne_zero_iff.1 hne
      obtain ⟨x, r, hr, rfl⟩ := exists_bit h i
      obtain ⟨⟨_, hw⟩, e, hlt⟩ := (hn x r hr).1 hi
      have := hfull x hw
      omega

end Connect4
