import Connect4.Checker

/-!
# Plans work

"Answer on top" keeps its promise: if `plan` says yes, then `p` reaches the goal whatever the opponent
does (`plan_holds`).
-/

namespace Connect4

theorem Player.ne_other (p : Player) : p ≠ p.other := fun e => p.other_ne e.symm

/-! ## Reaching the goal -/

theorem empties_eq_zero {w h : Nat} {b : Board} (hb : ∀ c, ¬b.Legal w h c) : empties h b w = 0 := by
  have : ∀ w', w' ≤ w → empties h b w' = 0 := by
    intro w' hw'
    induction w' with
    | zero => rfl
    | succ w' ih =>
      have := hb w'
      simp only [Board.Legal, not_and, Nat.not_lt] at this
      have := this (by omega)
      simp only [empties, ih (by omega)]
      omega
  exact this w (Nat.le_refl w)

/-- The opponent is to move on `b`, and `p` reaches the goal: `p` can force a win if `win` is true, and
the opponent can't if `win` is false. -/
def Holds (w h : Nat) (win : Bool) (p : Player) (b : Board) : Prop :=
  if win = true then Forces w h p (empties h b w) p.other b
  else ¬Forces w h p.other (empties h b w) p.other b

/-- `p` reaches the goal if the opponent's moves don't win and `p` has a good answer to each. -/
theorem Holds.step {w h : Nat} {win : Bool} {p : Player} {b : Board}
    (hw : win = true → ∃ c, b.Legal w h c)
    (H : ∀ c, b.Legal w h c → ¬(b.drop p.other c).Four w h p.other ∧
      ((win = false ∧ ∀ d, ¬(b.drop p.other c).Legal w h d) ∨
       ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
        Holds w h win p ((b.drop p.other c).drop p d)))) :
    Holds w h win p b := by
  unfold Holds
  cases win with
  | true =>
    rw [ite_eq_left rfl]
    obtain ⟨c₀, h₀⟩ := hw rfl
    have e₀ := empties_drop (p := p.other) h₀
    obtain ⟨n, hn⟩ : ∃ n, empties h b w = n + 1 := ⟨_, e₀.symm⟩
    rw [hn, Forces, ite_eq_right p.other_ne]
    intro c hc
    obtain ⟨h4, h5⟩ := H c hc
    refine ⟨h4, ?_⟩
    rcases h5 with ⟨h5, _⟩ | ⟨d, hd, h5⟩
    · simp at h5
    · have e₁ := empties_drop (p := p.other) hc
      have e₂ := empties_drop (p := p) hd
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm, Player.other_other, Forces, ite_eq_left rfl]
      refine ⟨d, hd, h5.imp id fun h5 => ?_⟩
      rw [Holds, ite_eq_left rfl] at h5
      have : empties h ((b.drop p.other c).drop p d) w = m := by omega
      rwa [this] at h5
  | false =>
    rw [ite_eq_right (by simp)]
    intro hf
    cases hn : empties h b w with
    | zero => rw [hn] at hf; exact hf
    | succ n =>
      rw [hn, Forces, ite_eq_left rfl] at hf
      obtain ⟨c, hc, hf⟩ := hf
      obtain ⟨h4, h5⟩ := H c hc
      have hf := hf.resolve_left h4
      have e₁ := empties_drop (p := p.other) hc
      rcases h5 with ⟨_, h5⟩ | ⟨d, hd, h5⟩
      · have := empties_eq_zero h5
        have : n = 0 := by omega
        subst this
        exact hf
      · have e₂ := empties_drop (p := p) hd
        obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [hm, Player.other_other, Forces, ite_eq_right p.ne_other] at hf
        obtain ⟨k4, hf⟩ := hf d hd
        have h5 := h5.resolve_left k4
        rw [Holds, ite_eq_right (by simp)] at h5
        have : empties h ((b.drop p.other c).drop p d) w = m := by omega
        rw [this] at h5
        exact h5 hf

/-! ## A disc of the opponent, a disc of `p` -/

theorem has_mine {b : Board} {p : Player} {c d c' r : Nat} :
    ((b.drop p.other c).drop p d).Has p c' r ↔
      b.Has p c' r ∨ (c' = d ∧ r = ((b.drop p.other c) d).length) := by
  rw [has_drop, has_drop]
  simp [p.ne_other]

theorem has_theirs {b : Board} {p : Player} {c d c' r : Nat} :
    ((b.drop p.other c).drop p d).Has p.other c' r ↔
      b.Has p.other c' r ∨ (c' = c ∧ r = (b c).length) := by
  rw [has_drop, has_drop]
  simp [p.other_ne]

theorem length_drop_same (b : Board) (q : Player) (c : Nat) :
    ((b.drop q c) c).length = (b c).length + 1 := by
  simp

theorem length_drop_ne (b : Board) (q : Player) {c c' : Nat} (hc : c' ≠ c) :
    ((b.drop q c) c').length = (b c').length := by
  rw [Board.drop_ne _ _ hc]

theorem length_drop (b : Board) (q : Player) (c x : Nat) :
    ((b.drop q c) x).length = if x = c then (b c).length + 1 else (b x).length := by
  split
  · next e => rw [e, length_drop_same]
  · next e => exact length_drop_ne _ _ e

/-- A disc on a winning cell wins. -/
theorem four_of_disc {w h : Nat} {b : Board} {p : Player} {mine c r : Nat} (hb : Fits w h b)
    (hm : ∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b.Has p c r) (hr : r ≤ h)
    (hw : (winning h mine).testBit (bit h c r) = true) (hd : b.Has p c r) : b.Four w h p := by
  have key : ∀ i, (mine ||| 2 ^ bit h c r).testBit i = true ↔
      mine.testBit i = true ∨ i = bit h c r := by
    intro i
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
    exact or_congr Iff.rfl eq_comm
  refine board_of_four (x := mine ||| 2 ^ bit h c r) hb ?_
    (four_of_winning hw (fun i hi => (key i).2 (.inl hi)) ((key _).2 (.inr rfl)))
  intro c' r' hr' hi
  rcases (key _).1 hi with hi | hi
  · exact hm _ _ hr' hi
  · obtain ⟨rfl, rfl⟩ := (bit_inj hr' hr).1 hi
    exact hd

/-! ## Answering on top -/

/-- The cells `low` are the ones where the opponent will drop discs, and `p` gets the cell above each. -/
structure Lows (w h : Nat) (p : Player) (b : Board) (mine low : Nat) : Prop where
  fits : Fits w h b
  room : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → c < w ∧ r + 1 < h
  apart : ∀ c r, r + 1 ≤ h → low.testBit (bit h c r) = true → ¬low.testBit (bit h c (r + 1)) = true
  goes_on : ∀ c r, r + 2 < h → low.testBit (bit h c r) = true →
    (winning h mine).testBit (bit h c (r + 1)) = true ∨ low.testBit (bit h c (r + 2)) = true
  mine : ∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b.Has p c r

/-- The opponent gets at most the cells `theirs`, and `p` gets at least the cells `ours`. -/
structure Gets (w h : Nat) (win : Bool) (p : Player) (b : Board) (low theirs ours : Nat) : Prop where
  has : ∀ c r, b.Has p.other c r → theirs.testBit (bit h c r) = true
  low : Sub low theirs
  safe : four h theirs = false
  line : win = true → four h ours = true

/-- One round of answering on top: the opponent drops a disc into column `c`, `p` drops one on it. -/
theorem Lows.round {w h : Nat} {p : Player} {b : Board} {mine low c : Nat}
    (hl : Lows w h p b mine low) (hc : b.Legal w h c)
    (hlow : low.testBit (bit h c (b c).length) = true) :
    (b.drop p.other c).Legal w h c ∧ Lows w h p ((b.drop p.other c).drop p c) mine low := by
  have hr := (hl.room c _ (hl.fits.height c) hlow).2
  have hd : (b.drop p.other c).Legal w h c := ⟨hc.1, by rw [length_drop_same]; exact hr⟩
  exact ⟨hd, { hl with
    fits := (hl.fits.drop hc).drop hd
    mine := fun c' r hr hm => has_mine.2 (.inl (hl.mine c' r hr hm)) }⟩

/-- After a round in column `c`, either `p` has won, or the next cell of the column is in `low` again. -/
theorem Lows.next {w h : Nat} {p : Player} {b : Board} {mine low c : Nat}
    (hl : Lows w h p b mine low) (hc : b.Legal w h c)
    (hlow : low.testBit (bit h c (b c).length) = true)
    (h4 : ¬((b.drop p.other c).drop p c).Four w h p)
    (hc' : ((b.drop p.other c).drop p c).Legal w h c) :
    low.testBit (bit h c (((b.drop p.other c).drop p c) c).length) = true := by
  have hlen : (((b.drop p.other c).drop p c) c).length = (b c).length + 2 := by simp
  have hlt := hc'.2
  rw [hlen] at hlt ⊢
  rcases hl.goes_on c _ hlt hlow with hw | hw
  · have hr := (hl.round hc hlow).2
    refine absurd (four_of_disc hr.fits hr.mine (by omega) hw ?_) h4
    exact has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩)
  · exact hw

/-- The opponent's disc in column `c` doesn't complete a line. -/
theorem Gets.quiet {w h : Nat} {win : Bool} {p : Player} {b : Board} {low theirs ours c : Nat}
    (hg : Gets w h win p b low theirs ours)
    (hc : theirs.testBit (bit h c (b c).length) = true) :
    ¬(b.drop p.other c).Four w h p.other := by
  intro h4
  have : four h theirs = true := four_of_board (fun c' r hr => by
    rcases has_drop.1 hr with hr | ⟨_, rfl, rfl⟩
    · exact hg.has _ _ hr
    · exact hc) h4
  simp [hg.safe] at this

theorem Gets.moves {w h : Nat} {win : Bool} {p : Player} {b : Board} {low theirs ours c d : Nat}
    (hg : Gets w h win p b low theirs ours)
    (hc : theirs.testBit (bit h c (b c).length) = true) :
    Gets w h win p ((b.drop p.other c).drop p d) low theirs ours :=
  { hg with
    has := fun c' r hr => by
      rcases has_theirs.1 hr with hr | ⟨rfl, rfl⟩
      · exact hg.has _ _ hr
      · exact hc }

/-- `p`'s cells: those of `ours` that `p` doesn't have yet are above empty cells of `low`. -/
def Waiting (h : Nat) (p : Player) (b : Board) (low ours : Nat) : Prop :=
  ∀ c r, r ≤ h → ours.testBit (bit h c r) = true → b.Has p c r ∨
    ∃ s, r = s + 1 ∧ low.testBit (bit h c s) = true ∧ (b c).length ≤ s

theorem Waiting.round {w h : Nat} {p : Player} {b : Board} {mine low ours c : Nat}
    (hl : Lows w h p b mine low) (hlow : low.testBit (bit h c (b c).length) = true)
    (hq : Waiting h p b low ours) : Waiting h p ((b.drop p.other c).drop p c) low ours := by
  intro c' r hr hi
  rcases hq c' r hr hi with hh | ⟨s, rfl, hs, hle⟩
  · exact .inl (has_mine.2 (.inl hh))
  · by_cases e : c' = c
    · subst e
      by_cases e₁ : s = (b c').length
      · subst e₁
        exact .inl (has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩))
      · have : s ≠ (b c').length + 1 := by
          rintro rfl
          exact hl.apart c' _ (by omega) hlow hs
        refine .inr ⟨s, rfl, hs, ?_⟩
        simp only [Board.drop_same, List.length_append, List.length_singleton]
        omega
    · refine .inr ⟨s, rfl, hs, ?_⟩
      rw [length_drop_ne _ _ e, length_drop_ne _ _ e]
      exact hle

/-- Answering on top reaches the goal. -/
theorem follow_holds {w h : Nat} {win : Bool} {p : Player} {mine low theirs ours : Nat} :
    ∀ (n : Nat) (b : Board), empties h b w = n → Lows w h p b mine low →
      Gets w h win p b low theirs ours → Waiting h p b low ours →
      (∀ c, b.Legal w h c → low.testBit (bit h c (b c).length) = true) →
      (win = true → ¬b.Four w h p) → Holds w h win p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn hl hg hq hstart h4
    apply Holds.step
    · -- while `p` hasn't won, there's a cell left that `p` is waiting for
      intro hwin
      apply Classical.byContradiction
      intro hno
      refine h4 hwin (board_of_four hl.fits (fun c r hr hi => ?_) (hg.line hwin))
      rcases hq c r hr hi with hh | ⟨s, rfl, hs, hle⟩
      · exact hh
      · have := hl.room c s (by omega) hs
        exact absurd ⟨c, this.1, by omega⟩ hno
    · intro c hc
      have hlow := hstart c hc
      have ht := hg.low _ hlow
      refine ⟨hg.quiet ht, .inr ⟨c, (hl.round hc hlow).1, ?_⟩⟩
      by_cases k4 : ((b.drop p.other c).drop p c).Four w h p
      · exact .inl k4
      · refine .inr (ih _ ?_ _ rfl (hl.round hc hlow).2 (hg.moves ht) (hq.round hl hlow) ?_
          (fun _ => k4))
        · have := empties_drop (p := p.other) hc
          have := empties_drop (p := p) (hl.round hc hlow).1
          omega
        · intro c' hc'
          by_cases e : c' = c
          · subst e
            exact hl.next hc hlow k4 hc'
          · rw [length_drop_ne _ _ e, length_drop_ne _ _ e]
            refine hstart c' ⟨hc'.1, ?_⟩
            have := hc'.2
            rwa [length_drop_ne _ _ e, length_drop_ne _ _ e] at this

/-- Answering on top reaches the goal, also if the first disc in one of the columns `x` and `y` is
answered in the other one. `theirs₁` and `ours₁` are the cells that the two get if the opponent goes
first in `x`, `theirs₂` and `ours₂` if it's in `y`. -/
theorem follow_pair_holds {w h : Nat} {win : Bool} {p : Player}
    {mine low x y theirs₁ ours₁ theirs₂ ours₂ : Nat} (hxy : x ≠ y) :
    ∀ (n : Nat) (b : Board), empties h b w = n → Lows w h p b mine low →
      Gets w h win p b low theirs₁ ours₁ → Gets w h win p b low theirs₂ ours₂ →
      b.Legal w h x → b.Legal w h y →
      theirs₁.testBit (bit h x (b x).length) = true → theirs₂.testBit (bit h y (b y).length) = true →
      (¬low.testBit (bit h x (b x).length) = true) → (¬low.testBit (bit h y (b y).length) = true) →
      (∀ c r, r ≤ h → ours₁.testBit (bit h c r) = true → b.Has p c r ∨ (c = y ∧ r = (b y).length) ∨
        ∃ s, r = s + 1 ∧ low.testBit (bit h c s) = true ∧ (b c).length ≤ s) →
      (∀ c r, r ≤ h → ours₂.testBit (bit h c r) = true → b.Has p c r ∨ (c = x ∧ r = (b x).length) ∨
        ∃ s, r = s + 1 ∧ low.testBit (bit h c s) = true ∧ (b c).length ≤ s) →
      (∀ c, c ≠ x → c ≠ y → b.Legal w h c → low.testBit (bit h c (b c).length) = true) →
      ((b x).length + 1 < h → low.testBit (bit h x ((b x).length + 1)) = true) →
      ((b y).length + 1 < h → low.testBit (bit h y ((b y).length + 1)) = true) →
      Holds w h win p b := by
  -- the opponent goes first in `x`, `p` answers in `y`
  have swap : ∀ {x y theirs ours : Nat} {b : Board}, x ≠ y → Lows w h p b mine low →
      Gets w h win p b low theirs ours → b.Legal w h x → b.Legal w h y →
      theirs.testBit (bit h x (b x).length) = true →
      (¬low.testBit (bit h x (b x).length) = true) → (¬low.testBit (bit h y (b y).length) = true) →
      (∀ c r, r ≤ h → ours.testBit (bit h c r) = true → b.Has p c r ∨ (c = y ∧ r = (b y).length) ∨
        ∃ s, r = s + 1 ∧ low.testBit (bit h c s) = true ∧ (b c).length ≤ s) →
      (∀ c, c ≠ x → c ≠ y → b.Legal w h c → low.testBit (bit h c (b c).length) = true) →
      ((b x).length + 1 < h → low.testBit (bit h x ((b x).length + 1)) = true) →
      ((b y).length + 1 < h → low.testBit (bit h y ((b y).length + 1)) = true) →
      ¬(b.drop p.other x).Four w h p.other ∧
        ((win = false ∧ ∀ d, ¬(b.drop p.other x).Legal w h d) ∨
         ∃ d, (b.drop p.other x).Legal w h d ∧ (((b.drop p.other x).drop p d).Four w h p ∨
          Holds w h win p ((b.drop p.other x).drop p d))) := by
    intro x y theirs ours b hxy hl hg hx hy ht nx ny hq hstart sx sy
    have ey : ((b.drop p.other x) y).length = (b y).length := length_drop_ne _ _ (Ne.symm hxy)
    have hy' : (b.drop p.other x).Legal w h y := ⟨hy.1, by rw [ey]; exact hy.2⟩
    refine ⟨hg.quiet ht, .inr ⟨y, hy', ?_⟩⟩
    by_cases k4 : ((b.drop p.other x).drop p y).Four w h p
    · exact .inl k4
    · refine .inr (follow_holds _ _ rfl { hl with
          fits := (hl.fits.drop hx).drop hy'
          mine := fun c' r hr hm => has_mine.2 (.inl (hl.mine c' r hr hm)) } (hg.moves ht) ?_ ?_
          (fun _ => k4))
      · intro c r hr hi
        rcases hq c r hr hi with hh | ⟨rfl, rfl⟩ | ⟨s, rfl, hs, hle⟩
        · exact .inl (has_mine.2 (.inl hh))
        · exact .inl (has_mine.2 (.inr ⟨rfl, ey.symm⟩))
        · refine .inr ⟨s, rfl, hs, ?_⟩
          by_cases ex : c = x
          · subst ex
            have : s ≠ (b c).length := fun e => nx (e ▸ hs)
            rw [length_drop_ne _ _ hxy, length_drop_same]
            omega
          · by_cases ey' : c = y
            · subst ey'
              have : s ≠ (b c).length := fun e => ny (e ▸ hs)
              rw [length_drop_same, ey]
              omega
            · rw [length_drop_ne _ _ ey', length_drop_ne _ _ ex]
              exact hle
      · intro c hc
        have hc2 := hc.2
        by_cases ex : c = x
        · subst ex
          rw [length_drop_ne _ _ hxy, length_drop_same] at hc2 ⊢
          exact sx hc2
        · by_cases ey' : c = y
          · subst ey'
            rw [length_drop_same, ey] at hc2 ⊢
            exact sy hc2
          · rw [length_drop_ne _ _ ey', length_drop_ne _ _ ex] at hc2 ⊢
            exact hstart c ex ey' ⟨hc.1, hc2⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn hl hg₁ hg₂ hx hy ht₁ ht₂ nx ny hq₁ hq₂ hstart sx sy
    apply Holds.step
    · exact fun _ => ⟨x, hx⟩
    · intro c hc
      by_cases ex : c = x
      · subst ex
        exact swap hxy hl hg₁ hx hy ht₁ nx ny hq₁ hstart sx sy
      · by_cases ey : c = y
        · subst ey
          exact swap (Ne.symm hxy) hl hg₂ hy hx ht₂ ny nx hq₂
            (fun c e₁ e₂ => hstart c e₂ e₁) sy sx
        · have hlow := hstart c ex ey hc
          have ht₁' := hg₁.low _ hlow
          have ht₂' := hg₂.low _ hlow
          have lx : (((b.drop p.other c).drop p c) x).length = (b x).length := by
            rw [length_drop_ne _ _ (Ne.symm ex), length_drop_ne _ _ (Ne.symm ex)]
          have ly : (((b.drop p.other c).drop p c) y).length = (b y).length := by
            rw [length_drop_ne _ _ (Ne.symm ey), length_drop_ne _ _ (Ne.symm ey)]
          refine ⟨hg₁.quiet ht₁', .inr ⟨c, (hl.round hc hlow).1, ?_⟩⟩
          by_cases k4 : ((b.drop p.other c).drop p c).Four w h p
          · exact .inl k4
          · have wait : ∀ {z ours : Nat}, (∀ c r, r ≤ h → ours.testBit (bit h c r) = true →
                b.Has p c r ∨ (c = z ∧ r = (b z).length) ∨
                  ∃ s, r = s + 1 ∧ low.testBit (bit h c s) = true ∧ (b c).length ≤ s) →
                (((b.drop p.other c).drop p c) z).length = (b z).length →
                ∀ c' r, r ≤ h → ours.testBit (bit h c' r) = true →
                  ((b.drop p.other c).drop p c).Has p c' r ∨
                  (c' = z ∧ r = (((b.drop p.other c).drop p c) z).length) ∨
                  ∃ s, r = s + 1 ∧ low.testBit (bit h c' s) = true ∧
                    (((b.drop p.other c).drop p c) c').length ≤ s := by
              intro z ours hq lz c' r hr hi
              rcases hq c' r hr hi with hh | hh | hh
              · exact .inl (has_mine.2 (.inl hh))
              · exact .inr (.inl ⟨hh.1, by rw [lz]; exact hh.2⟩)
              · -- a cell above an empty cell of `low`: use the same argument as without a pair
                have : Waiting h p b low (2 ^ bit h c' r) := by
                  intro c'' r'' hr'' hi''
                  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi''
                  obtain ⟨rfl, rfl⟩ := (bit_inj hr hr'').1 hi''
                  exact .inr hh
                rcases this.round hl hlow c' r hr (by simp) with k | k
                · exact .inl k
                · exact .inr (.inr k)
            refine .inr (ih _ ?_ _ rfl (hl.round hc hlow).2 (hg₁.moves ht₁') (hg₂.moves ht₂')
              ⟨hx.1, by rw [lx]; exact hx.2⟩ ⟨hy.1, by rw [ly]; exact hy.2⟩
              (by rw [lx]; exact ht₁) (by rw [ly]; exact ht₂) (by rw [lx]; exact nx)
              (by rw [ly]; exact ny) (wait hq₁ ly) (wait hq₂ lx) ?_ (by rw [lx]; exact sx)
              (by rw [ly]; exact sy))
            · have := empties_drop (p := p.other) hc
              have := empties_drop (p := p) (hl.round hc hlow).1
              omega
            · intro c' ex' ey' hc'
              by_cases e : c' = c
              · subst e
                exact hl.next hc hlow k4 hc'
              · rw [length_drop_ne _ _ e, length_drop_ne _ _ e]
                refine hstart c' ex' ey' ⟨hc'.1, ?_⟩
                have := hc'.2
                rwa [length_drop_ne _ _ e, length_drop_ne _ _ e] at this

end Connect4
