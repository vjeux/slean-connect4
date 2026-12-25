import Connect4.Plan

/-!
# The checker is right

If a table passes the checker, then `p` reaches the goal from every position in the table. So a table
with the start of the game in it proves that the first player wins, that the second player wins, or that
one of them can't lose.
-/

namespace Connect4

/-! ## `lowers` -/

theorem sub_lowers (go n x : Nat) : Sub x (lowers go n x) := by
  intro i hi
  cases n with
  | zero => exact hi
  | succ n =>
    show (x ||| _).testBit i = true
    rw [Nat.testBit_or, hi, Bool.true_or]

/-- With enough steps, `lowers` goes on two cells higher wherever `go` allows it. -/
theorem lowers_goes_on {h go : Nat}
    (hgo : ∀ c r, r ≤ h → go.testBit (bit h c r) = true → r + 2 < h) :
    ∀ n x, (∀ c r, r ≤ h → x.testBit (bit h c r) = true → h ≤ r + 2 * n + 2) →
      ∀ c r, r ≤ h → (lowers go n x).testBit (bit h c r) = true → go.testBit (bit h c r) = true →
        (lowers go n x).testBit (bit h c (r + 2)) = true := by
  intro n
  induction n with
  | zero =>
    intro x hx c r hr h1 h2
    have := hx c r hr h1
    have := hgo c r hr h2
    omega
  | succ n ih =>
    intro x hx c r hr h1 h2
    have e : lowers go (n + 1) x = x ||| lowers go n ((x &&& go) <<< 2) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h1 ⊢
    rcases h1 with h1 | h1
    · refine .inr (sub_lowers _ _ _ _ ?_)
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        show bit h c (r + 2) = bit h c r + 2 from rfl]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel, Nat.testBit_and, h1, h2]
      rfl
    · refine .inr (ih _ ?_ c r hr h1 h2)
      intro c' r' hr' hi
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and,
        Bool.and_eq_true] at hi
      obtain ⟨h2', hi, hg⟩ := hi
      obtain ⟨c'', r'', hr'', e''⟩ := exists_bit h (bit h c' r' - 2)
      rw [e''] at hi hg
      have k1 := hgo _ _ hr'' hg
      have k2 := hx _ _ hr'' hi
      have : bit h c' r' = bit h c'' (r'' + 2) := by
        have : bit h c'' (r'' + 2) = bit h c'' r'' + 2 := rfl
        omega
      obtain ⟨rfl, rfl⟩ := (bit_inj hr' (by omega)).1 this
      omega

/-- Everything in `lowers` comes from `x`, going up two cells at a time. -/
theorem lowers_ind {h go : Nat} {P : Nat → Nat → Prop}
    (hgo : ∀ c r, r ≤ h → go.testBit (bit h c r) = true → r + 2 < h)
    (hP : ∀ c r, P c r → P c (r + 2)) :
    ∀ n x, (∀ c r, r ≤ h → x.testBit (bit h c r) = true → P c r) →
      ∀ c r, r ≤ h → (lowers go n x).testBit (bit h c r) = true → P c r := by
  intro n
  induction n with
  | zero => exact fun x hx => hx
  | succ n ih =>
    intro x hx c r hr hi
    have e : lowers go (n + 1) x = x ||| lowers go n ((x &&& go) <<< 2) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hx c r hr hi
    · refine ih _ ?_ c r hr hi
      intro c' r' hr' hi
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and,
        Bool.and_eq_true] at hi
      obtain ⟨h2', hi, hg⟩ := hi
      obtain ⟨c'', r'', hr'', e''⟩ := exists_bit h (bit h c' r' - 2)
      rw [e''] at hi hg
      have k1 := hgo _ _ hr'' hg
      have : bit h c' r' = bit h c'' (r'' + 2) := by
        have : bit h c'' (r'' + 2) = bit h c'' r'' + 2 := rfl
        omega
      obtain ⟨rfl, rfl⟩ := (bit_inj hr' (by omega)).1 this
      exact hP _ _ (hx _ _ hr'' hi)

/-! ## Plans -/

/-- A move in column `x` doesn't change where a disc in column `y` lands. -/
theorem landing_after {w h : Nat} {p q : Player} {b : Board} {mine opp mine' opp' next x y : Nat}
    (hs : Shows w h p b mine opp next)
    (hs' : Shows w h p (b.drop q x) mine' opp' (after next (landing h next x))) (hxy : x ≠ y) :
    landing h (after next (landing h next x)) y = landing h next y := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨c, r, hr, rfl⟩ := exists_bit h i
  rw [Bool.eq_iff_iff, testBit_landing hs' hr, testBit_landing hs hr]
  have : ((b.drop q x) y) = b y := Board.drop_ne _ _ (Ne.symm hxy)
  simp only [Board.Legal, this]

theorem settled_iff {h : Nat} {win : Bool} {theirs ours : Nat} : settled h win theirs ours = true ↔
    four h theirs = false ∧ (win = true → four h ours = true) := by
  cases win <;> simp [settled]

theorem after_zero (next : Nat) : after next 0 = next := by
  simp [after]

/-- If the checker accepts a plan, the plan works. `x` and `y` are the excepted columns. -/
theorem plan_holds {w h : Nat} {win : Bool} {p : Player} {b : Board} {mine opp next x y : Nat}
    (hs : Shows w h p b mine opp next)
    (hxy : (landing h next x = 0 ∧ landing h next y = 0) ∨
      (landing h next x ≠ 0 ∧ landing h next y ≠ 0 ∧ x ≠ y))
    (hp : plan w h win mine opp next (landing h next x) (landing h next y) = true)
    (h4 : win = true → ¬b.Four w h p) : Holds w h win p b := by
  -- unfold the checker
  generalize hgo : rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1)) = go
  generalize hstart : after (after next (landing h next x)) (landing h next y) &&& rows h h w = start
  generalize hlow : lowers go ((h - 1) / 2) start = low
  have hp : (low ||| rows h (h - 1) w = rows h (h - 1) w ∧ low &&& (low <<< 1) = 0) ∧
      settled h win (opp ||| landing h next x ||| low) (mine ||| landing h next y ||| low <<< 1) = true ∧
      settled h win (opp ||| landing h next y ||| low) (mine ||| landing h next x ||| low <<< 1) = true := by
    subst hgo hstart hlow
    simp only [plan, both_iff, beq_iff] at hp
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1, hp.2.2.2⟩
  obtain ⟨⟨htop, hapart⟩, h₁, h₂⟩ := hp
  rw [settled_iff] at h₁ h₂
  -- what `go` and `low` are
  have go_iff : ∀ c r, r ≤ h → (go.testBit (bit h c r) = true ↔
      (c < w ∧ r + 2 < h) ∧ ¬(winning h mine).testBit (bit h c (r + 1)) = true) := by
    intro c r hr
    rw [← hgo, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1, ← bit_up]
    have hrows := testBit_rows (w := w) (c := c) (show h - 2 ≤ h + 1 by omega) hr
    have : (c < w ∧ r + 2 < h) ↔ (c < w ∧ r < h - 2) := by omega
    rw [this, ← hrows]
    cases (rows h (h - 2) w).testBit (bit h c r) <;>
      cases (winning h mine).testBit (bit h c (r + 1)) <;> simp
  have room : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → c < w ∧ r + 1 < h := by
    intro c r hr hi
    have : (rows h (h - 1) w).testBit (bit h c r) = true := by
      rw [← htop, Nat.testBit_or, hi, Bool.true_or]
    have := (testBit_rows (by omega) hr).1 this
    omega
  have apart : ∀ c r, r + 1 ≤ h → low.testBit (bit h c r) = true →
      ¬low.testBit (bit h c (r + 1)) = true := by
    intro c r _ h0 h1
    have : (low &&& (low <<< 1)).testBit (bit h c (r + 1)) = true := by
      rw [Nat.testBit_and, h1, Nat.testBit_shiftLeft, bit_up, Nat.add_sub_cancel, h0]
      simp
    rw [hapart] at this
    simp at this
  have start_iff : ∀ c r, r ≤ h → (start.testBit (bit h c r) = true ↔
      (after (after next (landing h next x)) (landing h next y)).testBit (bit h c r) = true ∧
        c < w ∧ r < h) := by
    intro c r hr
    rw [← hstart, Nat.testBit_and, Bool.and_eq_true, testBit_rows (by omega) hr]
  have goes_on : ∀ c r, r + 2 < h → low.testBit (bit h c r) = true →
      (winning h mine).testBit (bit h c (r + 1)) = true ∨ low.testBit (bit h c (r + 2)) = true := by
    intro c r hr hi
    by_cases hw : (winning h mine).testBit (bit h c (r + 1)) = true
    · exact .inl hw
    · refine .inr ?_
      rw [← hlow] at hi ⊢
      refine lowers_goes_on (fun c r hr hg => ((go_iff c r hr).1 hg).1.2) _ _ ?_ c r (by omega) hi
        ((go_iff c r (by omega)).2 ⟨⟨(room c r (by omega) (hlow ▸ hi)).1, hr⟩, hw⟩)
      intro c' r' _ hi'
      omega
  have start_low : Sub start low := hlow ▸ sub_lowers _ _ _
  have lows : Lows w h p b mine low :=
    ⟨hs.fits, room, apart, goes_on, fun c r hr hm => (hs.mine c r hr).1 hm⟩
  -- the cells of the two players
  have gets : ∀ z z', four h (opp ||| landing h next z ||| low) = false →
      (win = true → four h (mine ||| landing h next z' ||| low <<< 1) = true) →
      Gets w h win p b low (opp ||| landing h next z ||| low)
        (mine ||| landing h next z' ||| low <<< 1) := by
    intro z z' h₁ h₂
    refine ⟨fun c r hr => ?_, fun i hi => ?_, h₁, h₂⟩
    · have := (hs.opp c r (by have := hs.fits.has hr; omega)).2 hr
      rw [Nat.testBit_or, Nat.testBit_or, this]
      rfl
    · rw [Nat.testBit_or, hi, Bool.or_true]
  have ours : ∀ z' c r, r ≤ h →
      (mine ||| landing h next z' ||| low <<< 1).testBit (bit h c r) = true →
      b.Has p c r ∨ (landing h next z').testBit (bit h c r) = true ∨
        ∃ s, r = s + 1 ∧ low.testBit (bit h c s) = true := by
    intro z' c r hr hi
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hi
    rcases hi with (hi | hi) | hi
    · exact .inl ((hs.mine c r hr).1 hi)
    · exact .inr (.inl hi)
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
      obtain ⟨h1, hi⟩ := hi
      obtain ⟨c', s, hs', e⟩ := exists_bit h (bit h c r - 1)
      rw [e] at hi
      have := (room c' s hs' hi).2
      have : bit h c r = bit h c' (s + 1) := by rw [bit_up]; omega
      obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
      exact .inr (.inr ⟨s, rfl, hi⟩)
  -- `low` starts on top of the columns and goes up
  have above : ∀ (b' : Board), (∀ c r, r ≤ h → (start.testBit (bit h c r) = true →
      r = (b' c).length)) → ∀ c s, s ≤ h → low.testBit (bit h c s) = true → (b' c).length ≤ s := by
    intro b' hb' c s hs' hi
    rw [← hlow] at hi
    refine lowers_ind (P := fun c r => (b' c).length ≤ r)
      (fun c r hr hg => ((go_iff c r hr).1 hg).1.2) (fun c r => by omega) _ _ ?_ c s hs' hi
    intro c r hr hi
    have := hb' c r hr hi
    omega
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, hxy⟩
  · -- no exception
    rw [hx, hy, after_zero, after_zero] at start_iff
    have above := above b fun c r hr hi => ((hs.next c r hr).1 ((start_iff c r hr).1 hi).1).2
    refine follow_holds _ _ rfl lows (gets x y h₁.1 h₁.2) ?_ ?_ h4
    · intro c r hr hi
      rcases ours y c r hr hi with hh | hh | ⟨s, rfl, hh⟩
      · exact .inl hh
      · rw [hy] at hh
        simp at hh
      · exact .inr ⟨s, rfl, hh, above c s (by omega) hh⟩
    · intro c hc
      have hr := hs.fits.height c
      exact start_low _ ((start_iff c _ hr).2 ⟨(hs.next c _ hr).2 ⟨hc.1, rfl⟩, hc⟩)
  · -- the first disc in one of the columns `x` and `y` is answered in the other one
    rw [landing_ne_zero hs] at hx hy
    have hs₁ := hs.opp_moves hx
    have hy₁ : (b.drop p.other x).Legal w h y := by
      unfold Board.Legal
      rw [length_drop_ne _ _ (Ne.symm hxy)]
      exact hy
    have hs₂ := hs₁.mine_moves hy₁
    rw [landing_after hs hs₁ hxy] at hs₂
    have start_iff : ∀ c r, r ≤ h → (start.testBit (bit h c r) = true ↔
        (c < w ∧ r = (((b.drop p.other x).drop p y) c).length) ∧ c < w ∧ r < h) := by
      intro c r hr
      rw [start_iff c r hr, hs₂.next c r hr]
    have above := above _ fun c r hr hi => ((start_iff c r hr).1 hi).1.2
    have lx : (((b.drop p.other x).drop p y) x).length = (b x).length + 1 := by
      rw [length_drop_ne _ _ hxy, length_drop_same]
    have ly : (((b.drop p.other x).drop p y) y).length = (b y).length + 1 := by
      rw [length_drop_same, length_drop_ne _ _ (Ne.symm hxy)]
    have lc : ∀ c, c ≠ x → c ≠ y → (((b.drop p.other x).drop p y) c).length = (b c).length := by
      intro c ex ey
      rw [length_drop_ne _ _ ey, length_drop_ne _ _ ex]
    have above' : ∀ c s, s ≤ h → low.testBit (bit h c s) = true → (b c).length ≤ s := by
      intro c s hs' hi
      have := above c s hs' hi
      by_cases ex : c = x
      · subst ex; omega
      · by_cases ey : c = y
        · subst ey; omega
        · rw [lc c ex ey] at this; exact this
    have hrx := hs.fits.height x
    have hry := hs.fits.height y
    have ours : ∀ z, b.Legal w h z → ∀ c r, r ≤ h →
        (mine ||| landing h next z ||| low <<< 1).testBit (bit h c r) = true →
        b.Has p c r ∨ (c = z ∧ r = (b z).length) ∨
          ∃ s, r = s + 1 ∧ low.testBit (bit h c s) = true ∧ (b c).length ≤ s := by
      intro z hz c r hr hi
      rcases ours z c r hr hi with hh | hh | ⟨s, rfl, hh⟩
      · exact .inl hh
      · exact .inr (.inl ((testBit_landing hs hr).1 hh).2)
      · exact .inr (.inr ⟨s, rfl, hh, above' c s (by omega) hh⟩)
    refine follow_pair_holds hxy _ _ rfl lows (gets x y h₁.1 h₁.2) (gets y x h₂.1 h₂.2) hx hy
      ?_ ?_ ?_ ?_ (ours y hy) (ours x hx) ?_ ?_ ?_
    · rw [Nat.testBit_or, Nat.testBit_or, (testBit_landing' hs hx).2 rfl]
      simp
    · rw [Nat.testBit_or, Nat.testBit_or, (testBit_landing' hs hy).2 rfl]
      simp
    · intro hi
      have := above x _ hrx hi
      omega
    · intro hi
      have := above y _ hry hi
      omega
    · intro c ex ey hc
      have hr := hs.fits.height c
      refine start_low _ ((start_iff c _ hr).2 ⟨⟨hc.1, ?_⟩, hc⟩)
      rw [lc c ex ey]
    · intro hr
      exact start_low _ ((start_iff x _ (by omega)).2 ⟨⟨hx.1, lx.symm⟩, hx.1, hr⟩)
    · intro hr
      exact start_low _ ((start_iff y _ (by omega)).2 ⟨⟨hy.1, ly.symm⟩, hy.1, hr⟩)

/-- If the opponent can't complete a line even with all the cells that aren't `p`'s, they can't win. -/
theorem dead_holds {w h : Nat} {p : Player} {mine : Nat}
    (hd : four h (rows h h w ^^^ mine) = false) :
    ∀ (n : Nat) (b : Board), empties h b w = n → Fits w h b →
      (∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b.Has p c r) → Holds w h false p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn hb hm
    refine Holds.step (by simp) fun c hc => ?_
    have hb' := hb.drop (p := p.other) hc
    have hm' : ∀ c' r, r ≤ h → mine.testBit (bit h c' r) = true → (b.drop p.other c).Has p c' r :=
      fun c' r hr hi => has_drop.2 (.inl (hm c' r hr hi))
    refine ⟨fun h4 => ?_, ?_⟩
    · have := four_of_board (x := rows h h w ^^^ mine) (fun c' r hr => ?_) h4
      · simp [hd] at this
      · have hf := hb'.has hr
        have hr' : r ≤ h := by omega
        rw [Nat.testBit_xor, (testBit_rows (by omega) hr').2 hf]
        cases hi : mine.testBit (bit h c' r) with
        | false => rfl
        | true =>
          have := (hm' c' r hr' hi).symm.trans hr
          simp [p.ne_other] at this
    · by_cases hno : ∃ d, (b.drop p.other c).Legal w h d
      · obtain ⟨d, hd⟩ := hno
        refine .inr ⟨d, hd, .inr (ih _ ?_ _ rfl (hb'.drop hd) fun c' r hr hi =>
          has_drop.2 (.inl (hm' c' r hr hi)))⟩
        have := empties_drop (p := p.other) hc
        have := empties_drop (p := p) hd
        omega
      · exact .inl ⟨rfl, fun d hd => hno ⟨d, hd⟩⟩

/-! ## Mirror images -/

/-- The mirror image of a board. -/
def flip (w : Nat) (b : Board) : Board := fun c => if c < w then b (w - 1 - c) else []

theorem flip_lt {w c : Nat} (b : Board) (hc : c < w) : flip w b c = b (w - 1 - c) := by
  simp [flip, hc]

theorem flip_ge {w c : Nat} (b : Board) (hc : w ≤ c) : flip w b c = [] := by
  simp [flip, Nat.not_lt.2 hc]

theorem flip_flip {w h : Nat} {b : Board} (hb : Fits w h b) : flip w (flip w b) = b := by
  funext c
  rcases Nat.lt_or_ge c w with hc | hc
  · rw [flip_lt _ hc, flip_lt _ (by omega), show w - 1 - (w - 1 - c) = c by omega]
  · rw [flip_ge _ hc, hb.outside c hc]

theorem fits_flip {w h : Nat} {b : Board} (hb : Fits w h b) : Fits w h (flip w b) where
  outside c hc := flip_ge b hc
  height c := by
    rcases Nat.lt_or_ge c w with hc | hc
    · rw [flip_lt _ hc]; exact hb.height _
    · rw [flip_ge _ hc]; exact Nat.zero_le _

theorem has_flip {w : Nat} {b : Board} {p : Player} {c r : Nat} :
    (flip w b).Has p c r ↔ c < w ∧ b.Has p (w - 1 - c) r := by
  unfold Board.Has
  rcases Nat.lt_or_ge c w with hc | hc
  · simp [flip_lt _ hc, hc]
  · simp [flip_ge _ hc, Nat.not_lt.2 hc]

theorem legal_flip {w h c : Nat} {b : Board} (hc : c < w) :
    (flip w b).Legal w h c ↔ b.Legal w h (w - 1 - c) := by
  unfold Board.Legal
  rw [flip_lt _ hc]
  constructor
  · exact fun hl => ⟨by omega, hl.2⟩
  · exact fun hl => ⟨hc, hl.2⟩

theorem drop_flip {w c : Nat} {b : Board} {p : Player} (hc : c < w) :
    (flip w b).drop p c = flip w (b.drop p (w - 1 - c)) := by
  funext c'
  by_cases e : c' = c
  · subst e
    rw [Board.drop_same, flip_lt _ hc, flip_lt _ hc, Board.drop_same]
  · rw [Board.drop_ne _ _ e]
    rcases Nat.lt_or_ge c' w with hc' | hc'
    · rw [flip_lt _ hc', flip_lt _ hc', Board.drop_ne _ _ (by omega)]
    · rw [flip_ge _ hc', flip_ge _ hc']

theorem Board.Four.flip {w h : Nat} {b : Board} {p : Player} (h4 : (flip w b).Four w h p) :
    b.Four w h p := by
  obtain ⟨c, hc, r, hr, h4 | h4 | h4 | h4⟩ := h4
  · have k := fun i hi => has_flip.1 (h4 i hi)
    have := (k 3 (by omega)).1
    refine ⟨w - 1 - (c + 3), by omega, r, hr, .inl fun i hi => ?_⟩
    have := (k (3 - i) (by omega)).2
    rwa [show w - 1 - (c + (3 - i)) = w - 1 - (c + 3) + i by omega] at this
  · exact ⟨w - 1 - c, by omega, r, hr, .inr (.inl fun i hi => (has_flip.1 (h4 i hi)).2)⟩
  · have k := fun i hi => has_flip.1 (h4 i hi)
    have := (k 3 (by omega)).1
    refine ⟨w - 1 - (c + 3), by omega, r, hr, .inr (.inr (.inr fun i hi => ?_))⟩
    have := (k (3 - i) (by omega)).2
    rwa [show w - 1 - (c + (3 - i)) = w - 1 - (c + 3) + i by omega,
      show r + (3 - i) = r + 3 - i by omega] at this
  · have k := fun i hi => has_flip.1 (h4 i hi)
    have := (k 3 (by omega)).1
    refine ⟨w - 1 - (c + 3), by omega, r, hr, .inr (.inr (.inl fun i hi => ?_))⟩
    have := (k (3 - i) (by omega)).2
    rwa [show w - 1 - (c + (3 - i)) = w - 1 - (c + 3) + i by omega,
      show r + 3 - (3 - i) = r + i by omega] at this

theorem four_flip {w h : Nat} {b : Board} {p : Player} (hb : Fits w h b) :
    (flip w b).Four w h p ↔ b.Four w h p :=
  ⟨Board.Four.flip, fun h4 => Board.Four.flip (by rwa [flip_flip hb])⟩

theorem forces_flip {w h : Nat} {p : Player} : ∀ (n : Nat) (q : Player) (b : Board), Fits w h b →
    (Forces w h p n q (flip w b) ↔ Forces w h p n q b) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ n ih =>
    intro q b hb
    have key : ∀ c, c < w → b.Legal w h (w - 1 - c) →
        ((((flip w b).drop q c).Four w h q ↔ (b.drop q (w - 1 - c)).Four w h q) ∧
        (Forces w h p n q.other ((flip w b).drop q c) ↔
          Forces w h p n q.other (b.drop q (w - 1 - c)))) := by
      intro c hc hl
      rw [drop_flip hc, four_flip (hb.drop hl), ih _ _ (hb.drop hl)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    rw [Forces, Forces]
    split
    · constructor
      · rintro ⟨c, hc, hw⟩
        have hl := (legal_flip hc.1).1 hc
        obtain ⟨k₁, k₂⟩ := key c hc.1 hl
        exact ⟨w - 1 - c, hl, by rwa [k₁, k₂] at hw⟩
      · rintro ⟨c, hc, hw⟩
        have hcw := hc.1
        have e : w - 1 - (w - 1 - c) = c := by omega
        have hl : b.Legal w h (w - 1 - (w - 1 - c)) := by rwa [e]
        obtain ⟨k₁, k₂⟩ := key (w - 1 - c) (by omega) hl
        rw [e] at k₁ k₂
        exact ⟨w - 1 - c, (legal_flip (by omega)).2 hl, by rwa [k₁, k₂]⟩
    · constructor
      · intro H c hc
        have hcw := hc.1
        have e : w - 1 - (w - 1 - c) = c := by omega
        have hl : b.Legal w h (w - 1 - (w - 1 - c)) := by rwa [e]
        obtain ⟨k₁, k₂⟩ := key (w - 1 - c) (by omega) hl
        rw [e] at k₁ k₂
        have := H (w - 1 - c) ((legal_flip (by omega)).2 hl)
        rwa [k₁, k₂] at this
      · intro H c hc
        have hl := (legal_flip hc.1).1 hc
        obtain ⟨k₁, k₂⟩ := key c hc.1 hl
        rw [k₁, k₂]
        exact H _ hl

theorem empties_congr {h w : Nat} {b b' : Board} (hb : ∀ c, c < w → b c = b' c) :
    empties h b w = empties h b' w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [empties, ih fun c hc => hb c (by omega), hb w (by omega)]

theorem empties_succ_left {h w : Nat} {b : Board} :
    empties h b (w + 1) = empties h (fun c => b (c + 1)) w + (h - (b 0).length) := by
  induction w with
  | zero => simp [empties]
  | succ w ih => rw [empties, ih]; simp only [empties]; omega

theorem empties_flip {h : Nat} : ∀ (w : Nat) (b : Board), empties h (flip w b) w = empties h b w := by
  intro w
  induction w with
  | zero => exact fun _ => rfl
  | succ w ih =>
    intro b
    rw [empties_succ_left (b := b), empties, ← ih fun c => b (c + 1), flip_lt _ (by omega : w < w + 1),
      show w + 1 - 1 - w = 0 by omega]
    congr 1
    refine empties_congr fun c hc => ?_
    rw [flip_lt _ (by omega), flip_lt _ hc, show w + 1 - 1 - c = w - 1 - c + 1 by omega]

theorem holds_flip {w h : Nat} {win : Bool} {p : Player} {b : Board} (hb : Fits w h b) :
    Holds w h win p (flip w b) ↔ Holds w h win p b := by
  unfold Holds
  rw [empties_flip, forces_flip _ _ _ hb, forces_flip _ _ _ hb]

theorem testBit_mirrorOnto {h : Nat} : ∀ (w x y c r : Nat), r ≤ h →
    (mirrorOnto h w x y).testBit (bit h c r) =
      if c < w then x.testBit (bit h (w - 1 - c) r) else y.testBit (bit h (c - w) r) := by
  intro w
  induction w with
  | zero => intro x y c r _; rfl
  | succ w ih =>
    intro x y c r hr
    have e : mirrorOnto h (w + 1) x y =
      mirrorOnto h w (x >>> (h + 1)) ((y <<< (h + 1)) ||| x % 2 ^ (h + 1)) := rfl
    rw [e, ih _ _ _ _ hr]
    by_cases hc : c < w
    · rw [ite_eq_left hc, ite_eq_left (by omega), Nat.testBit_shiftRight, Nat.add_comm, ← bit_right,
        show w - 1 - c + 1 = w + 1 - 1 - c by omega]
    · rw [ite_eq_right hc, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      by_cases e : c = w
      · subst e
        have : bit h (c - c) r = r := by simp [bit]
        rw [ite_eq_left (by omega), this, show c + 1 - 1 - c = c - c by omega, this,
          decide_eq_false (by omega : ¬r ≥ h + 1), decide_eq_true (by omega : r < h + 1)]
        simp
      · have : bit h (c - w) r = bit h (c - (w + 1)) r + (h + 1) := by
          rw [← bit_right, show c - (w + 1) + 1 = c - w by omega]
        rw [ite_eq_right (by omega), this, Nat.add_sub_cancel, decide_eq_true (by omega),
          decide_eq_false (by omega)]
        simp

theorem testBit_mirror {h w x c r : Nat} (hr : r ≤ h) :
    (mirror h w x).testBit (bit h c r) = true ↔ c < w ∧ x.testBit (bit h (w - 1 - c) r) = true := by
  rw [mirror, testBit_mirrorOnto _ _ _ _ _ hr]
  by_cases hc : c < w <;> simp [hc]

theorem Shows.flip {w h : Nat} {p : Player} {b : Board} {mine opp next : Nat}
    (hs : Shows w h p b mine opp next) :
    Shows w h p (flip w b) (mirror h w mine) (mirror h w opp) (mirror h w next) where
  fits := fits_flip hs.fits
  mine c r hr := by rw [testBit_mirror hr, hs.mine _ _ hr, has_flip]
  opp c r hr := by rw [testBit_mirror hr, hs.opp _ _ hr, has_flip]
  next c r hr := by
    rw [testBit_mirror hr, hs.next _ _ hr]
    constructor
    · rintro ⟨hc, _, e⟩
      exact ⟨hc, by rw [flip_lt _ hc]; exact e⟩
    · rintro ⟨hc, e⟩
      exact ⟨hc, by omega, by rwa [flip_lt _ hc] at e⟩

/-! ## Tables -/

/-- What was checked for all entries was checked for the one that was found. -/
theorem Table.find_all {f : Nat → Bool} {n key mine opp next : Nat} :
    ∀ {t : Table}, t.find n key mine opp next = true → t.all f = true →
      ∃ x, f x = true ∧ field n x 0 = mine ∧ field n x 1 = opp ∧ field n x 2 = next := by
  intro t
  induction t with
  | entry x =>
    intro hf ha
    simp only [Table.find, both_iff, beq_iff] at hf
    exact ⟨x, ha, hf⟩
  | split l k r ihl ihr =>
    intro hf ha
    have ha : l.all f = true ∧ r.all f = true := both_iff.1 ha
    have hf : (Bool.rec (r.find n key mine opp next) (l.find n key mine opp next) (Nat.ble key k) : Bool)
      = true := hf
    cases hk : Nat.ble key k
    · rw [hk] at hf; exact ihr hf ha.2
    · rw [hk] at hf; exact ihl hf ha.1

theorem columns_iff {f : Nat → Bool} {w : Nat} : columns f w = true ↔ ∀ c, c < w → f c = true := by
  induction w with
  | zero => exact ⟨fun _ c hc => absurd hc (Nat.not_lt_zero c), fun _ => rfl⟩
  | succ w ih =>
    show both (columns f w) (f w) = true ↔ _
    rw [both_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases Nat.lt_or_ge c w with h | h
      · exact h1 c h
      · rwa [show c = w by omega]
    · exact fun H => ⟨fun c hc => H c (by omega), H w (by omega)⟩

/-- A good reply is a move after which `p` has won, or still reaches the goal. -/
theorem reply_holds {w h : Nat} {win : Bool} {p : Player} {t : Table} {b : Board}
    {mine opp next q : Nat} (hs : Shows w h p b mine opp next) (h4 : ¬b.Four w h p.other)
    (ht : ∀ (b' : Board) (k m o n : Nat), empties h b' w < empties h b w → t.find (w * (h + 1)) k m o n = true →
      Shows w h p b' m o n → ¬b'.Four w h p.other → Holds w h win p b')
    (hr : replyOK w h win t mine opp next q = true) :
    ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h win p (b.drop p d)) := by
  let m := landing h next (q % 32)
  -- all kinds of replies need a column that isn't full
  have go : m ≠ 0 → (¬(b.drop p (q % 32)).Four w h p → b.Legal w h (q % 32) →
      Shows w h p (b.drop p (q % 32)) (mine ||| m) opp (after next m) →
      ¬(b.drop p (q % 32)).Four w h p.other →
      empties h (b.drop p (q % 32)) w < empties h b w → Holds w h win p (b.drop p (q % 32))) →
      ∃ d, b.Legal w h d ∧ ((b.drop p d).Four w h p ∨ Holds w h win p (b.drop p d)) := by
    intro hm H
    have hl := (landing_ne_zero hs).1 hm
    refine ⟨_, hl, ?_⟩
    by_cases k4 : (b.drop p (q % 32)).Four w h p
    · exact .inl k4
    · have hs' := hs.mine_moves hl
      refine .inr (H k4 hl hs' (fun k => h4 (hs.four_opp.1 (hs'.four_opp.2 k))) ?_)
      have := empties_drop (p := p) hl
      omega
  unfold replyOK at hr
  generalize Nat.mod (Nat.div q 32) 8 = kind at hr
  match kind with
  | 0 =>
    obtain ⟨hm, hf⟩ := both_iff.1 hr
    exact go (some?_iff.1 hm) fun _ _ hs' k he => ht _ _ _ _ _ he hf hs' k
  | 1 =>
    obtain ⟨hm, hf⟩ := both_iff.1 hr
    refine go (some?_iff.1 hm) fun _ _ hs' k he => (holds_flip hs'.fits).1 ?_
    exact ht _ _ _ _ _ (by rwa [empties_flip]) hf hs'.flip (fun k' => k k'.flip)
  | 2 =>
    obtain ⟨hm, hr⟩ := both_iff.1 hr
    obtain ⟨hxy, hr⟩ := both_iff.1 hr
    refine go (some?_iff.1 hm) fun k4 _ hs' _ _ => plan_holds hs' ?_ hr (fun _ => k4)
    simp only [pick_iff, both_iff, beq_iff, some?_iff, Bool.not_eq_true'] at hxy
    rcases hxy with hxy | ⟨h1, h2, h3⟩
    · exact .inl hxy
    · exact .inr ⟨Nat.ne_of_beq_eq_false h1, h2, Nat.ne_of_beq_eq_false h3⟩
  | kind + 3 =>
    obtain ⟨hm, hr⟩ := both_iff.1 hr
    obtain ⟨hw, hd⟩ := both_iff.1 hr
    rw [Bool.not_eq_true'] at hw hd
    subst hw
    exact go (some?_iff.1 hm) fun _ _ hs' _ _ => dead_holds (mine := mine ||| m) hd _ _ rfl
      hs'.fits fun c r hr hi => (hs'.mine c r hr).1 hi

/-- **The checker is right:** if it accepts a table, then `p` reaches the goal from every position in
the table. -/
theorem table_holds {w h : Nat} {win : Bool} {p : Player} {t : Table}
    (ht : t.all (t.good w h win) = true) : ∀ (n : Nat) (b : Board) (k mine opp next : Nat), empties h b w = n →
      t.find (w * (h + 1)) k mine opp next = true → Shows w h p b mine opp next → ¬b.Four w h p.other →
      Holds w h win p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b k mine opp next hn hf hs h4
    obtain ⟨x, he, rfl, rfl, rfl⟩ := Table.find_all hf ht
    simp only [Table.good, entryOK, both_iff, beq_iff, columns_iff,
      show Nat.mul w (Nat.add h 1) = w * (h + 1) from rfl] at he
    obtain ⟨hquiet, hroom, hcols⟩ := he
    apply Holds.step
    · intro hwin
      subst hwin
      simp only [pick_iff, some?_iff, true_and, Bool.true_eq_false, false_and, or_false] at hroom
      obtain ⟨i, hi⟩ := ne_zero_iff.1 hroom
      obtain ⟨c, r, hr, rfl⟩ := exists_bit h i
      rw [land_eq, Nat.testBit_and, Bool.and_eq_true, hs.next c r hr,
        testBit_rows (by omega) hr] at hi
      obtain ⟨⟨hc, rfl⟩, _, hlt⟩ := hi
      exact ⟨c, hc, hlt⟩
    · intro c hc
      have hs' := hs.opp_moves hc
      have hquiet : ¬(b.drop p.other c).Four w h p.other := by
        intro k4
        have h0 : four h (field (w * (h + 1)) x 1) = false := by
          rw [← Bool.not_eq_true, hs.four_opp]; exact h4
        have := winning_of_four (i := bit h c (b c).length) (by have := hc.2; omega) h0
          (hs'.four_opp.2 k4) (fun j hj => by
            rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, testBit_landing' hs hc] at hj
            exact hj.symm)
        have hr := hs.fits.height c
        refine ne_zero_iff.2 ⟨bit h c (b c).length, ?_⟩ hquiet
        rw [land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, this,
          (testBit_rows (by omega) hr).2 hc, (hs.next c _ hr).2 ⟨hc.1, rfl⟩]
        rfl
      refine ⟨hquiet, .inr ?_⟩
      have hcol := hcols c hc.1
      have hm := (landing_ne_zero hs).2 hc
      simp only [pick_iff, beq_iff, hm, false_and, false_or] at hcol
      rcases hcol.2 with ⟨hwin, _⟩ | ⟨_, hreply⟩
      · -- `p` wins at once
        obtain ⟨i, hi⟩ := ne_zero_iff.1 (some?_iff.1 hwin)
        obtain ⟨d, r, hr, rfl⟩ := exists_bit h i
        rw [land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
          hs'.next d r hr, testBit_rows (by omega) hr] at hi
        obtain ⟨⟨hw, _, hlt⟩, hd, rfl⟩ := hi
        have hl : (b.drop p.other c).Legal w h d := ⟨hd, hlt⟩
        refine ⟨d, hl, .inl ?_⟩
        refine four_of_disc (hs'.fits.drop hl) (fun c' r hr hi => ?_) hr hw
          (has_drop.2 (.inr ⟨rfl, rfl, rfl⟩))
        exact has_drop.2 (.inl ((hs'.mine c' r hr).1 hi))
      · refine reply_holds hs' hquiet (fun b' k m o n he hf hs'' k4 => ?_) hreply
        refine ih _ ?_ b' k m o n rfl hf hs'' k4
        have := empties_drop (p := p.other) hc
        omega

/-! ## The start of the game -/

theorem not_four_empty {w h : Nat} {p : Player} : ¬Board.empty.Four w h p := by
  rintro ⟨c, _, r, _, h4 | h4 | h4 | h4⟩ <;>
    simpa [Board.Has, Board.empty] using h4 0 (by omega)

/-- What an accepted table says about the first player. -/
theorem first_holds {w h c : Nat} {win : Bool} {t : Table} (hf : t.first w h c = true)
    (ht : t.all (t.good w h win) = true) :
    Board.empty.Legal w h c ∧ Holds w h win .first (Board.empty.drop .first c) := by
  simp only [Table.first, both_iff, some?_iff] at hf
  obtain ⟨hm, hf⟩ := hf
  have hs := shows_empty w h .first
  have hl := (landing_ne_zero hs).1 hm
  have hs' := hs.mine_moves hl
  rw [lor_eq, Nat.zero_or] at hs'
  exact ⟨hl, table_holds ht _ _ _ _ _ _ rfl hf hs' fun k =>
    not_four_empty (hs.four_opp.1 (hs'.four_opp.2 k))⟩

/-- What an accepted table says about the second player. -/
theorem second_holds {w h : Nat} {win : Bool} {t : Table} (hf : t.second w h = true)
    (ht : t.all (t.good w h win) = true) : Holds w h win .second Board.empty :=
  table_holds ht _ _ _ _ _ _ rfl hf (shows_empty w h .second) not_four_empty

theorem firstWins_of_table {w h c : Nat} {t : Table} (hf : t.first w h c = true)
    (ht : t.all (t.good w h true) = true) : FirstWins w h := by
  obtain ⟨hl, hh⟩ := first_holds hf ht
  rw [firstWins_iff, ← empties_empty h w, ← empties_drop (p := .first) hl, Forces, ite_eq_left rfl]
  exact ⟨c, hl, .inr hh⟩

theorem not_secondWins_of_table {w h c : Nat} {t : Table} (hf : t.first w h c = true)
    (ht : t.all (t.good w h false) = true) : ¬SecondWins w h := by
  obtain ⟨hl, hh⟩ := first_holds hf ht
  rw [secondWins_iff, ← empties_empty h w, ← empties_drop (p := .first) hl, Forces,
    ite_eq_right (by simp)]
  exact fun H => hh (H c hl).2

theorem secondWins_of_table {w h : Nat} {t : Table} (hf : t.second w h = true)
    (ht : t.all (t.good w h true) = true) : SecondWins w h := by
  have hh := second_holds hf ht
  rw [secondWins_iff, ← empties_empty h w]
  exact hh

theorem not_firstWins_of_table {w h : Nat} {t : Table} (hf : t.second w h = true)
    (ht : t.all (t.good w h false) = true) : ¬FirstWins w h := by
  have hh := second_holds hf ht
  rw [firstWins_iff, ← empties_empty h w]
  exact hh

/-- Two tables, one for each player, prove a draw. -/
theorem draw_of_tables {w h c : Nat} {t₁ t₂ : Table} (h₁ : t₁.first w h c = true)
    (ht₁ : t₁.all (t₁.good w h false) = true) (h₂ : t₂.second w h = true)
    (ht₂ : t₂.all (t₂.good w h false) = true) : Draw w h :=
  draw_iff.2 ⟨not_firstWins_of_table h₂ ht₂, not_secondWins_of_table h₁ ht₁⟩

end Connect4
