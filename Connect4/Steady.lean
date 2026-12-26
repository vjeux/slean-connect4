import Connect4.Groups
import Connect4.Lines

/-!
# Steady columns

`p` answers on top. When the opponent fills a column, that's impossible: `p` has to move out of turn in another one, and
from then on the opponent gets the other cells there. But in the steady columns `p` never has to do that:

* The opponent can't fill them. The number of empty cells is even, so `p` gets the last one, or `p` completes a line there first.
* The number of empty cells in all other columns is even before each move of the opponent. So when they fill one of those, there's
  room in another one.

If `p` only wants not to lose, a single column can be steady even if the opponent can fill it. After that it doesn't matter any more how
many cells are left elsewhere.

So in a steady column the opponent gets every second cell, and `p` those above them. In the other columns the opponent may
get anything. A line of theirs in which every disc is on a disc of `p` comes too late: `p` had a line right below it. Any other line has a
loose disc, and that's one of now, or the next one in its column. So it's enough to look at the lines through these cells.
-/

namespace Connect4

/-! ## Counting the empty cells of the other columns -/

/-- The number of empty cells in the first `w` columns, without the columns `G`. -/
def others (G : Nat → Bool) (h : Nat) (b : Board) : Nat → Nat
  | 0 => 0
  | w + 1 => others G h b w + if G w = true then 0 else h - (b w).length

section count

variable {G : Nat → Bool} {w h c : Nat} {b : Board} {p : Player}

theorem others_drop_ge (hw : w ≤ c) : others G h (b.drop p c) w = others G h b w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have : w ≠ c := by omega
    simp only [others, ih (by omega), Board.drop_ne _ _ this]

theorem others_drop (hc : b.Legal w h c) (hG : G c = false) : others G h (b.drop p c) w + 1 = others G h b w := by
  obtain ⟨hcw, hch⟩ := hc
  induction w with
  | zero => omega
  | succ w ih =>
    rcases Nat.lt_or_ge c w with hlt | hge
    · have : w ≠ c := by omega
      simp only [others, Board.drop_ne _ _ this]
      have := ih hlt
      omega
    · have : c = w := by omega
      subst this
      simp only [others, others_drop_ge (Nat.le_refl c), length_drop_same, hG, Bool.false_eq_true, ite_false]
      omega

theorem others_drop_same (hG : G c = true) : others G h (b.drop p c) w = others G h b w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [others, ih]
    by_cases e : w = c
    · subst e; simp only [hG, ite_true]
    · rw [Board.drop_ne _ _ e]

theorem others_pos (hp : others G h b w ≠ 0) : ∃ c, c < w ∧ G c = false ∧ (b c).length < h := by
  induction w with
  | zero => exact absurd rfl hp
  | succ w ih =>
    by_cases h0 : others G h b w = 0
    · refine ⟨w, by omega, ?_⟩
      cases hg : G w with
      | true => simp only [others, h0, hg, ite_true] at hp; omega
      | false => simp only [others, h0, hg, Bool.false_eq_true, ite_false] at hp; exact ⟨rfl, by omega⟩
    · obtain ⟨c, h1, h2⟩ := ih h0
      exact ⟨c, by omega, h2⟩

end count

/-! ## The game -/

/-- What `p` knows about the steady columns `G`. The cells in `L` are those that the opponent gets there, and `p` those above them. -/
structure Steady (w h : Nat) (win : Bool) (s : Board) (G : Nat → Bool) (mine L : Nat) : Prop where
  inside : ∀ c r, r ≤ h → L.testBit (bit h c r) = true →
    G c = true ∧ c < w ∧ (s c).length ≤ r ∧ (r - (s c).length) % 2 = 0
  first : ∀ c, c < w → G c = true → (s c).length < h → L.testBit (bit h c (s c).length) = true
  goes_on : ∀ c r, r + 2 < h → L.testBit (bit h c r) = true →
    (winning h mine).testBit (bit h c (r + 1)) = true ∨ L.testBit (bit h c (r + 2)) = true
  /-- The opponent can't fill a steady column, or there's only one, and `p` doesn't have to win. -/
  closed : (win = false ∧ ∀ x y, G x = true → G y = true → x = y) ∨
    ∀ c r, r ≤ h → L.testBit (bit h c r) = true → r + 1 < h

/-- What's known about the board `b` if the game went on from `s`: a new disc of the opponent is the first new one in its column, or
it's on a disc of `p`. In a steady column it's in `L`. -/
structure Since (w h : Nat) (p : Player) (s : Board) (G : Nat → Bool) (L : Nat) (b : Board) : Prop where
  old : ∀ q c r, s.Has q c r → b.Has q c r
  new : ∀ c r, b.Has p.other c r → (s c).length ≤ r → r = (s c).length ∨ ∃ t, r = t + 1 ∧ b.Has p c t
  second : ∀ c r, c < w → G c = true → b.Has p.other c r → (s c).length ≤ r → L.testBit (bit h c r) = true

/-- What holds before each move of the opponent. -/
structure Before (w h : Nat) (win : Bool) (p : Player) (s : Board) (G : Nat → Bool) (L : Nat) (b : Board) : Prop
    extends Since w h p s G L b where
  fits : Fits w h b
  /-- When a single steady column is full, it doesn't matter any more how many cells are left. -/
  even : others G h b w % 2 = 0 ∨ win = false ∧ ∀ c, c < w → G c = true → h ≤ (b c).length
  steady : ∀ c, c < w → G c = true → (b c).length < h → L.testBit (bit h c (b c).length) = true
  longer : ∀ c, (s c).length ≤ (b c).length
  top : ∀ c, (b c).length < h → (s c).length < (b c).length → ∃ t, (b c).length = t + 1 ∧ b.Has p c t
  above : (∀ c r, r ≤ h → L.testBit (bit h c r) = true → r + 1 < h) →
    ∀ c r, r ≤ h → L.testBit (bit h c r) = true → b.Has p c (r + 1) ∨ (b c).length ≤ r

section game

variable {w h : Nat} {win : Bool} {p : Player} {s b : Board} {G : Nat → Bool} {mine L : Nat}

/-- After a disc of the opponent. -/
theorem Before.since (hb : Before w h win p s G L b) {c : Nat} (hc : b.Legal w h c) :
    Since w h p s G L (b.drop p.other c) where
  old q x r hh := has_drop.2 (.inl (hb.old q x r hh))
  new x r hh hle := by
    rcases has_drop.1 hh with hh | ⟨_, rfl, rfl⟩
    · exact (hb.new x r hh hle).imp id fun ⟨t, e, k⟩ => ⟨t, e, has_drop.2 (.inl k)⟩
    · by_cases e : (s x).length = (b x).length
      · exact .inl e.symm
      · obtain ⟨t, e, k⟩ := hb.top x hc.2 (by omega)
        exact .inr ⟨t, e, has_drop.2 (.inl k)⟩
  second x r hx hG hh hle := by
    rcases has_drop.1 hh with hh | ⟨_, rfl, rfl⟩
    · exact hb.second x r hx hG hh hle
    · exact hb.steady x hx hG hc.2

/-- After the answer of `p`: on top, or out of turn if the column is full. -/
theorem Before.next (hst : Steady w h win s G mine L) (hmine : ∀ c r, r ≤ h → mine.testBit (bit h c r) = true → s.Has p c r)
    (hb : Before w h win p s G L b) {c d : Nat} (hc : b.Legal w h c) (hd : (b.drop p.other c).Legal w h d)
    (hcd : d = c ∨ (b c).length + 1 = h ∧ G d = false ∧ (G c = false ∨ win = false ∧ ∀ x, G x = true → x = c))
    (h4 : ¬((b.drop p.other c).drop p d).Four w h p) : Before w h win p s G L ((b.drop p.other c).drop p d) := by
  have hs := hb.since hc
  have hl := hb.longer
  have lc : ∀ x, ((b.drop p.other c) x).length = if x = c then (b c).length + 1 else (b x).length := length_drop b _ c
  have ld : ∀ x, (((b.drop p.other c).drop p d) x).length =
      if x = d then ((b.drop p.other c) d).length + 1 else ((b.drop p.other c) x).length := length_drop _ _ d
  have grows : ∀ x, (b x).length ≤ (((b.drop p.other c).drop p d) x).length := fun x => by
    rw [ld, lc, lc]; repeat' split
    all_goals (try subst_vars) <;> omega
  -- a column that changes and isn't full afterwards
  have hdc : ∀ x, (((b.drop p.other c).drop p d) x).length < h → x = c → d = c := by
    rintro x hx rfl
    rcases hcd with e | ⟨e, _⟩
    · exact e
    · apply Classical.byContradiction
      intro k
      rw [ld, ite_eq_right (fun e => k e.symm), lc, ite_eq_left rfl] at hx
      omega
  -- a steady column where `p` moves is the one where the opponent did
  have hdG : G d = true → d = c := fun hg => by
    rcases hcd with k | ⟨_, k, _⟩
    · exact k
    · rw [hg] at k; cases k
  have hfit : Fits w h ((b.drop p.other c).drop p d) := (hb.fits.drop hc).drop hd
  refine { old := fun q x r hh => has_drop.2 (.inl (hs.old q x r hh)), new := fun x r hh hle => ?_, second := fun x r hx hG hh hle => ?_,
           fits := hfit, even := ?_, steady := fun x hx hG hlt => ?_,
           longer := fun x => Nat.le_trans (hl x) (grows x), top := fun x h1 h2 => ?_, above := fun hcl x r hr hi => ?_ }
  · exact (hs.new x r ((has_drop.1 hh).resolve_right fun k => p.other_ne k.1) hle).imp id
      fun ⟨t, e, k⟩ => ⟨t, e, has_drop.2 (.inl k)⟩
  · exact hs.second x r hx hG ((has_drop.1 hh).resolve_right fun k => p.other_ne k.1) hle
  · rcases hb.even with h0 | ⟨hw, hfull⟩
    · rcases hcd with rfl | ⟨e, g, g' | ⟨hw, hone⟩⟩
      · refine .inl ?_
        cases hg : G d with
        | true => rw [others_drop_same hg, others_drop_same hg]; exact h0
        | false =>
          have := others_drop (p := p.other) hc hg
          have := others_drop (p := p) hd hg
          omega
      · refine .inl ?_
        have := others_drop (p := p.other) hc g'
        have := others_drop (p := p) hd g
        omega
      · refine .inr ⟨hw, fun x hx hG => ?_⟩
        have := hone x hG
        subst this
        have hxd : x ≠ d := fun e => by rw [← e, hG] at g; cases g
        rw [ld, ite_eq_right hxd, lc, ite_eq_left rfl]
        omega
    · exact .inr ⟨hw, fun x hx hG => Nat.le_trans (hfull x hx hG) (grows x)⟩
  · have hx' : (b x).length < h := Nat.lt_of_le_of_lt (grows x) hlt
    have h0 := hb.steady x hx hG hx'
    by_cases e : x = c
    · have := hdc x hlt e
      subst this
      subst e
      rw [ld, ite_eq_left rfl, lc, ite_eq_left rfl] at hlt ⊢
      rcases hst.goes_on x _ hlt h0 with hw | hw
      · refine absurd (four_of_disc hfit (fun c' r hr hi => has_mine.2 (.inl (hb.old _ _ _ (hmine c' r hr hi)))) (by omega) hw ?_) h4
        exact has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩)
      · exact hw
    · have hxd : x ≠ d := fun k => e (k.trans (hdG (k ▸ hG)))
      rw [ld, ite_eq_right hxd, lc, ite_eq_right e]
      exact h0
  · by_cases e : x = d
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · have hxc : x ≠ c := fun k => e (by rw [k, hdc x h1 k])
      rw [ld, ite_eq_right e, lc, ite_eq_right hxc] at h1 h2 ⊢
      obtain ⟨t, e', k⟩ := hb.top x h1 h2
      exact ⟨t, e', has_mine.2 (.inl k)⟩
  · rcases hb.above hcl x r hr hi with hh | hle
    · exact .inl (has_mine.2 (.inl hh))
    · obtain ⟨hG, hx, _, hpar⟩ := hst.inside x r hr hi
      by_cases e : x = c
      · subst e
        have h0 := hb.steady x hx hG hc.2
        have h1 := hcl x _ (by have := hc.2; omega) h0
        have h2 := (hst.inside x _ (by have := hc.2; omega) h0).2.2
        have : d = x := hcd.resolve_right fun k => by omega
        subst this
        by_cases e₁ : r = (b d).length
        · subst e₁
          exact .inl (has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩))
        · refine .inr ?_
          rw [ld, ite_eq_left rfl, lc, ite_eq_left rfl]
          omega
      · have hxd : x ≠ d := fun k => e (k.trans (hdG (k ▸ hG)))
        rw [ld, ite_eq_right hxd, lc, ite_eq_right e]
        exact .inr hle

/-- `p` reaches the goal if the opponent never completes a line and, if `p` has to win, the cells above `L` give one. -/
theorem Before.holds (hst : Steady w h win s G mine L) (hmine : ∀ c r, r ≤ h → mine.testBit (bit h c r) = true → s.Has p c r)
    (hline : ∀ b, Fits w h b → Since w h p s G L b → ¬b.Four w h p → ¬b.Four w h p.other)
    (hwin : win = true → ∀ b, Fits w h b → (∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b.Has p c r) →
      (∀ c r, r ≤ h → L.testBit (bit h c r) = true → b.Has p c (r + 1)) → b.Four w h p) :
    ∀ (n : Nat) (b : Board), empties h b w = n → Before w h win p s G L b → ¬b.Four w h p → Holds w h win p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn hb h4
    refine Holds.step (fun hw => ?_) fun c hc => ?_
    · -- as long as `p` hasn't won, there's a column that isn't full
      apply Classical.byContradiction
      intro hno
      have hcl := hst.closed.resolve_left fun k => by rw [hw] at k; cases k.1
      refine h4 (hwin hw b hb.fits (fun c r hr hi => hb.old _ _ _ (hmine c r hr hi)) fun c r hr hi => ?_)
      refine (hb.above hcl c r hr hi).resolve_right fun hle => hno ⟨c, (hst.inside c r hr hi).2.1, ?_⟩
      have := hcl c r hr hi
      omega
    refine ⟨hline _ (hb.fits.drop hc) (hb.since hc) (not_four_drop p.ne_other h4), ?_⟩
    have go : ∀ d, (b.drop p.other c).Legal w h d →
        (d = c ∨ (b c).length + 1 = h ∧ G d = false ∧ (G c = false ∨ win = false ∧ ∀ x, G x = true → x = c)) →
        ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
          Holds w h win p ((b.drop p.other c).drop p d)) := by
      intro d hd hcd
      refine ⟨d, hd, ?_⟩
      by_cases k4 : ((b.drop p.other c).drop p d).Four w h p
      · exact .inl k4
      · refine .inr (ih _ ?_ _ rfl (hb.next hst hmine hc hd hcd k4) k4)
        have := empties_drop (p := p.other) hc
        have := empties_drop (p := p) hd
        omega
    by_cases hroom : (b c).length + 1 < h
    · exact .inr (go c ⟨hc.1, by rwa [length_drop_same]⟩ (.inl rfl))
    · have hfull : (b c).length + 1 = h := by have := hc.2; omega
      -- a column with room can't be `c`
      have hne : ∀ d, (b.drop p.other c).Legal w h d → d ≠ c := by
        rintro d hd rfl
        have := hd.2
        rw [length_drop_same] at this
        omega
      -- if any other column will do
      have any : win = false → (∀ d, (b.drop p.other c).Legal w h d → G d = false) →
          (G c = false ∨ win = false ∧ ∀ x, G x = true → x = c) → (win = false ∧ ∀ d, ¬(b.drop p.other c).Legal w h d) ∨
          ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
            Holds w h win p ((b.drop p.other c).drop p d)) := by
        intro hw hG hc'
        rcases Classical.em (∃ d, (b.drop p.other c).Legal w h d) with ⟨d, hd⟩ | hno
        · exact .inr (go d hd (.inr ⟨hfull, hG d hd, hc'⟩))
        · exact .inl ⟨hw, fun d hd => hno ⟨d, hd⟩⟩
      cases hg : G c with
      | true =>
        have h1 := hb.steady c hc.1 hg hc.2
        obtain ⟨hw, hone⟩ := hst.closed.resolve_right fun k => by
          have := k c _ (by have := hc.2; omega) h1
          omega
        refine any hw (fun d hd => ?_) (.inr ⟨hw, fun x hx => hone x c hx hg⟩)
        cases hgd : G d with
        | true => exact absurd (hone d c hgd hg) (hne d hd)
        | false => rfl
      | false =>
        rcases hb.even with h0 | ⟨hw, h0⟩
        · have h1 := others_drop (p := p.other) hc hg
          obtain ⟨d, h2, h3, h4⟩ := others_pos (G := G) (h := h) (b := b.drop p.other c) (w := w) (by omega)
          exact .inr (go d ⟨h2, h4⟩ (.inr ⟨hfull, h3, .inl hg⟩))
        · refine any hw (fun d hd => ?_) (.inl hg)
          cases hgd : G d with
          | true =>
            have h1 := h0 d hd.1 hgd
            have h2 := hd.2
            rw [length_drop_ne _ _ (hne d hd)] at h2
            omega
          | false => rfl

/-- The start. -/
theorem Before.start (hst : Steady w h win s G mine L) (hf : Fits w h s) (he : others G h s w % 2 = 0) :
    Before w h win p s G L s where
  old _ _ _ hh := hh
  new _ _ hh hle := absurd hh.lt (by omega)
  second _ _ _ _ hh hle := absurd hh.lt (by omega)
  fits := hf
  even := .inl he
  steady := hst.first
  longer _ := Nat.le_refl _
  top _ _ hlt := absurd hlt (Nat.lt_irrefl _)
  above _ c r hr hi := .inr (hst.inside c r hr hi).2.2.1

end game

/-! ## The lines -/

/-- The opponent has no line in all that may come: `A` has the cells of the steady columns. -/
theorem Since.no_line {w h : Nat} {p : Player} {s b : Board} {G : Nat → Bool} {mine opp next L A : Nat}
    (hs : Shows w h p s mine opp next) (hq : ¬s.Four w h p.other)
    (hcalm : (((next &&& rows h h w) &&& (opp <<< 1)) &&& (opp <<< 2)) &&& (opp <<< 3) = 0)
    (hlines : ∀ l : Slope, through (l.step h)
      (opp ||| (L ||| ((rows h h w ^^^ (mine ||| opp)) ^^^ ((rows h h w ^^^ (mine ||| opp)) &&& A))))
      ((opp ||| (next &&& rows h h w)) ^^^ ((opp ||| (next &&& rows h h w)) &&& (mine <<< 1))) = false)
    (hA : ∀ x r, r ≤ h → A.testBit (bit h x r) = true → G x = true)
    (hf : Fits w h b) (hb : Since w h p s G L b) (h4 : ¬b.Four w h p) : ¬b.Four w h p.other := by
  -- the old discs
  have old : ∀ x r, r < (s x).length → b.Has p.other x r → s.Has p.other x r := by
    intro x r hr hh
    obtain ⟨q, k⟩ : ∃ q, s.Has q x r := ⟨(s x)[r], List.getElem?_eq_getElem hr⟩
    rcases Player.eq_or_eq_other p q with rfl | rfl
    · exact absurd hh (not_has_both (hb.old _ _ _ k))
    · exact k
  have hnext : ∀ x, x < w → (s x).length < h → (next &&& rows h h w).testBit (bit h x (s x).length) = true := by
    intro x hx hl
    rw [Nat.testBit_and, Bool.and_eq_true, hs.next _ _ (by omega), testBit_rows (by omega) (by omega)]
    exact ⟨⟨hx, rfl⟩, hx, hl⟩
  rw [four_iff_line hf]
  rintro (⟨x, r, h4'⟩ | ⟨l, x, r, h4'⟩)
  · -- on top of each other
    have h3 := h4' 3 (by omega)
    have hfit := hf.has h3
    by_cases hr : r + 3 < (s x).length
    · exact hq ((four_iff_line hs.fits).2 (.inl ⟨x, r, fun i hi => old x _ (by omega) (h4' i hi)⟩))
    · have hr' : r + 3 = (s x).length := (hb.new x _ h3 (by omega)).resolve_right fun ⟨t, e, k⟩ => by
        have : t = r + 2 := by omega
        subst this
        exact not_has_both k (h4' 2 (by omega))
      have h0 := (hs.opp x r (by omega)).2 (old x r (by omega) (h4' 0 (by omega)))
      have h1 := (hs.opp x (r + 1) (by omega)).2 (old x _ (by omega) (h4' 1 (by omega)))
      have h2 := (hs.opp x (r + 2) (by omega)).2 (old x _ (by omega) (h4' 2 (by omega)))
      have hi : ((((next &&& rows h h w) &&& (opp <<< 1)) &&& (opp <<< 2)) &&& (opp <<< 3)).testBit
          (bit h x (s x).length) = true := by
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, hnext x hfit.1 (by omega), ← hr',
          Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
          show bit h x (r + 3) - 1 = bit h x (r + 2) from rfl, show bit h x (r + 3) - 2 = bit h x (r + 1) from rfl,
          show bit h x (r + 3) - 3 = bit h x r from rfl, h0, h1, h2]
        have : bit h x (r + 3) = bit h x r + 3 := rfl
        simp [this]
      rw [hcalm] at hi
      simp at hi
  · -- a disc that isn't on one of `p`
    obtain ⟨i, hi, hno⟩ : ∃ i, i < 4 ∧ ¬∃ t, l.row r i = t + 1 ∧ b.Has p (x + i) t := by
      apply Classical.byContradiction
      intro H
      obtain ⟨r', h'⟩ := line_below (b := b) (p := p) (s := l) (c := x) (r := r)
        fun i hi => Classical.byContradiction fun k => H ⟨i, hi, k⟩
      exact h4 ((four_iff_line hf).2 (.inr ⟨l, x, r', h'⟩))
    refine absurd (through_line (H := h) (c := x) (r := r) l (fun j hj => ?_) ⟨i, hi, ?_⟩) (by rw [hlines l]; simp)
    · have hh := h4' j hj
      have hfit := hf.has hh
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hr : l.row r j < (s (x + j)).length
      · exact .inl ((hs.opp _ _ (by omega)).2 (old _ _ hr hh))
      · refine .inr ?_
        rw [Nat.testBit_or, Bool.or_eq_true]
        cases hG : G (x + j) with
        | true => exact .inl (hb.second _ _ hfit.1 hG hh (by omega))
        | false =>
          refine .inr ?_
          rw [testBit_diff, Nat.testBit_xor, (testBit_rows (by omega) (by omega)).2 hfit]
          have hfree : (mine ||| opp).testBit (bit h (x + j) (l.row r j)) = false := by
            rw [Bool.eq_false_iff]
            intro k
            rw [Nat.testBit_or, Bool.or_eq_true, hs.mine _ _ (by omega), hs.opp _ _ (by omega)] at k
            exact hr (k.elim Board.Has.lt Board.Has.lt)
          rw [hfree]
          exact ⟨rfl, fun k => by rw [hA _ _ (by omega) k] at hG; cases hG⟩
    · have hh := h4' i hi
      have hfit := hf.has hh
      refine testBit_diff.2 ⟨?_, fun k => ?_⟩
      · rw [Nat.testBit_or, Bool.or_eq_true]
        by_cases hr : l.row r i < (s (x + i)).length
        · exact .inl ((hs.opp _ _ (by omega)).2 (old _ _ hr hh))
        · have e := (hb.new _ _ hh (by omega)).resolve_right hno
          have hx := hfit.2
          rw [e] at hx ⊢
          exact .inr (hnext _ hfit.1 hx)
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at k
        cases h0 : l.row r i with
        | zero =>
          -- the last bit of the column to the left is a spare one
          rw [h0] at k
          obtain ⟨k, hm⟩ := k
          cases hx : x + i with
          | zero => rw [hx, bit] at k; omega
          | succ y =>
            rw [hx, show bit h (y + 1) 0 - 1 = bit h y h by simp only [bit, Nat.add_mul]; omega] at hm
            have := (hs.fits.has ((hs.mine _ _ (by omega)).1 hm)).2
            omega
        | succ t =>
          rw [h0, bit_up, Nat.add_sub_cancel] at k
          exact hno ⟨t, h0, hb.old _ _ _ ((hs.mine _ _ (by omega)).1 k.2)⟩

/-! ## The checker -/

theorem picked_eq (c x : Nat) : picked c x = c.testBit x := by
  have e : picked c x = Nat.beq ((c >>> x) % 2) 1 := rfl
  rw [e, Bool.eq_iff_iff, beq_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftRight_eq_div_pow]

theorem testBit_among {h c : Nat} : ∀ (w x r : Nat), r ≤ h →
    ((among h c w).testBit (bit h x r) = true ↔ x < w ∧ r < h ∧ picked c x = true) := by
  intro w
  induction w with
  | zero => intro x r _; rw [show among h c 0 = 0 from rfl]; simp
  | succ w ih =>
    intro x r hr
    have e : among h c (w + 1) = Bool.rec (among h c w) (among h c w ||| column h h w) (picked c w) := rfl
    rw [e]
    cases hw : picked c w with
    | true =>
      show (among h c w ||| column h h w).testBit (bit h x r) = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih x r hr, testBit_column (by omega) hr]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h2⟩)
        · exact ⟨by omega, h2, h3⟩
        · exact ⟨by omega, h2, hw⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases e : x = w
        · exact .inr ⟨e, h2⟩
        · exact .inl ⟨by omega, h2, h3⟩
    | false =>
      show (among h c w).testBit (bit h x r) = true ↔ _
      rw [ih x r hr]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have : x ≠ w := by rintro rfl; rw [hw] at h3; cases h3
        exact ⟨by omega, h2, h3⟩

theorem testBit_stripes {h : Nat} : ∀ (w c r : Nat), r ≤ h →
    ((stripes h w).testBit (bit h c r) = true ↔ c < w ∧ r < h ∧ (h - r) % 2 = 1) := by
  intro w
  induction w with
  | zero => intro c r _; rw [show stripes h 0 = 0 from rfl]; simp
  | succ w ih =>
    intro c r hr
    have e : stripes h (w + 1) = stripes h w ||| (odds h <<< (w * (h + 1))) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih c r hr,
      testBit_in_column (fun i hi => by have := ((testBit_odds h i).1 hi).1; omega) hr, testBit_odds]
    omega

section checker

variable {w h : Nat} {p : Player} {s : Board} {mine opp next : Nat}

/-- The bit of a column with an odd number of empty cells. -/
theorem odd_column (hs : Shows w h p s mine opp next) {c : Nat} (hc : c < w) :
    some? (((next &&& rows h h w) &&& stripes h w) &&& column h h c) = true ↔ (h - (s c).length) % 2 = 1 := by
  rw [some?_iff, ne_zero_iff]
  have hle := hs.fits.height c
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨x, r, hr, rfl⟩ := exists_bit h i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      hs.next _ _ hr, testBit_stripes _ _ _ hr, testBit_column (by omega) hr] at hi
    obtain ⟨⟨⟨⟨_, h1⟩, _⟩, _, _, h2⟩, rfl, _⟩ := hi
    rw [← h1]; exact h2
  · intro ho
    refine ⟨bit h c (s c).length, ?_⟩
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      hs.next _ _ hle, testBit_stripes _ _ _ hle, testBit_column (by omega) hle, testBit_rows (by omega) hle]
    exact ⟨⟨⟨⟨hc, rfl⟩, hc, by omega⟩, hc, by omega, ho⟩, rfl, by omega⟩

/-- The number of empty cells in the other columns. -/
theorem evenly_iff (hs : Shows w h p s mine opp next) {c : Nat} : ∀ n, n ≤ w →
    (evenly h ((next &&& rows h h w) &&& stripes h w) c n = true ↔ others (picked c) h s n % 2 = 0) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    intro hn
    have e : evenly h ((next &&& rows h h w) &&& stripes h w) c (n + 1) =
      Bool.rec (Bool.xor (evenly h ((next &&& rows h h w) &&& stripes h w) c n)
        (some? (((next &&& rows h h w) &&& stripes h w) &&& column h h n)))
        (evenly h ((next &&& rows h h w) &&& stripes h w) c n) (picked c n) := rfl
    have h1 := ih (by omega)
    have h2 := odd_column hs (c := n) (by omega)
    rw [e, others]
    cases hg : picked c n with
    | true =>
      show evenly h ((next &&& rows h h w) &&& stripes h w) c n = true ↔ _
      rw [h1, ite_eq_left rfl, Nat.add_zero]
    | false =>
      show Bool.xor _ _ = true ↔ _
      rw [ite_eq_right (by simp)]
      cases ho : evenly h ((next &&& rows h h w) &&& stripes h w) c n <;>
        cases hc : some? (((next &&& rows h h w) &&& stripes h w) &&& column h h n) <;>
        simp only [ho, hc, Bool.false_eq_true, false_iff, true_iff, Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.not_false] at h1 h2 ⊢ <;>
        omega

/-- **If `steady` says yes, `p` reaches the goal.** -/
theorem steady_holds {win : Bool} {c : Nat} (hs : Shows w h p s mine opp next) (hp : steady w h win mine opp next c = true)
    (h4 : ¬s.Four w h p) (hq : ¬s.Four w h p.other) : Holds w h win p s := by
  simp only [steady, both_iff, Bool.or_eq_true, Bool.not_eq_true', beq_iff, land_eq, lor_eq, xor_eq, shl_eq, shr_eq, Nat.sub_eq,
    Nat.add_eq] at hp
  obtain ⟨heven, hclosed, hwin, hcalm, l₁, l₂, l₃⟩ := hp
  generalize hlow : lowers (rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1))) (Nat.div (h - 1) 2)
    (next &&& rows h h w) = low at *
  have hgo : ∀ x r, r ≤ h → (rows h (h - 2) w ^^^ (rows h (h - 2) w &&& (winning h mine >>> 1))).testBit (bit h x r) = true →
      r + 2 < h := by
    intro x r hr hi
    rw [testBit_diff, testBit_rows (by omega) hr] at hi
    omega
  have hin : ∀ x r, r ≤ h → low.testBit (bit h x r) = true → (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0 := by
    intro x r hr hi
    rw [← hlow] at hi
    refine lowers_ind (P := fun x r => (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0) hgo (fun x r hh => ?_) _ _
      (fun x r hr hi => ?_) x r hr hi
    · have hh : (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0 := hh
      show (s x).length ≤ r + 2 ∧ (r + 2 - (s x).length) % 2 = 0
      omega
    · rw [Nat.testBit_and, Bool.and_eq_true, hs.next _ _ hr] at hi
      show (s x).length ≤ r ∧ (r - (s x).length) % 2 = 0
      omega
  have hL : ∀ x r, r ≤ h → ((low &&& among h c w).testBit (bit h x r) = true ↔
      low.testBit (bit h x r) = true ∧ x < w ∧ r < h ∧ picked c x = true) := by
    intro x r hr
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_among w x r hr]
  have hst : Steady w h win s (picked c) mine (low &&& among h c w) := by
    refine ⟨fun x r hr hi => ?_, fun x hx hG hl => ?_, fun x r hr hi => ?_, ?_⟩
    · obtain ⟨h1, h2, _, h3⟩ := (hL x r hr).1 hi
      exact ⟨h3, h2, hin x r hr h1⟩
    · refine (hL x _ (by omega)).2 ⟨?_, hx, hl, hG⟩
      rw [← hlow]
      refine sub_lowers _ _ _ _ ?_
      rw [Nat.testBit_and, Bool.and_eq_true, hs.next _ _ (by omega), testBit_rows (by omega) (by omega)]
      exact ⟨⟨hx, rfl⟩, hx, hl⟩
    · obtain ⟨h1, h2, _, h3⟩ := (hL x r (by omega)).1 hi
      cases hw : (winning h mine).testBit (bit h x (r + 1)) with
      | true => exact .inl rfl
      | false =>
        refine .inr ((hL x _ (by omega)).2 ⟨?_, h2, hr, h3⟩)
        rw [← hlow] at h1 ⊢
        refine lowers_goes_on hgo _ _ (fun x r _ _ => ?_) x r (by omega) h1 ?_
        · show h ≤ r + 2 * ((h - 1) / 2) + 2
          omega
        · rw [testBit_diff, testBit_rows (by omega) (by omega), Nat.testBit_shiftRight, Nat.add_comm, ← bit_up, hw]
          exact ⟨⟨h2, by omega⟩, by simp⟩
    · rcases hclosed with ⟨h1, h2⟩ | h1
      · refine .inl ⟨h1, fun x y hx hy => ?_⟩
        have h2 : c = 2 ^ c.log2 := h2
        rw [picked_eq, h2, Nat.testBit_two_pow, decide_eq_true_eq] at hx hy
        omega
      · refine .inr fun x r hr hi => ?_
        have : (rows h (h - 1) w).testBit (bit h x r) = true := by rw [← h1, Nat.testBit_or, hi, Bool.true_or]
        have := ((testBit_rows (by omega) hr).1 this).2
        omega
  refine Before.holds hst (fun x r hr hi => (hs.mine x r hr).1 hi)
    (fun b hf hb k => hb.no_line hs hq hcalm (A := among h c w) (fun | .flat => l₁ | .up => l₂ | .down => l₃)
      (fun x r hr hi => ((testBit_among w x r hr).1 hi).2.2) hf k)
    (fun hw b hf hm ha => ?_) _ s rfl (Before.start hst hs.fits ((evenly_iff hs w (Nat.le_refl w)).1 heven)) h4
  have hfour := (pick_iff.1 hwin).elim (fun k => k.2) fun k => by rw [hw] at k; cases k.1
  refine board_of_four hf (fun x r hr hi => ?_) hfour
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | ⟨h1, hi⟩
  · exact hm x r hr hi
  · obtain ⟨x', r', hr', e⟩ := exists_bit h (bit h x r - 1)
    rw [e] at hi
    have h2 := ((hL x' r' hr').1 hi).2.2.1
    have : bit h x r = bit h x' (r' + 1) := by rw [bit_up]; omega
    obtain ⟨rfl, rfl⟩ := (bit_inj hr (by omega)).1 this
    exact ha x r' hr' hi

end checker

end Connect4
