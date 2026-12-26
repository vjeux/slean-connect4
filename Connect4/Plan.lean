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

/-- A cell holds only one disc. -/
theorem not_has_both {b : Board} {p : Player} {c r : Nat} (h₁ : b.Has p c r) : ¬b.Has p.other c r := by
  unfold Board.Has at *
  rw [h₁]
  simpa using p.ne_other

/-! ## Answering on top, with pairs of columns -/

/-- A plan that starts on the board `s`. The opponent will drop discs into the cells `low`, and `p` gets the cell
above each. The columns `c` and `d` are in a pair if `R c d`: the first disc in one of them is answered in the
other. The columns in `X` follow a rule of their own: `Mid` holds after each move of the opponent there, and `End`
when the board is full (see `Connect4/Switch.lean`). -/
structure Plan (w h : Nat) (win : Bool) (p : Player) (s : Board) (R : Nat → Nat → Prop) (X : Nat → Prop)
    (Mid End : Board → Prop) (mine low theirs : Nat) : Prop where
  out : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → ¬X c
  pair_out : ∀ {c d}, R c d → ¬X c
  symm : ∀ {c d}, R c d → R d c
  unique : ∀ {c d d'}, R c d → R c d' → d = d'
  irrefl : ∀ {c}, ¬R c c
  legal : ∀ {c d}, R c d → s.Legal w h c
  room : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → c < w ∧ r + 1 < h
  apart : ∀ c r, r + 1 ≤ h → low.testBit (bit h c r) = true → ¬low.testBit (bit h c (r + 1)) = true
  goes_on : ∀ c r, r + 2 < h → low.testBit (bit h c r) = true →
    (winning h mine).testBit (bit h c (r + 1)) = true ∨ low.testBit (bit h c (r + 2)) = true
  first : ∀ {c d}, R c d → ¬low.testBit (bit h c (s c).length) = true
  second : ∀ {c d}, R c d → (s c).length + 1 < h → low.testBit (bit h c ((s c).length + 1)) = true
  /-- The opponent gets at most the cells `theirs`, and only one cell of each pair. -/
  mem : ∀ i, low.testBit i = true → theirs.testBit i = true
  cell : ∀ {c d}, R c d → theirs.testBit (bit h c (s c).length) = true
  safe : ∀ b : Board, Fits w h b → (∀ c r, b.Has p.other c r → theirs.testBit (bit h c r) = true) →
    (∀ c d, R c d → b.Has p.other c (s c).length → ¬b.Has p.other d (s d).length) →
    (∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b.Has p c r) →
    (∀ c r r', low.testBit (bit h c r) = true → r < r' → b.Has p.other c r' → b.Has p c (r + 1)) →
    ¬b.Four w h p → Mid b → ¬b.Four w h p.other
  /-- What `p` gets has a line, if we need one. -/
  line : win = true → ∀ b : Board, Fits w h b → End b →
    (∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b.Has p c r) →
    (∀ c r, r ≤ h → low.testBit (bit h c r) = true → b.Has p c (r + 1)) →
    (∀ c d, R c d → b.Has p c (s c).length ∨ b.Has p d (s d).length) → b.Four w h p

/-- What holds before each move of the opponent. -/
structure Running (w h : Nat) (p : Player) (s : Board) (R : Nat → Nat → Prop) (X : Nat → Prop) (mine low theirs : Nat)
    (b : Board) : Prop where
  fits : Fits w h b
  mine : ∀ c r, r ≤ h → mine.testBit (bit h c r) = true → b.Has p c r
  theirs : ∀ c r, b.Has p.other c r → theirs.testBit (bit h c r) = true
  above : ∀ c r, r ≤ h → low.testBit (bit h c r) = true → b.Has p c (r + 1) ∨ (b c).length ≤ r
  pairs : ∀ c d, R c d → (b c = s c ∧ b d = s d) ∨
    (b.Has p c (s c).length ∧ b.Has p.other d (s d).length) ∨
    (b.Has p.other c (s c).length ∧ b.Has p d (s d).length)
  next : ∀ c, ¬X c → b.Legal w h c → low.testBit (bit h c (b c).length) = true ∨ ∃ d, R c d ∧ b c = s c

/-- A disc of one player gives no line to the other one. -/
theorem not_four_drop {w h : Nat} {p q : Player} {b : Board} {d : Nat} (hpq : p ≠ q) (h4 : ¬b.Four w h p) :
    ¬(b.drop q d).Four w h p := by
  have old : ∀ c r, (b.drop q d).Has p c r → b.Has p c r := fun c r hh =>
    (has_drop.1 hh).resolve_right fun k => hpq k.1
  rintro ⟨c, hc, r, hr, k⟩
  exact h4 ⟨c, hc, r, hr, k.imp (fun k i hi => old _ _ (k i hi)) (Or.imp (fun k i hi => old _ _ (k i hi))
    (Or.imp (fun k i hi => old _ _ (k i hi)) fun k i hi => old _ _ (k i hi)))⟩

/-- There's no disc on top of a column. -/
theorem not_has_top {b : Board} {q : Player} {c : Nat} : ¬b.Has q c (b c).length := fun hh =>
  absurd hh.lt (Nat.lt_irrefl _)

section

variable {w h : Nat} {win : Bool} {p : Player} {s b : Board} {R : Nat → Nat → Prop}
  {X : Nat → Prop} {Mid End : Board → Prop} {mine low theirs c d : Nat}

/-- The opponent's disc in column `c` doesn't complete a line. -/
theorem Running.quiet (hp : Plan w h win p s R X Mid End mine low theirs) (hr : Running w h p s R X mine low theirs b)
    (hc : b.Legal w h c) (ht : theirs.testBit (bit h c (b c).length) = true) (h4 : ¬b.Four w h p)
    (hmid : Mid (b.drop p.other c)) :
    ¬(b.drop p.other c).Four w h p.other := by
  refine hp.safe _ (hr.fits.drop hc) (fun x r hh => ?_) (fun x y hxy h1 h2 => ?_)
    (fun x r hle hi => has_drop.2 (.inl (hr.mine x r hle hi))) (fun x r r' hi hlt hh => ?_)
    (not_four_drop p.ne_other h4) hmid
  · rcases has_drop.1 hh with hh | ⟨_, rfl, rfl⟩
    · exact hr.theirs _ _ hh
    · exact ht
  · rcases hr.pairs x y hxy with ⟨e1, e2⟩ | ⟨k, _⟩ | ⟨_, k⟩
    · have new : ∀ z, b z = s z → (b.drop p.other c).Has p.other z (s z).length → z = c := by
        intro z e hh
        rw [← e] at hh
        exact ((has_drop.1 hh).resolve_left not_has_top).2.1
      have e3 := new x e1 h1
      have e4 := new y e2 h2
      rw [e3, e4] at hxy
      exact hp.irrefl hxy
    · exact not_has_both (has_drop.2 (.inl k)) h1
    · exact not_has_both (has_drop.2 (.inl k)) h2
  · have hle : r' ≤ (b x).length := by
      rcases has_drop.1 hh with hh | ⟨_, rfl, rfl⟩
      · exact Nat.le_of_lt hh.lt
      · exact Nat.le_refl _
    have := hr.fits.height x
    exact has_drop.2 (.inl ((hr.above x r (by omega) hi).resolve_right (by omega)))

/-- A round of answering on top. -/
theorem Running.on_top (hp : Plan w h win p s R X Mid End mine low theirs) (hr : Running w h p s R X mine low theirs b)
    (hc : b.Legal w h c) (hlow : low.testBit (bit h c (b c).length) = true) :
    (b.drop p.other c).Legal w h c ∧ (¬((b.drop p.other c).drop p c).Four w h p →
      Running w h p s R X mine low theirs ((b.drop p.other c).drop p c)) := by
  have hroom := (hp.room c _ (hr.fits.height c) hlow).2
  have hd : (b.drop p.other c).Legal w h c := ⟨hc.1, by rw [length_drop_same]; exact hroom⟩
  have hfits := (hr.fits.drop (p := p.other) hc).drop (p := p) hd
  have hmine : ∀ x r, r ≤ h → mine.testBit (bit h x r) = true →
      ((b.drop p.other c).drop p c).Has p x r := fun x r hr' hi => has_mine.2 (.inl (hr.mine x r hr' hi))
  have hlen : (((b.drop p.other c).drop p c) c).length = (b c).length + 2 := by simp
  have hne : ∀ x, x ≠ c → ((b.drop p.other c).drop p c) x = b x := fun x e => by
    rw [Board.drop_ne _ _ e, Board.drop_ne _ _ e]
  refine ⟨hd, fun h4 => ⟨hfits, hmine, fun x r hh => ?_, fun x r hr' hi => ?_, fun x y hxy => ?_,
    fun x hX hx => ?_⟩⟩
  · rcases has_theirs.1 hh with hh | ⟨rfl, rfl⟩
    · exact hr.theirs _ _ hh
    · exact hp.mem _ hlow
  · rcases hr.above x r hr' hi with hh | hle
    · exact .inl (has_mine.2 (.inl hh))
    · by_cases e : x = c
      · subst e
        by_cases e₁ : r = (b x).length
        · subst e₁
          exact .inl (has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩))
        · have : r ≠ (b x).length + 1 := by
            rintro rfl
            exact hp.apart x _ hr' hlow hi
          exact .inr (by rw [hlen]; omega)
      · exact .inr (by rw [hne x e]; exact hle)
  · -- the column `c` isn't in a fresh pair
    rcases hr.pairs x y hxy with ⟨e1, e2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have new : ∀ {z z'}, R z z' → b z = s z → z ≠ c := by
        rintro z z' hz e rfl
        rw [e] at hlow
        exact hp.first hz hlow
      exact .inl ⟨by rw [hne x (new hxy e1)]; exact e1, by rw [hne y (new (hp.symm hxy) e2)]; exact e2⟩
    · exact .inr (.inl ⟨has_mine.2 (.inl k1), has_theirs.2 (.inl k2)⟩)
    · exact .inr (.inr ⟨has_theirs.2 (.inl k1), has_mine.2 (.inl k2)⟩)
  · by_cases e : x = c
    · subst e
      have hlt := hx.2
      rw [hlen] at hlt ⊢
      rcases hp.goes_on x _ hlt hlow with hw | hw
      · refine absurd (four_of_disc hfits hmine (by omega) hw ?_) h4
        exact has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩)
      · exact .inl hw
    · rw [hne x e]
      exact hr.next x hX ⟨hx.1, by have := hx.2; rwa [hne x e] at this⟩

/-- A round in a pair of columns: the opponent goes first in `c`, and `p` answers in `d`. -/
theorem Running.across (hp : Plan w h win p s R X Mid End mine low theirs) (hr : Running w h p s R X mine low theirs b)
    (hc : b.Legal w h c) (hcd : R c d) (hbc : b c = s c) :
    (b.drop p.other c).Legal w h d ∧ Running w h p s R X mine low theirs ((b.drop p.other c).drop p d) := by
  have hbd : b d = s d := by
    rcases hr.pairs c d hcd with ⟨_, e⟩ | ⟨k, _⟩ | ⟨k, _⟩
    · exact e
    · rw [← hbc] at k; exact (not_has_top k).elim
    · rw [← hbc] at k; exact (not_has_top k).elim
  have hne : c ≠ d := fun e => hp.irrefl (e ▸ hcd)
  have ed : (b.drop p.other c) d = b d := Board.drop_ne _ _ (Ne.symm hne)
  have hd : (b.drop p.other c).Legal w h d := by
    unfold Board.Legal
    rw [ed, hbd]
    exact hp.legal (hp.symm hcd)
  have lc : (((b.drop p.other c).drop p d) c).length = (s c).length + 1 := by
    rw [length_drop_ne _ _ hne, length_drop_same, hbc]
  have ld : (((b.drop p.other c).drop p d) d).length = (s d).length + 1 := by
    rw [length_drop_same, ed, hbd]
  have lx : ∀ x, x ≠ c → x ≠ d → ((b.drop p.other c).drop p d) x = b x := fun x e e' => by
    rw [Board.drop_ne _ _ e', Board.drop_ne _ _ e]
  have kc : ((b.drop p.other c).drop p d).Has p.other c (s c).length :=
    has_theirs.2 (.inr ⟨rfl, by rw [hbc]⟩)
  have kd : ((b.drop p.other c).drop p d).Has p d (s d).length :=
    has_mine.2 (.inr ⟨rfl, by rw [ed, hbd]⟩)
  refine ⟨hd, (hr.fits.drop hc).drop hd, fun x r hr' hi => has_mine.2 (.inl (hr.mine x r hr' hi)),
    fun x r hh => ?_, fun x r hr' hi => ?_, fun x y hxy => ?_, fun x hX hx => ?_⟩
  · rcases has_theirs.1 hh with hh | ⟨rfl, rfl⟩
    · exact hr.theirs _ _ hh
    · rw [hbc]; exact hp.cell hcd
  · rcases hr.above x r hr' hi with hh | hle
    · exact .inl (has_mine.2 (.inl hh))
    · refine .inr ?_
      by_cases e : x = c
      · subst e
        have : r ≠ (s x).length := fun e => hp.first hcd (e ▸ hi)
        rw [lc]
        rw [hbc] at hle
        omega
      · by_cases e' : x = d
        · subst e'
          have : r ≠ (s x).length := fun e => hp.first (hp.symm hcd) (e ▸ hi)
          rw [ld]
          rw [hbd] at hle
          omega
        · rw [lx x e e']; exact hle
  · by_cases e : x = c
    · subst e
      cases hp.unique hxy hcd
      exact .inr (.inr ⟨kc, kd⟩)
    · by_cases e' : x = d
      · subst e'
        cases hp.unique hxy (hp.symm hcd)
        exact .inr (.inl ⟨kd, kc⟩)
      · have ey : y ≠ c := fun k => e' (hp.unique (k ▸ hp.symm hxy) hcd)
        have ey' : y ≠ d := fun k => e (hp.unique (k ▸ hp.symm hxy) (hp.symm hcd))
        rw [lx x e e', lx y ey ey']
        rcases hr.pairs x y hxy with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact .inl k
        · exact .inr (.inl ⟨has_mine.2 (.inl k1), has_theirs.2 (.inl k2)⟩)
        · exact .inr (.inr ⟨has_theirs.2 (.inl k1), has_mine.2 (.inl k2)⟩)
  · by_cases e : x = c
    · subst e
      have hlt := hx.2
      rw [lc] at hlt ⊢
      exact .inl (hp.second hcd hlt)
    · by_cases e' : x = d
      · subst e'
        have hlt := hx.2
        rw [ld] at hlt ⊢
        exact .inl (hp.second (hp.symm hcd) hlt)
      · rw [lx x e e']
        exact hr.next x hX ⟨hx.1, by have := hx.2; rwa [lx x e e'] at this⟩

/-- **A plan reaches the goal.** `S` is what holds before each move of the opponent for the columns in `X`. -/
theorem Running.holds {S : Board → Prop} (hp : Plan w h win p s R X Mid End mine low theirs)
    (hend : ∀ b, S b → (∀ c, c < w → h ≤ (b c).length) → End b)
    (hmid : ∀ b c, S b → ¬X c → Mid (b.drop p.other c))
    (hstay : ∀ b c d, S b → ¬X c → ¬X d → S ((b.drop p.other c).drop p d))
    (hmove : ∀ b c, S b → Running w h p s R X mine low theirs b → b.Legal w h c → X c →
      theirs.testBit (bit h c (b c).length) = true ∧ Mid (b.drop p.other c) ∧
        ∃ d, X d ∧ (b.drop p.other c).Legal w h d ∧
          (((b.drop p.other c).drop p d).Four w h p ∨ S ((b.drop p.other c).drop p d))) :
    ∀ (n : Nat) (b : Board), empties h b w = n → Running w h p s R X mine low theirs b → S b → ¬b.Four w h p →
    Holds w h win p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn hr hS h4
    apply Holds.step
    · -- as long as `p` hasn't won, there's a column that isn't full
      intro hwin
      apply Classical.byContradiction
      intro hno
      have full : ∀ c, c < w → h ≤ (b c).length :=
        fun c hc => Nat.le_of_not_lt fun hlt => hno ⟨c, hc, hlt⟩
      refine h4 (hp.line hwin b hr.fits (hend b hS full) hr.mine (fun c r hle hi => ?_) fun c d hcd => ?_)
      · have k := hp.room c r hle hi
        have := full c k.1
        exact (hr.above c r hle hi).resolve_right (by omega)
      · rcases hr.pairs c d hcd with ⟨e, _⟩ | ⟨k, _⟩ | ⟨_, k⟩
        · have k := hp.legal hcd
          have k' := full c k.1
          rw [e] at k'
          exact absurd k.2 (by omega)
        · exact .inl k
        · exact .inr k
    · intro c hc
      have go : ∀ d, (b.drop p.other c).Legal w h d →
          (¬((b.drop p.other c).drop p d).Four w h p →
            Running w h p s R X mine low theirs ((b.drop p.other c).drop p d)) →
          (((b.drop p.other c).drop p d).Four w h p ∨ S ((b.drop p.other c).drop p d)) →
          ∃ d, (b.drop p.other c).Legal w h d ∧ (((b.drop p.other c).drop p d).Four w h p ∨
            Holds w h win p ((b.drop p.other c).drop p d)) := by
        intro d hd hr' hS'
        refine ⟨d, hd, ?_⟩
        by_cases k4 : ((b.drop p.other c).drop p d).Four w h p
        · exact .inl k4
        · refine .inr (ih _ ?_ _ rfl (hr' k4) (hS'.resolve_left k4) k4)
          have := empties_drop (p := p.other) hc
          have := empties_drop (p := p) hd
          omega
      by_cases hX : X c
      · obtain ⟨ht, hm, d, hXd, hd, hS'⟩ := hmove b c hS hr hc hX
        refine ⟨hr.quiet hp hc ht h4 hm, .inr (go d hd (fun _ => ?_) hS')⟩
        -- the other columns don't change
        have ho : ∀ x, ¬X x → ((b.drop p.other c).drop p d) x = b x := fun x hx => by
          have h1 : x ≠ d := fun e => hx (by rw [e]; exact hXd)
          have h2 : x ≠ c := fun e => hx (by rw [e]; exact hX)
          rw [Board.drop_ne _ _ h1, Board.drop_ne _ _ h2]
        have hh : ∀ x q r, ¬X x → (((b.drop p.other c).drop p d).Has q x r ↔ b.Has q x r) := fun x q r hx => by
          unfold Board.Has; rw [ho x hx]
        refine ⟨(hr.fits.drop hc).drop hd, fun x r hr' hi => has_mine.2 (.inl (hr.mine x r hr' hi)),
          fun x r hx => ?_, fun x r hr' hi => ?_, fun x y hxy => ?_, fun x hx hl => ?_⟩
        · rcases has_theirs.1 hx with hx | ⟨rfl, rfl⟩
          · exact hr.theirs _ _ hx
          · exact ht
        · have k := hp.out x r hr' hi
          rw [hh _ _ _ k, ho _ k]
          exact hr.above x r hr' hi
        · have k := hp.pair_out hxy
          have k' := hp.pair_out (hp.symm hxy)
          rw [hh _ _ _ k, hh _ _ _ k, hh _ _ _ k', hh _ _ _ k', ho _ k, ho _ k']
          exact hr.pairs x y hxy
        · unfold Board.Legal at hl
          rw [ho _ hx] at hl ⊢
          exact hr.next x hx hl
      · rcases hr.next c hX hc with hlow | ⟨d, hcd, e⟩
        · obtain ⟨hd, hr'⟩ := hr.on_top hp hc hlow
          exact ⟨hr.quiet hp hc (hp.mem _ hlow) h4 (hmid b c hS hX), .inr (go c hd hr' (.inr (hstay b c c hS hX hX)))⟩
        · obtain ⟨hd, hr'⟩ := hr.across hp hc hcd e
          exact ⟨hr.quiet hp hc (by rw [e]; exact hp.cell hcd) h4 (hmid b c hS hX),
            .inr (go d hd (fun _ => hr') (.inr (hstay b c d hS hX (hp.pair_out (hp.symm hcd)))))⟩

end

end Connect4
