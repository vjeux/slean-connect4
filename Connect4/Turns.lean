import Connect4.Steady

/-!
# Taking turns in the columns that get full

`Connect4/Steady.lean` gives up a column completely if the opponent can fill it. This is sharper. As long as the opponent hasn't filled a
column, `p` answers on top everywhere, so the opponent gets every second cell. When they fill a column, `p` moves in another one with an odd
number of empty cells, and only there the opponent may get any cell from then on. After that `p` answers on top again.

So the columns with an odd number of empty cells are used up two at a time. `Turns` says that `p` has a good choice every time, and
`Playing.holds` that `p` wins then.
-/

namespace Connect4

/-- What `p` knows if it answers on top in every column: the opponent gets the cells `L`, and in a cell of `W`, `p` completes a line. -/
structure Calm (w h : Nat) (p : Player) (s : Board) (L W : Nat → Nat → Prop) : Prop where
  inside : ∀ x r, L x r → x < w ∧ (s x).length ≤ r ∧ r < h ∧ (r - (s x).length) % 2 = 0
  first : ∀ x, x < w → (s x).length < h → L x (s x).length
  goes_on : ∀ x r, r + 2 < h → L x r → W x (r + 1) ∨ L x (r + 2)
  wins : ∀ b, Fits w h b → (∀ x r, s.Has p x r → b.Has p x r) → ∀ x r, W x r → b.Has p x r → b.Four w h p

/-- The opponent has no line, if they may get the cells `L`, and any cell in the columns `M`. -/
def NoLine (w h : Nat) (p : Player) (s : Board) (L : Nat → Nat → Prop) (M : Nat → Bool) : Prop :=
  ∀ b, Fits w h b → Since w h p s (fun x => !M x) L b → ¬b.Four w h p → ¬b.Four w h p.other

/-- `M` are the columns where `p` has moved out of turn, and `N` those with an odd number of empty cells that are left. Whichever of them the
opponent fills, there's another one where `p` can move. `n` says how often that can happen at most. -/
def Turns (w h : Nat) (p : Player) (s : Board) (L : Nat → Nat → Prop) : Nat → (Nat → Bool) → (Nat → Bool) → Prop
  | 0, M, N => NoLine w h p s L M ∧ ∀ a, N a = true → ∀ r, L a r → r + 1 < h
  | n + 1, M, N => NoLine w h p s L M ∧ ∀ a, N a = true → (∀ r, L a r → r + 1 < h) ∨
      ∃ f, N f = true ∧ f ≠ a ∧ Turns w h p s L n (fun x => M x || x == f) (fun x => N x && (x != a && x != f))

/-- What holds before each move of the opponent. `C` are the columns where `p` never moves out of turn, and the opponent can't fill them. -/
structure Playing (w h : Nat) (p : Player) (s : Board) (L : Nat → Nat → Prop) (C M N : Nat → Bool) (b : Board) : Prop
    extends Since w h p s (fun x => !M x) L b where
  fits : Fits w h b
  steady : ∀ x, x < w → M x = false → (b x).length < h → L x (b x).length
  longer : ∀ x, (s x).length ≤ (b x).length
  top : ∀ x, (b x).length < h → (s x).length < (b x).length → ∃ t, (b x).length = t + 1 ∧ b.Has p x t
  above : ∀ x r, C x = true → L x r → b.Has p x (r + 1) ∨ (b x).length ≤ r
  moved : ∀ x, M x = true → (h - (b x).length) % 2 = 0
  left : ∀ x, N x = true → x < w ∧ M x = false ∧ (h - (b x).length) % 2 = 1
  odd : ∀ x, x < w → M x = false → (h - (b x).length) % 2 = 1 → N x = true ∨ ∀ r, L x r → r + 1 < h
  apart : ∀ x, C x = true → M x = false ∧ N x = false

section game

variable {w h : Nat} {p : Player} {s b : Board} {L W : Nat → Nat → Prop} {C M N : Nat → Bool}

theorem Turns.noLine : ∀ {n : Nat}, Turns w h p s L n M N → NoLine w h p s L M
  | 0, ht => ht.1
  | _ + 1, ht => ht.1

/-- After a disc of the opponent. -/
theorem Playing.since (hb : Playing w h p s L C M N b) {c : Nat} (hc : b.Legal w h c) :
    Since w h p s (fun x => !M x) L (b.drop p.other c) where
  old q x r hh := has_drop.2 (.inl (hb.old q x r hh))
  new x r hh hle := by
    rcases has_drop.1 hh with hh | ⟨_, rfl, rfl⟩
    · exact (hb.new x r hh hle).imp id fun ⟨t, e, k⟩ => ⟨t, e, has_drop.2 (.inl k)⟩
    · by_cases e : (s x).length = (b x).length
      · exact .inl e.symm
      · obtain ⟨t, e, k⟩ := hb.top x hc.2 (by have := hb.longer x; omega)
        exact .inr ⟨t, e, has_drop.2 (.inl k)⟩
  second x r hx hG hh hle := by
    rcases has_drop.1 hh with hh | ⟨_, rfl, rfl⟩
    · exact hb.second x r hx hG hh hle
    · exact hb.steady x hx (by simpa using hG) hc.2

/-- `p` answers on top. -/
theorem Playing.on_top (hq : Calm w h p s L W) (hb : Playing w h p s L C M N b) {c : Nat} (hc : b.Legal w h c) (hroom : (b c).length + 1 < h)
    (h4 : ¬((b.drop p.other c).drop p c).Four w h p) : Playing w h p s L C M N ((b.drop p.other c).drop p c) := by
  have hs := hb.since hc
  have hl : ∀ x, (((b.drop p.other c).drop p c) x).length = if x = c then (b c).length + 2 else (b x).length := fun x => by
    rw [length_drop, length_drop_same]
    split
    · rfl
    · next e => rw [length_drop_ne _ _ e]
  have hfit : Fits w h ((b.drop p.other c).drop p c) := (hb.fits.drop hc).drop ⟨hc.1, by rwa [length_drop_same]⟩
  refine { old := fun q x r hh => has_drop.2 (.inl (hs.old q x r hh)), new := fun x r hh hle => ?_, second := fun x r hx hG hh hle => ?_,
           fits := hfit, steady := fun x hx hM hlt => ?_, longer := fun x => ?_, top := fun x h1 h2 => ?_, above := fun x r hC hi => ?_,
           moved := fun x hM => ?_, left := fun x hN => ?_, odd := fun x hx hM ho => ?_, apart := hb.apart }
  · exact (hs.new x r ((has_drop.1 hh).resolve_right fun k => p.other_ne k.1) hle).imp id fun ⟨t, e, k⟩ => ⟨t, e, has_drop.2 (.inl k)⟩
  · exact hs.second x r hx hG ((has_drop.1 hh).resolve_right fun k => p.other_ne k.1) hle
  · rw [hl] at hlt ⊢
    by_cases e : x = c
    · subst e
      rw [ite_eq_left rfl] at hlt ⊢
      rcases hq.goes_on x _ hlt (hb.steady x hx hM hc.2) with hw | hw
      · exact absurd (hq.wins _ hfit (fun c' r hh => has_mine.2 (.inl (hb.old _ _ _ hh))) _ _ hw
          (has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩))) h4
      · exact hw
    · rw [ite_eq_right e] at hlt ⊢
      exact hb.steady x hx hM hlt
  · have := hb.longer x
    rw [hl]; split
    · next e => subst e; omega
    · exact this
  · by_cases e : x = c
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [hl, ite_eq_right e] at h1 h2 ⊢
      obtain ⟨t, e', k⟩ := hb.top x h1 h2
      exact ⟨t, e', has_mine.2 (.inl k)⟩
  · rcases hb.above x r hC hi with hh | hle
    · exact .inl (has_mine.2 (.inl hh))
    · by_cases e : x = c
      · subst e
        have h1 := (hq.inside x _ (hb.steady x hc.1 (hb.apart x hC).1 hc.2)).2.2.2
        have h2 := (hq.inside x _ hi).2.2.2
        have h3 := hb.longer x
        by_cases e₁ : r = (b x).length
        · subst e₁
          exact .inl (has_mine.2 (.inr ⟨rfl, (length_drop_same _ _ _).symm⟩))
        · refine .inr ?_
          rw [hl, ite_eq_left rfl]
          omega
      · refine .inr ?_
        rw [hl, ite_eq_right e]
        exact hle
  · have := hb.moved x hM
    rw [hl]; split
    · next e => subst e; omega
    · exact this
  · obtain ⟨h1, h2, h3⟩ := hb.left x hN
    refine ⟨h1, h2, ?_⟩
    rw [hl]; split
    · next e => subst e; omega
    · exact h3
  · refine hb.odd x hx hM ?_
    rw [hl] at ho
    split at ho
    · next e => subst e; omega
    · exact ho

/-- The opponent has filled column `c`, and `p` moves in column `f`. -/
theorem Playing.turn (hb : Playing w h p s L C M N b) {c f : Nat} (hc : b.Legal w h c) (hfull : (b c).length + 1 = h) (hNc : N c = true)
    (hNf : N f = true) (hne : f ≠ c) :
    Playing w h p s L C (fun x => M x || x == f) (fun x => N x && (x != c && x != f)) ((b.drop p.other c).drop p f) := by
  have hs := hb.since hc
  obtain ⟨hfw, hMf, hfo⟩ := hb.left f hNf
  have hl : ∀ x, (((b.drop p.other c).drop p f) x).length = if x = f then (b f).length + 1 else if x = c then h else (b x).length := fun x => by
    rw [length_drop, length_drop_ne _ _ hne]
    split
    · rfl
    · rw [length_drop]
      split
      · exact hfull
      · rfl
  have hfit : Fits w h ((b.drop p.other c).drop p f) := (hb.fits.drop hc).drop ⟨hfw, by rw [length_drop_ne _ _ hne]; omega⟩
  -- the columns where nothing has changed
  have hother : ∀ x, (M x || x == f) = false → M x = false ∧ x ≠ f := fun x hx => by
    simpa using hx
  refine { old := fun q x r hh => has_drop.2 (.inl (hs.old q x r hh)), new := fun x r hh hle => ?_, second := fun x r hx hG hh hle => ?_,
           fits := hfit, steady := fun x hx hM hlt => ?_, longer := fun x => ?_, top := fun x h1 h2 => ?_, above := fun x r hC hi => ?_,
           moved := fun x hM => ?_, left := fun x hN => ?_, odd := fun x hx hM ho => ?_, apart := fun x hC => ?_ }
  · exact (hs.new x r ((has_drop.1 hh).resolve_right fun k => p.other_ne k.1) hle).imp id fun ⟨t, e, k⟩ => ⟨t, e, has_drop.2 (.inl k)⟩
  · have hG : (!(M x || x == f)) = true := hG
    refine hs.second x r hx ?_ ((has_drop.1 hh).resolve_right fun k => p.other_ne k.1) hle
    have := (hother x (by simpa using hG)).1
    simp [this]
  · obtain ⟨h1, h2⟩ := hother x hM
    rw [hl, ite_eq_right h2] at hlt ⊢
    by_cases e : x = c
    · rw [ite_eq_left e] at hlt; omega
    · rw [ite_eq_right e] at hlt ⊢
      exact hb.steady x hx h1 hlt
  · have := hb.longer x
    have := hc.2
    rw [hl]
    split
    · next e => subst e; omega
    · split
      · next e => subst e; omega
      · assumption
  · by_cases e : x = f
    · subst e
      exact ⟨_, length_drop_same _ _ _, has_drop.2 (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rw [hl, ite_eq_right e] at h1 h2 ⊢
      by_cases e' : x = c
      · rw [ite_eq_left e'] at h1; omega
      · rw [ite_eq_right e'] at h1 h2 ⊢
        obtain ⟨t, e'', k⟩ := hb.top x h1 h2
        exact ⟨t, e'', has_mine.2 (.inl k)⟩
  · obtain ⟨_, h2⟩ := hb.apart x hC
    have e1 : x ≠ c := fun e => by rw [e, hNc] at h2; cases h2
    have e2 : x ≠ f := fun e => by rw [e, hNf] at h2; cases h2
    rw [hl, ite_eq_right e2, ite_eq_right e1]
    exact (hb.above x r hC hi).imp (fun hh => has_mine.2 (.inl hh)) id
  · rw [hl]
    by_cases e : x = f
    · rw [ite_eq_left e]; omega
    · have hM : M x = true := by simpa [e] using hM
      rw [ite_eq_right e]
      split
      · omega
      · exact hb.moved x hM
  · have hN : N x = true ∧ x ≠ c ∧ x ≠ f := by simpa using hN
    obtain ⟨h1, h2, h3⟩ := hb.left x hN.1
    refine ⟨h1, by simp [h2, hN.2.2], ?_⟩
    rw [hl, ite_eq_right hN.2.2, ite_eq_right hN.2.1]
    exact h3
  · obtain ⟨h1, h2⟩ := hother x hM
    rw [hl, ite_eq_right h2] at ho
    by_cases e : x = c
    · rw [ite_eq_left e] at ho; omega
    · rw [ite_eq_right e] at ho
      refine (hb.odd x hx h1 ho).imp (fun hN => ?_) id
      simp [hN, e, h2]
  · obtain ⟨h1, h2⟩ := hb.apart x hC
    have e2 : x ≠ f := fun e => by rw [e, hNf] at h2; cases h2
    exact ⟨by simp [h1, e2], by simp [h2]⟩

/-- **`p` wins** if there's a good choice each time the opponent fills a column, and the cells above `L` in the columns `C` give a line. -/
theorem Playing.holds (hq : Calm w h p s L W) (hC : ∀ x r, C x = true → L x r → r + 1 < h)
    (hwin : ∀ b, Fits w h b → (∀ x r, s.Has p x r → b.Has p x r) → (∀ x r, C x = true → L x r → b.Has p x (r + 1)) → b.Four w h p) :
    ∀ (n : Nat) (b : Board) (m : Nat) (M N : Nat → Bool), empties h b w = n → Turns w h p s L m M N → Playing w h p s L C M N b →
      ¬b.Four w h p → Holds w h true p b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b m M N hn ht hb h4
    refine Holds.step (fun _ => ?_) fun c hc => ?_
    · -- as long as `p` hasn't won, there's a column that isn't full
      apply Classical.byContradiction
      intro hno
      refine h4 (hwin b hb.fits (hb.old p) fun x r hCx hi => ?_)
      refine (hb.above x r hCx hi).resolve_right fun hle => hno ⟨x, (hq.inside x r hi).1, ?_⟩
      have := hC x r hCx hi
      omega
    refine ⟨ht.noLine _ (hb.fits.drop hc) (hb.since hc) (not_four_drop p.ne_other h4), .inr ?_⟩
    by_cases hroom : (b c).length + 1 < h
    · have hd : (b.drop p.other c).Legal w h c := ⟨hc.1, by rwa [length_drop_same]⟩
      refine ⟨c, hd, ?_⟩
      by_cases k4 : ((b.drop p.other c).drop p c).Four w h p
      · exact .inl k4
      · refine .inr (ih _ ?_ _ m M N rfl ht (hb.on_top hq hc hroom k4) k4)
        have := empties_drop (p := p.other) hc
        have := empties_drop (p := p) hd
        omega
    · have hfull : (b c).length + 1 = h := by have := hc.2; omega
      -- it's one of the columns that are left
      have hMc : M c = false := by
        cases hM : M c with
        | false => rfl
        | true => have := hb.moved c hM; omega
      have hLc := hb.steady c hc.1 hMc hc.2
      have hNc : N c = true := (hb.odd c hc.1 hMc (by omega)).resolve_right fun k => by have := k _ hLc; omega
      cases m with
      | zero => have := ht.2 c hNc _ hLc; omega
      | succ m =>
        obtain ⟨f, hNf, hne, ht'⟩ := (ht.2 c hNc).resolve_left fun k => by have := k _ hLc; omega
        have hb' := hb.turn hc hfull hNc hNf hne
        have hd : (b.drop p.other c).Legal w h f := ⟨(hb.left f hNf).1, by
          rw [length_drop_ne _ _ hne]; have := (hb.left f hNf).2.2; omega⟩
        refine ⟨f, hd, ?_⟩
        by_cases k4 : ((b.drop p.other c).drop p f).Four w h p
        · exact .inl k4
        · refine .inr (ih _ ?_ _ m _ _ rfl ht' hb' k4)
          have := empties_drop (p := p.other) hc
          have := empties_drop (p := p) hd
          omega

/-- The start: nothing has happened yet. `N` has every column with an odd number of empty cells that the opponent may fill. -/
theorem Playing.start (hq : Calm w h p s L W) (hf : Fits w h s) (hN : ∀ x, N x = true → x < w ∧ (h - (s x).length) % 2 = 1)
    (hodd : ∀ x, x < w → (h - (s x).length) % 2 = 1 → N x = true ∨ ∀ r, L x r → r + 1 < h) (hC : ∀ x, C x = true → N x = false) :
    Playing w h p s L C (fun _ => false) N s where
  old _ _ _ hh := hh
  new _ _ hh hle := absurd hh.lt (by omega)
  second _ _ _ _ hh hle := absurd hh.lt (by omega)
  fits := hf
  steady x hx _ hl := hq.first x hx hl
  longer _ := Nat.le_refl _
  top _ _ hlt := absurd hlt (Nat.lt_irrefl _)
  above _ _ _ hi := .inr (hq.inside _ _ hi).2.1
  moved _ hM := by cases hM
  left x hN' := ⟨(hN x hN').1, rfl, (hN x hN').2⟩
  odd x hx _ ho := hodd x hx ho
  apart x hx := ⟨rfl, hC x hx⟩

end game

end Connect4
