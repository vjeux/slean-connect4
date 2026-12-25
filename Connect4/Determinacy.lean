import Connect4.Rules

/-!
# Every board has exactly one outcome

`Forces` says by plain backward reasoning, one move at a time, that a player can force a win. The two
theorems about strategies connect it with games that are played out: a player who can force a win has
a strategy that wins against everything, and a player whose opponent can't force a win has a strategy
that never loses. So for every board size exactly one of `FirstWins`, `SecondWins` and `Draw` holds
(`exactly_one_outcome`).
-/

namespace Connect4

open Classical

@[simp] theorem Player.other_other (p : Player) : p.other.other = p := by cases p <;> rfl

theorem Player.other_ne (p : Player) : p.other ≠ p := by cases p <;> simp [Player.other]

theorem Player.eq_or_eq_other (p q : Player) : q = p ∨ q = p.other := by
  cases p <;> cases q <;> simp [Player.other]

/-! ## Empty cells -/

/-- The number of empty cells in the first `w` columns. -/
def empties (h : Nat) (b : Board) : Nat → Nat
  | 0 => 0
  | w + 1 => empties h b w + (h - (b w).length)

theorem empties_empty (h w : Nat) : empties h .empty w = w * h := by
  induction w with
  | zero => simp [empties]
  | succ w ih => simp [empties, ih, Board.empty, Nat.succ_mul]

@[simp] theorem Board.drop_same (b : Board) (p : Player) (c : Nat) : b.drop p c c = b c ++ [p] := by
  simp [Board.drop]

theorem Board.drop_ne (b : Board) (p : Player) {c c' : Nat} (hc : c' ≠ c) :
    b.drop p c c' = b c' := by
  simp [Board.drop, hc]

theorem empties_drop_ge {h : Nat} {b : Board} {p : Player} {c w : Nat} (hw : w ≤ c) :
    empties h (b.drop p c) w = empties h b w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have : w ≠ c := by omega
    simp [empties, ih (by omega), Board.drop_ne _ _ this]

/-- A move fills one empty cell. -/
theorem empties_drop {w h : Nat} {b : Board} {p : Player} {c : Nat} (hc : b.Legal w h c) :
    empties h (b.drop p c) w + 1 = empties h b w := by
  obtain ⟨hcw, hch⟩ := hc
  induction w with
  | zero => omega
  | succ w ih =>
    rcases Nat.lt_or_ge c w with hlt | hge
    · have : w ≠ c := by omega
      simp only [empties, Board.drop_ne _ _ this]
      have := ih hlt
      omega
    · have : c = w := by omega
      subst this
      simp only [empties, empties_drop_ge (Nat.le_refl c), Board.drop_same, List.length_append,
        List.length_singleton]
      omega

/-! ## Forcing a win -/

/-- With `q` to move on `b` and `n` empty cells left, player `p` can force a win. -/
def Forces (w h : Nat) (p : Player) : Nat → Player → Board → Prop
  | 0, _, _ => False
  | n + 1, q, b =>
    if q = p then
      ∃ c, b.Legal w h c ∧ ((b.drop q c).Four w h q ∨ Forces w h p n q.other (b.drop q c))
    else
      ∀ c, b.Legal w h c → ¬(b.drop q c).Four w h q ∧ Forces w h p n q.other (b.drop q c)

/-- Pick a move after which `p` has won or can still force a win. -/
noncomputable def attack (w h : Nat) (p : Player) : Strategy := fun b =>
  if H : ∃ c, b.Legal w h c ∧ ((b.drop p c).Four w h p ∨
      Forces w h p (empties h b w - 1) p.other (b.drop p c)) then H.choose else 0

/-- Pick a move after which `p` has won or the opponent can't force a win. -/
noncomputable def defend (w h : Nat) (p : Player) : Strategy := fun b =>
  if H : ∃ c, b.Legal w h c ∧ ((b.drop p c).Four w h p ∨
      ¬Forces w h p.other (empties h b w - 1) p.other (b.drop p c)) then H.choose else 0

theorem playFrom_attack {w h : Nat} {p : Player} {s : Player → Strategy} (hs : s p = attack w h p) :
    ∀ n q b, empties h b w = n → Forces w h p n q b → playFrom w h s n q b = .wins p := by
  intro n
  induction n with
  | zero => intro q b _ hf; exact hf.elim
  | succ n ih =>
    intro q b hn hf
    rw [playFrom]
    rcases Player.eq_or_eq_other p q with rfl | rfl
    · rw [Forces, ite_eq_left rfl] at hf
      have hn' : n = empties h b w - 1 := by omega
      rw [hn'] at hf
      have hc : s q b = hf.choose := by rw [hs, attack, dite_eq_left hf]
      obtain ⟨hl, hw⟩ := hf.choose_spec
      rw [← hc] at hl hw
      simp only [hl, ite_true]
      split
      · rfl
      · next h4 =>
        have := empties_drop (p := q) hl
        rcases hw with hw | hw
        · exact absurd hw h4
        · exact ih _ _ (by omega) (hn' ▸ hw)
    · rw [Forces, ite_eq_right p.other_ne] at hf
      split
      · next hl =>
        obtain ⟨h4, hw⟩ := hf _ hl
        have := empties_drop (p := p.other) hl
        simp only [h4, ite_false]
        exact ih _ _ (by omega) hw
      · simp

theorem playFrom_defend {w h : Nat} {p : Player} {s : Player → Strategy} (hs : s p = defend w h p) :
    ∀ n q b, empties h b w = n → ¬Forces w h p.other n q b →
      playFrom w h s n q b ≠ .wins p.other := by
  intro n
  induction n with
  | zero => intro q b _ _; simp [playFrom]
  | succ n ih =>
    intro q b hn hf
    rw [playFrom]
    rcases Player.eq_or_eq_other p q with rfl | rfl
    · rw [Forces, ite_eq_right (fun e => q.other_ne e.symm)] at hf
      have hn' : n = empties h b w - 1 := by omega
      have hf' : ∃ c, b.Legal w h c ∧ ((b.drop q c).Four w h q ∨
          ¬Forces w h q.other (empties h b w - 1) q.other (b.drop q c)) := by
        apply Classical.byContradiction
        intro H
        apply hf
        intro c hl
        refine ⟨fun h4 => H ⟨c, hl, .inl h4⟩, Classical.byContradiction fun hw => ?_⟩
        exact H ⟨c, hl, .inr (hn' ▸ hw)⟩
      have hc : s q b = hf'.choose := by rw [hs, defend, dite_eq_left hf']
      obtain ⟨hl, hw⟩ := hf'.choose_spec
      rw [← hc] at hl hw
      simp only [hl, ite_true]
      split
      · simpa using fun e => q.other_ne e.symm
      · next h4 =>
        have := empties_drop (p := q) hl
        rcases hw with hw | hw
        · exact absurd hw h4
        · exact ih _ _ (by omega) (hn' ▸ hw)
    · rw [Forces, ite_eq_left rfl] at hf
      split
      · next hl =>
        have := empties_drop (p := p.other) hl
        have h4 : ¬(b.drop p.other (s p.other b)).Four w h p.other :=
          fun h4 => hf ⟨_, hl, .inl h4⟩
        simp only [h4, ite_false]
        exact ih _ _ (by omega) (fun hw => hf ⟨_, hl, .inr hw⟩)
      · simpa using fun e => p.other_ne e.symm

/-! ## Outcomes -/

theorem firstWins_iff {w h : Nat} : FirstWins w h ↔ Forces w h .first (w * h) .first .empty := by
  constructor
  · intro ⟨s₁, hs⟩
    apply Classical.byContradiction
    intro hf
    exact playFrom_defend (p := .second)
      (s := fun | .first => s₁ | .second => defend w h .second) rfl _ _ _ (empties_empty h w) hf
      (hs (defend w h .second))
  · intro hf
    exact ⟨attack w h .first, fun s₂ => playFrom_attack
      (s := fun | .first => attack w h .first | .second => s₂) rfl _ _ _ (empties_empty h w) hf⟩

theorem secondWins_iff {w h : Nat} : SecondWins w h ↔ Forces w h .second (w * h) .first .empty := by
  constructor
  · intro ⟨s₂, hs⟩
    apply Classical.byContradiction
    intro hf
    exact playFrom_defend (p := .first)
      (s := fun | .first => defend w h .first | .second => s₂) rfl _ _ _ (empties_empty h w) hf
      (hs (defend w h .first))
  · intro hf
    exact ⟨attack w h .second, fun s₁ => playFrom_attack
      (s := fun | .first => s₁ | .second => attack w h .second) rfl _ _ _ (empties_empty h w) hf⟩

theorem draw_iff {w h : Nat} : Draw w h ↔ ¬FirstWins w h ∧ ¬SecondWins w h := by
  constructor
  · intro ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩
    exact ⟨fun ⟨t, ht⟩ => h₂ t (ht s₂), fun ⟨t, ht⟩ => h₁ t (ht s₁)⟩
  · intro ⟨h₁, h₂⟩
    rw [firstWins_iff] at h₁
    rw [secondWins_iff] at h₂
    exact ⟨⟨defend w h .first, fun s₂ => playFrom_defend (p := .first)
        (s := fun | .first => defend w h .first | .second => s₂)
        rfl _ _ _ (empties_empty h w) h₂⟩,
      ⟨defend w h .second, fun s₁ => playFrom_defend (p := .second)
        (s := fun | .first => s₁ | .second => defend w h .second)
        rfl _ _ _ (empties_empty h w) h₁⟩⟩

theorem not_both_win {w h : Nat} : ¬(FirstWins w h ∧ SecondWins w h) := by
  intro ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩
  have := (h₁ s₂).symm.trans (h₂ s₁)
  simp at this

/-- **Every board has a winner, or it's a draw:** for all `w` and `h`, exactly one of the three
outcomes holds. -/
theorem exactly_one_outcome (w h : Nat) :
    (FirstWins w h ∧ ¬SecondWins w h ∧ ¬Draw w h) ∨
    (¬FirstWins w h ∧ SecondWins w h ∧ ¬Draw w h) ∨
    (¬FirstWins w h ∧ ¬SecondWins w h ∧ Draw w h) := by
  have := @not_both_win w h
  rw [draw_iff]
  by_cases h₁ : FirstWins w h <;> by_cases h₂ : SecondWins w h <;> simp_all

end Connect4
