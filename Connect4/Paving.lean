import Connect4.Column

/-!
# Endless boards: playing strip by strip

Cut the board into strips of a few columns. If a player can take care of each strip by itself, they never lose.
That's what this file proves, whatever "taking care" means in detail.

After a move of the opponent the player answers in the same strip. They may also wait, if there's always a fresh
strip somewhere to put a disc in.
-/

namespace Connect4.Endless

/-! ## From one round to a whole game -/

/-- If `Safe` holds before each move of the opponent, and `p` can keep it that way, the opponent never wins. -/
theorem never_wins {f : Field} {p : Player} {Safe : Board → Prop}
    (step : ∀ (b : Board) (c : Int), Safe b → b.Legal f c → ¬(b.drop p.other c).Four p.other ∧
      ∃ d, (b.drop p.other c).Legal f d ∧ Safe ((b.drop p.other c).drop p d)) :
    ∃ t : Strategy, ∀ s : Player → Strategy, s p = t →
      (∀ b, Safe b → ∀ n, winner f s n p.other b ≠ some p.other) ∧
      ∀ b : Board, (∃ d, b.Legal f d ∧ Safe (b.drop p d)) → ∀ n, winner f s n p b ≠ some p.other := by
  classical
  let t : Strategy := fun b =>
    if h : ∃ d, b.Legal f d ∧ Safe (b.drop p d) then Classical.choose h else 0
  have ht : ∀ b : Board, (∃ d, b.Legal f d ∧ Safe (b.drop p d)) →
      b.Legal f (t b) ∧ Safe (b.drop p (t b)) := by
    intro b h
    have e : t b = Classical.choose h := dite_eq_left h
    rw [e]
    exact Classical.choose_spec h
  have hne : ∀ p : Player, some p ≠ some p.other := by
    intro p h
    cases p <;> simp [Player.other] at h
  have hoo : ∀ p : Player, p.other.other = p := by intro p; cases p <;> rfl
  refine ⟨t, fun s hs => ?_⟩
  have key : ∀ n, (∀ b, Safe b → winner f s n p.other b ≠ some p.other) ∧
      ∀ b : Board, (∃ d, b.Legal f d ∧ Safe (b.drop p d)) → winner f s n p b ≠ some p.other := by
    intro n
    induction n with
    | zero => exact ⟨fun b _ => by simp [winner], fun b _ => by simp [winner]⟩
    | succ n ih =>
      constructor
      · intro b hb
        rw [winner]
        split
        · rename_i hl
          obtain ⟨h4, h⟩ := step b _ hb hl
          rw [ite_eq_right h4, hoo]
          exact ih.2 _ h
        · rw [hoo]
          exact hne p
      · intro b h
        obtain ⟨hl, hsafe⟩ := ht b h
        rw [winner, hs, ite_eq_left hl]
        split
        · exact hne p
        · exact ih.1 _ hsafe
  exact ⟨fun b hb n => (key n).1 b hb, fun b h n => (key n).2 b h⟩

/-- A draw, if both players have a way to stay safe. -/
theorem draw_of_safe {f : Field} (Safe : Player → Board → Prop)
    (step : ∀ (p : Player) (b : Board) (c : Int), Safe p b → b.Legal f c → ¬(b.drop p.other c).Four p.other ∧
      ∃ d, (b.drop p.other c).Legal f d ∧ Safe p ((b.drop p.other c).drop p d))
    (h₁ : ∃ d, Board.empty.Legal f d ∧ Safe .first (Board.empty.drop .first d))
    (h₂ : Safe .second .empty) : Draw f := by
  obtain ⟨t₁, k₁⟩ := never_wins (step .first)
  obtain ⟨t₂, k₂⟩ := never_wins (step .second)
  exact ⟨⟨t₁, fun s₂ n => (k₁ _ rfl).2 _ h₁ n⟩, ⟨t₂, fun s₁ n => (k₂ _ rfl).1 _ h₂ n⟩⟩

/-! ## Discs -/

theorem Board.drop_same (b : Board) (p : Player) (c : Int) : b.drop p c c = b c ++ [p] := ite_eq_left rfl

theorem Board.drop_ne (b : Board) (p : Player) {c c' : Int} (h : c' ≠ c) : b.drop p c c' = b c' :=
  ite_eq_right h

/-! ## Strips -/

/-- A way to cut the columns of a board into strips. -/
structure Cut (f : Field) where
  /-- the number of columns of a strip -/
  width : Int → Nat
  /-- its first column -/
  start : Int → Int
  /-- the strip of a column -/
  strip : Int → Int
  inside : ∀ c, f.column c → start (strip c) ≤ c ∧ c < start (strip c) + width (strip c)
  unique : ∀ k c, start k ≤ c → c < start k + width k → strip c = k

namespace Cut

variable {f : Field} (t : Cut f)

/-- Strip `k` as a board of its own. -/
def part (b : Board) (k : Int) : Connect4.Board :=
  fun i => if i < t.width k then b (t.start k + i) else []

/-- The place of a column in its strip. -/
def place (c : Int) : Nat := (c - t.start (t.strip c)).toNat

theorem place_lt {c : Int} (hc : f.column c) : t.place c < t.width (t.strip c) := by
  have := t.inside c hc
  unfold place
  omega

theorem start_place {c : Int} (hc : f.column c) : t.start (t.strip c) + (t.place c : Int) = c := by
  have := t.inside c hc
  unfold place
  omega

theorem part_place (b : Board) {c : Int} (hc : f.column c) : t.part b (t.strip c) (t.place c) = b c := by
  rw [part, ite_eq_left (t.place_lt hc), t.start_place hc]

theorem part_empty (k : Int) : t.part .empty k = .empty := by
  funext i
  unfold part Board.empty Connect4.Board.empty
  split <;> rfl

theorem part_drop (b : Board) (p : Player) {c : Int} (hc : f.column c) :
    t.part (b.drop p c) (t.strip c) = (t.part b (t.strip c)).drop p (t.place c) := by
  funext i
  by_cases hi : i = t.place c
  · subst hi
    rw [t.part_place _ hc, Board.drop_same, Connect4.Board.drop_same, t.part_place _ hc]
  · rw [Connect4.Board.drop_ne _ _ hi]
    unfold part
    split
    · refine Board.drop_ne _ _ fun e => hi ?_
      unfold place
      omega
    · rfl

theorem part_drop_ne (b : Board) (p : Player) {c k : Int} (h : k ≠ t.strip c) :
    t.part (b.drop p c) k = t.part b k := by
  funext i
  unfold part
  split
  · exact Board.drop_ne _ _ fun e => h (t.unique k c (by omega) (by omega)).symm
  · rfl

end Cut

/-- All discs are on the board. -/
structure Inside (f : Field) (b : Board) : Prop where
  column : ∀ c, b c ≠ [] → f.column c
  top : ∀ c h, f.height = some h → (b c).length ≤ h

theorem inside_empty (f : Field) : Inside f .empty := ⟨fun _ h => (h rfl).elim, fun _ _ _ => Nat.zero_le _⟩

theorem Inside.drop {f : Field} {b : Board} {q : Player} {c : Int} (h : Inside f b) (hl : b.Legal f c) :
    Inside f (b.drop q c) := by
  refine ⟨fun c' h' => ?_, fun c' n hn => ?_⟩
  · by_cases e : c' = c
    · rw [e]; exact hl.1
    · rw [Board.drop_ne _ _ e] at h'; exact h.column c' h'
  · by_cases e : c' = c
    · subst e
      have := hl.2 n hn
      rw [Board.drop_same, List.length_append]
      exact this
    · rw [Board.drop_ne _ _ e]; exact h.top c' n hn

/-- How `p` takes care of the strips: `Ok k` is what holds in strip `k` before each move of the opponent, and
`Fine k` is what holds after it, too. With `wait`, the player doesn't have to answer in the same strip. -/
structure Care (f : Field) (t : Cut f) (p : Player) (wait : Prop) (Ok Fine : Int → Connect4.Board → Prop) :
    Prop where
  step : ∀ k s i, Ok k s → i < t.width k → f.column (t.start k + i) → HasRoom f.height (s i) →
    Fine k (s.drop p.other i) ∧ ((wait ∧ Ok k (s.drop p.other i)) ∨
      ∃ j, j < t.width k ∧ f.column (t.start k + j) ∧ HasRoom f.height (s.drop p.other i j) ∧
        Ok k ((s.drop p.other i).drop p j))
  fine : ∀ k s, Ok k s → Fine k s
  /-- If all strips are fine, the opponent has no line. -/
  lines : ∀ b : Board, (∀ k, Fine k (t.part b k)) → Inside f b → ¬b.Four p.other
  /-- As far to the right as you like, there's a strip where `p` can put a disc. -/
  fresh : wait → ∀ N : Int, ∃ k i, N ≤ t.start k ∧ i < t.width k ∧ f.column (t.start k + i) ∧
    HasRoom f.height [] ∧ Ok k (Connect4.Board.empty.drop p i)

/-- What holds on the whole board before each move of the opponent. -/
structure Safe (f : Field) (t : Cut f) (Ok : Int → Connect4.Board → Prop) (b : Board) : Prop where
  ok : ∀ k, Ok k (t.part b k)
  inside : Inside f b
  last : ∃ N : Int, ∀ c, N ≤ c → b c = []

variable {f : Field} {t : Cut f} {p : Player} {wait : Prop} {Ok Fine : Int → Connect4.Board → Prop}

theorem last_drop {b : Board} {q : Player} {c : Int} (h : ∃ N : Int, ∀ c, N ≤ c → b c = []) :
    ∃ N : Int, ∀ c', N ≤ c' → b.drop q c c' = [] := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max N (c + 1), fun c' h' => ?_⟩
  rw [Board.drop_ne _ _ (by omega)]
  exact hN c' (by omega)

/-- `p` puts a disc somewhere, and the strip stays all right. -/
theorem Safe.drop {b : Board} {q : Player} {k : Int} {i : Nat} (hi : i < t.width k)
    (hcol : f.column (t.start k + i)) (hothers : ∀ k', k' ≠ k → Ok k' (t.part b k'))
    (hok : Ok k ((t.part b k).drop q i)) (hin : Inside f b) (hroom : b.Room f (t.start k + i))
    (hlast : ∃ N : Int, ∀ c, N ≤ c → b c = []) : Safe f t Ok (b.drop q (t.start k + i)) := by
  have hk : t.strip (t.start k + i) = k := t.unique _ _ (by omega) (by omega)
  have hp : t.place (t.start k + i) = i := by
    unfold Cut.place
    rw [hk]
    omega
  refine ⟨fun k' => ?_, hin.drop ⟨hcol, hroom⟩, last_drop hlast⟩
  by_cases e : k' = k
  · subst e
    have := t.part_drop b q hcol
    rw [hk, hp] at this
    rw [this]
    exact hok
  · rw [t.part_drop_ne _ _ (by rw [hk]; exact e)]
    exact hothers k' e

theorem Care.round (h : Care f t p wait Ok Fine) {b : Board} {c : Int} (hs : Safe f t Ok b)
    (hl : b.Legal f c) : ¬(b.drop p.other c).Four p.other ∧
      ∃ d, (b.drop p.other c).Legal f d ∧ Safe f t Ok ((b.drop p.other c).drop p d) := by
  obtain ⟨hcol, hroom⟩ := hl
  obtain ⟨hfine, hans⟩ := h.step (t.strip c) (t.part b (t.strip c)) (t.place c) (hs.ok _) (t.place_lt hcol)
    (by rw [t.start_place hcol]; exact hcol) (by rw [t.part_place _ hcol]; exact hroom)
  rw [← t.part_drop _ _ hcol] at hfine hans
  have hothers : ∀ k, k ≠ t.strip c → t.part (b.drop p.other c) k = t.part b k :=
    fun k e => t.part_drop_ne _ _ e
  have hex := hs.inside.drop (q := p.other) ⟨hcol, hroom⟩
  have hla := last_drop (q := p.other) (c := c) hs.last
  constructor
  · refine h.lines _ (fun k => ?_) hex
    by_cases e : k = t.strip c
    · subst e; exact hfine
    · rw [hothers k e]; exact h.fine _ _ (hs.ok k)
  · rcases hans with ⟨hw, hok⟩ | ⟨j, hj, hcj, hrj, hok⟩
    · obtain ⟨N, hN⟩ := hla
      obtain ⟨k, i, h1, h2, h3, h4, h5⟩ := h.fresh hw N
      have hempty : t.part (b.drop p.other c) k = .empty := by
        funext i
        unfold Cut.part Connect4.Board.empty
        split
        · exact hN _ (by omega)
        · rfl
      have hr : (b.drop p.other c).Room f (t.start k + i) := by
        unfold Board.Room
        rw [hN _ (by omega)]
        exact h4
      refine ⟨t.start k + i, ⟨h3, hr⟩,
        Safe.drop h2 h3 (fun k' _ => ?_) (by rw [hempty]; exact h5) hex hr ⟨N, hN⟩⟩
      · by_cases e : k' = t.strip c
        · subst e; exact hok
        · rw [hothers k' e]; exact hs.ok k'
    · have hr : (b.drop p.other c).Room f (t.start (t.strip c) + j) := by
        unfold Cut.part at hrj
        rw [ite_eq_left hj] at hrj
        exact hrj
      refine ⟨t.start (t.strip c) + j, ⟨hcj, hr⟩, Safe.drop hj hcj (fun k' e => ?_) hok hex hr hla⟩
      · rw [hothers k' e]; exact hs.ok k'

/-- **If both players can take care of all strips, it's a draw.** -/
theorem draw_of_care {f : Field} {t : Cut f} {wait : Prop} (Ok Fine : Player → Int → Connect4.Board → Prop)
    (h : ∀ p, Care f t p wait (Ok p) (Fine p)) (empty : ∀ p k, Ok p k .empty)
    (opening : ∃ k i, i < t.width k ∧ f.column (t.start k + i) ∧ HasRoom f.height [] ∧
      Ok .first k (Connect4.Board.empty.drop .first i)) : Draw f := by
  have hla : ∃ N : Int, ∀ c, N ≤ c → Board.empty c = [] := ⟨0, fun _ _ => rfl⟩
  have hok : ∀ p k, Ok p k (t.part .empty k) := fun p k => by rw [t.part_empty]; exact empty p k
  refine draw_of_safe (fun p => Safe f t (Ok p)) (fun p b c hs hl => (h p).round hs hl) ?_
    ⟨hok _, inside_empty f, hla⟩
  obtain ⟨k, i, h1, h2, h3, h4⟩ := opening
  exact ⟨t.start k + i, ⟨h2, h3⟩, Safe.drop h1 h2 (fun k' _ => hok _ k') (by rw [t.part_empty]; exact h4)
    (inside_empty f) h3 hla⟩

end Connect4.Endless
