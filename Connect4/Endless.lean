import Connect4.Rules

/-!
# Endless boards: the rules

Connect Four on a board that never ends: to one side, to both sides, or upwards. Discs fall as usual, but a game
may go on forever. So "a draw" means here that each player can make sure that the other one never wins, however
long they play.

This file is a specification, like `Connect4/Rules.lean`. The columns are numbered by integers, because a board
may have no end on the left either.
-/

namespace Connect4.Endless

/-- For each column, the discs in it, from the bottom up. -/
abbrev Board := Int → List Player

/-- Which columns there are, and how many rows. `none` means that there's no top. -/
structure Field where
  column : Int → Prop
  height : Option Nat

namespace Board

/-- The board before the first move. -/
def empty : Board := fun _ => []

/-- Player `p` drops a disc into column `c`. It lands on top of the discs that are there. -/
def drop (b : Board) (p : Player) (c : Int) : Board :=
  fun c' => if c' = c then b c ++ [p] else b c'

/-- Player `p` has a disc in column `c`, row `r`. Row `0` is the bottom row. -/
def Has (b : Board) (p : Player) (c : Int) (r : Nat) : Prop :=
  (b c)[r]? = some p

/-- Player `p` has four discs in a row. -/
def Four (b : Board) (p : Player) : Prop :=
  ∃ (c : Int) (r : Nat),
    (∀ i : Nat, i < 4 → b.Has p (c + i) r) ∨           -- side by side
    (∀ i : Nat, i < 4 → b.Has p c (r + i)) ∨           -- on top of each other
    (∀ i : Nat, i < 4 → b.Has p (c + i) (r + i)) ∨     -- diagonally, going up
    (∀ i : Nat, i < 4 → b.Has p (c + i) (r + 3 - i))   -- diagonally, going down

/-- There's an empty cell in column `c`. -/
def Room (f : Field) (b : Board) (c : Int) : Prop :=
  ∀ h, f.height = some h → (b c).length < h

/-- A player may drop a disc into column `c` if there is such a column and it isn't full. -/
def Legal (f : Field) (b : Board) (c : Int) : Prop :=
  f.column c ∧ b.Room f c

end Board

/-- A strategy looks at the board and answers with a column. -/
abbrev Strategy := Board → Int

open Classical in
/-- Who has won after at most `n` more moves, when it is `p`'s turn on board `b`. Whoever gets four in a row
wins at once. Whoever picks a column that is full, or that doesn't exist, loses at once. -/
noncomputable def winner (f : Field) (s : Player → Strategy) : Nat → Player → Board → Option Player
  | 0, _, _ => none
  | n + 1, p, b =>
    if b.Legal f (s p b) then
      if (b.drop p (s p b)).Four p then some p else winner f s n p.other (b.drop p (s p b))
    else some p.other

/-- A game from the empty board, up to move `n`. -/
noncomputable def play (f : Field) (s₁ s₂ : Strategy) (n : Nat) : Option Player :=
  winner f (fun | .first => s₁ | .second => s₂) n .first .empty

/-- Each player has a strategy against which the other one never wins. -/
def Draw (f : Field) : Prop :=
  (∃ s₁, ∀ s₂ n, play f s₁ s₂ n ≠ some .second) ∧ (∃ s₂, ∀ s₁ n, play f s₁ s₂ n ≠ some .first)

/-- No end on either side. -/
def plane (height : Option Nat) : Field where
  column _ := True
  height := height

/-- A left end, but no right one. -/
def halfPlane (height : Option Nat) : Field where
  column c := 0 ≤ c
  height := height

/-- `w` columns without a top. -/
def tower (w : Nat) : Field where
  column c := 0 ≤ c ∧ c < w
  height := none

/-! ## An example, to see that the definitions say what they should -/

section Examples

/-- If the discs are all in the columns 0 and 1, with at most three in each, nobody has a line. -/
private theorem no_line {b : Board} (h : ∀ c, b c ≠ [] → c = 0 ∨ c = 1) (h' : ∀ c, (b c).length ≤ 3)
    (p : Player) : ¬b.Four p := by
  have key : ∀ (c : Int) (r : Nat), b.Has p c r → (c = 0 ∨ c = 1) ∧ r < 3 := by
    intro c r hh
    have hr := (List.getElem?_eq_some_iff.1 hh).1
    exact ⟨h c fun e => by simp [Board.Has, e] at hh, Nat.lt_of_lt_of_le hr (h' c)⟩
  rintro ⟨c, r, h | h | h | h⟩
  · have h0 := key _ _ (h 0 (by omega))
    have h3 := key _ _ (h 3 (by omega))
    omega
  · have h3 := key _ _ (h 3 (by omega))
    omega
  · have h0 := key _ _ (h 0 (by omega))
    have h3 := key _ _ (h 3 (by omega))
    omega
  · have h0 := key _ _ (h 0 (by omega))
    have h3 := key _ _ (h 3 (by omega))
    omega

/-- The first player always plays column 0, the second one column 1. After three moves each nobody has won, and
then the first player gets four discs on top of each other. -/
private theorem example_game :
    play (plane none) (fun _ => 0) (fun _ => 1) 6 = none ∧
    play (plane none) (fun _ => 0) (fun _ => 1) 7 = some .first := by
  have hl : ∀ (b : Board) c, b.Legal (plane none) c := fun b c => ⟨trivial, fun h hh => by simp [plane] at hh⟩
  -- the board with `m` discs in column 0 and `n` in column 1
  let B : Nat → Nat → Board := fun m n c =>
    if c = 0 then List.replicate m .first else if c = 1 then List.replicate n .second else []
  have h₁ : ∀ m n, (B m n).drop .first 0 = B (m + 1) n := by
    intro m n
    funext c
    unfold Board.drop
    by_cases e : c = 0
    · subst e
      simp [B, List.replicate_succ']
    · simp [B, e]
  have h₂ : ∀ m n, (B m n).drop .second 1 = B m (n + 1) := by
    intro m n
    funext c
    unfold Board.drop
    by_cases e : c = 1
    · subst e
      simp [B, List.replicate_succ']
    · simp [B, e]
  have h4 : ∀ m n, m ≤ 3 → n ≤ 3 → ∀ p, ¬(B m n).Four p := by
    intro m n hm hn
    refine no_line (fun c h => ?_) (fun c => ?_)
    · by_cases e : c = 0
      · exact .inl e
      · by_cases e' : c = 1
        · exact .inr e'
        · exact (h (by simp [B, e, e'])).elim
    · by_cases e : c = 0
      · simpa [B, e] using hm
      · by_cases e' : c = 1
        · simpa [B, e'] using hn
        · simp [B, e, e']
  have h0 : Board.empty = B 0 0 := by
    funext c
    simp [B, Board.empty]
  have hwin : (B 4 3).Four .first := by
    refine ⟨0, 0, .inr (.inl fun i hi => ?_)⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  constructor
  · simp [play, winner, hl, h0, h₁, h₂, h4, Player.other]
  · simp [play, winner, hl, h0, h₁, h₂, h4, hwin, Player.other]

end Examples

end Connect4.Endless
