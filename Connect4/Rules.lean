/-!
# Connect Four: the rules, and what it means to win

This file is the specification. The theorems in `Connect4/Results.lean` are stated with the
definitions below and nothing else, so this is the file to read if you want to know what was proved.

The board has `w` columns and `h` rows. The game you can buy has `w = 7` and `h = 6`.
-/

namespace Connect4

/-! ## The board -/

/-- The two players. `first` drops the first disc of the game. -/
inductive Player where
  | first
  | second
  deriving DecidableEq, Repr

/-- The opponent. -/
def Player.other : Player → Player
  | first => second
  | second => first

/-- A board: for each column, the discs in it, from the bottom up.
Columns are numbered `0, 1, 2, …` from the left. -/
abbrev Board := Nat → List Player

namespace Board

/-- The board before the first move. -/
def empty : Board := fun _ => []

/-- Player `p` drops a disc into column `c`. It lands on top of the discs that are there. -/
def drop (b : Board) (p : Player) (c : Nat) : Board :=
  fun c' => if c' = c then b c ++ [p] else b c'

/-- Player `p` has a disc in column `c`, row `r`. Row `0` is the bottom row. -/
def Has (b : Board) (p : Player) (c r : Nat) : Prop :=
  (b c)[r]? = some p

/-- Player `p` has four discs in a row on a board with `w` columns and `h` rows. -/
def Four (w h : Nat) (b : Board) (p : Player) : Prop :=
  ∃ c, c < w ∧ ∃ r, r < h ∧
    ((∀ i, i < 4 → b.Has p (c + i) r) ∨           -- side by side
     (∀ i, i < 4 → b.Has p c (r + i)) ∨           -- on top of each other
     (∀ i, i < 4 → b.Has p (c + i) (r + i)) ∨     -- diagonally, going up
     (∀ i, i < 4 → b.Has p (c + i) (r + 3 - i)))  -- diagonally, going down

/-- A player may drop a disc into column `c` if there is such a column and it isn't full. -/
def Legal (w h : Nat) (b : Board) (c : Nat) : Prop :=
  c < w ∧ (b c).length < h

instance (b : Board) (p : Player) (c r : Nat) : Decidable (b.Has p c r) :=
  inferInstanceAs (Decidable (_ = _))

instance (w h : Nat) (b : Board) (p : Player) : Decidable (b.Four w h p) :=
  inferInstanceAs (Decidable (∃ c, c < w ∧ ∃ r, r < h ∧ _))

instance (w h : Nat) (b : Board) (c : Nat) : Decidable (b.Legal w h c) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Board

/-! ## A game -/

/-- A strategy looks at the board and answers with a column. -/
abbrev Strategy := Board → Nat

/-- How a game can end. -/
inductive Result where
  | wins (p : Player)
  | draw
  deriving DecidableEq, Repr

/-- The rest of a game, when it is `p`'s turn on board `b` and `n` cells are still empty.
Whoever gets four in a row wins at once, and a full board is a draw.
Whoever picks a column that is full, or that doesn't exist, loses at once. -/
def playFrom (w h : Nat) (s : Player → Strategy) : Nat → Player → Board → Result
  | 0, _, _ => .draw
  | n + 1, p, b =>
    let c := s p b
    if b.Legal w h c then
      let b' := b.drop p c
      if b'.Four w h p then .wins p else playFrom w h s n p.other b'
    else .wins p.other

/-- A whole game, from the empty board. -/
def play (w h : Nat) (s₁ s₂ : Strategy) : Result :=
  playFrom w h (fun | .first => s₁ | .second => s₂) (w * h) .first .empty

/-! ## Who wins, if both play as well as they can -/

/-- The first player has a strategy that wins whatever the second player does. -/
def FirstWins (w h : Nat) : Prop :=
  ∃ s₁, ∀ s₂, play w h s₁ s₂ = .wins .first

/-- The second player has a strategy that wins whatever the first player does. -/
def SecondWins (w h : Nat) : Prop :=
  ∃ s₂, ∀ s₁, play w h s₁ s₂ = .wins .second

/-- Each player has a strategy that never loses, whatever the other one does. -/
def Draw (w h : Nat) : Prop :=
  (∃ s₁, ∀ s₂, play w h s₁ s₂ ≠ .wins .second) ∧
  (∃ s₂, ∀ s₁, play w h s₁ s₂ ≠ .wins .first)

/-! ## A few boards and games, to see that the definitions say what they should -/

section Examples

/-- A board from its columns, left to right. -/
private def ofColumns (cols : List (List Player)) : Board := fun c => cols[c]?.getD []

private abbrev X := Player.first
private abbrev O := Player.second

/-- Four side by side. -/
example : (ofColumns [[X, O], [X, O], [X, O], [X]]).Four 7 6 X := by decide
/-- Four on top of each other. -/
example : (ofColumns [[X, O, O, O, O], [X], [X], []]).Four 7 6 O := by decide
/-- A diagonal going up. -/
example : (ofColumns [[X], [O, X], [O, O, X], [X, O, O, X]]).Four 7 6 X := by decide
/-- A diagonal going down. -/
example : (ofColumns [[O, O, O, X], [X, O, X], [O, X], [X]]).Four 7 6 X := by decide
/-- Three aren't enough. -/
example : ¬(ofColumns [[X, O], [X, O], [X, O]]).Four 7 6 X := by decide
/-- Nor are four with a gap. -/
example : ¬(ofColumns [[X], [X], [X], [], [X]]).Four 7 6 X := by decide

/-- The first player plays the leftmost column, the second one the rightmost: with six rows the first
player gets four on top of each other first. -/
example : play 7 6 (fun _ => 0) (fun _ => 6) = .wins .first := by decide
/-- If both insist on the same column, it's full after six moves, and the first player has to give up. -/
example : play 7 6 (fun _ => 0) (fun _ => 0) = .wins .second := by decide
/-- Both take the first column that isn't full: on a board with two columns nobody wins. -/
example : play 2 6 (fun b => if (b 0).length < 6 then 0 else 1)
    (fun b => if (b 0).length < 6 then 0 else 1) = .draw := by decide

end Examples

end Connect4
