import Search.Strategy

/-!
# Fights in a window

The search for the small boards of `Connect4/Wide.lean`: a window of `m` columns and three more, on a board
with two rows.
-/

namespace Connect4.Search

/-- The small board. A column takes three bits. -/
def windowSize (m : Nat) : Size UInt64 := .of UInt64 (m + 3) 2

/-- The discs of the second player, those of the first, and the free cells, before the first player's second
move. This is `fightStart` in `Connect4/Wide.lean`: the first player has started in column `x` of the window,
or outside if that's `none`, and the second player has answered in column `c`. -/
def windowStart (m : Nat) (x : Option Nat) (c : Nat) : UInt64 × UInt64 × UInt64 :=
  let s := windowSize m
  let discs := [(false, m), (false, m), (true, m + 1), (true, m + 1)] ++
    match x with
    | none => [(false, m + 2), (true, c)]
    | some x => [(false, m + 2), (true, m + 2), (false, x), (true, c)]
  discs.foldl (init := (0, 0, s.bottom)) fun (mine, opp, next) (who, c) =>
    let d := landing s next c
    (if who then mine ||| d else mine, if who then opp else opp ||| d, next + d)

end Connect4.Search
