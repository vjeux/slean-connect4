import Search.Tall
open Connect4.Search

/-- Break a long line. -/
def wrap (text : String) (width : Nat := 100) : String := Id.run do
  let mut out := ""
  let mut n := 0
  for c in text.toList do
    if n == width then
      out := out.push '\n'
      n := 0
    out := out.push c
    n := n + 1
  return out.push '\n'

def usage : String := "usage: solve WIDTH HEIGHT (first|second) (win|draw) FILE [POSITIONS]
       solve WIDTH HEIGHTup (first|second) draw FILE [POSITIONS]

Looks for a strategy for one of the two players that always wins (win) or never loses (draw), and
writes it to FILE. With `9up` for the height, it's a strategy for all heights 9, 11, 13 and so on.
POSITIONS is the size of the search's table, 16 bytes each (default 20000000)."

/-- How to search, write a strategy and read it. -/
structure Problem where
  size : Size
  solve : (mine opp next : UInt64) → FloatArray → FloatArray × Bool
  write : Option Nat → FloatArray → Except String (String × Nat)
  read : Bool → String → Except String (Array Entry × Array Nat × Nat)

def main (args : List String) : IO UInt32 := do
  let width :: height :: who :: goal :: file :: rest := args | IO.eprintln usage; return 1
  let some w := width.toNat? | IO.eprintln usage; return 1
  let up := height.endsWith "up"
  let some h := (if up then (height.dropEnd 2).toString else height).toNat? | IO.eprintln usage; return 1
  let win := goal == "win"
  if up && win then IO.eprintln usage; return 1
  if h < 2 || w * (h + if up then 4 else 1) > (if up then 65 else 62) then
    IO.eprintln "the board is too large or too small for this program"
    return 1
  let task : Problem := if up then
      let s := Size.tall w h
      { size := s, solve := solveTall s, write := writeTall s, read := readTall w h }
    else
      let s := Size.of w h
      { size := s, solve := Connect4.Search.solve s win, write := write s win, read := read w h win }
  let size := (rest.head?.bind String.toNat?).getD 20000000
  let t₀ ← IO.monoMsNow
  let time : IO String := return s!"{((← IO.monoMsNow) - t₀) / 1000} s"
  let mut tt := emptyTable size
  let starts := if who == "second" then [none] else
    (List.range ((w + 1) / 2)).map fun i => some ((w - 1) / 2 - i)
  for first in starts do
    let (mine, opp, next) := start task.size first
    let (tt', ok) := task.solve mine opp next tt
    tt := tt'
    IO.println s!"{width}x{height}, {who} player, {goal}{first.elim "" fun c => s!", starting in column {c}"}: {
      if ok then "yes" else "no"} ({← time})"
    if ok then
      match task.write first tt with
      | .error e => IO.eprintln e; return 1
      | .ok (text, n) =>
        IO.FS.writeFile file (wrap text)
        IO.println s!"{n} positions, {text.length} answers, written to {file} ({← time})"
        match task.read first.isSome text with
        | .error e => IO.eprintln e; return 1
        | .ok (es, _) => IO.println s!"read back: {es.size} positions ({← time})"
        return 0
  return 2
