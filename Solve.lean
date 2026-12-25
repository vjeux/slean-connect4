import Search.Strategy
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

Looks for a strategy for one of the two players that always wins (win) or never loses (draw), and
writes it to FILE. POSITIONS is the size of the search's table, 16 bytes each (default 20000000)."

def main (args : List String) : IO UInt32 := do
  let w :: h :: who :: goal :: file :: rest := args | IO.eprintln usage; return 1
  let some w := w.toNat? | IO.eprintln usage; return 1
  let some h := h.toNat? | IO.eprintln usage; return 1
  if w * (h + 1) > 62 || h < 2 then
    IO.eprintln "the board is too large for this program: WIDTH * (HEIGHT + 1) can be 62 at most"
    return 1
  let win := goal == "win"
  let size := (rest.head?.bind String.toNat?).getD 20000000
  let s := Size.of w h
  let t₀ ← IO.monoMsNow
  let time : IO String := return s!"{((← IO.monoMsNow) - t₀) / 1000} s"
  let mut tt := emptyTable size
  let starts := if who == "second" then [none] else
    (List.range ((w + 1) / 2)).map fun i => some ((w - 1) / 2 - i)
  for first in starts do
    let (mine, opp, next) := start s first
    let (tt', ok) := solve s win mine opp next tt
    tt := tt'
    IO.println s!"{w}x{h}, {who} player, {goal}{first.elim "" fun c => s!", starting in column {c}"}: {
      if ok then "yes" else "no"} ({← time})"
    if ok then
      match write s win first tt with
      | .error e => IO.eprintln e; return 1
      | .ok (text, n) =>
        IO.FS.writeFile file (wrap text)
        IO.println s!"{n} positions, {text.length} answers, written to {file} ({← time})"
        match read w h win first.isSome text with
        | .error e => IO.eprintln e; return 1
        | .ok (es, _) => IO.println s!"read back: {es.size} positions ({← time})"
        return 0
  return 2
