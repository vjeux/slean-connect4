import Search.Tall

/-!
# Strategies that win at all heights

This reads the strategies for `Connect4/TallWins.lean`. Only the lowest `k` rows are looked at, and `next` has one bit for each column: the
free cell in one of these rows, or row `k` for an even number of empty cells, row `k + 1` for an odd number, or row `k + 2` for a full column
with a disc of the opponent on top.

As in `Search/Strategy.lean`, a strategy is a string of digits, one for each move of the opponent that needs an answer. If the opponent's disc
is in row `k - 1` or above row `k`, `p` answers on top, and that needs no digit, unless it was the last cell of the column. A position in
which it's enough to answer on top from there on isn't listed.
-/

namespace Connect4.Search

variable {U : Type} [Word U]

/-- The cells above row `k` that the opponent may have: see `aboveTall` in `Connect4/Towers.lean`. -/
@[inline] def aboveTall (s : Size U) (mine opp : U) : U :=
  let a := mine &&& s.top
  let b := opp &&& s.top
  (a <<< (1 : UInt64)) ||| (a <<< (3 : UInt64)) ||| (b <<< (2 : UInt64)) ||| (b <<< (3 : UInt64))

/-- The columns in `N` have an odd number of empty cells. When the opponent has filled one of them, `p` moves in another one, and there the opponent may get any
cell of `free` from then on: see `turnsTall` in `Connect4/Towers.lean`. `fills` has the columns that the opponent can fill. -/
@[specialize] partial def turnsTall (s : Size U) (fills : Nat) (loose free : U) (N : Nat) (theirs : U) : Bool :=
  let column (c : Nat) : U := s.wide <<< (c * (s.h + 1)).toUInt64
  !crosses s theirs loose && (List.range s.w).all fun a => !((N &&& fills).testBit a) || (List.range s.w).any fun f =>
    (N ^^^ (1 <<< a)).testBit f && turnsTall s fills loose free ((N ^^^ (1 <<< a)) ^^^ (1 <<< f)) (theirs ||| (free &&& column f))

/-- The columns where `p` always answers on top, with which it wins that way, one bit for each, if there are any that will do: see `steadyTall` in
`Connect4/Towers.lean`. First come all columns that the opponent can't fill, then all but one with an odd number of empty cells, then all but some of these. -/
@[specialize] def steadyTall (s : Size U) (mine opp next : U) : Option Nat := Id.run do
  let row := s.top <<< (1 : UInt64)
  let upTo := s.board ||| row
  let room := next &&& s.board
  if room &&& (opp <<< (1 : UInt64)) &&& (opp <<< (2 : UInt64)) &&& (opp <<< (3 : UInt64)) != 0 then return none
  let low := lowers (upTo ^^^ (upTo &&& ((winning s mine &&& upTo) >>> (1 : UInt64)))) room room
  let column (c : Nat) : U := s.wide <<< (c * (s.h + 1)).toUInt64
  let mut line := row <<< (1 : UInt64)
  let mut stripes : U := 0
  while line != 0 do
    stripes := stripes ||| line
    line := (line >>> (2 : UInt64)) &&& upTo
  let theirs := opp ||| low ||| aboveTall s mine opp
  let loose := (opp ||| room) ^^^ ((opp ||| room) &&& (mine <<< (1 : UInt64)))
  if crosses s theirs loose then return none
  let odd := next &&& stripes
  let last := (low ||| next) &&& (row <<< (1 : UInt64))
  let mut all : U := 0
  let mut fills := 0
  let mut odds := 0
  for c in [0:s.w] do
    all := all ||| column c
    if last &&& column c != 0 then fills := fills + 2 ^ c
    if odd &&& column c != 0 then odds := odds + 2 ^ c
  let free := (s.board ||| row ||| (row <<< (1 : UInt64)) ||| (row <<< (2 : UInt64))) ^^^ (mine ||| opp)
  let free := free ^^^ (free &&& ((opp &&& s.top) <<< (1 : UInt64)))
  -- `p` gets a line, and the opponent none, if the columns `out` aren't among those where `p` always answers on top
  let good (out : Nat) : Bool := Id.run do
    let mut A : U := 0
    for c in [0:s.w] do if !(fills ||| out).testBit c then A := A ||| column c
    let l := low &&& A
    if !(four s ((mine ||| (l <<< (1 : UInt64))) &&& s.board) || hit (s.h' + 1) ((l ||| (next &&& A)) &&& row)) then return false
    turnsTall s fills loose free (odds &&& (fills ||| out)) theirs
  let steady := 2 ^ s.w - 1 - fills
  let both := odds &&& steady
  let count (x : Nat) : Nat := (List.range s.w).foldl (fun n c => if x.testBit c then n + 1 else n) 0
  let must := count (odds &&& fills)
  for n in [0:must + 1] do
    if (n + must) % 2 == 0 then
      for out in [0:both + 1] do
        if out &&& both == out && count out == n then
          if good out then return some (steady - out)
  return none

/-- What kind of position this is, for the checker: `c + 2` if it's enough to answer on top, with the steady columns `c`, `0` if it's in the
table, and `1` if its mirror image is. -/
@[specialize] def Met.kind (s : Size U) (l : Met U) (mine opp next : U) : Met U × Nat :=
  if let some c := steadyTall s mine opp next then (l, c + 2)
  else if l.has mine next then (l, 0)
  else if l.has (mirror s mine) (mirror s next) then (l, 1)
  else (l.add mine opp next, 0)

/-- The positions of a strategy and the replies, from the text. -/
@[specialize] partial def readTallWins (s : Size U) (bytes : ByteArray) (start : U × U × U) (i : Nat) :
    Except String (Array (Entry U) × Array Nat) := do
  let (mine, opp, next) := start
  go 0 (({} : Met U).add mine opp next) #[] i
where
  go (n : Nat) (l : Met U) (codes : Array Nat) (i : Nat) : Except String (Array (Entry U) × Array Nat) := do
    if h : n < l.entries.size then
      let e := l.entries[n]
      let wins := winning s e.mine &&& s.board
      let mut l := l
      let mut i := i
      let mut replies : Array (Nat × Nat) := #[]
      for c in [0:s.w] do
        let m := e.next &&& (s.wide <<< (c * (s.h + 1)).toUInt64)
        if m &&& s.top != 0 then
          -- `p` answers on top
          let next := e.next ^^^ m
          if wins &&& next == 0 then
            let (l', kind) := l.kind s e.mine (e.opp ||| m) (next ||| (m <<< (2 : UInt64)))
            l := l'
            replies := replies.push (c, kind)
        else if m &&& (s.board ||| (s.top <<< (2 : UInt64))) != 0 then
          let opp := e.opp ||| (m &&& s.board)
          let next := (e.next ^^^ m) ||| (m <<< (1 : UInt64))
          if wins &&& next == 0 then
            let (d, i') ← readDigit bytes i
            i := i'
            if d ≥ s.w then throw s!"there is no column {d}"
            let y := next &&& (s.wide <<< (d * (s.h + 1)).toUInt64)
            let low := y &&& s.board
            if low == 0 && y &&& (s.top <<< (2 : UInt64)) == 0 then throw s!"no disc of this player can go into column {d}"
            let next := (next ^^^ y) ||| if low == 0 then y >>> (1 : UInt64) else y <<< (1 : UInt64)
            let (l', kind) := l.kind s (e.mine ||| low) opp next
            l := l'
            replies := replies.push (c, d + 32 * kind)
      let size : Nat := replies.foldl (fun n (_, r) => max n (bitsOf r)) 8
      let code := replies.foldl (fun x (c, r) => x ||| (r <<< (size * c))) 0
      go (n + 1) l (codes.push (size + code <<< sizeBits)) i
    else return (l.entries, codes)

/-- The positions, the replies, and the column of the first disc. The numbers are for the checker. -/
def readTallWinsAny (w k : Nat) (first : Bool) (text : String) : Except String (Array (Nat × Nat × Nat) × Array Nat × Nat) := do
  let bytes := text.toUTF8
  let (c, i) ← if first then readDigit bytes 0 else pure (0, 0)
  let column := if first then some c else none
  if w * (k + 4) ≤ 64 then
    let s := Size.lowest UInt64 w k
    let (es, r) ← readTallWins s bytes (start s column) i
    return (numbers es, r, c)
  else if w * (k + 4) ≤ 128 then
    let s := Size.lowest Wide w k
    let (es, r) ← readTallWins s bytes (start s column) i
    return (numbers es, r, c)
  else throw "this board is too large"

end Connect4.Search
