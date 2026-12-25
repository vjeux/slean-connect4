import Std.Data.HashMap
import Std.Data.HashSet
import Search.Basic

/-!
# Strategies as text

A strategy is written down as a string of digits, each of them a column (`a` is 10, `b` is 11 and so on). If `p` has the first move of the
game, that's the first digit. Then come the positions with the opponent to move, in the order in which
they're met, and each has one digit for each move of the opponent that has to be answered, from left to
right: the column of the answer. A move after which `p` wins at once needs no digit, and a position that a
plan settles isn't listed.

Nothing in this file is trusted either. `Entry` is what the checker gets to see.
-/

namespace Connect4.Search

/-- A position with the opponent to move. -/
structure Entry where
  mine : UInt64
  opp : UInt64
  next : UInt64
  deriving Inhabited

/-- Where the game starts: `first` is the column of the first disc if `p` goes first. -/
def start (s : Size) (first : Option Nat) : UInt64 × UInt64 × UInt64 :=
  match first with
  | none => (0, 0, s.bottom)
  | some c => let m := landing s s.bottom c; (m, 0, s.bottom + m)

/-- The column of a landing cell. -/
def columnOf (s : Size) (m : UInt64) : Nat := m.toNat.log2 / (s.h + 1)

/-- The positions met so far. -/
structure Met where
  entries : Array Entry := #[]
  index : Std.HashSet UInt64 := {}

def Met.has (l : Met) (mine next : UInt64) : Bool := l.index.contains (mine + next)

def Met.add (l : Met) (mine opp next : UInt64) : Met :=
  ⟨l.entries.push ⟨mine, opp, next⟩, l.index.insert (mine + next)⟩

/-- How many bits a reply takes. -/
def replyBits (s : Size) : Nat := 8 + 10 * (s.w / 2)

/-- Go through the positions in order. For each move of the opponent that has to be answered, `pick`
says in which column. The result is the list of positions and, for each, the replies in the form in which
the checker wants them. -/
partial def walk {σ : Type} (s : Size) (win : Bool)
    (pick : σ → Met → (mine opp next : UInt64) → Except String (Nat × σ))
    (start : UInt64 × UInt64 × UInt64)
    (init : σ) : Except String (Array Entry × Array Nat × σ) := do
  let (mine, opp, next) := start
  go 0 (({} : Met).add mine opp next) #[] init
where
  go (i : Nat) (l : Met) (replies : Array Nat) (st : σ) : Except String (Array Entry × Array Nat × σ) := do
    if h : i < l.entries.size then
      let ⟨mine, opp, next⟩ := l.entries[i]
      let (l, code, st) ← answers mine opp next (winning s mine &&& s.board) 0 l 0 st
      go (i + 1) l (replies.push code) st
    else return (l.entries, replies, st)
  /-- The answers to the moves in column `c` and to the right of it. -/
  answers (mine opp next wins : UInt64) (c : Nat) (l : Met) (code : Nat) (st : σ) :
      Except String (Met × Nat × σ) := do
    if c == s.w then return (l, code, st)
    let m := landing s next c
    if m == 0 || wins &&& (next + m) != 0 then answers mine opp next wins (c + 1) l code st
    else
      let opp' := opp ||| m
      let next' := next + m
      let (d, st) ← pick st l mine opp' next'
      let r := landing s next' d
      if r == 0 then throw s!"column {d} is full"
      let mine' := mine ||| r
      let next' := next' + r
      let (l, q) := match settled s win mine' opp' next' with
        | .block q => (l, d + 32 * 3 + 256 * q)
        | .plan q => (l, d + 32 * 2 + 256 * q)
        | .no =>
          if l.has mine' next' then (l, d)
          else if l.has (mirror s mine') (mirror s next') then (l, d + 32)
          else (l.add mine' opp' next', d)
      answers mine opp next wins (c + 1) l (code + q <<< (replyBits s * c)) st

/-! ## Writing a strategy -/

def digits : String := "0123456789abcdefghijklmnopqrstu"

/-- What a solved game leaves behind: the table, and what a position costs. -/
structure Solved where
  tt : FloatArray
  cost : Std.HashMap UInt64 Nat := {}
  text : String := ""

/-- The bits of `x`. -/
partial def bits (x : UInt64) (acc : Array UInt64 := #[]) : Array UInt64 :=
  if x == 0 then acc else let m := x &&& (0 - x); bits (x ^^^ m) (acc.push m)

/-- How many positions it takes to win (or not to lose) from here, if none is met twice. -/
partial def cost (s : Size) (win : Bool) (mine opp next : UInt64) (st : Solved) : Nat × Solved := Id.run do
  let k := key s mine next
  if let some n := st.cost[k]? then return (n, st)
  if settled s win mine opp next != .no then return (0, { st with cost := st.cost.insert k 0 })
  let wins := winning s mine &&& s.board
  let mut total := 1
  let mut st := st
  for m in bits (next &&& s.board) do
    if wins &&& (next + m) == 0 then
      let opp := opp ||| m
      let next := next + m
      let mut best : Option Nat := none
      for r in bits (replies s opp next) do
        let v := look st.tt (key s (mine ||| r) (next + r))
        if v == proved || (v == 0 && classify s win (mine ||| r) opp (next + r) == proved) then
          let (n, st') := cost s win (mine ||| r) opp (next + r) st
          st := st'
          best := some (min n (best.getD n))
      if best.isNone then
        -- the table was full, and the answer got lost: search again
        for r in bits (replies s opp next) do
          if best.isNone then
            let tt := st.tt
            st := { st with tt := .empty }
            let (tt, ok) := solve s win (mine ||| r) opp (next + r) tt
            st := { st with tt }
            if ok then
              let (n, st') := cost s win (mine ||| r) opp (next + r) st
              st := st'
              best := some n
      total := total + best.getD 0
  return (total, { st with cost := st.cost.insert k total })

/-- The best answer: one that needs no new position if there is one, or else the cheapest one. -/
def pickCheapest (s : Size) (win : Bool) (st : Solved) (l : Met) (mine opp next : UInt64) :
    Except String (Nat × Solved) := do
  let mut best : Option (Nat × UInt64) := none
  for r in bits (replies s opp next) do
    let mine := mine ||| r
    let next := next + r
    let n :=
      if l.has mine next || l.has (mirror s mine) (mirror s next) then some 0
      else if settled s win mine opp next != .no then some 0
      else st.cost[key s mine next]?
    if let some n := n then
      if best.all (n < ·.1) then best := some (n, r)
  let some (_, r) := best | throw "no answer"
  let c := columnOf s r
  return (c, { st with text := st.text.push (digits.toList[c]!) })

/-- Write down a strategy from a given position on. -/
def writeFrom (s : Size) (win : Bool) (start : UInt64 × UInt64 × UInt64) (tt : FloatArray) :
    Except String (String × Nat) := do
  let (mine, opp, next) := start
  let (_, st) := cost s win mine opp next { tt }
  let (entries, _, st) ← walk s win (pickCheapest s win) start st
  return (st.text, entries.size)

/-- Write down a strategy for a solved game. -/
def write (s : Size) (win : Bool) (first : Option Nat) (tt : FloatArray) :
    Except String (String × Nat) := do
  let (text, n) ← writeFrom s win (start s first) tt
  let opening := match first with
    | some c => digits.toList[c]!.toString
    | none => ""
  return (opening ++ text, n)

/-! ## Reading a strategy -/

def digit (c : UInt8) : Option Nat :=
  if 48 ≤ c && c < 58 then some (c - 48).toNat
  else if 97 ≤ c && c < 118 then some (c - 87).toNat
  else none

/-- The next digit from position `i` on, and the position after it. -/
def readDigit (bytes : ByteArray) (i : Nat) : Except String (Nat × Nat) := do
  let mut i := i
  while i < bytes.size && bytes[i]! ≤ 32 do i := i + 1
  if h : i < bytes.size then
    let some d := digit bytes[i] | throw s!"unexpected character at {i}"
    return (d, i + 1)
  else throw "it ends too early"

/-- The positions of a strategy from a given position on, and the replies, from the text. -/
def readFrom (s : Size) (win : Bool) (start : UInt64 × UInt64 × UInt64) (bytes : ByteArray) (i : Nat) :
    Except String (Array Entry × Array Nat) := do
  let (entries, replies, _) ← walk s win (fun i _ _ _ _ => readDigit bytes i) start i
  return (entries, replies)

/-- The positions of a strategy, the replies, and the column of the first disc, from the text. -/
def read (w h : Nat) (win first : Bool) (text : String) :
    Except String (Array Entry × Array Nat × Nat) := do
  let bytes := text.toUTF8
  let (c, i) ← if first then readDigit bytes 0 else pure (0, 0)
  let s := Size.of w h
  let (entries, replies) ← readFrom s win (start s (if first then some c else none)) bytes i
  return (entries, replies, c)

end Connect4.Search
