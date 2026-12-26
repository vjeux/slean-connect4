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

variable {U : Type} [Word U]

/-- A position with the opponent to move. -/
structure Entry (U : Type) where
  mine : U
  opp : U
  next : U
  deriving Inhabited

/-- Where the game starts: `first` is the column of the first disc if `p` goes first. -/
def start (s : Size U) (first : Option Nat) : U × U × U :=
  match first with
  | none => (0, 0, s.bottom)
  | some c => let m := landing s s.bottom c; (m, 0, s.bottom + m)

/-- The column of a landing cell. -/
def columnOf (s : Size U) (m : U) : Nat := (Word.toNat m).log2 / (s.h + 1)

/-- The positions met so far. -/
structure Met (U : Type) [Word U] where
  entries : Array (Entry U) := #[]
  index : Std.HashSet U := {}

@[specialize] def Met.has (l : Met U) (mine next : U) : Bool := l.index.contains (mine + next)

@[specialize] def Met.add (l : Met U) (mine opp next : U) : Met U :=
  ⟨l.entries.push ⟨mine, opp, next⟩, l.index.insert (mine + next)⟩

/-- How many bits a reply takes. -/
def replyBits (w : Nat) : Nat := 8 + 10 * (w / 2)

/-- Go through the positions in order. For each move of the opponent that has to be answered, `pick`
says in which column. The result is the list of positions and, for each, the replies in the form in which
the checker wants them. -/
@[specialize] partial def walk {σ : Type} (s : Size U) (win : Bool)
    (pick : σ → Met U → (mine opp next : U) → Except String (Nat × σ))
    (start : U × U × U)
    (init : σ) : Except String (Array (Entry U) × Array Nat × σ) := do
  let (mine, opp, next) := start
  go 0 (({} : Met U).add mine opp next) #[] init
where
  go (i : Nat) (l : Met U) (replies : Array Nat) (st : σ) : Except String (Array (Entry U) × Array Nat × σ) := do
    if h : i < l.entries.size then
      let ⟨mine, opp, next⟩ := l.entries[i]
      let (l, code, st) ← answers mine opp next (winning s mine &&& s.board) 0 l 0 st
      go (i + 1) l (replies.push code) st
    else return (l.entries, replies, st)
  /-- The answers to the moves in column `c` and to the right of it. -/
  answers (mine opp next wins : U) (c : Nat) (l : Met U) (code : Nat) (st : σ) :
      Except String (Met U × Nat × σ) := do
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
        | .switch q => (l, d + 32 * 4 + 256 * q)
        | .no =>
          if l.has mine' next' then (l, d)
          else if l.has (mirror s mine') (mirror s next') then (l, d + 32)
          else (l.add mine' opp' next', d)
      answers mine opp next wins (c + 1) l (code + q <<< (replyBits s.w * c)) st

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
partial def cost (s : Size UInt64) (win : Bool) (mine opp next : UInt64) (st : Solved) : Nat × Solved := Id.run do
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
def pickCheapest (s : Size UInt64) (win : Bool) (st : Solved) (l : Met UInt64) (mine opp next : UInt64) :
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
def writeFrom (s : Size UInt64) (win : Bool) (start : UInt64 × UInt64 × UInt64) (tt : FloatArray) :
    Except String (String × Nat) := do
  let (mine, opp, next) := start
  let (_, st) := cost s win mine opp next { tt }
  let (entries, _, st) ← walk s win (pickCheapest s win) start st
  return (st.text, entries.size)

/-- Write down a strategy for a solved game. -/
def write (s : Size UInt64) (win : Bool) (first : Option Nat) (tt : FloatArray) :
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

/-! ## Reading a strategy

Most of the work is to see which positions a plan settles, and all processors share it. The positions that are known but not looked at yet
are dealt out, and what comes back is put together in order. The result is the same as that of `walk`. -/

/-- The digits of a text from `i` on, as numbers and without the white space. -/
def digitsOf (text : ByteArray) (i : Nat) : Except String ByteArray := do
  let mut out := ByteArray.emptyWithCapacity (text.size - i)
  for j in [i:text.size] do
    let c := text.get! j
    if c > 32 then
      let some d := digit c | throw s!"unexpected character at {j}"
      out := out.push d.toUInt8
  return out

/-- A position that an answer leads to and that no plan settles. `key` and `mirrored` are what it and its mirror image are remembered by,
and `column` is where the opponent moved. -/
structure Step (U : Type) where
  entry : Entry U
  key : U
  mirrored : U
  column : Nat
  deriving Inhabited

/-- How many moves of the opponent have to be answered. -/
@[specialize] def needs (s : Size U) (e : Entry U) : Nat := Id.run do
  let wins := winning s e.mine &&& s.board
  let mut n := 0
  for c in [0:s.w] do
    let m := landing s e.next c
    unless m == 0 || wins &&& (e.next + m) != 0 do n := n + 1
  return n

/-- The answers in one position, with the digits from `i` on. The reply is as the checker wants it, except that it doesn't say yet which
positions are in the table as their mirror image. -/
@[specialize] def answersAt (s : Size U) (win : Bool) (digits : ByteArray) (e : Entry U) (i : Nat) :
    Except String (Nat × Array (Step U) × Nat) := do
  let wins := winning s e.mine &&& s.board
  let mut i := i
  let mut code := 0
  let mut steps : Array (Step U) := #[]
  for c in [0:s.w] do
    let m := landing s e.next c
    unless m == 0 || wins &&& (e.next + m) != 0 do
      if i ≥ digits.size then throw "it ends too early"
      let d := (digits.get! i).toNat
      i := i + 1
      let opp := e.opp ||| m
      let next := e.next + m
      let r := landing s next d
      if r == 0 then throw s!"column {d} is full"
      let mine := e.mine ||| r
      let next := next + r
      match settled s win mine opp next with
      | .block q => code := code + (d + 32 * 3 + 256 * q) <<< (replyBits s.w * c)
      | .plan q => code := code + (d + 32 * 2 + 256 * q) <<< (replyBits s.w * c)
      | .switch q => code := code + (d + 32 * 4 + 256 * q) <<< (replyBits s.w * c)
      | .no =>
        code := code + d <<< (replyBits s.w * c)
        steps := steps.push ⟨⟨mine, opp, next⟩, mine + next, mirror s mine + mirror s next, c⟩
  return (code, steps, i)

/-- The positions of a strategy and the replies. `level` has the positions that are known but not looked at yet, and `index` all that are
known. -/
@[specialize] partial def levels (s : Size U) (win : Bool) (digits : ByteArray) (level : Array (Entry U)) (i : Nat)
    (index : Std.HashSet U) (entries : Array (Entry U)) (replies : Array Nat) :
    Except String (Array (Entry U) × Array Nat) := do
  if level.isEmpty then return (entries, replies)
  let size := 512
  let shares := (level.size + size - 1) / size
  -- where in the text each share starts
  let counts := (Array.range shares).map fun k => Task.spawn fun _ => Id.run do
    let mut n := 0
    for j in [k * size : min level.size ((k + 1) * size)] do n := n + needs s level[j]!
    return n
  let mut i := i
  let mut tasks : Array (Task (Except String (Array (Nat × Array (Step U))))) := Array.mkEmpty shares
  for k in [0:shares], count in counts do
    let start := i
    tasks := tasks.push <| Task.spawn fun _ => do
      let mut i := start
      let mut out := Array.mkEmpty size
      for j in [k * size : min level.size ((k + 1) * size)] do
        let (code, steps, i') ← answersAt s win digits level[j]! i
        i := i'
        out := out.push (code, steps)
      return out
    i := i + count.get
  let mut index := index
  let mut replies := replies
  let mut next : Array (Entry U) := #[]
  for task in tasks do
    for (code, steps) in ← task.get do
      let mut code := code
      for step in steps do
        unless index.contains step.key do
          if index.contains step.mirrored then code := code + 32 <<< (replyBits s.w * step.column)
          else
            index := index.insert step.key
            next := next.push step.entry
      replies := replies.push code
  levels s win digits next i index (entries ++ level) replies

/-- The positions of a strategy from a given position on, and the replies, from the text. -/
@[specialize] def readFrom (s : Size U) (win : Bool) (start : U × U × U) (bytes : ByteArray) (i : Nat) :
    Except String (Array (Entry U) × Array Nat) := do
  let (mine, opp, next) := start
  levels s win (← digitsOf bytes i) #[⟨mine, opp, next⟩] 0 (Std.HashSet.emptyWithCapacity.insert (mine + next)) #[] #[]

/-- The positions of a strategy, the replies, and the column of the first disc, from the text. -/
@[specialize] def read (U : Type) [Word U] (w h : Nat) (win first : Bool) (text : String) :
    Except String (Array (Entry U) × Array Nat × Nat) := do
  let bytes := text.toUTF8
  let (c, i) ← if first then readDigit bytes 0 else pure (0, 0)
  let s := Size.of U w h
  let (entries, replies) ← readFrom s win (start s (if first then some c else none)) bytes i
  return (entries, replies, c)

/-- The three numbers of each position, for the checker. -/
@[specialize] def numbers (es : Array (Entry U)) : Array (Nat × Nat × Nat) :=
  es.map fun e => (Word.toNat e.mine, Word.toNat e.opp, Word.toNat e.next)

/-- Read the strategy with one machine word for each set of cells if the board is small enough, or else with two. -/
def readAny (w h : Nat) (win first : Bool) (text : String) :
    Except String (Array (Nat × Nat × Nat) × Array Nat × Nat) := do
  if w * (h + 1) ≤ 64 then
    let (es, rs, c) ← read UInt64 w h win first text
    return (numbers es, rs, c)
  else
    let (es, rs, c) ← read Wide w h win first text
    return (numbers es, rs, c)

end Connect4.Search
