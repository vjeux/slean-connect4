import Std.Data.HashMap
import Std.Data.HashSet
import Search.Basic
import Search.Games

/-!
# Strategies as text

A strategy is written down as a string of digits, each of them a column (`a` is 10, `b` is 11 and so on). If `p` has the first move of the
game, that's the first digit. Then come the positions with the opponent to move, in the order in which
they're met, and each has one digit for each move of the opponent that has to be answered, from left to
right: the column of the answer. A move after which `p` wins at once needs no digit, and a position that a
plan settles isn't listed.

If the answer is a capital letter, `A` for column 0, `B` for column 1 and so on, then a plan with groups takes over from there
(see `groups` in `Connect4/Checker.lean`), and the groups come right after it. `C04_/,13!*.` has the columns 0 and 4 in one group and 1 and 3 in the
other one. A group ends with marks:

- `_`, `/` and `\`: it takes care of all lines in this direction that go through it. Without the mark, a line that goes through a later group, too, is
  left to that one.
- `!`: the game in this group has to end with a line of four.
- `*`: during the game in this group, the cells where `p` wins have to be brought up to date.

`G.` has no groups: `p` answers on top in all columns.

`G~` says that `p` answers on top and never has to move out of turn in some of the columns (see `steady` in `Connect4/Checker.lean`).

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

/-- In an entry of the table, this many bits say how many bits a reply takes. -/
def sizeBits : Nat := 16

/-- How many bits a number has. -/
def bitsOf (n : Nat) : Nat := if n == 0 then 0 else n.log2 + 1

/-- Go through the positions in order. For each move of the opponent that has to be answered, `pick`
says in which column. The result is the list of positions. -/
@[specialize] partial def walk {σ : Type} (s : Size U) (win : Bool)
    (pick : σ → Met U → (mine opp next : U) → Except String (Nat × σ))
    (start : U × U × U)
    (init : σ) : Except String (Array (Entry U) × σ) := do
  let (mine, opp, next) := start
  go 0 (({} : Met U).add mine opp next) init
where
  go (i : Nat) (l : Met U) (st : σ) : Except String (Array (Entry U) × σ) := do
    if h : i < l.entries.size then
      let ⟨mine, opp, next⟩ := l.entries[i]
      let (l, st) ← answers mine opp next (winning s mine &&& s.board) 0 l st
      go (i + 1) l st
    else return (l.entries, st)
  /-- The answers to the moves in column `c` and to the right of it. -/
  answers (mine opp next wins : U) (c : Nat) (l : Met U) (st : σ) : Except String (Met U × σ) := do
    if c == s.w then return (l, st)
    let m := landing s next c
    if m == 0 || wins &&& (next + m) != 0 then answers mine opp next wins (c + 1) l st
    else
      let opp' := opp ||| m
      let next' := next + m
      let (d, st) ← pick st l mine opp' next'
      let r := landing s next' d
      if r == 0 then throw s!"column {d} is full"
      let mine' := mine ||| r
      let next' := next' + r
      let known := settled s win mine' opp' next' != .no || l.has mine' next' || l.has (mirror s mine') (mirror s next')
      answers mine opp next wins (c + 1) (if known then l else l.add mine' opp' next') st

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
  let (entries, st) ← walk s win (pickCheapest s win) start st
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

/-- What stands for `~` in the list of plans. -/
def outOfTurn : Nat := 2 ^ 64

/-- The answers in a text. -/
structure Answers where
  /-- The column of each answer, and 32 more if there's a plan with groups or `~`. -/
  columns : ByteArray
  /-- The plans with groups, in the form in which the checker wants them, or `outOfTurn`. -/
  plans : Array Nat
  /-- How many of these plans come before the answers 0, 1024, 2048 and so on. -/
  before : Array Nat

/-- The answers in a text from `i` on, for a board with `w` columns. -/
def answersOf (w : Nat) (text : ByteArray) (i : Nat) : Except String Answers := do
  let mut columns := ByteArray.emptyWithCapacity (text.size - i)
  let mut plans := #[]
  let mut before := #[]
  -- the plan that's being read: how many groups are complete, and the columns and marks of the next one
  let mut open? := false
  let mut plan := 0
  let mut groups := 0
  let mut size := 0
  let mut group := 0
  for j in [i:text.size] do
    let c := text.get! j
    if c > 32 then
      if open? then
        if let some d := digit c then
          if size == 3 then throw s!"a group with too many columns at {j}"
          group := group + d <<< (5 * size)
          size := size + 1
        else if c == '~'.toUInt8 && plan == 0 && size == 0 && group == 0 then
          plans := plans.push outOfTurn
          open? := false
        else if c == '.'.toUInt8 && plan == 0 && size == 0 && group == 0 then
          -- no groups: all columns are answered on top
          plans := plans.push 0
          open? := false
        else if c == ','.toUInt8 || c == '.'.toUInt8 then
          if size < 2 then throw s!"a group with too few columns at {j}"
          -- a pair has a column next to the board as its third one
          if size == 2 then group := group + w <<< 10
          plan := plan + group <<< (20 * groups)
          groups := groups + 1
          size := 0
          group := 0
          if c == '.'.toUInt8 then
            plans := plans.push plan
            plan := 0
            groups := 0
            open? := false
        else
          let some k := #['_', '/', '\\', '!', '*'].findIdx? (·.toUInt8 == c) | throw s!"unexpected character at {j}"
          group := group ||| (1 <<< (15 + k))
      else
        if columns.size % 1024 == 0 then before := before.push plans.size
        if let some d := digit c then columns := columns.push d.toUInt8
        else if 65 ≤ c && c ≤ 90 then
          columns := columns.push (c - 65 + 32)
          open? := true
        else throw s!"unexpected character at {j}"
  if open? then throw "it ends too early"
  return { columns, plans, before }

/-- How many plans with groups come before the answer `i`. -/
def Answers.plansBefore (a : Answers) (i : Nat) : Nat := Id.run do
  let i := min i a.columns.size
  let mut n := a.before.getD (i / 1024) a.plans.size
  for j in [i - i % 1024 : i] do
    if a.columns.get! j ≥ 32 then n := n + 1
  return n

/-- With the steady columns `A`, does `p` reach the goal by answering on top? See `steady` in `Connect4/Checker.lean`. `low` has the cells that the opponent
gets if every disc is answered on top. -/
@[specialize] def steadyWith (s : Size U) (win : Bool) (mine opp next low A : U) : Bool :=
  let room := next &&& s.board
  let free := s.board ^^^ (mine ||| opp)
  let low := low &&& A
  let theirs := opp ||| low ||| (free ^^^ (free &&& A))
  let loose := (opp ||| room) ^^^ ((opp ||| room) &&& (mine <<< (1 : UInt64)))
  let bad (d : UInt64) : Bool :=
    let n := theirs &&& (theirs >>> d)
    let v := loose ||| (loose >>> d)
    n &&& (n >>> (d + d)) &&& (v ||| (v >>> (d + d))) != 0
  !bad (s.h' + 1) && !bad (s.h' + 2) && !bad s.h' && (!win || four s (mine ||| (low <<< (1 : UInt64))))

/-- The steady columns, one bit for each, if there are any that will do. First come all columns that the opponent can't fill, then all but one
with an odd number of empty cells, and then single columns. -/
@[specialize] def steadyColumns (s : Size U) (win : Bool) (mine opp next : U) : Option Nat := Id.run do
  let room := next &&& s.board
  if room &&& (opp <<< (1 : UInt64)) &&& (opp <<< (2 : UInt64)) &&& (opp <<< (3 : UInt64)) != 0 then return none
  let low := lowers (s.low ^^^ (s.low &&& (winning s mine >>> (1 : UInt64)))) room room
  if win && !four s (mine ||| ((low ^^^ (low &&& s.top)) <<< (1 : UInt64))) then return none
  let column (c : Nat) : U := s.column <<< (c * (s.h + 1)).toUInt64
  let mut row := s.top
  let mut stripes : U := 0
  while row != 0 do
    stripes := stripes ||| row
    row := (row >>> (2 : UInt64)) &&& s.board
  let odd := room &&& stripes
  -- all columns that the opponent can't fill
  let mut A : U := 0
  let mut set := 0
  let mut total := 0
  let mut out := 0
  for c in [0:s.w] do
    let o := if odd &&& column c != 0 then 1 else 0
    total := total + o
    if low &&& s.top &&& column c != 0 then out := out + o
    else
      A := A ||| column c
      set := set + 2 ^ c
  if out % 2 == 0 then
    if steadyWith s win mine opp next low A then return some set
  else
    for c in [0:s.w] do
      if odd &&& column c != 0 && low &&& s.top &&& column c == 0 then
        if steadyWith s win mine opp next low (A ^^^ column c) then return some (set - 2 ^ c)
  for c in [0:s.w] do
    let o := if odd &&& column c != 0 then 1 else 0
    if (total - o) % 2 == 0 && (!win || low &&& s.top &&& column c == 0) then
      if steadyWith s win mine opp next low (column c) then return some (2 ^ c)
  return none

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

/-- The replies in one position, as the checker wants them: how many bits each takes, and one after the other. -/
structure Replies where
  size : Nat
  code : Nat
  deriving Inhabited

/-- The answers in one position, from answer `i` and plan `j` on. They don't say yet which positions are in the table as their mirror image. -/
@[specialize] def answersAt (s : Size U) (win : Bool) (a : Answers) (e : Entry U) (i j : Nat) :
    Except String (Replies × Array (Step U) × Nat × Nat) := do
  let wins := winning s e.mine &&& s.board
  let mut i := i
  let mut j := j
  let mut replies : Array (Nat × Nat) := #[]
  let mut steps : Array (Step U) := #[]
  for c in [0:s.w] do
    let m := landing s e.next c
    unless m == 0 || wins &&& (e.next + m) != 0 do
      if i ≥ a.columns.size then throw "it ends too early"
      let x := (a.columns.get! i).toNat
      let d := x % 32
      i := i + 1
      let opp := e.opp ||| m
      let next := e.next + m
      let r := landing s next d
      if r == 0 then throw s!"column {d} is full"
      let mine := e.mine ||| r
      let next := next + r
      if x ≥ 32 then
        let q := a.plans[j]!
        if q == outOfTurn then
          let some q := steadyColumns s win mine opp next | throw s!"answering on top isn't enough after the answer {i - 1}"
          replies := replies.push (c, d + 32 * 6 + 256 * q)
          j := j + 1
          continue
        let r ← scripts s win mine opp next q
        -- the groups, 20 bits that are 0, and the answers
        replies := replies.push (c, d + 32 * 5 + 256 * (q + r.bits <<< (20 * ((bitsOf q + 19) / 20 + 1))))
        j := j + 1
      else match settled s win mine opp next with
      | .block q => replies := replies.push (c, d + 32 * 3 + 256 * q)
      | .plan q => replies := replies.push (c, d + 32 * 2 + 256 * q)
      | .switch q => replies := replies.push (c, d + 32 * 4 + 256 * q)
      | .no =>
        replies := replies.push (c, d)
        steps := steps.push ⟨⟨mine, opp, next⟩, mine + next, mirror s mine + mirror s next, c⟩
  let size : Nat := replies.foldl (fun n (_, r) => max n (bitsOf r)) 8
  if size ≥ 2 ^ sizeBits then throw "a game with too many answers"
  return (⟨size, replies.foldl (fun x (c, r) => x ||| (r <<< (size * c))) 0⟩, steps, i, j)

/-- The positions of a strategy and the replies. `level` has the positions that are known but not looked at yet, and `index` all that are
known. -/
@[specialize] partial def levels (s : Size U) (win : Bool) (a : Answers) (level : Array (Entry U)) (i : Nat)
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
  let mut tasks : Array (Task (Except String (Array (Replies × Array (Step U))))) := Array.mkEmpty shares
  for k in [0:shares], count in counts do
    let start := i
    tasks := tasks.push <| Task.spawn fun _ => do
      let mut i := start
      let mut plan := a.plansBefore start
      let mut out := Array.mkEmpty size
      for j in [k * size : min level.size ((k + 1) * size)] do
        let (code, steps, i', plan') ← answersAt s win a level[j]! i plan
        i := i'
        plan := plan'
        out := out.push (code, steps)
      return out
    i := i + count.get
  let mut index := index
  let mut replies := replies
  let mut next : Array (Entry U) := #[]
  for task in tasks do
    for (⟨size, code⟩, steps) in ← task.get do
      let mut code := code
      for step in steps do
        unless index.contains step.key do
          if index.contains step.mirrored then code := code + 32 <<< (size * step.column)
          else
            index := index.insert step.key
            next := next.push step.entry
      replies := replies.push (size + code <<< sizeBits)
  levels s win a next i index (entries ++ level) replies

/-- The positions of a strategy from a given position on, and the replies, from the text. -/
@[specialize] def readFrom (s : Size U) (win : Bool) (start : U × U × U) (bytes : ByteArray) (i : Nat) :
    Except String (Array (Entry U) × Array Nat) := do
  let (mine, opp, next) := start
  levels s win (← answersOf s.w bytes i) #[⟨mine, opp, next⟩] 0 (Std.HashSet.emptyWithCapacity.insert (mine + next)) #[] #[]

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
    let (es, r) ← read UInt64 w h win first text
    return (numbers es, r)
  else
    let (es, r) ← read Wide w h win first text
    return (numbers es, r)

end Connect4.Search
