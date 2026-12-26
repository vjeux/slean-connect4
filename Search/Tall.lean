import Search.Strategy

/-!
# Strategies for all heights

The search for boards with `k + 2 * j` rows, where `j` can be any number: see `Connect4/Tall.lean` for the
game that is played here. Only the lowest `k` rows are looked at. `next` has one bit for each column: the
free cell in one of these rows, or row `k`, or row `k + 1` if an odd number of cells is left above. `p`
only wants not to lose.

As in `Search/Strategy.lean`, a strategy is a string of digits, one for each move of the opponent that needs
an answer.
-/

namespace Connect4.Search

/-- `Size` for the lowest `k` rows. Columns take `k + 4` bits. -/
def Size.lowest (U : Type) [Word U] (w k : Nat) : Size U :=
  let rows (n : Nat) := (List.range w).foldl (fun x c => x ||| ((2 ^ n - 1) <<< (c * (k + 4)))) 0
  { Size.of U w (k + 3) with
    board := Word.ofNat (rows k)
    top := Word.ofNat (rows k - rows (k - 1))
    column := Word.ofNat (2 ^ k - 1) }

/-- The same for boards that fit into one machine word. -/
abbrev Size.tall (w k : Nat) : Size UInt64 := .lowest UInt64 w k

/-- Are there four bits of `n`, each `d` after the one before, with a bit of `v` among them? -/
@[inline] def through {U : Type} [Word U] (d : UInt64) (n v : U) : Bool :=
  let n := n &&& (n >>> d)
  let n := n &&& (n >>> (d + d))
  let v := v ||| (v >>> d)
  n &&& (v ||| (v >>> (d + d))) != 0

/-- Is there such a line in one of the directions other than vertical? -/
@[inline] def crosses {U : Type} [Word U] (s : Size U) (n v : U) : Bool :=
  through (s.h' + 1) n v || through (s.h' + 2) n v || through s.h' n v

/-- The cells in the three rows from row `k` on that the opponent may get. -/
@[inline] def highs (s : Size UInt64) (mine opp : UInt64) : UInt64 :=
  let t := s.top
  ((t <<< 1) ||| (t <<< 2) ||| (t <<< 3)) ^^^ ((opp &&& t) <<< 1) ^^^ ((mine &&& t) <<< 2)

/-- The discs of the opponent that aren't on a disc of `p`. -/
@[inline] def unsupported (s : Size UInt64) (opp : UInt64) : UInt64 := opp &&& ((opp <<< 1) ||| s.bottom)

/-- The opponent has no line, and won't get one above row `k` with an unsupported disc below. -/
@[inline] def quiet (s : Size UInt64) (mine opp : UInt64) : Bool :=
  !hit 1 opp && !crosses s (opp ||| highs s mine opp) (unsupported s opp)

/-- `p` can't lose any more. -/
@[inline] def safe (s : Size UInt64) (mine opp next : UInt64) : Bool :=
  let room := next &&& s.board
  room &&& (opp <<< 1) &&& (opp <<< 2) &&& (opp <<< 3) == 0 &&
  !crosses s ((s.board ^^^ mine) ||| highs s 0 opp)
    (unsupported s opp ||| (room ^^^ (room &&& (mine <<< 1))))

/-- The bit in row `k + 1` of column `c`: an odd number of cells is left above. -/
@[inline] def oddCell (s : Size UInt64) (next : UInt64) (c : Nat) : UInt64 :=
  next &&& ((s.top <<< 2) &&& (s.wide <<< (c * (s.h + 1)).toUInt64))

/-- `next`, after a disc has landed above row `k` in a column with an odd number of empty cells. -/
@[inline] def useUp (next m : UInt64) : UInt64 := next ^^^ m ^^^ (m >>> 1)

/-- The position after `p` has dropped a disc into column `c`. -/
def dropIn (s : Size UInt64) (mine opp next : UInt64) (c : Nat) : Option Reply :=
  let m := landing s next c
  if m != 0 then some ⟨mine ||| m, opp, next + m, 0, 0⟩
  else
    let m := oddCell s next c
    if m != 0 then some ⟨mine, opp, useUp next m, 0, 0⟩ else none

/-- A move of the opponent that `p` has to answer: the position after it, and if the opponent's disc is in
row `k - 1`, also the position after an answer on top. -/
structure Question where
  column : Nat
  mine : UInt64
  opp : UInt64
  next : UInt64
  onTop : Option Reply
  deriving Inhabited

/-- What `p` has to answer. `none`: the opponent has a move that wins, or that may win later. -/
def questions (s : Size UInt64) (mine opp next : UInt64) : Option (Array Question) := Id.run do
  let wins := winning s mine &&& s.board
  let mut qs := #[]
  for c in [0:s.w] do
    let m := landing s next c
    if m != 0 then
      let opp' := opp ||| m
      let next' := next + m
      if !quiet s mine opp' then return none
      if wins &&& next' == 0 then
        let onTop := if m &&& s.top == 0 then none else some ⟨mine, opp', next' + (m <<< 1), 0, 0⟩
        qs := qs.push ⟨c, mine, opp', next', onTop⟩
    else
      let m := oddCell s next c
      if m != 0 && wins &&& next == 0 then
        qs := qs.push ⟨c, mine, opp, useUp next m, none⟩
  return some qs

/-- The answers worth trying: block if there's a threat, and don't make room for a disc that wins for the
opponent. -/
def Question.answers (s : Size UInt64) (q : Question) : Array Reply := Id.run do
  if let some r := q.onTop then return #[r]
  let threats := winning s q.opp &&& s.board
  let cells := replies s q.opp q.next
  let mut rs := #[]
  for c in [0:s.w] do
    let m := landing s q.next c
    if m != 0 then
      if m &&& cells != 0 then rs := rs.push ⟨q.mine ||| m, q.opp, q.next + m, 0, 0⟩
    else if threats &&& q.next == 0 then
      if let some r := dropIn s q.mine q.opp q.next c then rs := rs.push r
  return rs

/-- What's known about a position without a search. -/
def classifyTall (s : Size UInt64) (r : Reply) : UInt64 :=
  if safe s r.mine r.opp r.next then proved
  else if winning s r.opp &&& s.board &&& r.next != 0 then disproved
  else pack 1 1

/-- The rules, for the search. -/
def movesTall (s : Size UInt64) : Moves := fun r tt => Id.run do
  let some qs := questions s r.mine r.opp r.next | return (tt, none)
  let mut tt := tt
  let mut ms := #[]
  for q in qs do
    let mut rs := #[]
    let mut done := false
    for r in q.answers s do
      if !done then
        let k := key s r.mine r.next
        let mut v := look tt k
        if v == 0 then
          v := classifyTall s r
          if v == proved || v == disproved then tt := store tt k v
        if v == proved then done := true
        else if v != disproved then rs := rs.push { r with key := k, value := v }
    if !done then
      if rs.isEmpty then return (tt, none)
      ms := ms.push rs
  return (tt, some ms)

/-- Can `p` make sure not to lose, whatever the height of the board? -/
def solveTall (s : Size UInt64) (mine opp next : UInt64) (tt : FloatArray) : FloatArray × Bool :=
  let r : Reply := ⟨mine, opp, next, key s mine next, 0⟩
  prove (movesTall s) r (classifyTall s r) tt

/-! ## Strategies as text -/

/-- Go through the positions in order, like `walk`. -/
partial def walkTall {σ : Type} (s : Size UInt64) (pick : σ → Met UInt64 → Question → Except String (Nat × σ))
    (first : Option Nat) (init : σ) : Except String (Array (Entry UInt64) × Array Nat × σ) := do
  let (mine, opp, next) := start s first
  go 0 (({} : Met UInt64).add mine opp next) #[] init
where
  go (i : Nat) (l : Met UInt64) (codes : Array Nat) (st : σ) : Except String (Array (Entry UInt64) × Array Nat × σ) := do
    if h : i < l.entries.size then
      let ⟨mine, opp, next⟩ := l.entries[i]
      let some qs := questions s mine opp next | throw "the opponent wins"
      let mut l := l
      let mut code := 0
      let mut st := st
      for q in qs do
        let mut x := 0
        if let some r := q.onTop then
          let (l', kind) := meet l r
          l := l'
          x := 256 * kind
        if safe s q.mine q.opp q.next then x := x + 32 * 3
        else
          let (d, st') ← pick st l q
          st := st'
          let some r := dropIn s q.mine q.opp q.next d | throw s!"column {d} is full"
          let (l', kind) := meet l r
          l := l'
          x := x + d + 32 * kind
        code := code + x <<< (18 * q.column)
      go (i + 1) l (codes.push code) st
    else return (l.entries, codes, st)
  /-- Is the position safe (`2`), or in the list already, or its mirror image (`1`)? If not, add it. -/
  meet (l : Met UInt64) (r : Reply) : Met UInt64 × Nat :=
    if safe s r.mine r.opp r.next then (l, 2)
    else if l.has r.mine r.next then (l, 0)
    else if l.has (mirror s r.mine) (mirror s r.next) then (l, 1)
    else (l.add r.mine r.opp r.next, 0)

/-- How many positions it takes not to lose from here, if none is met twice. -/
partial def costTall (s : Size UInt64) (r : Reply) (st : Solved) : Nat × Solved := Id.run do
  let k := key s r.mine r.next
  if let some n := st.cost[k]? then return (n, st)
  if safe s r.mine r.opp r.next then return (0, { st with cost := st.cost.insert k 0 })
  let mut total := 1
  let mut st := st
  for q in (questions s r.mine r.opp r.next).getD #[] do
    let mut best : Option Nat := none
    for r in q.answers s do
      let v := look st.tt (key s r.mine r.next)
      if v == proved || (v == 0 && classifyTall s r == proved) then
        let (n, st') := costTall s r st
        st := st'
        best := some (min n (best.getD n))
    if best.isNone then
      -- the table was full, and the answer got lost: search again
      for r in q.answers s do
        if best.isNone then
          let tt := st.tt
          st := { st with tt := .empty }
          let (tt, ok) := solveTall s r.mine r.opp r.next tt
          st := { st with tt }
          if ok then
            let (n, st') := costTall s r st
            st := st'
            best := some n
    total := total + best.getD 0
  return (total, { st with cost := st.cost.insert k total })

/-- The best answer: one that needs no new position if there is one, or else the cheapest one. -/
def pickTall (s : Size UInt64) (st : Solved) (l : Met UInt64) (q : Question) : Except String (Nat × Solved) := do
  let mut best : Option (Nat × Nat) := none
  for c in [0:s.w] do
    if let some r := dropIn s q.mine q.opp q.next c then
      if { q with onTop := none }.answers s |>.any fun a => a.mine == r.mine && a.next == r.next then
        let n :=
          if safe s r.mine r.opp r.next then some 0
          else if l.has r.mine r.next || l.has (mirror s r.mine) (mirror s r.next) then some 0
          else st.cost[key s r.mine r.next]?
        if let some n := n then
          if best.all (n < ·.1) then best := some (n, c)
  let some (_, c) := best | throw "no answer"
  return (c, { st with text := st.text.push (digits.toList[c]!) })

/-- Write down a strategy for a solved game. -/
def writeTall (s : Size UInt64) (first : Option Nat) (tt : FloatArray) : Except String (String × Nat) := do
  let (mine, opp, next) := start s first
  let (_, st) := costTall s ⟨mine, opp, next, 0, 0⟩ { tt }
  let (entries, _, st) ← walkTall s (pickTall s) first st
  let opening := match first with
    | some c => digits.toList[c]!.toString
    | none => ""
  return (opening ++ st.text, entries.size)

/-- The positions of a strategy, the replies, and the column of the first disc, from the text. -/
def readTall (w k : Nat) (first : Bool) (text : String) :
    Except String (Array (Entry UInt64) × Array Nat × Nat) := do
  let bytes := text.toUTF8
  let (c, i) ← if first then readDigit bytes 0 else pure (0, 0)
  let (entries, replies, _) ←
    walkTall (.tall w k) (fun i _ _ => readDigit bytes i) (if first then some c else none) i
  return (entries, replies, c)

end Connect4.Search
