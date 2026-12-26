/-!
# Finding a strategy

Nothing in this file is trusted: it only has to come up with a table that the checker accepts.

The search is a proof-number search (`df-pn`): it always works on the part of the game where the fewest
positions are still in the way of a proof. Positions are the same three numbers as in the checker, as
machine words. A position counts as solved as soon as a plan settles it, which keeps the search small.
-/

namespace Connect4.Search

/-! ## Sets of cells

A set of cells is a machine word with one bit for each cell, or two of them if the board has more than 64 bits. -/

class Word (U : Type) extends BEq U, Hashable U, Inhabited U, AndOp U, OrOp U, XorOp U, Add U, Sub U,
    HShiftLeft U UInt64 U, HShiftRight U UInt64 U where
  zero : U
  one : U
  ofNat : Nat → U
  toNat : U → Nat
  less : U → U → Bool

@[always_inline, inline] instance (priority := low) {U : Type} [Word U] : OfNat U 0 := ⟨Word.zero⟩
@[always_inline, inline] instance (priority := low) {U : Type} [Word U] : OfNat U 1 := ⟨Word.one⟩

@[always_inline, inline] instance : Word UInt64 where
  zero := 0
  one := 1
  ofNat := Nat.toUInt64
  toNat := UInt64.toNat
  less a b := a < b

/-- Two machine words. -/
structure Wide where
  lo : UInt64
  hi : UInt64
  deriving BEq, Hashable, Inhabited

@[always_inline, inline] instance : Word Wide where
  and a b := ⟨a.lo &&& b.lo, a.hi &&& b.hi⟩
  or a b := ⟨a.lo ||| b.lo, a.hi ||| b.hi⟩
  xor a b := ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩
  add a b := let lo := a.lo + b.lo; ⟨lo, a.hi + b.hi + if lo < a.lo then 1 else 0⟩
  sub a b := ⟨a.lo - b.lo, a.hi - b.hi - if a.lo < b.lo then 1 else 0⟩
  hShiftLeft a n :=
    if n == 0 then a
    else if n < 64 then ⟨a.lo <<< n, (a.hi <<< n) ||| (a.lo >>> (64 - n))⟩
    else if n < 128 then ⟨0, a.lo <<< (n - 64)⟩ else ⟨0, 0⟩
  hShiftRight a n :=
    if n == 0 then a
    else if n < 64 then ⟨(a.lo >>> n) ||| (a.hi <<< (64 - n)), a.hi >>> n⟩
    else if n < 128 then ⟨a.hi >>> (n - 64), 0⟩ else ⟨0, 0⟩
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  ofNat n := ⟨n.toUInt64, (n >>> 64).toUInt64⟩
  toNat a := a.lo.toNat + a.hi.toNat <<< 64
  less a b := a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)

/-- The size of the board, and the sets of cells that depend on it. -/
structure Size (U : Type) where
  w : Nat
  h : Nat
  /-- `h` as a machine word -/
  h' : UInt64
  /-- all cells -/
  board : U
  /-- the bottom row -/
  bottom : U
  /-- the top row -/
  top : U
  /-- the rows below the two highest ones -/
  low : U
  /-- the cells of the first column -/
  column : U
  /-- the first column with its spare bit -/
  wide : U

def Size.of (U : Type) [Word U] (w h : Nat) : Size U :=
  let rows (k : Nat) := (List.range w).foldl (fun x c => x ||| ((2 ^ k - 1) <<< (c * (h + 1)))) 0
  { w, h, h' := h.toUInt64
    board := Word.ofNat (rows h)
    bottom := Word.ofNat (rows 1)
    top := Word.ofNat (rows h - rows (h - 1))
    low := Word.ofNat (rows (h - 2))
    column := Word.ofNat (2 ^ h - 1)
    wide := Word.ofNat (2 ^ (h + 1) - 1) }

section

variable {U : Type} [Word U]

@[inline] def hit (d : UInt64) (x : U) : Bool :=
  let y := x &&& (x >>> d)
  y &&& (y >>> (d + d)) != 0

@[inline] def four (s : Size U) (x : U) : Bool :=
  hit 1 x || hit (s.h' + 1) x || hit (s.h' + 2) x || hit s.h' x

@[inline] def completes (d : UInt64) (x : U) : U :=
  let r := x >>> d
  let l := x <<< d
  let d2 := d + d
  let d3 := d2 + d
  (r &&& (x >>> d2) &&& ((x >>> d3) ||| l)) ||| (l &&& (x <<< d2) &&& ((x <<< d3) ||| r))

@[inline] def winning (s : Size U) (x : U) : U :=
  ((x <<< (1 : UInt64)) &&& (x <<< (2 : UInt64)) &&& (x <<< (3 : UInt64))) ||| completes (s.h' + 1) x ||| completes (s.h' + 2) x |||
    completes s.h' x

/-! ## Plans

See `Connect4/Checker.lean` for what a plan is. If a column would leave the last cell to the opponent, it has to be
in a pair. One or two other columns can be in a pair, too, if they stop below a cell that wins for `p`. -/

/-- How `p` settles a position: not at all, by blocking every line that's left, with a plan, or with a plan where two
columns switch. The number has the pairs, in the form in which the checker wants them. -/
inductive Settled where
  | no
  | block (pairs : Nat)
  | plan (pairs : Nat)
  | switch (pairs : Nat)
  deriving Repr, BEq

@[specialize] partial def lowers (go : U) (x low : U) : U :=
  let x := (x &&& go) <<< (2 : UInt64)
  if x == 0 then low else lowers go x (low ||| x)

/-- The landing cell of a column, as long as it isn't full. -/
@[inline] def landing (s : Size U) (next : U) (c : Nat) : U :=
  next &&& (s.column <<< (c * (s.h + 1)).toUInt64)

/-- Columns for the pairs: the landing cell, and the number of the column. -/
abbrev Cells (U : Type) := Array (U × Nat)

/-- All lines of four in `x`, each as a set of cells. `none` if there are more than 48. -/
@[specialize] def linesOf (s : Size U) (x : U) : Option (Array U) := Id.run do
  let mut ls := #[]
  for d in [1, s.h' + 1, s.h' + 2, s.h'] do
    let y := x &&& (x >>> d)
    let mut a := y &&& (y >>> (d + d))
    while a != 0 do
      let b := a &&& (0 - a)
      a := a ^^^ b
      if ls.size ≥ 48 then return none
      let two := b ||| (b <<< d)
      ls := ls.push (two ||| (two <<< (d + d)))
  return some ls

/-- A line of the opponent does no harm if `p` has one before the opponent can complete it: by then the cells below
it are taken, and `p` has answered on top of those in `low`. -/
@[specialize] def late (s : Size U) (mine low line : U) : Bool := Id.run do
  let mut l := line
  let mut below := 0
  while l != 0 do
    let b := l &&& (0 - l)
    l := l ^^^ b
    let i := (Word.toNat b).log2
    below := below ||| (b - ((1 : U) <<< (i - i % (s.h + 1)).toUInt64))
  return four s (mine ||| ((low &&& below) <<< (1 : UInt64)))

/-- Are all lines in `x` late? -/
@[specialize] def harmless (s : Size U) (mine low x : U) : Bool :=
  !four s x || (!hit 1 x && match linesOf s x with
    | some ls => ls.all (late s mine low)
    | none => false)

/-- Choose pairs such that each line contains one. `pairs` has those that are chosen already, as places in
`cells`, and `used` their columns. The number is how often this may still look. -/
@[specialize] partial def cover (cells : Cells U) (ls : Array U) (used : UInt64) (pairs : Array (Nat × Nat)) (left : Nat) :
    Nat × Option (Array (Nat × Nat)) := Id.run do
  if left == 0 then return (0, none)
  let mut left := left - 1
  for l in ls do
    if !pairs.any fun (a, b) => ((cells[a]!.1 ||| cells[b]!.1) &&& (l ^^^ (0 - 1))) == 0 then
      for a in [0:cells.size] do
        if (used >>> a.toUInt64) &&& 1 == 0 && cells[a]!.1 &&& l != 0 then
          for b in [a + 1:cells.size] do
            if (used >>> b.toUInt64) &&& 1 == 0 && cells[b]!.1 &&& l != 0 then
              let used := used ||| (1 <<< a.toUInt64) ||| (1 <<< b.toUInt64)
              let (left', r) := cover cells ls used (pairs.push (a, b)) left
              left := left'
              if r.isSome then return (left, r)
      return (left, none)
  return (left, some pairs)

/-- The pairs as a number. -/
@[specialize] def writePairs (cells : Cells U) (pairs : Array (Nat × Nat)) : Nat :=
  pairs.foldr (init := 0) fun (a, b) q => 1024 * q + 32 * cells[b]!.2 + cells[a]!.2

/-- Pair up the columns that are left. -/
@[specialize] def pairRest (cells : Cells U) (pairs : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let mut pairs := pairs
  let mut rest : Option Nat := none
  for i in [0:cells.size] do
    if !pairs.any fun (a, b) => a == i || b == i then
      match rest with
      | none => rest := some i
      | some j =>
        pairs := pairs.push (j, i)
        rest := none
  return pairs

/-- Can `p` block every line that the opponent still could get, with pairs of landing cells? -/
@[specialize] def blockAll (s : Size U) (mine next : U) : Option Nat := Id.run do
  let theirs := s.board ^^^ mine
  if hit 1 theirs then return none
  let some ls := linesOf s theirs | return none
  let mut cells : Cells U := #[]
  for c in [0:s.w] do
    let a := landing s next c
    if a != 0 then cells := cells.push (a, c)
  return (cover cells ls 0 #[] 400).2.map (writePairs cells)

/-- Is there a plan where exactly these columns are in pairs? `low` is what the opponent gets for sure. -/
@[specialize] def pairUp (s : Size U) (win : Bool) (mine opp low : U) (cells : Cells U) : Option Nat := Id.run do
  let sure := opp ||| low
  if !harmless s mine low sure then return none
  let mut all := sure
  for (a, _) in cells do
    if !harmless s mine low (sure ||| a) then return none
    all := all ||| a
  if hit 1 all then return none
  let some ls := linesOf s all | return none
  let ls := ls.filter fun l => !late s mine low l
  let ours := mine ||| (low <<< (1 : UInt64))
  if !win || four s ours then
    return (cover cells ls 0 #[] 400).2.map fun pairs => writePairs cells (pairRest cells pairs)
  let good := cells.map fun (a, _) => four s (ours ||| a)
  let mut left := 400
  for i in [0:cells.size] do
    if good[i]! then
      for j in [i + 1:cells.size] do
        if good[j]! then
          let (left', r) := cover cells ls ((1 <<< i.toUInt64) ||| (1 <<< j.toUInt64)) #[(i, j)] left
          left := left'
          if let some pairs := r then return some (writePairs cells (pairRest cells pairs))
  return none

/-- The columns that can be in a pair, and what `low` changes by if they are. -/
structure Split (U : Type) where
  must : Cells U := #[]
  may : Array (U × Nat × U) := #[]
  low : U

/-- Look at all columns. `none` if one of them can't be in a plan. -/
@[specialize] def split (s : Size U) (go next low : U) : Option (Split U) := Id.run do
  let mut r : Split U := { low }
  for c in [0:s.w] do
    let a := landing s next c
    if a != 0 then
      let col := s.column <<< (c * (s.h + 1)).toUInt64
      let one := low &&& col
      let up := (next + a) &&& col
      let two := lowers go up up
      let odd := one &&& s.top != 0
      if two &&& s.top != 0 then
        if odd then return none
      else if odd then r := { r with must := r.must.push (a, c), low := r.low ^^^ one ^^^ two }
      else r := { r with may := r.may.push (a, c, one ^^^ two) }
  return some r

/-- Is there a plan without a switch for `p`, with the opponent to move? -/
@[specialize] def settledPlain (s : Size U) (win : Bool) (mine opp next : U) : Settled := Id.run do
  if !win then
    if let some q := blockAll s mine next then return .block q
  let go := s.low &&& ((winning s mine >>> (1 : UInt64)) ^^^ (0 - 1))
  let start := next &&& s.board
  let low := lowers go start start
  if low &&& s.top == 0 && (!win || four s (mine ||| (low <<< (1 : UInt64)))) && harmless s mine low (opp ||| low) then
    return .plan 0
  let some r := split s go next low | return .no
  if r.must.size % 2 == 0 then
    if r.must.size != 0 then
      if let some q := pairUp s win mine opp r.low r.must then return .plan q
    if r.must.size ≤ 2 then
      for i in [0:r.may.size] do
        for j in [i + 1:r.may.size] do
          let (a, c, x) := r.may[i]!
          let (b, d, y) := r.may[j]!
          if let some q := pairUp s win mine opp (r.low ^^^ x ^^^ y) ((r.must.push (a, c)).push (b, d)) then
            return .plan q
  else
    for (a, c, x) in r.may do
      if let some q := pairUp s win mine opp (r.low ^^^ x) (r.must.push (a, c)) then return .plan q
  return .no

/-- Two columns that switch: the cells that the opponent gets before the switch in `e₁` and `e₂`, and the other ones
in `o₁` and `o₂`. A line of the opponent does no harm if `p` has one before it's complete. -/
@[specialize] def lateSwitch (s : Size U) (mine low e₁ o₁ e₂ o₂ line : U) : Bool := Id.run do
  let mut l := line
  let mut below := 0
  while l != 0 do
    let b := l &&& (0 - l)
    l := l ^^^ b
    let i := (Word.toNat b).log2
    below := below ||| (b - ((1 : U) <<< (i - i % (s.h + 1)).toUInt64))
  let mut lo := low
  let mut got := mine
  if line &&& o₁ == 0 then lo := lo ||| e₁ else got := got ||| o₂
  if line &&& o₂ == 0 then lo := lo ||| e₂ else got := got ||| o₁
  return four s (got ||| ((lo &&& below) <<< (1 : UInt64)))

/-- Is there a plan where these two columns switch, and exactly the columns in `cells` are in pairs? -/
@[specialize] def switchUp (s : Size U) (win : Bool) (mine opp low e₁ o₁ e₂ o₂ : U) (cells : Cells U) : Option Nat := Id.run do
  let mut all := opp ||| low ||| e₁ ||| e₂
  for (a, _) in cells do all := all ||| a
  if hit 1 all then return none
  all := all ||| o₁ ||| o₂
  -- the lines that need a pair
  let mut ls := #[]
  for d in [s.h' + 1, s.h' + 2, s.h'] do
    let y := all &&& (all >>> d)
    let mut a := y &&& (y >>> (d + d))
    while a != 0 do
      let b := a &&& (0 - a)
      a := a ^^^ b
      let two := b ||| (b <<< d)
      let l := two ||| (two <<< (d + d))
      if l &&& o₁ != 0 && l &&& o₂ != 0 then continue
      if lateSwitch s mine low e₁ o₁ e₂ o₂ l then continue
      if ls.size ≥ 48 || (cells.filter fun (a, _) => a &&& l != 0).size < 2 then return none
      ls := ls.push l
  let some pairs := (cover cells ls 0 #[] 400).2 | return none
  if win then
    let ours := mine ||| (low <<< (1 : UInt64))
    if !four s ours then
      for (e, o, other) in [(e₂, o₂, o₁), (e₁, o₁, o₂)] do
        let mut x := e
        while x != 0 do
          let b := x &&& (0 - x)
          x := x ^^^ b
          if !four s (ours ||| other ||| (o &&& (b - 1)) ||| (e &&& ((b - 1) ^^^ (0 - 1)))) then return none
  return some (writePairs cells (pairRest cells pairs))

/-- Is there a plan where two columns switch? -/
@[specialize] def settledSwitch (s : Size U) (win : Bool) (mine opp next : U) : Settled := Id.run do
  let go := s.low &&& ((winning s mine >>> (1 : UInt64)) ^^^ (0 - 1))
  let start := next &&& s.board
  let low := lowers go start start
  if low &&& s.top == 0 then return .no
  -- the columns with an odd number of empty cells, and those that could be in a pair as well
  let mut must : Array (U × Nat × U × U) := #[]
  let mut may : Array (U × Nat × U × U) := #[]
  let mut l : U := 0
  for c in [0:s.w] do
    let a := landing s next c
    if a != 0 then
      let col := s.column <<< (c * (s.h + 1)).toUInt64
      let one := low &&& col
      let up := (next + a) &&& col
      let two := lowers go up up
      if one &&& s.top != 0 then must := must.push (a, c, one, two)
      else
        l := l ||| one
        if two &&& s.top == 0 then may := may.push (a, c, one, two)
  if must.size < 2 || must.size > 5 then return .no
  for i in [0:must.size] do
    for j in [i + 1:must.size] do
      let mut cells : Cells U := #[]
      let mut lf := l
      for k in [0:must.size] do
        if k != i && k != j then
          let (a, c, _, two) := must[k]!
          cells := cells.push (a, c)
          lf := lf ||| two
      let (_, ci, ei, _) := must[i]!
      let (_, cj, ej, _) := must[j]!
      let first := 32 * cj + ci
      let up (e : U) := (e <<< (1 : UInt64)) &&& s.board
      if cells.size % 2 == 0 then
        if let some q := switchUp s win mine opp lf ei (up ei) ej (up ej) cells then return .switch (1024 * q + first)
      else
        for (a, c, one, two) in may do
          let low := (lf &&& (one ^^^ (0 - 1))) ||| two
          if let some q := switchUp s win mine opp low ei (up ei) ej (up ej) (cells.push (a, c)) then
            return .switch (1024 * q + first)
  return .no

/-- Is there a plan for `p`, with the opponent to move? -/
@[specialize] def settled (s : Size U) (win : Bool) (mine opp next : U) : Settled :=
  match settledPlain s win mine opp next with
  | .no => settledSwitch s win mine opp next
  | r => r

/-! ## Mirror images -/

@[specialize] partial def mirrorOnto (s : Size U) (c : Nat) (x y : U) : U :=
  if c == 0 then y
  else mirrorOnto s (c - 1) (x >>> (s.h' + 1)) ((y <<< (s.h' + 1)) ||| (x &&& s.wide))

/-- The mirror image of a set of cells. -/
@[inline] def mirror (s : Size U) (x : U) : U := mirrorOnto s s.w x 0

/-- The same number for a position and its mirror image, and for no other. -/
@[inline] def key (s : Size U) (mine next : U) : U :=
  let k := mine + next
  let m := mirror s k
  if Word.less k m then k else m

end

/-! ## The table of positions

Two words for each position: the key, and the two proof numbers of 26 bits. They're kept in a
`FloatArray` because its elements aren't boxed. No word has ones in all of the bits 52 to 62, so none is
taken for a `NaN`. The last element is where the search leaves its answer. -/

def slots : Nat := 8

/-- "Never": the proof number of a position that can't be proved. -/
def never : UInt64 := 0x3ffffff

@[inline] def pack (pn dn : UInt64) : UInt64 := (pn <<< 26) ||| dn
@[inline] def proof (x : UInt64) : UInt64 := (x >>> 26) &&& never
@[inline] def disproof (x : UInt64) : UInt64 := x &&& never

/-- The numbers of a position that is proved, and of one that can't be. -/
def proved : UInt64 := never
def disproved : UInt64 := never <<< 26

@[inline] def mix (k : UInt64) : UInt64 :=
  let k := k * 0x9E3779B97F4A7C15
  let k := k ^^^ (k >>> 32)
  let k := k * 0xD6E8FEB86659FD93
  k ^^^ (k >>> 32)

@[inline] def first (tt : FloatArray) (k : UInt64) : Nat :=
  2 * ((mix k).toNat % (tt.size / 2 - slots))

partial def lookFrom (tt : FloatArray) (k : UInt64) (i n : Nat) : UInt64 :=
  if n == 0 then 0
  else
    let k' := (tt.get! i).toBits
    if k' == k then (tt.get! (i + 1)).toBits
    else if k' == 0 then 0
    else lookFrom tt k (i + 2) (n - 1)

/-- The two numbers of a position, or `0` if it isn't in the table. -/
@[inline] def look (tt : FloatArray) (k : UInt64) : UInt64 := lookFrom tt k (first tt k) slots

/-- Where to put a position: where it is, or in a free slot, or in place of the one that cost least. -/
partial def slotFrom (tt : FloatArray) (k : UInt64) (i n best : Nat) (cost : UInt64) : Nat :=
  if n == 0 then best
  else
    let k' := (tt.get! i).toBits
    if k' == k || k' == 0 then i
    else
      let v := (tt.get! (i + 1)).toBits
      let c := if v == proved || v == disproved then never * 2 else proof v + disproof v / 4
      if c < cost then slotFrom tt k (i + 2) (n - 1) i c
      else slotFrom tt k (i + 2) (n - 1) best cost

@[inline] def store (tt : FloatArray) (k v : UInt64) : FloatArray :=
  let i := first tt k
  let i := slotFrom tt k i slots (i + 2 * ((mix k >>> 40).toNat % slots)) (never * 4)
  (tt.set! i (Float.ofBits k)).set! (i + 1) (Float.ofBits v)

@[inline] def answer (tt : FloatArray) : UInt64 := (tt.get! (tt.size - 1)).toBits
@[inline] def leave (tt : FloatArray) (v : UInt64) : FloatArray := tt.set! (tt.size - 1) (Float.ofBits v)

/-! ## The search -/

/-- What's known about a position with the opponent to move, without a search. -/
def classify (s : Size UInt64) (win : Bool) (mine opp next : UInt64) : UInt64 :=
  let room := next &&& s.board
  if room == 0 then (if win then disproved else proved)
  else if winning s opp &&& room != 0 then disproved
  else if settled s win mine opp next != .no then proved
  else pack 1 1

/-- A reply: the position after it, its key and its two numbers. -/
structure Reply where
  mine : UInt64
  opp : UInt64
  next : UInt64
  key : UInt64
  value : UInt64
  deriving Inhabited

/-- The replies worth trying after a move of the opponent: block if the opponent threatens to win, and
don't make room for a disc that wins for the opponent. `none` if there are none, or two threats. -/
@[inline] def replies (s : Size UInt64) (opp next : UInt64) : UInt64 :=
  let room := next &&& s.board
  let threats := winning s opp &&& s.board
  let must := threats &&& room
  let try' := if must == 0 then room else if must &&& (must - 1) != 0 then 0 else must
  try' &&& ((threats >>> 1) ^^^ (0 - 1))

/-- Look at all replies to one move. `inl true`: one of them is proved. -/
partial def tryReplies (s : Size UInt64) (win : Bool) (mine opp next room : UInt64) (tt : FloatArray)
    (acc : Array Reply) : FloatArray × Array Reply × Bool :=
  if room == 0 then (tt, acc, false)
  else
    let m := room &&& (0 - room)
    let room := room ^^^ m
    let mine' := mine ||| m
    let next' := next + m
    let k := key s mine' next'
    let v := look tt k
    if v == 0 then
      let v := classify s win mine' opp next'
      if v == proved then (store tt k v, acc, true)
      else if v == disproved then tryReplies s win mine opp next room (store tt k v) acc
      else tryReplies s win mine opp next room tt (acc.push ⟨mine', opp, next', k, v⟩)
    else if v == proved then (tt, acc, true)
    else if v == disproved then tryReplies s win mine opp next room tt acc
    else tryReplies s win mine opp next room tt (acc.push ⟨mine', opp, next', k, v⟩)

/-- Look at all moves of the opponent. `none`: one of them has no good reply. The others that are left
are those that still need a proof. -/
partial def tryMoves (s : Size UInt64) (win : Bool) (mine opp next room wins : UInt64) (tt : FloatArray)
    (acc : Array (Array Reply)) : FloatArray × Option (Array (Array Reply)) :=
  if room == 0 then (tt, some acc)
  else
    let m := room &&& (0 - room)
    let room := room ^^^ m
    let opp' := opp ||| m
    let next' := next + m
    if wins &&& next' != 0 then tryMoves s win mine opp next room wins tt acc
    else if next' &&& s.board == 0 then
      if win then (tt, none) else tryMoves s win mine opp next room wins tt acc
    else
      let r := replies s opp' next'
      if r == 0 then (tt, none)
      else if winning s opp' &&& s.board &&& next' == 0 && settled s (!win) opp' mine next' != .no then
        (tt, none)
      else
        let (tt, rs, done) := tryReplies s win mine opp' next' r tt #[]
        if done then tryMoves s win mine opp next room wins tt acc
        else if rs.isEmpty then (tt, none)
        else tryMoves s win mine opp next room wins tt (acc.push rs)

/-- The smallest proof number of the replies, and the sum of the disproof numbers. -/
partial def sumUp (rs : Array Reply) (i : Nat) (pn dn : UInt64) : UInt64 :=
  if h : i < rs.size then
    let v := rs[i].value
    sumUp rs (i + 1) (min pn (proof v)) (min never (dn + disproof v))
  else pack pn dn

/-- Over all moves: the sum of the proof numbers, the smallest disproof number and the move that has
it, and the second smallest. -/
partial def choose (ms : Array (Array Reply)) (i : Nat) (pn d₁ d₂ : UInt64) (best : Nat) :
    UInt64 × UInt64 × UInt64 × Nat :=
  if h : i < ms.size then
    let v := sumUp ms[i] 0 never 0
    let pn := min (never - 1) (pn + proof v)
    let d := disproof v
    if d < d₁ then choose ms (i + 1) pn d d₁ i
    else choose ms (i + 1) pn d₁ (min d d₂) best
  else (pn, d₁, d₂, best)

/-- The reply with the smallest proof number, and the second smallest. -/
partial def cheapest (rs : Array Reply) (i : Nat) (p₁ p₂ : UInt64) (best : Nat) : UInt64 × UInt64 × Nat :=
  if h : i < rs.size then
    let p := proof rs[i].value
    if p < p₁ then cheapest rs (i + 1) p p₁ i else cheapest rs (i + 1) p₁ (min p p₂) best
  else (p₁, p₂, best)

/-- The rules of a game, as far as the search needs them. For a position with the opponent to move, these
are all moves that still need a proof, each with the replies worth trying, or `none` if a move has no good
reply. Of the `Reply` only the position counts. -/
abbrev Moves := Reply → FloatArray → FloatArray × Option (Array (Array Reply))

mutual

/-- Search below a position with the opponent to move, until its proof number reaches `tp` or its
disproof number reaches `td`. Leaves the two numbers in the last element of the table. -/
partial def search (moves : Moves) (r : Reply) (tp td : UInt64) (tt : FloatArray) : FloatArray :=
  match moves r tt with
  | (tt, none) => leave (store tt r.key disproved) disproved
  | (tt, some ms) => loop moves r.key tp td ms tt

partial def loop (moves : Moves) (k tp td : UInt64) (ms : Array (Array Reply)) (tt : FloatArray) :
    FloatArray :=
  if ms.isEmpty then leave (store tt k proved) proved
  else
    let (pn, dn, dn₂, i) := choose ms 0 0 never never 0
    if pn >= tp || dn >= td then
      let v := pack pn (min dn (never - 1))
      leave (store tt k v) v
    else
      let rs := ms[i]!
      let (p₁, p₂, j) := cheapest rs 0 never never 0
      let r := rs[j]!
      let td' := min td (dn₂ + 1 + dn₂ / 4)
      let td' := min never (td' - (dn - disproof r.value))
      let tp' := min (tp - (pn - p₁)) (p₂ + 1 + p₂ / 4)
      let tt := search moves r tp' td' tt
      let v := answer tt
      if v == proved then loop moves k tp td (ms.eraseIdx! i) tt
      else if v == disproved then
        if rs.size == 1 then leave (store tt k disproved) disproved
        else
          let ms := ms.modify i fun rs => (rs.swapIfInBounds j (rs.size - 1)).pop
          loop moves k tp td ms tt
      else
        let ms := ms.modify i fun rs => rs.modify j fun r => { r with value := v }
        loop moves k tp td ms tt

end

/-- An empty table for `n` positions. -/
def emptyTable (n : Nat) : FloatArray :=
  let rec go : Nat → FloatArray → FloatArray
    | 0, tt => tt
    | n + 1, tt => go n (tt.push 0)
  go (2 * (n + slots) + 1) (.emptyWithCapacity (2 * (n + slots) + 1))

/-- Is there a proof for this position? `v` is what's known about it without a search. -/
def prove (moves : Moves) (r : Reply) (v : UInt64) (tt : FloatArray) : FloatArray × Bool :=
  let v₀ := look tt r.key
  let v := if v₀ == 0 then v else v₀
  if v == proved then (tt, true)
  else if v == disproved then (tt, false)
  else
    let tt := search moves r never never tt
    let r := answer tt == proved
    (tt, r)

/-- Can `p` reach the goal, with the opponent to move? -/
def solve (s : Size UInt64) (win : Bool) (mine opp next : UInt64) (tt : FloatArray) : FloatArray × Bool :=
  let moves : Moves := fun r tt =>
    tryMoves s win r.mine r.opp r.next (r.next &&& s.board) (winning s r.mine &&& s.board) tt #[]
  prove moves ⟨mine, opp, next, key s mine next, 0⟩ (classify s win mine opp next) tt

end Connect4.Search
