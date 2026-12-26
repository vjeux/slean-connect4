import Std.Data.HashMap
import Search.Basic

/-!
# Games in groups of columns

A plan can have groups of columns with a game of their own (see `groups` in `Connect4/Checker.lean`). This file plays these games and writes down the
answers, in the form in which the checker wants them. As always, the checker looks at everything again.
-/

namespace Connect4.Search

variable {U : Type} [Word U]

/-- The answers for a game or for a part of it: a number with `size` bits. `work` says how much the checker has to do, and it's 0 if there's no good
answer. -/
structure Script where
  bits : Nat := 0
  size : Nat := 0
  work : Nat := 0
  deriving Inhabited

/-- First `a`, then `b`. -/
@[inline] def Script.and (a b : Script) : Script := ⟨a.bits ||| (b.bits <<< a.size), a.size + b.size, a.work + b.work⟩

/-- The game in one group. -/
structure Game (U : Type) where
  /-- The opponent must not get all cells of one of these. -/
  parts : Array U
  columns : Array U
  mine : U
  ours : U
  /-- `p` has to have a line at the end. -/
  need : Bool
  /-- The cells where `p` wins are brought up to date after each answer. -/
  renew : Bool

@[specialize] def Game.clear (g : Game U) (ob : U) : Bool := g.parts.all fun q => q &&& ob != q

/-- What the opponent gets if `p` answers on top from here on. -/
@[specialize] def onTop (s : Size U) (W next : U) : U :=
  let start := next &&& s.board
  lowers (s.low &&& ((W >>> (1 : UInt64)) ^^^ (0 - 1))) start start

/-- What's known about the rest of a game: the answers, or else that there are none that make less work than `bound`, and none at all if `bound`
is 0. -/
structure Known where
  script : Script
  bound : Nat

/-- What `play` has found out so far. `left` says how many positions it may still look at to find answers that make less work. -/
structure Memo (U : Type) [Word U] where
  known : Std.HashMap U Known := {}
  left : Nat := 2000

/-- Answers for the rest of a game, with the opponent to move. They have to make less work than `limit`, but if `limit` is 0, any good answers will do.
`next` has the spare bit of a full column, so that `ob` and `next` together say who has which cell. -/
@[specialize] partial def play (s : Size U) (g : Game U) (ob pb next W : U) (limit : Nat) (memo : Memo U) : Script × Memo U := Id.run do
  let low := onTop s W next
  if low &&& s.top == 0 && g.clear (ob ||| low) && (!g.need || four s (g.ours ||| pb ||| (low <<< (1 : UInt64)))) then
    return (⟨1, 1, 2⟩, memo)
  if next &&& s.board == 0 then return ({}, memo)
  if let some k := memo.known[ob ||| next]? then
    if k.script.work != 0 then return (if limit == 0 || k.script.work < limit then k.script else {}, memo)
    if k.bound == 0 || (limit != 0 && limit ≤ k.bound) then return ({}, memo)
  if limit != 0 && memo.left == 0 then return ({}, memo)
  let mut memo := { memo with left := memo.left - 1 }
  let mut all : Script := ⟨0, 1, 1⟩
  for a in g.columns do
    let m := next &&& a
    if m != 0 && all.work != 0 then
      let next := next + m
      if !g.clear (ob ||| m) then all := {}
      else if W &&& (next &&& a) == 0 then
        let mut best : Script := {}
        for j in [0:g.columns.size] do
          if W &&& (next &&& g.columns[j]!) != 0 then best := ⟨j, 2, 1⟩
        if best.work == 0 then
          -- on top first, and then the other columns
          for first in [true, false] do
            for j in [0:g.columns.size] do
              let y := next &&& g.columns[j]!
              if y != 0 && (g.columns[j]! == a) == first then
                -- how much work the rest may make
                let most := if limit == 0 then best.work else
                  let most := limit - all.work
                  if best.work == 0 then most else min most best.work
                if limit == 0 && best.work == 0 || most > 3 then
                  let pb := pb ||| y
                  let (r, memo') := play s g (ob ||| m) pb (next + y) (if g.renew then winning s (g.mine ||| pb) else W) (most - 1) memo
                  memo := memo'
                  if r.work != 0 then best := (⟨j, 2, 1⟩ : Script).and r
        all := if best.work == 0 then {} else all.and best
  if limit != 0 && all.work ≥ limit then all := {}
  return (all, { memo with known := memo.known.insert (ob ||| next) ⟨all, limit⟩ })

/-- Keep only the smallest sets. -/
@[specialize] def addPart (parts : Array U) (q : U) : Array U :=
  if parts.any fun p => p &&& q == p then parts else (parts.filter fun p => q &&& p != q).push q

/-- The answers for all games of a plan, with the opponent to move. `q` has the groups, 20 bits for each. -/
@[specialize] def scripts (s : Size U) (win : Bool) (mine opp next : U) (q : Nat) : Except String Script := do
  let column (c : Nat) : U := if c < s.w then s.column <<< (c * (s.h + 1)).toUInt64 else 0
  let columns (q : Nat) : Array U := #[column (q % 32), column (q / 32 % 32), column (q / 1024 % 32)]
  let mut groups : Array Nat := #[]
  let mut x := q
  while x != 0 do
    groups := groups.push (x % 1048576)
    x := x >>> 20
  let cells : U := groups.foldl (fun r q => (columns q).foldl (· ||| ·) r) 0
  let free := cells &&& ((mine ||| opp) ^^^ (0 - 1))
  let W := winning s mine
  let low := onTop s W (next &&& (cells ^^^ (0 - 1)))
  if low &&& s.top != 0 then throw "a column with an odd number of empty cells has to be in a group"
  let theirs := opp ||| low ||| free
  let ours := mine ||| (low <<< (1 : UInt64))
  let mut won := !win || four s ours
  let ds : Array UInt64 := #[1, s.h' + 1, s.h' + 2, s.h']
  -- the lines that no group has taken care of yet
  let mut left : Array U := ds.map fun d => let y := theirs &&& (theirs >>> d); y &&& (y >>> (d + d))
  let mut later := free
  let mut all : Script := ⟨0, 0, 1⟩
  let through (d : UInt64) (x : U) : U := let y := x ||| (x >>> d); y ||| (y >>> (d + d))
  for q in groups do
    let cs := columns q
    let f := free &&& cs.foldl (· ||| ·) 0
    if later &&& f != f then throw "a column is in two groups"
    later := later ^^^ f
    let mut parts : Array U := #[]
    for k in [0:4] do
      let d := ds[k]!
      let mut a := left[k]! &&& through d f
      if k != 0 && (q >>> (14 + k)) % 2 == 0 then a := a &&& (through d later ^^^ (0 - 1))
      left := left.set! k (left[k]! ^^^ a)
      while a != 0 do
        let b := a &&& (0 - a)
        a := a ^^^ b
        let two := b ||| (b <<< d)
        parts := addPart parts ((two ||| (two <<< (d + d))) &&& f)
    let need := (q >>> 18) % 2 == 1
    let g : Game U := { parts, columns := cs, mine, ours, need, renew := (q >>> 19) % 2 == 1 }
    let (r, _) := play s g 0 0 (next &&& cs.foldl (· ||| ·) 0) W 0 {}
    if r.work == 0 then throw s!"there's no good answer in the group with the columns {q % 32}, {q / 32 % 32} and {q / 1024 % 32}"
    won := won || need
    all := all.and r
  if !won then throw "this isn't a win"
  return all

end Connect4.Search
