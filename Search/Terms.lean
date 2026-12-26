import Lean

/-!
# Tables as terms

A table with millions of entries is a large term. This file builds it and hands it to the kernel, in parts. It's in the
library `Search` because that one is compiled. It only knows the names of `Connect4/Checker.lean`, and what it builds
doesn't have to be right: the kernel looks at everything.
-/

namespace Connect4

open Lean Meta

/-- Two sorted lists as one. -/
def merge (a b : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let mut out := Array.mkEmpty (a.size + b.size)
  let mut i := 0
  let mut j := 0
  while i < a.size && j < b.size do
    if a[i]!.1 < b[j]!.1 then out := out.push a[i]!; i := i + 1
    else out := out.push b[j]!; j := j + 1
  return out ++ a.extract i a.size ++ b.extract j b.size

/-- The entries of a table as numbers, sorted, with the numbers they're sorted by. All processors share the work. -/
partial def sortedEntries (n : Nat) (entries : Array (Nat × Nat × Nat)) (replies : Array Nat) : Array (Nat × Nat) :=
  go 0 entries.size
where
  go (lo hi : Nat) : Array (Nat × Nat) :=
    if hi - lo ≤ 16384 then
      let es := (entries.extract lo hi).zipWith (bs := replies.extract lo hi) fun (mine, opp, next) r =>
        (mine + next, mine + opp <<< n + next <<< (2 * n) + r <<< (3 * n))
      es.qsort (·.1 < ·.1)
    else
      let mid := (lo + hi) / 2
      let left := Task.spawn fun _ => go lo mid
      let right := go mid hi
      merge left.get right

/-- The entries from `lo` to `hi` as a search tree in Lean's own terms, ready for the kernel. -/
partial def tableExpr (es : Array (Nat × Nat)) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then
    .app (.const `Connect4.Table.entry []) (mkRawNatLit es[lo]!.2)
  else
    let mid := (lo + hi) / 2
    mkApp3 (.const `Connect4.Table.split []) (tableExpr es lo mid) (mkRawNatLit es[mid - 1]!.1)
      (tableExpr es mid hi)

/-- The kernel checks a table with `n` entries in parts of at most this many. It remembers a lot while it checks a
theorem, and forgets it afterwards. So small parts are faster, as long as there aren't too many of them. -/
def partSize (n : Nat) : Nat := min 2048 (max 128 (n / 4096))

/-- Define a table, with a constant for each part. -/
partial def defineTable (name : Name) (es : Array (Nat × Nat)) (lo hi : Nat) : CoreM Expr := do
  if hi - lo ≤ partSize es.size then
    let name := name.num lo
    addDecl <| .defnDecl {
      name, levelParams := [], type := .const `Connect4.Table [], value := tableExpr es lo hi
      hints := .opaque, safety := .safe }
    return .const name []
  else
    let mid := (lo + hi) / 2
    return mkApp3 (.const `Connect4.Table.split []) (← defineTable name es lo mid)
      (mkRawNatLit es[mid - 1]!.1) (← defineTable name es mid hi)

/-- A theorem that the kernel proves by computing. -/
def addCheck (name : Name) (check : Expr) : CoreM Expr := do
  -- the kernel gets as much time as it needs
  withOptions (maxHeartbeats.set · 0) <| addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp3 (.const ``Eq [1]) (.const ``Bool []) check (toExpr true)
    value := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (toExpr true) }
  return .const name []

/-- Prove that `f` holds for all entries of the table, part by part. The result is the table as
`defineTable` made it, and the proof. -/
partial def checkTable (name : Name) (f : Expr) (es : Array (Nat × Nat)) (lo hi : Nat) :
    CoreM (Expr × Expr) := do
  if hi - lo ≤ partSize es.size then
    let part := .const (name.num lo) []
    return (part, ← addCheck ((name.num lo).str "ok") (mkApp2 (.const `Connect4.Table.all []) f part))
  else
    let mid := (lo + hi) / 2
    let (l, hl) ← checkTable name f es lo mid
    let (r, hr) ← checkTable name f es mid hi
    let key := mkRawNatLit es[mid - 1]!.1
    return (mkApp3 (.const `Connect4.Table.split []) l key r,
      mkAppN (.const `Connect4.Table.all_split []) #[f, l, r, key, hl, hr])

end Connect4
