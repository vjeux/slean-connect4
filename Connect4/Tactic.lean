import Lean
import Connect4.Soundness
import Search.Strategy

/-!
# `by connect4`

The tactic proves `FirstWins w h`, `SecondWins w h` or `Draw w h`. It gets a strategy, either from a file
or by searching for one, turns it into a table, and leaves the rest to the kernel: that the table passes
the checker is a proof by `rfl`. So nothing that the tactic does has to be right.
-/

namespace Connect4

open Lean Elab Tactic Meta Search

/-- `t` as a search tree in Lean's own terms, ready for the kernel. -/
partial def tableExpr (es : Array (UInt64 × Nat)) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then
    .app (.const ``Table.entry []) (mkRawNatLit es[lo]!.2)
  else
    let mid := (lo + hi) / 2
    mkApp3 (.const ``Table.split []) (tableExpr es lo mid) (mkRawNatLit es[mid - 1]!.1.toNat)
      (tableExpr es mid hi)

/-- A strategy for one player, as text: from a file next to the source file, or from a search. -/
def getStrategy (w h : Nat) (first win : Bool) (file : Option String) : MetaM String := do
  match file with
  | some file =>
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    IO.FS.readFile (dir / file)
  | none =>
    if w * (h + 1) > 62 || h < 2 then throwError "this board is too large or too small for the search"
    let s := Size.of w h
    let mut tt := emptyTable 4000000
    let starts := if first then (List.range ((w + 1) / 2)).map fun i => some ((w - 1) / 2 - i)
      else [none]
    for c in starts do
      let (mine, opp, next) := start s c
      let (tt', ok) := solve s win mine opp next tt
      tt := tt'
      if ok then
        match write s win c tt with
        | .ok (text, _) => return text
        | .error e => throwError e
    throwError "there is no such strategy"

/-- Prove that a player has a strategy. The result is the column of the first disc, a table, and a proof of
`Table.first w h win column table = true` or `Table.second w h win table = true`. -/
def proveStrategy (w h : Nat) (first win : Bool) (file : Option String) : MetaM (Expr × Expr × Expr) := do
  let text ← getStrategy w h first win file
  let (es, replies, column) ← match read w h win first text with
    | .ok r => pure r
    | .error e => throwError "this is no strategy: {e}"
  let es := es.zipWith (bs := replies) fun e r =>
    (e.mine + e.next, e.mine.toNat + e.opp.toNat <<< 64 + e.next.toNat <<< 128 + r <<< 192)
  let es := es.qsort (·.1 < ·.1)
  let name ← mkAuxDeclName (if first then `first else `second)
  addDecl <| .defnDecl {
    name, levelParams := [], type := .const ``Table [], value := tableExpr es 0 es.size
    hints := .opaque, safety := .safe }
  let table := .const name []
  let column := mkRawNatLit column
  let args := #[mkRawNatLit w, mkRawNatLit h, toExpr win] ++ (if first then #[column] else #[]) ++ #[table]
  let check := mkAppN (.const (if first then ``Table.first else ``Table.second) []) args
  let ok := name ++ `ok
  -- the kernel gets as much time as it needs
  withOptions (maxHeartbeats.set · 0) <| addDecl <| .thmDecl {
    name := ok, levelParams := [], type := mkApp3 (.const ``Eq [1]) (.const ``Bool []) check (toExpr true)
    value := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (toExpr true) }
  return (column, table, .const ok [])

/-- `by connect4` proves who wins on a board of a given size. `by connect4 "file"` takes the strategy from
a file; for a draw there are two strategies and two files. -/
syntax (name := connect4) "connect4" (ppSpace str)* : tactic

@[tactic connect4] def evalConnect4 : Tactic := fun stx => withMainContext do
  let heartbeats ← IO.getNumHeartbeats
  let files := stx[1].getArgs.map fun s => s.isStrLit?.getD ""
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let size (e : Expr) : MetaM Nat := do
    let some n := (← instantiateMVars e).nat? | throwError "the size of the board has to be a numeral"
    return n
  let need (n : Nat) : MetaM Unit := do
    unless files.isEmpty || files.size == n do throwError "this takes {n} strategy file(s)"
  match type.getAppFnArgs with
  | (``FirstWins, #[w, h]) =>
    need 1
    let (c, t, ok) ← proveStrategy (← size w) (← size h) true true files[0]?
    goal.assign (mkAppN (.const ``firstWins_of_table []) #[w, h, c, t, ok])
  | (``SecondWins, #[w, h]) =>
    need 1
    let (_, t, ok) ← proveStrategy (← size w) (← size h) false true files[0]?
    goal.assign (mkAppN (.const ``secondWins_of_table []) #[w, h, t, ok])
  | (``Draw, #[w, h]) =>
    need 2
    let (c, t₁, ok₁) ← proveStrategy (← size w) (← size h) true false files[0]?
    let (_, t₂, ok₂) ← proveStrategy (← size w) (← size h) false false files[1]?
    goal.assign (mkAppN (.const ``draw_of_tables []) #[w, h, c, t₁, t₂, ok₁, ok₂])
  | _ => throwError "`connect4` proves `FirstWins w h`, `SecondWins w h` and `Draw w h`"
  -- a long search is no reason for Lean to give up on the theorem
  IO.setNumHeartbeats heartbeats

end Connect4
