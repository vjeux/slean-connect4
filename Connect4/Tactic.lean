import Lean
import Connect4.Soundness
import Connect4.TallChecker
import Search.Tall

/-!
# `by connect4`

The tactic proves `FirstWins w h`, `SecondWins w h` or `Draw w h`, and for all heights at once,
`¬FirstWins w (k + 2 * j)` or `¬SecondWins w (k + 2 * j)`. It gets a strategy, either from a file or by
searching for one, turns it into a table, and leaves the rest to the kernel: that the table passes the
checker is a proof by `rfl`. So nothing that the tactic does has to be right.
-/

namespace Connect4

open Lean Elab Tactic Meta Search

/-- The entries from `lo` to `hi` as a search tree in Lean's own terms, ready for the kernel. -/
partial def tableExpr (es : Array (Nat × Nat)) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then
    .app (.const ``Table.entry []) (mkRawNatLit es[lo]!.2)
  else
    let mid := (lo + hi) / 2
    mkApp3 (.const ``Table.split []) (tableExpr es lo mid) (mkRawNatLit es[mid - 1]!.1)
      (tableExpr es mid hi)

/-- The kernel checks a large table in parts of at most this many entries. It remembers a lot while it
checks a theorem, and forgets it afterwards. -/
def partSize : Nat := 2048

/-- Define a table, with a constant for each part. -/
partial def defineTable (name : Name) (es : Array (Nat × Nat)) (lo hi : Nat) : CoreM Expr := do
  if hi - lo ≤ partSize then
    let name := name.num lo
    addDecl <| .defnDecl {
      name, levelParams := [], type := .const ``Table [], value := tableExpr es lo hi
      hints := .opaque, safety := .safe }
    return .const name []
  else
    let mid := (lo + hi) / 2
    return mkApp3 (.const ``Table.split []) (← defineTable name es lo mid)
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
  if hi - lo ≤ partSize then
    let part := .const (name.num lo) []
    return (part, ← addCheck ((name.num lo).str "ok") (mkApp2 (.const ``Table.all []) f part))
  else
    let mid := (lo + hi) / 2
    let (l, hl) ← checkTable name f es lo mid
    let (r, hr) ← checkTable name f es mid hi
    let key := mkRawNatLit es[mid - 1]!.1
    return (mkApp3 (.const ``Table.split []) l key r,
      mkAppN (.const ``Table.all_split []) #[f, l, r, key, hl, hr])

/-- What a strategy is for: for a win or only for not losing, on a board with `h` rows or, if `up` is true,
with `h`, `h + 2`, `h + 4` and so on. -/
structure Goal where
  w : Nat
  h : Nat
  up : Bool := false
  first : Bool
  win : Bool := false

/-- A strategy for one player, as text: from a file next to the source file, or from a search. -/
def Goal.getStrategy (g : Goal) (file : Option String) : MetaM String := do
  if let some file := file then
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    return ← IO.FS.readFile (dir / file)
  if g.h == 0 || g.up && g.h == 1 || g.w * (g.h + if g.up then 4 else 1) > (if g.up then 65 else 62) then
    throwError "this board is too large or too small for the search"
  let s := if g.up then Size.tall g.w g.h else Size.of g.w g.h
  let mut tt := emptyTable 4000000
  let starts := if g.first then (List.range ((g.w + 1) / 2)).map fun i => some ((g.w - 1) / 2 - i)
    else [none]
  for c in starts do
    let (mine, opp, next) := start s c
    let (tt', ok) := if g.up then solveTall s mine opp next tt else solve s g.win mine opp next tt
    tt := tt'
    if ok then
      match if g.up then writeTall s c tt else write s g.win c tt with
      | .ok (text, _) => return text
      | .error e => throwError e
  throwError "there is no such strategy"

/-- Prove that a player has a strategy. The result is the column of the first disc, the table, a proof that
it has the start of the game, and a proof that all its entries are good. -/
def Goal.prove (g : Goal) (file : Option String) : MetaM (Expr × Expr × Expr × Expr) := do
  let text ← g.getStrategy file
  let r := if g.up then readTall g.w g.h g.first text else read g.w g.h g.win g.first text
  let (es, replies, column) ← match r with
    | .ok r => pure r
    | .error e => throwError "this is no strategy: {e}"
  let es := es.zipWith (bs := replies) fun e r =>
    (e.mine.toNat + e.next.toNat,
      e.mine.toNat + e.opp.toNat <<< 64 + e.next.toNat <<< 128 + r <<< 192)
  let es := es.qsort (·.1 < ·.1)
  let name ← mkAuxDeclName (if g.first then `first else `second)
  addDecl <| .defnDecl {
    name, levelParams := [], type := .const ``Table [], value := ← defineTable name es 0 es.size
    hints := .opaque, safety := .safe }
  let table := .const name []
  let column := mkRawNatLit column
  let w := mkRawNatLit g.w
  let h := mkRawNatLit g.h
  let (start, good) := if g.up then
      let H := mkRawNatLit (g.h + 3)
      (if g.first then mkAppN (.const ``Table.firstTall []) #[w, h, H, column, table]
        else mkAppN (.const ``Table.secondTall []) #[w, H, table],
       mkAppN (.const ``Table.goodTall []) #[w, h, H, table])
    else
      (if g.first then mkAppN (.const ``Table.first []) #[w, h, column, table]
        else mkAppN (.const ``Table.second []) #[w, h, table],
       mkAppN (.const ``Table.good []) #[w, h, toExpr g.win, table])
  let start ← addCheck (name.str "start") start
  let (_, all) ← checkTable name good es 0 es.size
  return (column, table, start, all)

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
  /- `k + 2 * j` -/
  let tall (e : Expr) : MetaM (Nat × Expr) := do
    let (``HAdd.hAdd, #[_, _, _, _, k, e]) := (← instantiateMVars e).getAppFnArgs
      | throwError "the height of the board has to be `k + 2 * j`"
    let (``HMul.hMul, #[_, _, _, _, two, j]) := e.getAppFnArgs
      | throwError "the height of the board has to be `k + 2 * j`"
    unless two.nat? == some 2 do throwError "the height of the board has to be `k + 2 * j`"
    return (← size k, j)
  let need (n : Nat) : MetaM Unit := do
    unless files.isEmpty || files.size == n do throwError "this takes {n} strategy file(s)"
  match type.getAppFnArgs with
  | (``FirstWins, #[w, h]) =>
    need 1
    let (c, t, hf, ht) ← Goal.prove { w := ← size w, h := ← size h, first := true, win := true } files[0]?
    goal.assign (mkAppN (.const ``firstWins_of_table []) #[w, h, c, t, hf, ht])
  | (``SecondWins, #[w, h]) =>
    need 1
    let (_, t, hf, ht) ← Goal.prove { w := ← size w, h := ← size h, first := false, win := true } files[0]?
    goal.assign (mkAppN (.const ``secondWins_of_table []) #[w, h, t, hf, ht])
  | (``Draw, #[w, h]) =>
    need 2
    let (c, t₁, h₁, ht₁) ← Goal.prove { w := ← size w, h := ← size h, first := true } files[0]?
    let (_, t₂, h₂, ht₂) ← Goal.prove { w := ← size w, h := ← size h, first := false } files[1]?
    goal.assign (mkAppN (.const ``draw_of_tables []) #[w, h, c, t₁, t₂, h₁, ht₁, h₂, ht₂])
  | (``Not, #[e]) =>
    need 1
    match e.getAppFnArgs with
    | (``FirstWins, #[w, h]) =>
      let (k, j) ← tall h
      let (_, t, hf, ht) ← Goal.prove { w := ← size w, h := k, up := true, first := false } files[0]?
      let H := mkRawNatLit (k + 3)
      goal.assign (mkAppN (.const ``not_firstWins_of_tall [])
        #[w, mkNatLit k, H, t, ← mkEqRefl H, ← mkDecideProof (← mkLe (mkNatLit 2) (mkNatLit k)), hf, ht, j])
    | (``SecondWins, #[w, h]) =>
      let (k, j) ← tall h
      let (c, t, hf, ht) ← Goal.prove { w := ← size w, h := k, up := true, first := true } files[0]?
      let H := mkRawNatLit (k + 3)
      goal.assign (mkAppN (.const ``not_secondWins_of_tall [])
        #[w, mkNatLit k, H, c, t, ← mkEqRefl H, ← mkDecideProof (← mkLe (mkNatLit 2) (mkNatLit k)), hf, ht, j])
    | _ => throwError "`connect4` proves only `¬FirstWins w (k + 2 * j)` and `¬SecondWins w (k + 2 * j)`"
  | _ => throwError "`connect4` proves `FirstWins w h`, `SecondWins w h` and `Draw w h`, and
    `¬FirstWins w (k + 2 * j)` and `¬SecondWins w (k + 2 * j)` for all `j`"
  -- a long search is no reason for Lean to give up on the theorem
  IO.setNumHeartbeats heartbeats

end Connect4
