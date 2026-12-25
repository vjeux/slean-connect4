import Lean
import Connect4.Soundness
import Connect4.TallChecker
import Connect4.Wide
import Search.Tall
import Search.Window

/-!
# `by connect4`

The tactic proves `FirstWins w h`, `SecondWins w h` or `Draw w h`, and for all heights at once,
`¬FirstWins w (k + 2 * j)` or `¬SecondWins w (k + 2 * j)`. For the boards in `Connect4/Wide.lean` it proves
`Fight m x c`. It gets a strategy, either from a file or by searching for one, turns it into a table, and leaves the rest to the kernel: that the table passes the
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

/-- Turn a strategy into a table and check it. `n` is the number of bits of a position, `start` says what the
table has to begin with, and `good` what has to hold for each entry. The result is the table and the proofs of
the two. -/
def proveTable (base : Name) (n : Nat) (entries : Array Entry) (replies : Array Nat) (start good : Expr → Expr) :
    MetaM (Expr × Expr × Expr) := do
  let es := entries.zipWith (bs := replies) fun e r =>
    (e.mine.toNat + e.next.toNat,
      e.mine.toNat + e.opp.toNat <<< n + e.next.toNat <<< (2 * n) + r <<< (3 * n))
  let es := es.qsort (·.1 < ·.1)
  let name ← mkAuxDeclName base
  addDecl <| .defnDecl {
    name, levelParams := [], type := .const ``Table [], value := ← defineTable name es 0 es.size
    hints := .opaque, safety := .safe }
  let table := .const name []
  let first ← addCheck (name.str "start") (start table)
  let (_, all) ← checkTable name (good table) es 0 es.size
  return (table, first, all)

/-- Prove that a player has a strategy. The result is the column of the first disc, the table, a proof that
it has the start of the game, and a proof that all its entries are good. After the column comes the number of bits
of a reply. -/
def Goal.prove (g : Goal) (file : Option String) : MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let text ← g.getStrategy file
  let r := if g.up then readTall g.w g.h g.first text else read g.w g.h g.win g.first text
  let (es, replies, column) ← match r with
    | .ok r => pure r
    | .error e => throwError "this is no strategy: {e}"
  let column := mkRawNatLit column
  let w := mkRawNatLit g.w
  let h := mkRawNatLit g.h
  let H := mkRawNatLit (g.h + 3)
  let bits := mkRawNatLit (replyBits (.of g.w g.h))
  let start := fun table => match g.up, g.first with
    | true, true => mkAppN (.const ``Table.firstTall []) #[w, h, H, column, table]
    | true, false => mkAppN (.const ``Table.secondTall []) #[w, H, table]
    | false, true => mkAppN (.const ``Table.first []) #[w, h, column, table]
    | false, false => mkAppN (.const ``Table.second []) #[w, h, table]
  let good := fun table =>
    if g.up then mkAppN (.const ``Table.goodTall []) #[w, h, H, table]
    else mkAppN (.const ``Table.good []) #[w, h, toExpr g.win, bits, table]
  return (column, bits, ← proveTable (if g.first then `first else `second) (g.w * ((if g.up then g.h + 3 else g.h) + 1))
    es replies start good)

/-- Prove `Fight m x c` with a strategy from a file, or by looking for one. The result is the width of the
small board, the number of bits of a reply, the table and the proofs. -/
def proveFight (m : Nat) (x : Option Nat) (c : Nat) (discs : Expr) (file : Option String) :
    MetaM (Expr × Expr × Expr × Expr × Expr) := do
  if m < 4 || m > 18 then throwError "the window has to have 4 to 18 columns"
  let s := windowSize m
  let start := windowStart m x c
  let text ← if let some file := file then
      let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
      IO.FS.readFile (dir / file)
    else
      let (tt, ok) := solve s true start.1 start.2.1 start.2.2 (emptyTable 4000000)
      if !ok then throwError "there is no such strategy"
      match writeFrom s true start tt with
      | .ok (text, _) => pure text
      | .error e => throwError e
  let (es, replies) ← match readFrom s true start text.toUTF8 0 with
    | .ok r => pure r
    | .error e => throwError "this is no strategy: {e}"
  let w := mkRawNatLit (m + 3)
  let h := mkRawNatLit 2
  return (w, mkRawNatLit (replyBits s), ← proveTable `fight ((m + 3) * 3) es replies
    (fun table => mkAppN (.const ``Table.position []) #[w, h, discs, table])
    (fun table => mkAppN (.const ``Table.good []) #[w, h, toExpr true, mkRawNatLit (replyBits s), table]))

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
    let (c, k, t, hf, ht) ← Goal.prove { w := ← size w, h := ← size h, first := true, win := true } files[0]?
    goal.assign (mkAppN (.const ``firstWins_of_table []) #[w, h, c, k, t, hf, ht])
  | (``SecondWins, #[w, h]) =>
    need 1
    let (_, k, t, hf, ht) ← Goal.prove { w := ← size w, h := ← size h, first := false, win := true } files[0]?
    goal.assign (mkAppN (.const ``secondWins_of_table []) #[w, h, k, t, hf, ht])
  | (``Draw, #[w, h]) =>
    need 2
    let (c, k, t₁, h₁, ht₁) ← Goal.prove { w := ← size w, h := ← size h, first := true } files[0]?
    let (_, k', t₂, h₂, ht₂) ← Goal.prove { w := ← size w, h := ← size h, first := false } files[1]?
    goal.assign (mkAppN (.const ``draw_of_tables []) #[w, h, c, k, k', t₁, t₂, h₁, ht₁, h₂, ht₂])
  | (``Fight, #[m, x, c]) =>
    need 1
    let first ← match (← whnfR x).getAppFnArgs with
      | (``Option.none, _) => pure none
      | (``Option.some, #[_, x]) => some <$> size x
      | _ => throwError "the column of the first disc has to be `none` or `some` numeral"
    let (w, k, t, hf, ht) ← proveFight (← size m) first (← size c) (mkApp3 (.const ``fightStart []) m x c) files[0]?
    goal.assign (mkAppN (.const ``fight_of_table []) #[m, c, w, k, x, t, ← mkEqRefl w, hf, ht])
  | (``Not, #[e]) =>
    need 1
    match e.getAppFnArgs with
    | (``FirstWins, #[w, h]) =>
      if let some n := (← instantiateMVars h).nat? then
        let (_, k, t, hf, ht) ← Goal.prove { w := ← size w, h := n, first := false } files[0]?
        goal.assign (mkAppN (.const ``not_firstWins_of_table []) #[w, h, k, t, hf, ht])
        IO.setNumHeartbeats heartbeats
        return
      let (k, j) ← tall h
      let (_, _, t, hf, ht) ← Goal.prove { w := ← size w, h := k, up := true, first := false } files[0]?
      let H := mkRawNatLit (k + 3)
      goal.assign (mkAppN (.const ``not_firstWins_of_tall [])
        #[w, mkNatLit k, H, t, ← mkEqRefl H, ← mkDecideProof (← mkLe (mkNatLit 2) (mkNatLit k)), hf, ht, j])
    | (``SecondWins, #[w, h]) =>
      if let some n := (← instantiateMVars h).nat? then
        let (c, k, t, hf, ht) ← Goal.prove { w := ← size w, h := n, first := true } files[0]?
        goal.assign (mkAppN (.const ``not_secondWins_of_table []) #[w, h, c, k, t, hf, ht])
        IO.setNumHeartbeats heartbeats
        return
      let (k, j) ← tall h
      let (c, _, t, hf, ht) ← Goal.prove { w := ← size w, h := k, up := true, first := true } files[0]?
      let H := mkRawNatLit (k + 3)
      goal.assign (mkAppN (.const ``not_secondWins_of_tall [])
        #[w, mkNatLit k, H, c, t, ← mkEqRefl H, ← mkDecideProof (← mkLe (mkNatLit 2) (mkNatLit k)), hf, ht, j])
    | _ => throwError "`connect4` proves `¬FirstWins w h` and `¬SecondWins w h`, also for `h = k + 2 * j`"
  | _ => throwError "`connect4` proves `FirstWins w h`, `SecondWins w h`, `Draw w h`, `¬FirstWins w h`,
    `¬SecondWins w h`, the last two also for `h = k + 2 * j` with any `j`, and `Fight m x c`"
  -- a long search is no reason for Lean to give up on the theorem
  IO.setNumHeartbeats heartbeats

end Connect4
