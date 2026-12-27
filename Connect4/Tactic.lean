import Lean
import Connect4.Soundness
import Connect4.TallWins
import Connect4.Wide
import Search.TallWins
import Search.Window
import Search.Terms

/-!
# `by connect4`

The tactic proves `FirstWins w h`, `SecondWins w h` or `Draw w h`, and for all heights at once, with `k + 2 * j` for `h`, the first two of
them, `¬FirstWins w h` and `¬SecondWins w h`. For the boards in `Connect4/Wide.lean` it proves
`Fight m x c`. It gets a strategy, either from a file or by searching for one, turns it into a table, and leaves the rest to the kernel: that the table passes the
checker is a proof by `rfl`. So nothing that the tactic does has to be right.
-/

namespace Connect4

open Lean Elab Tactic Meta Search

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
  let s := if g.up then Size.tall g.w g.h else Size.of UInt64 g.w g.h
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
def proveTable (base : Name) (n : Nat) (entries : Array (Nat × Nat × Nat)) (replies : Array Nat) (start good : Expr → Expr) :
    MetaM (Expr × Expr × Expr) := do
  let es := sortedEntries n entries replies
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
  let r := if g.up then (readTall g.w g.h g.first text).map fun (es, rs, c) => (numbers es, rs, c)
    else readAny g.w g.h g.win g.first text
  let (es, replies, column) ← match r with
    | .ok r => pure r
    | .error e => throwError "this is no strategy: {e}"
  let column := mkRawNatLit column
  let w := mkRawNatLit g.w
  let h := mkRawNatLit g.h
  let H := mkRawNatLit (g.h + 3)
  let bits := mkRawNatLit sizeBits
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

/-- Prove that a player wins on all boards with `K + 2 * j` rows, with a strategy for the lowest `K - 2` rows. The result is that number, the
column of the first disc, the table, a proof that it has the start of the game, and a proof that all its entries are good. -/
def proveTallWins (w K : Nat) (first : Bool) (file : String) : MetaM (Nat × Expr × Expr × Expr × Expr) := do
  if K < 3 then throwError "the board is too low"
  -- reading a large strategy doesn't count for Lean's time limit
  let heartbeats ← IO.getNumHeartbeats
  let k := K - 2
  let text ← Goal.getStrategy { w, h := k, up := true, first, win := true } file
  let (es, replies, column) ← match readTallWinsAny w k first text with
    | .ok r => pure r
    | .error e => throwError "this is no strategy: {e}"
  let c := mkRawNatLit column
  let w' := mkRawNatLit w
  let k' := mkRawNatLit k
  let H := mkRawNatLit (k + 3)
  let proof ← proveTable (if first then `first else `second) (w * (k + 4)) es replies
    (fun table => if first then mkAppN (.const ``Table.firstTall []) #[w', k', H, c, table]
      else mkAppN (.const ``Table.secondTall []) #[w', H, table])
    (fun table => mkAppN (.const ``Table.goodWin []) #[w', k', H, table])
  IO.setNumHeartbeats heartbeats
  return (k, c, proof)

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
  let bits := mkRawNatLit sizeBits
  return (w, bits, ← proveTable `fight ((m + 3) * 3) (numbers es) replies
    (fun table => mkAppN (.const ``Table.position []) #[w, h, discs, table])
    (fun table => mkAppN (.const ``Table.good []) #[w, h, toExpr true, bits, table]))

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
    if (← instantiateMVars h).nat?.isNone then
      let some file := files[0]? | throwError "a win at all heights takes a strategy file"
      let (K, j) ← tall h
      let (k, c, t, hf, ht) ← proveTallWins (← size w) K true file
      goal.assign (mkAppN (.const ``firstWins_of_towers []) #[w, mkNatLit k, mkNatLit K, mkRawNatLit (k + 3), c, t, ← mkEqRefl (mkNatLit K),
        ← mkEqRefl (mkRawNatLit (k + 3)), ← mkDecideProof (← mkLe (mkNatLit 1) (mkNatLit k)), hf, ht, j])
      IO.setNumHeartbeats heartbeats
      return
    let (c, k, t, hf, ht) ← Goal.prove { w := ← size w, h := ← size h, first := true, win := true } files[0]?
    goal.assign (mkAppN (.const ``firstWins_of_table []) #[w, h, c, k, t, hf, ht])
  | (``SecondWins, #[w, h]) =>
    need 1
    if (← instantiateMVars h).nat?.isNone then
      let some file := files[0]? | throwError "a win at all heights takes a strategy file"
      let (K, j) ← tall h
      let (k, _, t, hf, ht) ← proveTallWins (← size w) K false file
      goal.assign (mkAppN (.const ``secondWins_of_towers []) #[w, mkNatLit k, mkNatLit K, mkRawNatLit (k + 3), t, ← mkEqRefl (mkNatLit K),
        ← mkEqRefl (mkRawNatLit (k + 3)), ← mkDecideProof (← mkLe (mkNatLit 1) (mkNatLit k)), hf, ht, j])
      IO.setNumHeartbeats heartbeats
      return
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
  | _ => throwError "`connect4` proves `FirstWins w h`, `SecondWins w h`, `¬FirstWins w h` and `¬SecondWins w h`, all of them also for
    `h = k + 2 * j` with any `j`, `Draw w h`, and `Fight m x c`"
  -- a long search is no reason for Lean to give up on the theorem
  IO.setNumHeartbeats heartbeats

end Connect4
