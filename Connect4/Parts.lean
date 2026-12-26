import Connect4.Tactic

/-!
# Large tables, in several files

The kernel needs a while for a table with millions of positions. Lake builds files side by side, so such a table is
checked in several of them. One file defines it:

```lean
connect4_table table_10x5 for FirstWins 10 5 from "../strategies/10x5-first-wins.txt"
```

Each of the others imports that one and checks a share of its parts, here the first of sixteen:

```lean
connect4_check table_10x5 0 of 16
```

And the last one imports them all and puts the proofs together:

```lean
theorem board_10x5 : FirstWins 10 5 := by connect4_from table_10x5
```

As in `Connect4/Tactic.lean`, nothing here has to be right: if a proof is missing or wrong, the kernel says no.
-/

namespace Connect4

open Lean Elab Tactic Meta Command Search

/-- The parts of a table, as `defineTable` made it. -/
partial def partsOf (t : Expr) (acc : Array Name := #[]) : Array Name :=
  match t with
  | .app (.app (.app (.const ``Table.split _) l) _) r => partsOf r (partsOf l acc)
  | .const n _ => acc.push n
  | _ => acc

/-- The proof that `f` holds for the whole table, from the proofs for its parts. -/
partial def allParts (f : Expr) (t : Expr) : MetaM Expr :=
  match t with
  | .app (.app (.app (.const ``Table.split _) l) key) r =>
    return mkAppN (.const ``Table.all_split []) #[f, l, r, key, ← allParts f l, ← allParts f r]
  | .const n _ => do
    unless (← getEnv).contains (n.str "ok") do throwError "nobody has checked the part {n}"
    return .const (n.str "ok") []
  | _ => throwError "this is no table"

/-- The value of a definition. -/
def valueOf (name : Name) : MetaM Expr := do
  let some v := (← getConstInfo name).value? | throwError "{name} has no value"
  return v

/-- The board, the player and what the player wants. -/
def goalOf (type : Expr) : MetaM Goal := do
  let size (e : Expr) : MetaM Nat := do
    let some n := (← instantiateMVars e).nat? | throwError "the size of the board has to be a numeral"
    return n
  match type.getAppFnArgs with
  | (``FirstWins, #[w, h]) => return { w := ← size w, h := ← size h, first := true, win := true }
  | (``SecondWins, #[w, h]) => return { w := ← size w, h := ← size h, first := false, win := true }
  | (``Not, #[e]) => match e.getAppFnArgs with
    | (``FirstWins, #[w, h]) => return { w := ← size w, h := ← size h, first := false }
    | (``SecondWins, #[w, h]) => return { w := ← size w, h := ← size h, first := true }
    | _ => throwError "this has to be about `FirstWins` or `SecondWins`"
  | _ => throwError "this has to be `FirstWins w h`, `SecondWins w h` or the negation of one of them"

/-- `connect4_table T for FirstWins w h from "file"` defines the table `T` for a strategy. `T.start` says that it has
the start of the game, and `T.good` is what has to hold for its entries. -/
elab "connect4_table " t:ident " for " type:term " from " file:str : command => liftTermElabM do
  let g ← goalOf (← instantiateMVars (← Term.elabType type))
  let text ← g.getStrategy file.getString
  let (es, replies, column) ← match readAny g.w g.h g.win g.first text with
    | .ok r => pure r
    | .error e => throwError "this is no strategy: {e}"
  let name := (← getCurrNamespace) ++ t.getId
  let table := .const name []
  let w := mkRawNatLit g.w
  let h := mkRawNatLit g.h
  let es := sortedEntries (g.w * (g.h + 1)) es replies
  addDecl <| .defnDecl {
    name, levelParams := [], type := .const ``Table [], value := ← defineTable name es 0 es.size
    hints := .opaque, safety := .safe }
  discard <| addCheck (name.str "start") <|
    if g.first then mkAppN (.const ``Table.first []) #[w, h, mkRawNatLit column, table]
    else mkAppN (.const ``Table.second []) #[w, h, table]
  addDecl <| .defnDecl {
    name := name.str "good", levelParams := [], type := ← mkArrow (.const ``Nat []) (.const ``Bool [])
    value := mkAppN (.const ``Table.good []) #[w, h, toExpr g.win, mkRawNatLit (replyBits g.w), table]
    hints := .opaque, safety := .safe }

/-- `connect4_check T i of n` checks every `n`th part of the table `T`, from part `i` on. -/
elab "connect4_check " t:ident i:num " of " n:num : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo t
  let good ← valueOf (name.str "good")
  let parts := partsOf (← valueOf name)
  for j in [0:parts.size] do
    if j % n.getNat == i.getNat then
      discard <| addCheck (parts[j]!.str "ok") (mkApp2 (.const ``Table.all []) good (.const parts[j]! []))

/-- `connect4_from T` proves who wins, from a table that is checked already. -/
elab "connect4_from " t:ident : tactic => withMainContext do
  let name ← realizeGlobalConstNoOverloadWithInfo t
  let goal ← getMainGoal
  let g ← goalOf (← instantiateMVars (← goal.getType))
  let good ← valueOf (name.str "good")
  let start := .const (name.str "start") []
  let some (_, lhs, _) := (← getConstInfo (name.str "start")).type.eq? | throwError "this is no table"
  let args := good.getAppArgs
  let all ← allParts good (← valueOf name)
  let table := .const name []
  let w := args[0]!
  let h := args[1]!
  let k := args[3]!
  goal.assign <| match g.first, g.win with
    | true, true => mkAppN (.const ``firstWins_of_table []) #[w, h, lhs.getAppArgs[2]!, k, table, start, all]
    | true, false => mkAppN (.const ``not_secondWins_of_table []) #[w, h, lhs.getAppArgs[2]!, k, table, start, all]
    | false, true => mkAppN (.const ``secondWins_of_table []) #[w, h, k, table, start, all]
    | false, false => mkAppN (.const ``not_firstWins_of_table []) #[w, h, k, table, start, all]

end Connect4
