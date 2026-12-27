import Connect4.Stack
import Connect4.Parts

/-!
# Tables that start with a stack in the middle

These commands define a table `T` for a strategy on a board with seven columns that starts with a stack in the middle column, for all heights
`k + 2 + 2 * j` at once:

* `connect4_low_table T k n x d from "file"`: there are `n` discs in the middle, the second player moves in column `x`, the first one in column `d`.
* `connect4_high_table T k x d from "file"`: the same for every odd number of discs from `k + 1` on.
* `connect4_full_table T k d from "file"`: the column in the middle is full, and the first player moves in column `d`.

`T.start` says that the table has this position, and `T.good` is what has to hold for its entries. `connect4_check` from `Connect4/Parts.lean` checks
them, and `connect4_all T` puts the proofs of the parts together. `Connect4/Stack.lean` says what that proves.
-/

namespace Connect4

open Lean Elab Tactic Meta Command Search

/-- One more disc in column `c`, for the reader of the strategies. -/
def Search.oneMore {U : Type} [Word U] (s : Search.Size U) (who : Bool) (x : U × U × U) (c : Nat) : U × U × U :=
  let (mine, opp, next) := x
  let m := next &&& (s.wide <<< (c * (s.h + 1)).toUInt64)
  let next := (next ^^^ m) ||| (m <<< (1 : UInt64))
  if who then (mine ||| m, opp, next) else (mine, opp ||| m, next)

/-- A stack of `n` discs in column `c`. If there are more than `k`, only the lowest `k` are looked at, and the free cell is in row `k + 1` or, for a full
column, in row `k + 2`. -/
def Search.stack {U : Type} [Word U] (s : Search.Size U) (k c n : Nat) (full : Bool) : U × U × U :=
  let (mine, opp, next) := (List.range (min n k)).foldl (fun x i => Search.oneMore s (i % 2 == 0) x c) (0, 0, s.bottom)
  let col := next &&& (s.wide <<< (c * (s.h + 1)).toUInt64)
  (mine, opp, if n ≤ k then next else (next ^^^ col) ||| (col <<< (if full then 2 else 1 : UInt64)))

/-- What a table starts with. -/
inductive StackStart where
  | low (n x d : Nat)
  | high (x d : Nat)
  | full (d : Nat)

def StackStart.position {U : Type} [Word U] (s : Search.Size U) (k c : Nat) : StackStart → U × U × U
  | .low n x d => Search.oneMore s true (Search.oneMore s false (Search.stack s k c n false) x) d
  | .high x d => Search.oneMore s true (Search.oneMore s false (Search.stack s k c (k + 1) false) x) d
  | .full d => Search.oneMore s true (Search.stack s k c (k + 2) true) d

/-- The first digit of a file is the column of the first disc that isn't in the stack yet, if that's one of the first player. -/
def StackStart.skip (c : Nat) : StackStart → Option Nat
  | .low .. => some c
  | .high .. => none
  | .full d => some d

def readStack (w k : Nat) (start : StackStart) (text : String) : Except String (Array (Nat × Nat × Nat) × Array Nat) := do
  let bytes := text.toUTF8
  let c := w / 2
  let mut i := 0
  if let some d := start.skip c then
    let (d', i') ← readDigit bytes 0
    if d' != d then throw "the strategy starts in another column"
    i := i'
  if w * (k + 4) ≤ 64 then
    let s := Size.lowest UInt64 w k
    let (es, r) ← readTallWins s bytes (start.position s k c) i
    return (numbers es, r)
  else if w * (k + 4) ≤ 128 then
    let s := Size.lowest Wide w k
    let (es, r) ← readTallWins s bytes (start.position s k c) i
    return (numbers es, r)
  else throw "this board is too large"

/-- Define the table and check how it starts. -/
def stackTable (t : Ident) (k : Nat) (start : StackStart) (file : String) : MetaM Unit := do
  let w := 7
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let text ← IO.FS.readFile (dir / file)
  let (es, replies) ← match readStack w k start text with
    | .ok r => pure r
    | .error e => throwError "this is no strategy: {e}"
  let name := (← getCurrNamespace) ++ t.getId
  let table := .const name []
  let es := sortedEntries (w * (k + 4)) es replies
  addDecl <| .defnDecl {
    name, levelParams := [], type := .const ``Table [], value := ← defineTable name es 0 es.size
    hints := .opaque, safety := .safe }
  let n := mkRawNatLit
  let start := match start with
    | .low m x d => mkAppN (.const ``Table.leave []) #[n w, n k, n (k + 3), mkAppN (.const ``lowStack []) #[n w, n k, n (k + 3), n (w / 2), n m], n (w / 2), n x, n d, table]
    | .high x d => mkAppN (.const ``Table.leave []) #[n w, n k, n (k + 3), mkAppN (.const ``highStack []) #[n w, n k, n (k + 3), n (w / 2)], n (w / 2), n x, n d, table]
    | .full d => mkAppN (.const ``Table.full []) #[n w, n k, n (k + 3), n (w / 2), n d, table]
  discard <| addCheck (name.str "start") start
  addDecl <| .defnDecl {
    name := name.str "good", levelParams := [], type := ← mkArrow (.const ``Nat []) (.const ``Bool [])
    value := mkAppN (.const ``Table.goodWin []) #[n w, n k, n (k + 3), table]
    hints := .opaque, safety := .safe }
  logInfo m!"{es.size} positions"

@[inherit_doc stackTable] elab "connect4_low_table " t:ident k:num n:num x:num d:num " from " file:str : command => liftTermElabM do
  stackTable t k.getNat (.low n.getNat x.getNat d.getNat) file.getString

@[inherit_doc stackTable] elab "connect4_high_table " t:ident k:num x:num d:num " from " file:str : command => liftTermElabM do
  stackTable t k.getNat (.high x.getNat d.getNat) file.getString

@[inherit_doc stackTable] elab "connect4_full_table " t:ident k:num d:num " from " file:str : command => liftTermElabM do
  stackTable t k.getNat (.full d.getNat) file.getString

/-- `connect4_all T` proves that all entries of `T` are good, from the proofs for its parts. -/
elab "connect4_all " t:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo t
  let good := .const (name.str "good") []
  let all ← allParts (← valueOf (name.str "good")) (← valueOf name)
  let type ← mkEq (mkApp2 (.const ``Table.all []) good (.const name [])) (.const ``Bool.true [])
  addDecl <| .thmDecl { name := name.str "all", levelParams := [], type, value := all }

end Connect4
