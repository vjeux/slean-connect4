import Connect4.Position

/-!
# The checker

A strategy is a table of positions, all with the opponent to move, and for each move of the opponent a
reply. The checker looks at one position after the other and makes sure that whatever the opponent does,
the reply leads to a win, to another position of the table (or to its mirror image), or to a position
where a *plan* settles the rest of the game.

A plan is "answer on top": wherever the opponent drops a disc, drop yours on it. Then it's known who gets
which cell, and one look at the two sets of cells tells how the game ends. A plan may except some pairs
of columns: the first time the opponent plays in one of the two, answer in the other.

Lean's kernel runs the checker. It's written with `Bool.rec`, `Nat.rec` and `Table.rec` and the plain
functions on `Nat`, because that is what the kernel is fast at.
-/

namespace Connect4

local infixl:60 " &. " => Nat.land
local infixl:55 " |. " => Nat.lor
local infixl:58 " ^. " => Nat.xor
local infixl:75 " <<. " => Nat.shiftLeft
local infixl:75 " >>. " => Nat.shiftRight

/-- `a && b` -/
noncomputable def both (a b : Bool) : Bool := Bool.rec false b a

/-- `if c then t else e` -/
noncomputable def pick (c t e : Bool) : Bool := Bool.rec e t c

/-- `x ≠ 0` -/
noncomputable def some? (x : Nat) : Bool := Bool.rec true false (Nat.beq x 0)

@[simp] theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> simp [both]

@[simp] theorem pick_iff {c t e : Bool} :
    pick c t e = true ↔ (c = true ∧ t = true) ∨ (c = false ∧ e = true) := by
  cases c <;> simp [pick]

@[simp] theorem some?_iff {x : Nat} : some? x = true ↔ x ≠ 0 := by
  unfold some?
  cases h : Nat.beq x 0
  · simp only [true_iff]
    intro e
    simp [e] at h
  · simp only [Bool.false_eq_true, false_iff, Decidable.not_not]
    exact Nat.eq_of_beq_eq_true h

@[simp] theorem some?_eq_false {x : Nat} : some? x = false ↔ x = 0 := by
  rw [← Bool.not_eq_true, some?_iff, Decidable.not_not]

theorem beq_iff {x y : Nat} : Nat.beq x y = true ↔ x = y := by
  rw [Nat.beq_eq]

/-! ## Plans -/

/-- The cells the opponent gets when every disc is answered on top: from `x`, every second cell, as
long as the cell below is in `go`. -/
noncomputable def lowers (go n x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ more x => x |. more ((x &. go) <<. 2)) n x

/-! A plan can have pairs of columns: the first disc in one of them is answered in the other. They're written
down as a number `q`, with ten bits for each pair, five for each of its columns, and `0` at the end. -/

/-- Go through the pairs in `q`, at most `n`. If the columns are all different and none of them is full, go on with
the set of their landing cells. -/
noncomputable def withPairs (h next n : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ cells k => k cells)
    (fun _ more q cells k => pick (Nat.beq q 0) (k cells) <|
      let a := landing h next (Nat.mod q 32)
      let b := landing h next (Nat.mod (Nat.div q 32) 32)
      both (some? a) <| both (some? b) <|
      both (Nat.beq (cells &. a) 0) <| both (Nat.beq ((cells |. a) &. b) 0) <|
      more (Nat.div q 1024) ((cells |. a) |. b) k) n

/-- The first cells of the lines of four in `x`, in the direction `d`. -/
noncomputable def linesIn (d x : Nat) : Nat :=
  let y := x &. (x >>. d)
  y &. (y >>. Nat.add d d)

/-- The first cells of all lines of four through a cell of `x`, in the direction `d`. -/
noncomputable def linesAt (d x : Nat) : Nat :=
  let y := x |. (x >>. d)
  y |. (y >>. Nat.add d d)

/-- Does each of these lines, in the direction `d`, contain both cells of a pair? `s` has their first cells. If not,
`rest` has to hold for those that are left. -/
noncomputable def blocked (h next d : Nat) (rest : Nat → Bool) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ s => rest s)
    (fun _ more q s => pick (Nat.beq s 0) true <| pick (Nat.beq q 0) (rest s) <|
      let a := linesAt d (landing h next (Nat.mod q 32))
      let b := linesAt d (landing h next (Nat.mod (Nat.div q 32) 32))
      more (Nat.div q 1024) (s ^. (s &. (a &. b)))) n

/-- The cells below the cell with bit `i`, in the same column. -/
def under (h i : Nat) : Nat := column h (Nat.mod i (Nat.add h 1)) (Nat.div i (Nat.add h 1))

/-- A line of the opponent starts at bit `i`, in the direction `d`. Does `p` have a line before the opponent can
complete this one? By then the cells below it are taken, and `p` has answered on top of those in `low`. -/
noncomputable def late (h mine low d i : Nat) : Bool :=
  let below := (under h i |. under h (Nat.add i d)) |.
    (under h (Nat.add i (Nat.mul 2 d)) |. under h (Nat.add i (Nat.mul 3 d)))
  four h (mine |. ((low &. below) <<. 1))

/-- Does `f` hold for each bit of `s`, at most `n`? -/
noncomputable def every (f : Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun s => Nat.beq s 0)
    (fun _ more s => pick (Nat.beq s 0) true <|
      both (f (Nat.log2 s)) (more (s ^. Nat.pow 2 (Nat.log2 s)))) n

/-- Does the plan with the pairs in `q` work, with the opponent to move? The opponent gets the cells `low` for sure
and one cell of each pair, so a line has to contain a whole pair, or it has to be late. `p` gets the cells above `low` and
the other cell of each pair. If `p` has to win, that gives a line, or either cell of the first pair does. A column
where `p` completes a line goes no further. -/
noncomputable def plan (w h : Nat) (win : Bool) (mine opp next q : Nat) : Bool :=
  withPairs h next (Nat.succ w) q 0 fun cells =>
  let go := rows h (Nat.sub h 2) w
  let go := go ^. (go &. (winning h mine >>. 1))
  let low := lowers go (Nat.div (Nat.sub h 1) 2) (after next cells &. rows h h w)
  let top := rows h (Nat.sub h 1) w
  let theirs := (opp |. cells) |. low
  let ours := mine |. (low <<. 1)
  both (Nat.beq (low |. top) top) <|
  both (Nat.beq (low &. (low <<. 1)) 0) <|
  both (Bool.not (hit 1 theirs)) <|
  both (blocked h next (Nat.add h 1) (every (late h mine low (Nat.add h 1)) 64) (Nat.succ w) q (linesIn (Nat.add h 1) theirs)) <|
  both (blocked h next (Nat.add h 2) (every (late h mine low (Nat.add h 2)) 64) (Nat.succ w) q (linesIn (Nat.add h 2) theirs)) <|
  both (blocked h next h (every (late h mine low h) 64) (Nat.succ w) q (linesIn h theirs)) <|
  pick win (pick (four h ours) true <| both (some? q) <|
    both (four h (ours |. landing h next (Nat.mod q 32)))
      (four h (ours |. landing h next (Nat.mod (Nat.div q 32) 32)))) true

/-- Can the opponent not win any more, whatever the number of cells left? Each line that's still open for them
has to contain a whole pair, for the pairs in `q`. -/
noncomputable def safe (w h : Nat) (mine next q : Nat) : Bool :=
  withPairs h next (Nat.succ w) q 0 fun _ =>
  let theirs := rows h h w ^. mine
  both (Bool.not (hit 1 theirs)) <|
  both (blocked h next (Nat.add h 1) (fun s => Nat.beq s 0) (Nat.succ w) q (linesIn (Nat.add h 1) theirs)) <|
  both (blocked h next (Nat.add h 2) (fun s => Nat.beq s 0) (Nat.succ w) q (linesIn (Nat.add h 2) theirs))
    (blocked h next h (fun s => Nat.beq s 0) (Nat.succ w) q (linesIn h theirs))

/-! ### Steady columns

`p` answers on top. When that's impossible because the column is full, `p` has to move out of turn, and from then on the
opponent gets the other cells of the column where that happened. But in some columns, the steady ones, `p` never has to do
that. The opponent can't fill them, because the number of empty cells is even or because `p` completes a line there first, and
the number of empty cells in all other columns is even. A single column can also be steady if the opponent can fill it.
[Connect4/Steady.lean](Steady.lean) has the details. -/

/-- Are there four bits of `n`, each `d` after the one before, with a bit of `v` among them? -/
noncomputable def through (d n v : Nat) : Bool :=
  let n₂ := n &. (n >>. d)
  let v₂ := v |. (v >>. d)
  some? (n₂ &. (n₂ >>. Nat.add d d) &. (v₂ |. (v₂ >>. Nat.add d d)))

/-- Every second one of `n` cells, down from the highest. -/
noncomputable def odds (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n x => (Nat.sub (Nat.pow 2 (Nat.succ n)) 1) ^. x) n

/-- The cells with an even number of cells above them in their column. -/
noncomputable def stripes (h w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c x => x |. (odds h <<. Nat.mul c (Nat.add h 1))) w

/-- Is column `x` one of those in `c`, a number with one bit for each column? -/
noncomputable def picked (c x : Nat) : Bool := Nat.beq (Nat.mod (c >>. x) 2) 1

/-- The cells of the columns in `c`. -/
noncomputable def among (h c w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun x a => Bool.rec a (a |. column h h x) (picked c x)) w

/-- Is the number of empty cells in all columns but those in `c` even? `odd` has a bit in each column with an odd number of them. -/
noncomputable def evenly (h odd c w : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun x r => Bool.rec (Bool.xor r (some? (odd &. column h h x))) r (picked c x)) w

/-- Does `p` reach the goal by answering on top, with the steady columns in `c`? The opponent gets every second empty cell of a steady column, up
to where `p` completes a line, and perhaps every cell of the others. If they have a line there, all its discs have to be on
discs of `p`. If `p` has to win, the cells that `p` gets in the steady columns have to give a line. -/
noncomputable def steady (w h : Nat) (win : Bool) (mine opp next c : Nat) : Bool :=
  let room := next &. rows h h w
  let free := rows h h w ^. (mine |. opp)
  let cells := among h c w
  let go := rows h (Nat.sub h 2) w
  let low := lowers (go ^. (go &. (winning h mine >>. 1))) (Nat.div (Nat.sub h 1) 2) room &. cells
  let top := rows h (Nat.sub h 1) w
  let theirs := opp |. (low |. (free ^. (free &. cells)))
  let loose := (opp |. room) ^. ((opp |. room) &. (mine <<. 1))
  both (evenly h (room &. stripes h w) c w) <|
  both (Bool.or (both (Bool.not win) (Nat.beq c (Nat.pow 2 (Nat.log2 c)))) (Nat.beq (low |. top) top)) <|
  both (pick win (four h (mine |. (low <<. 1))) true) <|
  both (Nat.beq (((room &. (opp <<. 1)) &. (opp <<. 2)) &. (opp <<. 3)) 0) <|
  both (Bool.not (through (Nat.add h 1) theirs loose)) <|
  both (Bool.not (through (Nat.add h 2) theirs loose)) (Bool.not (through h theirs loose))

/-! ### Two columns that switch

In two columns with an odd number of empty cells, `i` and `j`, every disc is answered on top until the opponent fills
one of them. That disc is answered in the other column, and from then on the opponent gets the other cells there.
[Connect4/Switch.lean](Switch.lean) has the details. The columns are the first pair in `q`. -/

/-- The empty cells of a column that the opponent gets if there's no switch in it. -/
noncomputable def firsts (h next c : Nat) : Nat :=
  let e := column h h c
  (e ^. (e &. under h (Nat.log2 (landing h next c)))) &. (odds h <<. Nat.mul c (Nat.add h 1))

/-- The other empty cells. -/
noncomputable def seconds (h next c : Nat) : Nat :=
  let e := column h h c
  let f := e ^. (e &. under h (Nat.log2 (landing h next c)))
  f ^. (f &. (odds h <<. Nat.mul c (Nat.add h 1)))

/-- `x` if `c`, else nothing. -/
noncomputable def cellsIf (c : Bool) (x : Nat) : Nat := Bool.rec 0 x c

/-- A line of the opponent starts at bit `i`, in the direction `d`. It does no harm if it has cells of `si` and of
`sj`, because there's a switch in only one of the two columns. Or if `p` has a line before it's complete. -/
noncomputable def lateSwitch (h mine low fi si fj sj d i : Nat) : Bool :=
  let line := (Nat.pow 2 i |. Nat.pow 2 (Nat.add i d)) |.
    (Nat.pow 2 (Nat.add i (Nat.mul 2 d)) |. Nat.pow 2 (Nat.add i (Nat.mul 3 d)))
  let below := (under h i |. under h (Nat.add i d)) |.
    (under h (Nat.add i (Nat.mul 2 d)) |. under h (Nat.add i (Nat.mul 3 d)))
  let ti := some? (line &. si)
  let tj := some? (line &. sj)
  pick (both ti tj) true <|
    four h (((mine |. (((low |. (cellsIf (Bool.not ti) fi |. cellsIf (Bool.not tj) fj)) &. below) <<. 1)) |.
      cellsIf tj si) |. cellsIf ti sj)

/-- Does `p` have a line at the end, wherever the switch is in the column with the cells `f` and `s`? -/
noncomputable def lineAnyway (h ours f s other : Nat) : Bool :=
  every (fun k => four h ((ours |. other) |. ((s &. under h k) |. (f ^. (f &. under h k))))) h f

/-- Does a plan with a switch work? -/
noncomputable def switches (w h : Nat) (win : Bool) (mine opp next q : Nat) : Bool :=
  both (some? q) <|
  withPairs h next (Nat.succ w) q 0 fun cells =>
  let i := Nat.mod q 32
  let j := Nat.mod (Nat.div q 32) 32
  let q' := Nat.div q 1024
  let fi := firsts h next i
  let si := seconds h next i
  let fj := firsts h next j
  let sj := seconds h next j
  let go := rows h (Nat.sub h 2) w
  let go := go ^. (go &. (winning h mine >>. 1))
  let start := after next cells &. rows h h w
  let start := start ^. (start &. (column h h i |. column h h j))
  let low := lowers go (Nat.div (Nat.sub h 1) 2) start
  let top := rows h (Nat.sub h 1) w
  let theirs := ((opp |. cells) |. low) |. (fi |. fj)
  let all := theirs |. (si |. sj)
  let ours := mine |. (low <<. 1)
  both (some? (landing h next i &. fi)) <|
  both (some? (landing h next j &. fj)) <|
  both (Nat.beq (low |. top) top) <|
  both (Nat.beq (low &. (low <<. 1)) 0) <|
  both (Bool.not (hit 1 theirs)) <|
  both (blocked h next (Nat.add h 1) (every (lateSwitch h mine low fi si fj sj (Nat.add h 1)) 64) w q'
    (linesIn (Nat.add h 1) all)) <|
  both (blocked h next (Nat.add h 2) (every (lateSwitch h mine low fi si fj sj (Nat.add h 2)) 64) w q'
    (linesIn (Nat.add h 2) all)) <|
  both (blocked h next h (every (lateSwitch h mine low fi si fj sj h) 64) w q' (linesIn h all)) <|
  pick win (pick (four h ours) true <| both (lineAnyway h ours fi si sj) (lineAnyway h ours fj sj si)) true

/-! ### Groups of columns with a game of their own

Take up to three columns. Whenever the opponent drops a disc into one of them, `p` answers in one of them, too, and everywhere else `p` answers on
top. `duel` plays the game in such a group, with all moves of the opponent, until answering on top does the rest there as well. It's enough that the
opponent never gets the whole part that a line has in one of the groups. [Connect4/Duel.lean](Duel.lean) and [Connect4/Groups.lean](Groups.lean) have
the proof.

The answers are given as a number `t`, so nothing has to be tried. Each step reads its part of `t` and hands on what's left, plus one. The result `0`
means that something is wrong.

`ob` and `pb` are the discs that were dropped into the group by the opponent and by `p`, `nx` are the cells where the next discs land,
and `W` has cells where a disc of `p` completes a line. -/

/-- `if c then t else e`, for numbers. -/
noncomputable def pickNat (c : Bool) (t e : Nat) : Nat := Bool.rec e t c

/-- Go on with what's left, unless something is wrong. -/
noncomputable def andThen (r : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun t _ => f t) r

/-- `p` answers in the column with the cells `col`: that wins, or the game goes on. If it wins, the opponent's discs have to be `clear`. -/
noncomputable def answerIn (clear : Bool) (more : Nat → Nat → Nat → Nat) (W pb nx t col : Nat) : Nat :=
  let y := nx &. col
  pickNat (Nat.beq y 0) 0 <| pickNat (some? (W &. y)) (pickNat clear (Nat.succ t) 0)
    (more (pb |. y) ((nx ^. y) |. ((y <<. 1) &. col)) t)

/-- The opponent moves in the column with the cells `col`. -/
noncomputable def moveIn (clear : Nat → Bool) (answer : Nat → Nat → Nat → Nat) (W ob nx col t : Nat) : Nat :=
  let m := nx &. col
  pickNat (Nat.beq m 0) (Nat.succ t) <|
    let u := (m <<. 1) &. col
    pickNat (some? (W &. u)) (pickNat (clear (ob |. m)) (Nat.succ t) 0) (answer (ob |. m) ((nx ^. m) |. u) t)

/-- One of three columns. -/
noncomputable def oneOf (a b c k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun k _ => Nat.rec (motive := fun _ => Nat) b (fun _ _ => c) k) k

/-- What the opponent gets if `p` answers on top from here on. A column where `p` completes a line goes no further. -/
noncomputable def onTop (w h W nx : Nat) : Nat :=
  let go := rows h (Nat.sub h 2) w
  lowers (go ^. (go &. (W >>. 1))) (Nat.div (Nat.sub h 1) 2) nx

/-- `p` has an answer to all moves of the opponent, for at most `n` rounds. `clear` has to hold for the opponent's discs, `last` for those of
`p` at the end, and `win` can bring `W` up to date. If the next bit of `t` is 1, `p` answers on top from here on. -/
noncomputable def duel (w h : Nat) (clear last : Nat → Bool) (win : Nat → Nat → Nat) (a b c n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ _ => 0)
    (fun _ more ob pb nx W t =>
      pickNat (Nat.beq (Nat.mod t 2) 1)
        (let l := onTop w h W nx
         let top := rows h (Nat.sub h 1) w
         pickNat (both (Nat.beq (l |. top) top) (both (clear (ob |. l)) (last (pb |. (l <<. 1))))) (Nat.succ (Nat.div t 2)) 0) <|
      pickNat (Nat.beq nx 0) 0 <|
      let answer := fun o nx t =>
        answerIn (clear o) (fun pb' nx' t => more o pb' nx' (win pb' W) t) W pb nx (Nat.div t 4) (oneOf a b c (Nat.mod t 4))
      andThen (moveIn clear answer W ob nx a (Nat.div t 2)) fun t =>
      andThen (moveIn clear answer W ob nx b t) fun t => moveIn clear answer W ob nx c t) n

/-- The opponent has the cells `x`. Do they have none of the lines that start in `a`, in the direction `d`? -/
noncomputable def noLine (d x a : Nat) : Bool := pick (Nat.beq a 0) true (Nat.beq (linesIn d x &. a) 0)

/-- The same for all directions. -/
noncomputable def harmless (h a₁ a₂ a₃ a₄ x : Nat) : Bool :=
  both (noLine 1 x a₁) <| both (noLine (Nat.add h 1) x a₂) <| both (noLine (Nat.add h 2) x a₃) (noLine h x a₄)

/-- The lines of `s` that a group with the empty cells `f` takes care of: all that go through one of them if `first` is 1, and if it's 0, only those
that go through no `later` group. -/
noncomputable def takes (d s f later first : Nat) : Nat :=
  let a := s &. linesAt d f
  Nat.rec (motive := fun _ => Nat) (a ^. (a &. linesAt d later)) (fun _ _ => a) first

/-- The game in a group with the empty cells `f`, in the columns with the cells `a`, `b` and `c`. If `need` is 1, `p` has to have a line at the end, and
if `renew` is 1, the cells where `p` wins are brought up to date after each answer. -/
noncomputable def groupGame (w h mine ours next theirs a b c f a₁ a₂ a₃ a₄ need renew t : Nat) : Nat :=
  duel w h (fun ob => harmless h a₁ a₂ a₃ a₄ ((theirs ^. f) |. ob))
    (fun pb => Nat.rec (motive := fun _ => Bool) true (fun _ _ => four h (ours |. pb)) need)
    (fun pb W => Nat.rec (motive := fun _ => Nat) W (fun _ _ => winning h (mine |. pb)) renew) a b c (Nat.mul 2 h) 0 0
    (next &. f) (winning h mine) t

/-- The cells of a group, whose columns are the first 15 bits of `q`. -/
noncomputable def groupCells (h q : Nat) : Nat :=
  (column h h (Nat.mod q 32) |. column h h (Nat.mod (Nat.div q 32) 32)) |. column h h (Nat.mod (Nat.div q 1024) 32)

/-- The cells of all groups in `q`. Each of them has 20 bits, and 20 bits that are 0 come after the last one. -/
noncomputable def allCells (h n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ more q => Bool.rec (groupCells h q |. more (Nat.div q 1048576)) 0 (Nat.beq (Nat.mod q 1048576) 0)) n

/-- What comes after the groups: the answers for their games. -/
noncomputable def afterGroups (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ more q => Bool.rec (more (Nat.div q 1048576)) (Nat.div q 1048576) (Nat.beq (Nat.mod q 1048576) 0)) n

/-- Check the groups in `q`, one after the other. `later` has the empty cells of those that are left, and `s₁` to `s₄` the lines that no group has
taken care of yet. `rest` has to hold for the lines at the end. If `won` is false, some group has to end with a line for `p`. -/
noncomputable def eachGroup (w h mine ours free next theirs : Nat) (rest : Nat → Nat → Nat → Nat → Bool) (n : Nat) :
    Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool → Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ _ _ _ _ => false)
    (fun _ more q later won s₁ s₂ s₃ s₄ t =>
      pick (Nat.beq (Nat.mod q 1048576) 0) (both won (rest s₁ s₂ s₃ s₄)) <|
      let e := Nat.div q 32768
      let f := free &. groupCells h q
      let after := later ^. f
      let a₁ := takes 1 s₁ f after 1
      let a₂ := takes (Nat.add h 1) s₂ f after (Nat.mod e 2)
      let a₃ := takes (Nat.add h 2) s₃ f after (Nat.mod (Nat.div e 2) 2)
      let a₄ := takes h s₄ f after (Nat.mod (Nat.div e 4) 2)
      let need := Nat.mod (Nat.div e 8) 2
      both (Nat.beq (later &. groupCells h q) f) <|
      Nat.rec (motive := fun _ => Bool) false
        (fun t _ => more (Nat.div q 1048576) after (Bool.or won (Nat.beq need 1)) (s₁ ^. a₁) (s₂ ^. a₂) (s₃ ^. a₃) (s₄ ^. a₄) t)
        (groupGame w h mine ours next theirs (column h h (Nat.mod q 32)) (column h h (Nat.mod (Nat.div q 32) 32))
          (column h h (Nat.mod (Nat.div q 1024) 32)) f a₁ a₂ a₃ a₄ need (Nat.mod (Nat.div e 16) 2) t)) n

/-- Does the plan with the groups in `q` work? -/
noncomputable def groups (w h : Nat) (win : Bool) (mine opp next q : Nat) : Bool :=
  let board := rows h h w
  let cells := allCells h (Nat.succ w) q &. board
  let free := cells ^. (cells &. (mine |. opp))
  let start := next &. board
  let low := onTop w h (winning h mine) (start ^. (start &. cells))
  let top := rows h (Nat.sub h 1) w
  let theirs := (opp |. low) |. free
  let ours := mine |. (low <<. 1)
  both (Nat.beq (low |. top) top) <|
  eachGroup w h mine ours free next theirs
    (fun s₁ s₂ s₃ s₄ => both (every (late h mine low 1) 64 s₁) <| both (every (late h mine low (Nat.add h 1)) 64 s₂) <|
      both (every (late h mine low (Nat.add h 2)) 64 s₃) (every (late h mine low h) 64 s₄))
    (Nat.succ w) q free (Bool.or (Bool.not win) (four h ours))
    (linesIn 1 theirs) (linesIn (Nat.add h 1) theirs) (linesIn (Nat.add h 2) theirs) (linesIn h theirs) (afterGroups (Nat.succ w) q)

/-! ## Tables -/

/-- A search tree of positions. An entry is one number that holds four: `mine`, `opp` and `next` with `n` bits
each, where `n` is `w * (h + 1)`. The next `k` bits say how many bits a reply takes, and above them are the replies, one for each column the
opponent may play: 5 bits for the column of the reply, 3 for its kind, and the rest for the pairs or groups of a plan. -/
inductive Table where
  | entry (x : Nat)
  | split (left : Table) (key : Nat) (right : Table)

/-- One of the numbers in an entry. -/
noncomputable def field (n x k : Nat) : Nat := Nat.mod (x >>. Nat.mul n k) (Nat.pow 2 n)

/-- Is this position in the table? `key` is `mine + next`. -/
noncomputable def Table.find (n : Nat) (t : Table) (key mine opp next : Nat) : Bool :=
  Table.rec (motive := fun _ => Bool)
    (fun x => both (Nat.beq (field n x 0) mine) <|
      both (Nat.beq (field n x 1) opp) (Nat.beq (field n x 2) next))
    (fun _ k _ left right => Bool.rec right left (Nat.ble key k)) t

/-- Does `f` hold for each entry of the table? -/
noncomputable def Table.all (f : Nat → Bool) (t : Table) : Bool :=
  Table.rec (motive := fun _ => Bool) f (fun _ _ _ left right => both left right) t

/-- Move the lowest `w` columns of `x`, one after the other, to the left end of `y`. -/
noncomputable def mirrorOnto (h w : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ y => y)
    (fun _ more x y => more (x >>. Nat.add h 1)
      ((y <<. Nat.add h 1) |. Nat.mod x (Nat.pow 2 (Nat.add h 1)))) w

/-- The mirror image of a set of cells: the `w` columns in the opposite order. -/
noncomputable def mirror (h w x : Nat) : Nat := mirrorOnto h w x 0

/-- Is the reply `q` good? The opponent has just moved, so it's `p`'s turn.
Kinds of replies: `0` leads into the table, `1` leads to the mirror image of a position in the table,
`2` leads to a position with a plan, `3` to one where the opponent can't win any more, because `p` can block
every line that's left, `4` to one with a plan where two columns switch, `5` to one with a plan with groups, and `6` to one where
`p` answers on top and never has to move out of turn in some columns. -/
noncomputable def replyOK (w h : Nat) (win : Bool) (t : Table) (mine opp next q : Nat) : Bool :=
  let n := Nat.mul w (Nat.add h 1)
  let m := landing h next (Nat.mod q 32)
  let mine' := mine |. m
  let next' := after next m
  Nat.rec (motive := fun _ => Bool)
    (both (some? m) (t.find n (Nat.add mine' next') mine' opp next'))
    (fun k _ => Nat.rec (motive := fun _ => Bool)
      (let mm := mirror h w mine'
       let mn := mirror h w next'
       both (some? m) (t.find n (Nat.add mm mn) mm (mirror h w opp) mn))
      (fun k _ => Nat.rec (motive := fun _ => Bool)
        (both (some? m) (plan w h win mine' opp next' (Nat.div q 256)))
        (fun k _ => Nat.rec (motive := fun _ => Bool)
          (both (some? m) (both (Bool.not win) (safe w h mine' next' (Nat.div q 256))))
          (fun k _ => Nat.rec (motive := fun _ => Bool)
            (both (some? m) (switches w h win mine' opp next' (Nat.div q 256)))
            (fun k _ => Nat.rec (motive := fun _ => Bool)
              (both (some? m) (groups w h win mine' opp next' (Nat.div q 256)))
              (fun _ _ => both (some? m) (steady w h win mine' opp next' (Nat.div q 256))) k) k) k) k) k)
    (Nat.mod (Nat.div q 32) 8)

/-- Does `f` hold for each column? -/
noncomputable def columns (f : Nat → Bool) (w : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun c more => both more (f c)) w

/-- Check one position of the table: the opponent can't win at once, and for each of their moves `p`
wins at once or has a good reply. -/
noncomputable def entryOK (w h : Nat) (win : Bool) (k : Nat) (t : Table) (mine opp next replies : Nat) : Bool :=
  let board := rows h h w
  let wins := winning h mine &. board
  both (Nat.beq (winning h opp &. board &. next) 0) <|
  both (pick win (some? (next &. board)) true) <|
  columns (fun c =>
    let m := landing h next c
    pick (Nat.beq m 0) true <|
    let next' := after next m
    pick (some? (wins &. next')) true <|
    replyOK w h win t mine (opp |. m) next'
      (Nat.mod (replies >>. (Nat.mul k c)) (Nat.pow 2 k))) w

/-- Check one entry of the table `t`. The table is good if all its entries are. -/
noncomputable def Table.good (w h : Nat) (win : Bool) (k : Nat) (t : Table) (x : Nat) : Bool :=
  let n := Nat.mul w (Nat.add h 1)
  let r := x >>. Nat.mul n 3
  entryOK w h win (Nat.mod r (Nat.pow 2 k)) t (field n x 0) (field n x 1) (field n x 2) (r >>. k)

/-- Does `t` have the position after the first player's disc in column `c`? -/
noncomputable def Table.first (w h c : Nat) (t : Table) : Bool :=
  let m := landing h (rows h 1 w) c
  let next := after (rows h 1 w) m
  both (some? m) (t.find (Nat.mul w (Nat.add h 1)) (Nat.add m next) m 0 next)

/-- Does `t` have the empty board, for the second player? -/
noncomputable def Table.second (w h : Nat) (t : Table) : Bool :=
  let next := rows h 1 w
  t.find (Nat.mul w (Nat.add h 1)) next 0 0 next

/-- The kernel checks a large table part by part, which saves memory. -/
theorem Table.all_split {f : Nat → Bool} {l r : Table} {k : Nat} (hl : l.all f = true)
    (hr : r.all f = true) : (Table.split l k r).all f = true :=
  both_iff.2 ⟨hl, hr⟩

end Connect4
