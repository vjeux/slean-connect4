import Connect4.Position

/-!
# The checker

A strategy is a table of positions, all with the opponent to move, and for each move of the opponent a
reply. The checker looks at one position after the other and makes sure that whatever the opponent does,
the reply leads to a win, to another position of the table (or to its mirror image), or to a position
where a *plan* settles the rest of the game.

A plan is "answer on top": wherever the opponent drops a disc, drop yours on it. Then it's known who gets
which cell, and one look at the two sets of cells tells how the game ends. A plan may except one pair
of columns: the first time the opponent plays in one of them, answer in the other.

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

/-- Opponent gets `theirs`, `p` gets `ours`: the opponent has no line, and `p` has one if we need it. -/
noncomputable def settled (h : Nat) (win : Bool) (theirs ours : Nat) : Bool :=
  both (Bool.not (four h theirs)) (pick win (four h ours) true)

/-- Does the plan work, with the opponent to move? `a` and `b` are the landing cells of the two excepted
columns, or both `0` if there are none. A column where `p` completes a line goes no further. -/
noncomputable def plan (w h : Nat) (win : Bool) (mine opp next a b : Nat) : Bool :=
  let go := rows h (Nat.sub h 2) w
  let go := go ^. (go &. (winning h mine >>. 1))
  let low := lowers go (Nat.div (Nat.sub h 1) 2) (after (after next a) b &. rows h h w)
  let top := rows h (Nat.sub h 1) w
  both (Nat.beq (low |. top) top) <|
  both (Nat.beq (low &. (low <<. 1)) 0) <|
  both (settled h win (opp |. a |. low) (mine |. b |. (low <<. 1)))
    (settled h win (opp |. b |. low) (mine |. a |. (low <<. 1)))

/-! ## Tables -/

/-- A search tree of positions. An entry is one number that holds four: `mine`, `opp` and `next` with `n` bits
each, where `n` is `w * (h + 1)`, and above them the replies, with 18 bits for each column the opponent may
play: 5 for the column of the reply, 3 for its kind, and 5 for each of two excepted columns. -/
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
`2` leads to a position with a plan, and after `3` the opponent can't complete a line any more, even
with all the cells that are left. -/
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
        (let ca := Nat.mod (Nat.div q 256) 32
         let cb := Nat.div q 8192
         let a := landing h next' ca
         let b := landing h next' cb
         both (some? m) <|
         both (pick (Nat.beq a 0) (Nat.beq b 0) (both (some? b) (Bool.not (Nat.beq ca cb)))) <|
         plan w h win mine' opp next' a b)
        (fun _ _ => both (some? m) (both (Bool.not win) (Bool.not (four h (rows h h w ^. mine'))))) k) k)
    (Nat.mod (Nat.div q 32) 8)

/-- Does `f` hold for each column? -/
noncomputable def columns (f : Nat → Bool) (w : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun c more => both more (f c)) w

/-- Check one position of the table: the opponent can't win at once, and for each of their moves `p`
wins at once or has a good reply. -/
noncomputable def entryOK (w h : Nat) (win : Bool) (t : Table) (mine opp next replies : Nat) : Bool :=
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
      (Nat.mod (replies >>. (Nat.mul 18 c)) 262144)) w

/-- Check one entry of the table `t`. The table is good if all its entries are. -/
noncomputable def Table.good (w h : Nat) (win : Bool) (t : Table) (x : Nat) : Bool :=
  let n := Nat.mul w (Nat.add h 1)
  entryOK w h win t (field n x 0) (field n x 1) (field n x 2) (x >>. Nat.mul n 3)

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
