# Connect Four in Lean

The rules of Connect Four in [Lean 4](https://lean-lang.org), and proofs of who wins when both players
play as well as they can: for the board you can buy, for many others, and for whole families of boards at once,
like every board with up to five columns, or every board with two rows and at least 22 columns.

```lean
/-- The board you can buy, seven columns and six rows: the first player wins. -/
theorem board_7x6 : FirstWins 7 6
```

Lean's kernel checks everything. There is no `native_decide`, so no compiler has to be trusted: the
theorems rest on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`, and on
nothing else.

It's written and built with [slean](https://github.com/vjeux/slean), a Lean 4 toolchain in Rust. The official
Lean 4.36.0 has checked version 1.1.0 of this repository too, but not what has come after it.

## What is proved

**Every board has a winner, or it's a draw.** For any number of columns and rows, exactly one of these
holds: the first player can always win, the second player can always win, or each of them can make sure not
to lose.

```lean
theorem exactly_one_outcome (w h : Nat) :
    (FirstWins w h ∧ ¬SecondWins w h ∧ ¬Draw w h) ∨
    (¬FirstWins w h ∧ SecondWins w h ∧ ¬Draw w h) ∨
    (¬FirstWins w h ∧ ¬SecondWins w h ∧ Draw w h)
```

**With up to five columns it's a draw,** however high the board is.

```lean
theorem draw_up_to_five_columns {w h : Nat} (hw : w ≤ 5) : Draw w h
```

**With one row it's a draw,** however wide the board is.

```lean
theorem draw_one_row (w : Nat) : Draw w 1
```

**With two rows it's a draw up to 13 columns, and from 22 columns on the second player wins.** The boards in
between aren't settled here, but the first player can't win on any of them.

```lean
theorem draw_two_rows {w : Nat} (hw : w ≤ 13) : Draw w 2
theorem second_wins_two_rows {w : Nat} (hw : 22 ≤ w) : SecondWins w 2
theorem not_firstWins_two_rows (w : Nat) : ¬FirstWins w 2
```

**With three rows** only one player can possibly win: the second one if the number of columns is even, and the
first one if it's odd. Up to ten columns it's a draw.

```lean
theorem not_firstWins_low {w h : Nat} (h3 : h ≤ 3) (he : w * h % 2 = 0) : ¬FirstWins w h
theorem not_secondWins_low {w h : Nat} (h3 : h ≤ 3) (ho : w * h % 2 = 1) : ¬SecondWins w h
```

**Which of the three it is on other boards,** as far as it's proved here (`1` the first player wins, `2` the
second player wins, `=` a draw):

| rows ↓ columns → | 1 to 5 | 6 | 7 | 8 | 9 | 10 | 11 to 13 | 14 to 21 | 22 and more |
|---|---|---|---|---|---|---|---|---|---|
| **1** | = | = | = | = | = | = | = | = | = |
| **2** | = | = | = | = | = | = | = | | 2 |
| **3** | = | = | = | = | = | = | | | |
| **4** | = | 2 | = | 2 | 2 | 2 * | | | |
| **5** | = | = | = | 1 | 1 * | | | | |
| **6** | = | 2 | **1** | 2 * | | | | | |
| **7** | = | 1 | = * | | | | | | |
| **8** | = | 2 | | | | | | | |
| **9** | = | 1 | | | | | | | |
| **10 and more** | = | | | | | | | | |

An empty cell isn't proved here. The four boards with a `*` take longer, so `lake build` leaves them out.

## The pattern

[John Tromp](https://tromp.github.io/c4/c4.html) and
[Christophe Steininger](https://github.com/ChristopheSteininger/c4) have computed who wins on many more
boards, with 4 to 12 columns and 4 to 13 rows. The proofs here agree with their tables, and all together it
looks like this:

- **Up to five columns: a draw.** That's proved, see above.
- **One row: a draw.** That's proved, too.
- **Two rows: a draw, until the board gets very wide.** From 22 columns on, the second player wins. We found no
  trace of this in the literature. On an endless board Connect Four is a draw
  ([Yamaguchi, Yamaguchi, Tanaka and Kaneko](https://doi.org/10.1007/978-3-642-31866-5_18), 2012). A wide board
  is different because it runs out of cells: in the end the first player has to make a move they'd rather not
  make, and the second player's strategy here waits for that.
- **Three rows: a draw** on every board that was solved. Whether that changes on wider boards, too, is open.
- **Six columns:** the second player wins if the number of rows is even and at least 4, and the first player
  if it's odd and at least 7. Five rows are a draw.
  [wugang6812](https://github.com/wugang6812/six-column-connect-four) has proved all this for every height.
- **Seven columns:** the first player wins with 6, 8 and 10 rows, and it's a draw with 4, 5, 7 and 9 rows.
- **Eight columns or more, four rows or more: somebody always wins.** It's the second player if the number of
  rows is even, and the first player if it's odd. There's one known exception: with ten columns and six rows
  the first player wins.

The last two are only what the solved boards look like. As the boards with two rows show, a pattern like that
can end.

## What you have to trust

One file: [Connect4/Rules.lean](Connect4/Rules.lean), 141 lines with the comments. It says what a board is,
where a disc lands, what four in a row means, how a game between two strategies goes, and what it means
that a player can always win. If you agree that this is Connect Four, the rest is Lean's business.

```lean
/-- The first player has a strategy that wins whatever the second player does. -/
def FirstWins (w h : Nat) : Prop :=
  ∃ s₁, ∀ s₂, play w h s₁ s₂ = .wins .first
```

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/vjeux/slean-connect4
cd slean-connect4
lake build
lake env lean Audit.lean
```

`lean-toolchain` names the version of slean, and elan fetches it. The build takes three minutes if each board
gets a processor of its own, and about twenty minutes on a single one. The standard board alone takes
40 seconds (`lake build Boards.B7x6`). The last command prints the axioms.

The four boards with a `*` have to be asked for. They take 6 to 19 minutes each:

```
lake build Large
lake env lean AuditLarge.lean
```

## How it works

You can't try all games: the standard board has 4,531,985,219,092 positions. But to show that the first
player wins it's enough to know one good answer to everything the second player might do, and most
positions don't have to be played to the end.

**Answer on top.** Wherever your opponent drops a disc, drop yours on it. Then it's known who gets which
cell, and one look at the two sets of cells tells how the game will end. If the opponent gets no line of
four this way, and you do, nothing else needs to be checked. A plan like that may have one exception: the
first disc in one of two chosen columns is answered in the other one. [Connect4/Plan.lean](Connect4/Plan.lean)
proves that such plans work.

**A strategy** is a table of positions with an answer to each move of the opponent. For the standard board
it has 65,203 positions, and in each other one a plan takes over. As text it's 176,775 digits, each of them
a column: [strategies/7x6-first-wins.txt](strategies/7x6-first-wins.txt).

**The checker** ([Connect4/Checker.lean](Connect4/Checker.lean)) goes through the table and makes sure that
every answer leads to a win, to a plan, or to another position of the table.
[Connect4/Soundness.lean](Connect4/Soundness.lean) proves that a table which passes is a strategy that
works. Boards are numbers there, with one bit for each cell, because that's what the kernel computes with
quickly.

**All heights at once.** With up to three columns, answering on top is enough not to lose. With four and
five, a table says what to do in the lowest `k` rows of a board with `k`, `k + 2`, `k + 4` or any such number
of rows, and above them the answer goes on top again. There's one thing to know about the upper part of a
column: whether an odd number of cells is left in it. Then the opponent can take the last one, and the
answer has to go into another column. [Connect4/TallChecker.lean](Connect4/TallChecker.lean) proves that a
table which passes keeps its player from losing on all these boards. The largest one has 160,330 positions,
and it's for the second player on five columns and 9, 11, 13 and so on rows.

**All widths at once.** On a board with at most three rows all lines are horizontal, and a player can do most
of the work in a *window* of a few neighbouring columns. Outside of it the columns go in pairs of neighbours,
and a disc in one of them is answered in the other. So the opponent never gets two discs side by side in a
pair, and no line of theirs can leave the window by more than one cell.
[Connect4/Wide.lean](Connect4/Wide.lean) proves that a win in the window is a win on the whole board, however
wide it is. With two rows the second player wins in a window of 11 columns if the first disc of the game is
somewhere else. Two more windows, of 12 and of 13 columns, take care of first discs near the middle.

**The search** ([Search/](Search/)) finds the strategies. It's a proof-number search, also in Lean, and
nothing depends on it being right. For small boards you don't even need a file:

```lean
theorem board_6x4 : SecondWins 6 4 := by connect4
```

This looks for a strategy while Lean reads the file, and the kernel checks what it found. To write a
strategy down, for one board, for the heights 9, 11, 13 and so on, or for a window of 11 columns:

```
lake exe solve 7 6 first win strategies/7x6-first-wins.txt
lake exe solve 5 9up second draw strategies/5x9up-second-draws.txt
lake exe solve window 11 outside 5 strategies/window-11.txt
```

## What was known

- James D. Allen and Victor Allis solved the standard board in 1988, independently of each other. The two
  plans above are the first rules in [Allis's thesis](https://tromp.github.io/c4/connect4_thesis.pdf),
  "claimeven" and "baseinverse".
- [John Tromp](https://tromp.github.io/c4/c4.html) computed who wins on all boards with columns + rows ≤ 15,
  and on 8×8. [Christophe Steininger](https://github.com/ChristopheSteininger/c4) went on to
  columns + rows = 16 and some larger ones.
- For boards with [five](https://github.com/wugang6812/five-column-connect-four) and
  [six](https://github.com/wugang6812/six-column-connect-four) columns and any number of rows, there are Lean
  proofs by wugang6812, and for the standard board there's a program with a proof in Rattle by
  [raid-teyar](https://github.com/raid-teyar/connect-four-proof).

## License

Apache 2.0
