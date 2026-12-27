# Connect Four in Lean

The rules of Connect Four in [Lean 4](https://lean-lang.org), and proofs of who wins when both players
play as well as they can: for the board you can buy, for many others, and for whole families of boards at once,
like every board with up to six columns, every board with seven columns and an even number of rows, every board with two rows, and boards
that never end. Every board size in the
published tables has a proof here, and so do thirteen larger ones: 7×11, 7×12, 7×13, 8×10, 8×11, 8×12, 9×8, 9×9, 9×10, 10×7, 11×6,
12×5 and 13×4.

![Who wins on each board size, from 4 to 12 columns and 4 to 12 rows, and how many positions the strategy has](assets/boards.png)

The number in a disc says how many positions the winner's strategy has, or both players' strategies together if it's a draw.
A white ring marks a board that, as far as we know, nobody had solved before.

```lean
/-- The board you can buy, seven columns and six rows: the first player wins. -/
theorem board_7x6 : FirstWins 7 6
```

Lean's kernel checks everything. There is no `native_decide`, so no compiler has to be trusted: the
theorems rest on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`, and on
nothing else.

It's written and built with [slean](https://github.com/vjeux/slean), a Lean 4 toolchain in Rust. The official
Lean 4.36.0 has checked version 1.1.0 of this repository too, but not what has come after it.

If you want to go on from here, start with [what we learned](docs/notes.md) and the [programs](tools/) that found the strategies.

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

**With six columns** it's a draw with 1, 2, 3 or 5 rows. On every other board with six columns somebody wins, however high it is: the
second player if the number of rows is even, and the first player if it's odd.

```lean
theorem six_columns (h : Nat) :
    ((h ≤ 3 ∨ h = 5) ∧ Draw 6 h) ∨
    (4 ≤ h ∧ h % 2 = 0 ∧ SecondWins 6 h) ∨
    (7 ≤ h ∧ h % 2 = 1 ∧ FirstWins 6 h)
```

**With one row it's a draw,** however wide the board is.

```lean
theorem draw_one_row (w : Nat) : Draw w 1
```

**With two rows it's a draw up to 16 columns, and from 17 columns on the second player wins.** That's all the
boards with two rows.

```lean
theorem two_rows (w : Nat) : (w ≤ 16 ∧ Draw w 2) ∨ (17 ≤ w ∧ SecondWins w 2)
```

**With three rows** only one player can possibly win: the second one if the number of columns is even, and the
first one if it's odd. Up to 12 columns it's a draw.

```lean
theorem not_firstWins_low {w h : Nat} (h3 : h ≤ 3) (he : w * h % 2 = 0) : ¬FirstWins w h
theorem not_secondWins_low {w h : Nat} (h3 : h ≤ 3) (ho : w * h % 2 = 1) : ¬SecondWins w h
```

**Without an end it's a draw.** The board can go on for ever to one side or to both, with any number of rows or
without a top, or it can have any number of columns and no top. A game may go on for ever there, so a draw means
that each player can make sure that the other one never gets four in a row, however long they play.

```lean
theorem draw_plane {height : Option Nat} (h : height ≠ some 0) : Draw (plane height)
theorem draw_halfPlane {height : Option Nat} (h : height ≠ some 0) : Draw (halfPlane height)
theorem draw_tower {w : Nat} (h : 0 < w) : Draw (tower w)
```

**With seven columns and an even number of rows, 6 or more, the first player wins,** however high the board is.

```lean
theorem first_wins_7_even {h : Nat} (hh : 6 ≤ h) (he : h % 2 = 0) : FirstWins 7 h
```

[wugang6812](https://github.com/wugang6812/seven-column-connect-four) proved this first, and two cases of the proof here are theirs: see below. It takes longer, so
`lake build` leaves it out (`lake build Seven`).

**With seven columns and an odd number of rows** the second player can't win, however high the board is. One strategy covers
5, 7, 9 rows and so on: it says what to do in the lowest five rows, and above them the answer goes on top.

```lean
theorem not_secondWins_odd {w h : Nat} (hw : w = 6 ∨ w = 7) (ho : h % 2 = 1) : ¬SecondWins w h
```

**Which of the three it is on other boards,** as far as it's proved here (`1` the first player wins, `2` the
second player wins, `=` a draw):

| rows ↓ columns → | 1 to 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 to 16 | 17 and more |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **1** | = | = | = | = | = | = | = | = | = | = | = |
| **2** | = | = | = | = | = | = | = | = | = | = | 2 |
| **3** | = | = | = | = | = | = | = * | = * | | | |
| **4** | = | 2 | = | 2 | 2 | 2 * | 2 * | 2 * | 2 * | | |
| **5** | = | = | = | 1 | 1 * | 1 * | 1 * | 1 * | | | |
| **6** | = | 2 | **1** | 2 * | 2 * | 1 * | 1 * | | | | |
| **7** | = | 1 | = * | 1 * | 1 * | 1 * | | | | | |
| **8** | = | 2 | 1 * | 2 * | 1 * | | | | | | |
| **9** | = | 1 | = * | 1 * | 1 * | | | | | | |
| **10** | = | 2 | 1 * | 2 * | 1 * | | | | | | |
| **11** | = | 1 | = * | 1 * | | | | | | | |
| **12** | = | 2 | 1 * | 2 * | | | | | | | |
| **13** | = | 1 | = * | | | | | | | | |
| **14, 16, 18, …** | = | 2 | 1 * | | | | | | | | |
| **15, 17, 19, …** | = | 1 | | | | | | | | | |

An empty cell isn't proved here. The boards with a `*` take longer, so `lake build` leaves them out.

## The pattern

[John Tromp](https://tromp.github.io/c4/c4.html) and
[Christophe Steininger](https://github.com/ChristopheSteininger/c4) have computed who wins on many
boards, with 4 to 12 columns and 4 to 13 rows. Each board in their tables has a proof here, with the same result. Thirteen boards here are
larger than those in the tables: 7×11, 7×12, 7×13, 8×10, 8×11, 8×12, 9×8, 9×9, 9×10, 10×7, 11×6, 12×5 and 13×4. All together it looks like
this:

- **Up to five columns: a draw.** That's proved, see above.
- **One row: a draw.** That's proved, too.
- **Two rows: a draw, until the board gets very wide.** From 17 columns on, the second player wins. That's proved,
  and we found no trace of it in the literature.
- **Endless boards: a draw.** That's proved, too.
  [Yamaguchi, Yamaguchi, Tanaka and Kaneko](https://doi.org/10.1007/978-3-642-31866-5_18) had shown it in 2012 for
  boards without an end to the side. A very wide board is different because it runs out of cells: in the end the
  first player has to make a move they'd rather not make.
- **Three rows: a draw** on every board that was solved. Whether that changes on wider boards, too, is open.
- **Six columns:** the second player wins if the number of rows is even and at least 4, and the first player
  if it's odd and at least 7. That's proved, see above.
  [wugang6812](https://github.com/wugang6812/six-column-connect-four) proved it first.
- **Seven columns:** the first player wins if the number of rows is even and at least 6. That's proved, see above.
  [wugang6812](https://github.com/wugang6812/seven-column-connect-four) proved it first. It's a draw with 4, 5, 7, 9, 11 and 13 rows.
  With an odd number of rows the second player can't win. Whether it's a draw or the first player wins there is open from 15 rows on.
- **Eight columns or more, four rows or more: somebody always wins.** It's the second player if the number of
  rows is even, and the first player if it's odd. There are four known exceptions: the first player also wins with ten or
  eleven columns and six rows, and with nine columns and eight or ten rows.

With eight columns or more, and with an odd number of rows on seven, that's only what these boards look like. As the
boards with two rows show, a pattern like that can end.

## What you have to trust

One file: [Connect4/Rules.lean](Connect4/Rules.lean), 141 lines with the comments. (For the endless boards it's the
first half of [Connect4/Endless.lean](Connect4/Endless.lean).) It says what a board is,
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

`lean-toolchain` names the version of slean, and elan fetches it. The build takes a few
minutes, and the standard board alone takes seconds (`lake build Boards.B7x6`). The last command prints the axioms.

The boards with a `*` have to be asked for:

```
lake build Large
lake env lean AuditLarge.lean
```

The largest boards need a lot of time and memory. One board at a time works, too, for example `lake build Large.B8x8`.

And seven columns with any even number of rows:

```
lake build Seven
lake env lean AuditSeven.lean
```

## How it works

You can't try all games: the standard board has 4,531,985,219,092 positions. But to show that the first
player wins it's enough to know one good answer to everything the second player might do, and most
positions don't have to be played to the end.

**Plans.** Many positions don't need a table, because one simple rule plays the rest of the game:

- **Answer on top.** Wherever your opponent drops a disc, drop yours on it. Then it's known who gets which cell, and
  one look at the two sets of cells tells how the game will end.
- **Pairs.** That goes wrong in a column with an odd number of empty cells, because the last one has nothing on top
  of it. So these columns are paired up: the first disc in one of them is answered in the other. The opponent never
  gets both cells of such a pair, so a line with both of them in it is no danger.
- **Switching.** Two columns with an odd number of empty cells can also do without a pair. Answer on top in both of
  them until your opponent fills one, and then drop a disc into the other. From there on the two of you have swapped
  cells in that column ([Connect4/Switch.lean](Connect4/Switch.lean)).
- **Groups.** The strongest rule: take two or three columns and always answer inside them, whatever it takes. All moves of the
  opponent are played out there, until answering on top does the rest. If the opponent can't get their part of a line in one of the
  groups, they can't get the line ([Connect4/Duel.lean](Connect4/Duel.lean), [Connect4/Groups.lean](Connect4/Groups.lean)). The
  first strategy for the standard board had 65,203 positions. Better rules, this one above all, and a search for smaller strategies have brought it down to 2,562.
- **Steady columns.** Answering on top goes wrong when your opponent fills a column, because you have to go somewhere else then. That
  gives away the other cells of the column where you go. But it's no harm if there are columns where you never have to do that, and
  what you get there is enough. An even number of empty cells in all other columns sees to it: whenever your opponent fills one of them,
  there's room in another one ([Connect4/Steady.lean](Connect4/Steady.lean)).
- **Too late.** A line of the opponent does no harm if you have one before they can complete it.
- **Blocking.** If you only want not to lose, it's enough to have a pair in every line the opponent could still get.

[Connect4/Plan.lean](Connect4/Plan.lean) and [Connect4/Soundness.lean](Connect4/Soundness.lean) prove that this works.

**A strategy** is a table of positions with an answer to each move of the opponent. For the standard board it has
2,562 positions, and in each other one a plan takes over. As text it's 40,286 characters: a digit is the column of an answer, and a
capital letter is an answer after which a plan with groups takes over, followed by the groups
([strategies/7x6-first-wins.txt](strategies/7x6-first-wins.txt), and [Search/Strategy.lean](Search/Strategy.lean) explains the format).

**The checker** ([Connect4/Checker.lean](Connect4/Checker.lean)) goes through the table and makes sure that
every answer leads to a win, to a plan, or to another position of the table.
[Connect4/Soundness.lean](Connect4/Soundness.lean) proves that a table which passes is a strategy that
works. Boards are numbers there, with one bit for each cell, because that's what the kernel computes with
quickly.

**Large boards.** The largest table, for 13×4, has nine million positions, and those for 7×13, 12×5 and 9×10 have about three to four million each. Such a table is
in a file of its own, and many files check their share of it side by side
([Connect4/Parts.lean](Connect4/Parts.lean)). The large strategies come from faster programs in C++, which are in [tools/](tools/). That
makes no difference for the proofs, because Lean checks every table in the same way.

**Six columns.** With an even number of rows the second player wins, but not to lose is much easier: they answer on top in the four outer
columns, answer the first disc in the middle in the other middle column, and go on like that. Then every line has a disc of theirs
in it ([Connect4/SixColumns.lean](Connect4/SixColumns.lean)). A program found these rules in 1988, see below.

**All heights at once.** With up to three columns, answering on top is enough not to lose. With four and
five, a table says what to do in the lowest `k` rows of a board with `k`, `k + 2`, `k + 4` or any such number
of rows, and above them the answer goes on top again. There's one thing to know about the upper part of a
column: whether an odd number of cells is left in it. Then the opponent can take the last one, and the
answer has to go into another column. [Connect4/TallChecker.lean](Connect4/TallChecker.lean) proves that a
table which passes keeps its player from losing on all these boards. The largest one has 139,135 positions,
and it's for the second player on five columns and 9, 11, 13 and so on rows.

For a win you also need a line of four on every one of these boards. Either it's in the lowest `k` rows, or it's in the top row: if
your opponent can't fill any of four neighbouring columns, you get the last cell of all four
([Connect4/TallWins.lean](Connect4/TallWins.lean)). And when your opponent fills a column, you give away as little as possible: you drop a
disc into one other column, and only there do they get cells that would have been yours ([Connect4/Turns.lean](Connect4/Turns.lean)). With that, one
table with 19,539 positions for the lowest eight rows wins on six columns and 10, 12, 14 and so on rows, and one with 493,678 positions for the
lowest eleven rows wins with 13, 15, 17 and so on.

**Seven columns, an even number of rows.** The first player starts in the middle column and answers there as long as the second player stays. So the
second player has to leave it some time, after an odd number of discs, or it gets full ([Connect4/Stack.lean](Connect4/Stack.lean)). If they leave it after 1, 3, 5, 7
or 9 discs, one table for each number and each side wins at all heights at once, in the way above ([Seven/](Seven/)). After that the first player needs lines near the top
of the board, and those tables know too little about the upper rows. So the last two cases come from
[wugang6812's proof](https://github.com/wugang6812/seven-column-connect-four), whose files are in [C4W7/](C4W7/), unchanged: the second player leaves the column after 11
discs or more, and the column is full. Their strategies know the lowest rows and the highest ones, and a block of rows between them stands for any even number of rows.
[Seven/Borrowed.lean](Seven/Borrowed.lean) proves that a win under their rules is one under ours, and [Seven/Even.lean](Seven/Even.lean) puts everything together. Those two
cases are the hardest ones: their 57 files written by hand have about 20,100 lines, which is well over half of the Lean written by hand in this proof. Their 18 strategies for
them have 653,092 positions, and our tables for the other cases have 14.5 million.

**All widths at once.** On a board with at most three rows all lines are horizontal, and a player can do most
of the work in a *window* of a few neighbouring columns. Outside of it the columns go in pairs of neighbours,
and a disc in one of them is answered in the other. So the opponent never gets two discs side by side in a
pair, and no line of theirs can leave the window by more than one cell.
[Connect4/Wide.lean](Connect4/Wide.lean) proves that a win in the window is a win on the whole board, however
wide it is. With two rows the second player wins in a window of 11 columns if the first disc of the game is
somewhere else. Four more windows, of 12, 13 and 15 columns, take care of first discs near the middle.

**Boards without an end.** Cut the board into strips of five columns and answer every disc in the strip where it
was dropped. In the three lowest rows of a strip a table says what to do, and above them the answer goes on top. A
line can cross the border between two strips, so for each such line one of the two makes sure that the opponent
doesn't get all of its part. The largest table has 585 positions
([Connect4/Kind.lean](Connect4/Kind.lean), [Boards/Endless.lean](Boards/Endless.lean)).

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

**Larger boards** need more speed. [tools/](tools/) has the programs behind the large strategies: a parallel search in C++, one that makes strategies smaller, and one that looks for
strategies for all heights at once, with instructions. No proof depends on them. [docs/notes.md](docs/notes.md) says what we learned on the way: which ideas worked and which
didn't, how long the searches took, and what's still open.

## What was known

- James D. Allen and Victor Allis solved the standard board in 1988, independently of each other. Answering on top,
  pairs and blocking are rules from [Allis's thesis](https://tromp.github.io/c4/connect4_thesis.pdf). So is the way not to lose on six
  columns with an even number of rows.
- [John Tromp](https://tromp.github.io/c4/c4.html) computed who wins on all boards with columns + rows ≤ 15,
  and on 8×8. [Christophe Steininger](https://github.com/ChristopheSteininger/c4) went on to
  columns + rows = 16 and some larger ones.
- The smallest solution of the standard board that we know is [WeakC4](https://github.com/2swap/WeakC4): 654
  positions, and 72 small diagrams that say how to play on. It's checked by a program that plays every game.
- For boards with [five](https://github.com/wugang6812/five-column-connect-four) and
  [six](https://github.com/wugang6812/six-column-connect-four) columns and any number of rows, there are Lean proofs
  by wugang6812, also for boards with that many columns and no top. That a line can come too late is from there, and so are columns
  that switch. Another proof of theirs covers [seven](https://github.com/wugang6812/seven-column-connect-four) columns with
  every even number of rows from 6 on, and we use a part of it here. For the standard board there's a program with a proof in Rattle by
  [raid-teyar](https://github.com/raid-teyar/connect-four-proof).

## License

MIT. The files in [C4W7/](C4W7/) are from [wugang6812](https://github.com/wugang6812/seven-column-connect-four), and their MIT license is
[there](C4W7/LICENSE).
