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

If you want to go on from here: [what we learned](#what-we-learned), the [open questions](#open-questions) and the [programs](tools/) that found the strategies.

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
boards, with 4 to 12 columns and 4 to 13 rows. Each board in their tables has a proof here, with the same result. Together with the thirteen
larger ones it looks like this:

- **Up to five columns: a draw.** That's proved, see above.
- **One row: a draw.** That's proved, too.
- **Two rows: a draw, until the board gets very wide.** From 17 columns on, the second player wins. That's proved,
  and we found no trace of it in the literature.
- **Endless boards: a draw.** That's proved, too.
  [Yamaguchi, Yamaguchi, Tanaka and Kaneko](https://doi.org/10.1007/978-3-642-31866-5_18) had shown it in 2012 for
  boards without an end to the side. A very wide board is different because it runs out of cells: in the end the
  first player has to make a move they'd rather not make.
- **Three rows: a draw** on every board that was solved.
- **Six columns:** the second player wins if the number of rows is even and at least 4, and the first player
  if it's odd and at least 7. That's proved, see above.
  [wugang6812](https://github.com/wugang6812/six-column-connect-four) proved it first.
- **Seven columns:** the first player wins if the number of rows is even and at least 6. That's proved, see above.
  [wugang6812](https://github.com/wugang6812/seven-column-connect-four) proved it first. It's a draw with 4, 5, 7, 9, 11 and 13 rows.
  With an odd number of rows the second player can't win, however high the board is.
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
  groups, they can't get the line ([Connect4/Duel.lean](Connect4/Duel.lean), [Connect4/Groups.lean](Connect4/Groups.lean)).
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
([Connect4/Parts.lean](Connect4/Parts.lean)).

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

**Larger boards** need more speed. [tools/](tools/) has the programs behind the large strategies, in C++ and with instructions: a parallel search, a program that makes strategies smaller, and a search for
all heights at once. No proof depends on them, because Lean checks every table in the same way.

## What we learned

This is for anyone who wants to go on from here: which ideas helped and how much, which ones didn't, and how long it all took. The numbers are from our own runs, on machines with about 170 threads
(AVX-512) and 200 to 300 GB of memory.

`p` is the player whose strategy we look for, and columns are counted from 0. The *positions* of a strategy are those with the opponent to move that no rule settles. The search keeps two numbers for each
position: `pn` is about how much work it still takes to show that `p` reaches the goal, and `dn` is the same for showing that `p` doesn't. A *node* is one step of the search.

### The rules decide everything

The more positions a rule settles, the smaller the strategy, and the search can stop earlier, too. No trick in the search came close to a new rule. This is how the strategy for the standard board shrank:

| | positions |
|---|---|
| answering on top, with one pair of columns at most | 65,203 |
| any number of pairs, blocking, and lines that come too late | 30,615 |
| two columns that switch | 27,203 |
| the first program that makes strategies smaller | 19,233 |
| groups of columns, and that program again | 3,054 |
| steady columns, and a local search over the choice of answers | 2,562 |

- **Groups are the big lever.** They made strategies 3 to 6 times smaller at once, and another 1.4 to 1.8 times when the answers were chosen with this rule in mind.
- **Groups need a limit.** We allow 300 positions in each. Without a limit, strategies were up to 3% smaller, but a single group could keep Lean busy for many minutes. With 3,000 positions, six small boards got 2 to 13%
  smaller, and Lean took 7 to 13 times as long.
- **Steady columns are made for draws.** They cut draws by 65 to 94% (12×3 from 830,000 positions to 52,000), and wins by 0 to 15%. The second player's half of 7×11 took 16 minutes and 2.6 million positions with them, and more than
  four hours and 100 million positions without.
- **Taking turns** ([Connect4/Turns.lean](Connect4/Turns.lean)) made strategies for all heights at once up to 27% smaller, but those for single boards only 0 to 3%. So the checker for single boards doesn't have it.
- **A waiting move**, as in wugang6812's proof (once in the game `p` may pass), would settle only 0.2 to 8% of the positions that are left with our rules.

A rule has to be proved in Lean before it's worth anything, and that was most of the work. It helped to look for the simplest version that still does nearly all of it, and only then to prove it.

### Searching a board

`boards/search` in [tools/](tools/) is a depth-first proof-number search in which all threads share one table. What mattered:

- **Ask the expensive rule once.** The rule with groups takes about as long as five nodes. So a position is asked only after 2 nodes (is it won?) and after 64 (is it lost?). 8×8 took 23 seconds that way, 40 without the rule, and 55
  when every position was asked at once.
- **Learned first guesses.** A new position gets its two numbers from 44 simple features and a logistic formula, fitted on solved positions of small boards. 8×8 needs 120 million nodes with it and 355 million without. Draws need
  weights of their own. A network with 32 hidden units was a bit better on small boards and hardly on 8×8.
- **Keep what's proved.** The table forgets, and then the strategy can't be written down without searching again. A second set, from which nothing is thrown out, has room for a billion proved positions in 8 GB.
- **One first disc at a time** if you look for the second player: a file for each of them, joined by `boards/shrink`.
- **Memory isn't the first limit.** 9×7 needs about 270 million nodes. A table with a quarter as many entries as that was as good as a large one, an eighth took 35% more nodes, a sixteenth twice as many, and a thirty-second
  3.4 times as many.

What didn't pay off:

- Positions that differ only in discs that can't be in a line any more can share an entry. That's 5% fewer positions, and not fewer nodes.
- The answer for the same board with two rows less as a first guess: at best 37% fewer nodes on 8×8, and none on 8×7 and 9×7.
- Sharing the small games of groups between positions, trying all points where two columns can switch, splitting the work by the first move, and a Bloom filter in front of the table.

**The two numbers are a hint, and no more.** On 9×10 `dn` was ahead after a few minutes, and for seven hours it grew slowly, to 87 million. Then `pn` fell from 200,000 to 27,000 within 45 minutes, `dn` rose to
590 million, and after that hardly anything moved for two hours, until the answer was there. But 11×6 from column 4 looked like a win, too: a quarter of an hour before the search said no, `pn` was at 1.7 million and `dn` at 4.2.

### Which first disc

Where the first player wins, this is the column of the first disc in our strategies:

- **Column 1 on boards with six columns.** On 7, 9, 11 and 13 rows the middle doesn't win.
- **The middle** on 7×6, 7×8, 7×10, 7×12, 8×5, 8×7, 8×9, 8×11, 9×5, 9×7, 9×9, 10×5, 10×7, 11×5 and 12×5.
- **Column 3 on 9×8, 9×10, 10×6 and 11×6,** the four exceptions to the pattern above. On 9×8 the first player even loses with a first disc in column 0, 1, 2 or 4. On 10×6 the middle doesn't win, and on 11×6 the columns 4 and 5
  don't.

So with eight columns or more and an even number of rows, column 3 is the first thing to try.

### How long it took

| board | who wins | first disc | time | nodes |
|---|---|---|---|---|
| 9×8 | first | 3 | 28 minutes | 6 billion |
| 11×6 | first | 3 | 39 minutes | 6 billion |
| 10×7 | first | 4 | about an hour | 9 billion |
| 9×9 | first | 4 | 1½ hours | 12 billion |
| 8×11 | first | 3 | 2¼ hours | 31 billion |
| 12×5 | first | 5 | 2¼ hours | |
| 7×13 | draw | | under 3 hours | |
| 8×12 | second | | 3½ hours | |
| 9×10 | first | 3 | 10 hours | 116 billion |

A wrong first disc costs a lot: 11×6 from column 4 took 3½ hours and 36 billion nodes to say no. 9×8, 10×7 and 8×11 ran before we had the learned first guesses. With the program as it is now, 9×8 took 7 minutes and
1.2 billion nodes.

These boards have no answer yet. Each search had one machine with a table of 150 to 170 GB and looked for a win of the first player, until we stopped it:

| board | first disc | time | nodes | `pn` | `dn` |
|---|---|---|---|---|---|
| 11×7 | 3 | 17 hours | 104 billion | 0.2 million | 132 million |
| 12×6 | 3 | 23 hours | 162 billion | 0.8 million | 96 million |
| 10×9 | 4 | 14 hours | 100 billion | 1.8 million | 34 million |
| 9×12 | 3 | 12 hours | 106 billion | 2.0 million | 25 million |
| 10×8 | 3 | 24 hours | 252 billion | 2.1 million | 32 million |
| 9×11 | 4 | 15 hours | 125 billion | 5.0 million | 31 million |

11×7 looked like the closest one: `pn` more than halved in the last hour.

### Making strategies smaller

`boards/shrink` starts from any strategy. It takes all positions that can come up with proved answers, chooses few of them, looks for more answers to the chosen ones, and starts over.

- **The choice is the hard part.** Each position needs an answer to each move of the opponent, and answers share positions. A cost that's shared by all who need a position is a good start. The local search does the rest: take a
  position out, cover what's missing as cheaply as possible, and sometimes accept a few positions more. It got the standard board from 3,054 to 2,865 in 40 seconds, after a day without progress.
- **From 20,000 positions on, all threads should work on one choice** instead of each on its own. That brought another 6% on 8×7 in two minutes.
- **Mirror images are one position.** Our first local search counted them twice and left gaps.
- **The first hour brings most of it.** 9×10 went from 6.9 to 3.3 million positions in the first hour, to 3.0 in the second, and to 2.7 in twelve more.
- **Start from a good strategy or from several.** Different searches prove different things. `ALSO` puts two strategies together.

### What makes Lean fast

- **Numbers.** The kernel is quick with large natural numbers, and with little else. So all rules are `land`, `lor`, shifts and comparisons, written with `Nat.rec` and `Bool.rec`.
- **Put the answers into the table.** Checking an answer is cheap, and looking for one isn't. When the kernel still had to find the answers inside a group, it took 7 times as long.
- **Stop as soon as possible.** The game in a group ends when answering on top is enough, and that's usually after a few moves.
- **Many small proofs.** A table is checked in thousands of small pieces, each with a proof of its own, and large tables in 8 to 64 files. With 8 files side by side, 10×4 went from 231 seconds to 53.
- **Watch the memory.** 16 files side by side for a table with 14 million positions took 140 GB together.
- GitHub takes files up to 100 MB. The first strategy for 13×4 had 260 MB, and it was 85 million positions.

### One strategy for all heights

`heights/search` looks for these. A "no" only means that the rules in Lean don't do it with that many exact rows at the bottom.

- **Six columns:** at even heights the second player wins with 8 exact rows, and not with 6. At odd heights the first player wins from column 1 with 11 rows, and not with 9.
- **Seven columns, odd heights:** the first player doesn't lose with 5 exact rows. For the second player it's a no with 5, 7 and 9 rows, and there was no answer with 11 and 13 rows after 80 minutes each. That's with a sharper rule
  than Lean has (`CALM=1`).
- **Seven columns, even heights:** from the empty board it's a no with 6 and 8 exact rows. The way out was to fix the first moves, with both players in the middle column. If the opponent leaves it after 1 or 3 discs, 8 exact rows are
  enough. After 5 discs it takes 10, and after 7 or 9 discs 12 (or 10, if the 7th is followed by column 1). These searches took between a second and two hours. After 11 discs or more, or with a full middle column, it's a no with
  8 and 10 exact rows, and there was no answer with 12 after three hours.
- **The first player shouldn't leave the middle first.** After 2, 4, 6 or 8 discs in the middle that's a no on 7×8 and 7×10, as long as there's room in it.
- **Eight columns:** a no with up to 7 exact rows, and no answer with 8, 9, 10 and 11 rows after 80 minutes each.
- **Nine columns:** a no with 4 and 5 exact rows, and no answer with 6 to 10 rows after an hour each. For 10, 11 and 12 columns we only tried up to 6 rows.

One yes for eight columns or more would settle many open boards at once.

### Exact rows at the bottom and at the top

`heights/two-ended` is an experiment with the idea behind wugang6812's proof, and **nothing from it is proved in Lean**. The lowest 6 rows and the highest 4 are exact, and between them is any even number of rows. The new thing is a
*free move*: `p` may drop a disc somewhere in the middle of a column, without saying in which row.

- **It works for the last cases with seven columns.** With a full middle column it's a yes within a minute, and with one empty cell left in it after 5 to 50 minutes. If the opponent leaves after 11 discs or more, column 2 took
  23 minutes and column 0 almost four hours.
- **The centre pair.** Column 1 only got a yes with wugang6812's idea: if the opponent goes on in the middle column, `p` answers on top, and it's the same position with two more discs. That took 45 minutes. But it leaves positions near the
  top of the stack to prove, and with our rules a few of those are a no: 36 of 5,186 for column 2, and 19 of 8,458 for column 0.
- **Which rules it takes.** The defaults in `two-ended.cpp` are the smallest set that was enough. Free moves are needed in even and in odd rows: without one of the two it's a no.
- **What's missing.** Only one of these answers has been checked with the rules that Lean knows: 11 discs or more and then column 2, with 14.8 million positions. For a proof, someone would have to write a checker for exact rows at
  both ends.

### Wide boards

- **Three rows:** we found no win in windows of up to 12 columns. So a wide board with three rows may be a draw at every width, or the window has to be larger.
- **Four rows:** we looked for strips of 4, 5 and 6 columns in which the second player answers every disc in its own strip, and in which each line across the border is stopped in one of the two strips. No way to share these lines works, not even
  if a strip can lend another one a spare move. The search tries all of them and is done in seconds.

### How we fooled ourselves

- **A rule that looks right.** The first version of the steady columns for wins was wrong in many positions: in the program, a cell above the top row was the lowest cell of the next column. `boards/check-rules` compares every yes with an exact
  solver on small boards, and that takes seconds. Run it after every change.
- **Tests on random boards aren't enough.** A version of the two-ended model forgot one cell of the opponent, in the last exact row. It passed the test on random boards, and it said that a full middle column is won within a second. When we played its
  strategies with the rules that Lean knows, a quarter to a third of the positions failed. Since then we don't believe a yes from that model without a replay.
- **A wrong "no".** Two threads that write the same entry, or numbers that reach their limit, can make a search hang or say no. So a no only counts together with a strategy for the other player. `boards/search` writes one after each no.
- **A wrong test.** When a test fails, it can be the test. Ours once compared a position with boards that don't belong to it.
- **"Our own proof" isn't a goal.** We spent hours on a way of our own through the last cases with seven columns, although there was a proof with a free license. Carrying it over to our definition of the game took one Lean file with
  291 lines ([Seven/Borrowed.lean](Seven/Borrowed.lean)).
- **Lost work.** Machines end. Keep each strategy in two places as soon as it's written, and save a long search now and then (see `SAVE` in [tools/README.md](tools/README.md)).

## Open questions

- **Boards up to 12×12:** 20 of 81 are open: 9×11, 9×12, 10×8 to 10×12, 11×7 to 11×12 and 12×6 to 12×12.
- **Seven columns and 15, 17, 19 or more rows:** a draw, or does the first player win? The second player can't.
- **Eight columns or more, all heights:** is it really the second player at even heights and the first one at odd heights, apart from a few exceptions?
- **Three rows:** does anybody ever win on a wider board?
- **How small can a strategy get?** For the standard board, 2,562 positions are far from the 654 of WeakC4 (see below).

What we haven't tried:

- One search on several machines. For the open boards that's the obvious way. [Čížek, Balko and Schmid](https://arxiv.org/abs/2511.10339) do it for another game.
- Win chances and the size of the proof together, instead of proof numbers alone ([Expected Work Search](https://arxiv.org/abs/2405.05594)).
- Exact rows at both ends for eight columns, and for draws.
- Sets of positions as finite automata ([Compressed Game Solving](https://arxiv.org/abs/2411.07273)), perhaps for all heights at once.

## What was known

- James D. Allen and Victor Allis solved the standard board in 1988, independently of each other. Answering on top,
  pairs and blocking are rules from [Allis's thesis](https://tromp.github.io/c4/connect4_thesis.pdf). So is the way not to lose on six
  columns with an even number of rows.
- [John Tromp](https://tromp.github.io/c4/c4.html) computed who wins on all boards with columns + rows ≤ 15,
  and on 8×8. [Christophe Steininger](https://github.com/ChristopheSteininger/c4) went on to
  columns + rows = 16 and some larger ones.
- [Markus Böck](https://arxiv.org/abs/2507.05267) computed who wins in every position of the standard board.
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
