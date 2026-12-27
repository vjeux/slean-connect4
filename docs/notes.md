# What we learned

The [README](../README.md) says what's proved and how the proofs work. This is the rest: which ideas helped and how much, which ones didn't, how long the searches took, and what's still open. The
programs are in [tools/](../tools/). All numbers are from our own runs, on machines with about 170 threads (AVX-512) and 200 to 300 GB of memory.

Some words: `p` is the player whose strategy we look for, and the *opponent* is the other one. Columns are counted from 0. The *positions* of a strategy are those with the opponent to move that no rule
settles. A search has two numbers for each position: `pn` is about how much work it still takes to show that `p` reaches the goal, and `dn` is the same for showing that `p` doesn't. A *node* is one step of the search.

## The rules decide everything

The more positions a rule settles, the smaller the strategy, and the search can stop earlier, too. No trick in the search came close to a new rule. The standard board shows it:

| | positions for 7×6 |
|---|---|
| answering on top, with one pair of columns at most | 65,203 |
| any number of pairs, blocking, and lines that come too late | 30,615 |
| two columns that switch | 27,203 |
| the first program that makes strategies smaller | 19,233 |
| groups of columns, and that program again | 3,054 |
| steady columns, and a local search over the choice of answers | 2,562 |

- **Groups are the big lever.** Two or three columns get a small game of their own, and everywhere else the answer goes on top. That alone made strategies 3 to 6 times smaller, and choosing the answers with this rule in mind
  another 1.4 to 1.8 times.
- **Small games need a limit.** We allow 300 positions in each. Without a limit, strategies were up to 3% smaller, but a single game could keep Lean busy for many minutes. With 3,000 positions, six small boards got 2 to 13%
  smaller, and Lean took 7 to 13 times as long.
- **Steady columns are made for draws.** They cut draws by 65 to 94% (12×3 from 830,000 positions to 52,000), and wins by 0 to 15%. The second player's half of 7×11 took 16 minutes and 2.6 million positions with them, and more than
  four hours and 100 million positions without.
- **Taking turns** (the rule in [Connect4/Turns.lean](../Connect4/Turns.lean)) made strategies for all heights at once up to 27% smaller, but those for single boards only 0 to 3%. So the checker for single boards doesn't have it.
- **A waiting move**, as in wugang6812's proof (once in the game `p` may pass), would settle only 0.2 to 8% of the positions that are left with our rules.

A rule has to be proved in Lean before it's worth anything, and that was most of the work. What helped: first look for the simplest version of a rule that still does nearly all of it, and only then prove it.

## Searching a board

`tools/boards/search` is a depth-first proof-number search in which all threads share one table. What mattered:

- **Ask the expensive rule once.** The rule with groups takes about as long as five nodes. 8×8 took 40 seconds without it, 55 when every position was asked at once, and 23 when a position is asked after 2 nodes (is it won?) and
  after 64 (is it lost?). Those were 353, 71 and 116 million nodes.
- **Learned first guesses.** A new position gets its two numbers from 44 simple features and a logistic formula, fitted on solved positions of small boards. 8×8 needs 120 million nodes with it and 355 million without, and 8×7
  32 and 65 million. Draws need weights of their own. A network with 32 hidden units was a bit better on small boards and hardly on 8×8.
- **Keep what's proved.** The table forgets, and then the strategy can't be written down without searching again. A second set, from which nothing is thrown out, has room for a billion proved positions in 8 GB.
- **One first disc at a time** if you look for the second player: a file for each of them, joined by `shrink`.
- **Memory isn't the first limit.** 9×7 needs about 270 million nodes. A table with a quarter as many entries as that was as good as a large one, an eighth took 35% more nodes, a sixteenth twice as many, and a thirty-second
  3.4 times as many.

What didn't pay off:

- Positions that differ only in discs that can't be in a line any more can share an entry. That's 5% fewer positions, and not fewer nodes.
- The answer for the same board with two rows less as a first guess: at best 37% fewer nodes on 8×8, and none on 8×7 and 9×7.
- Cutting a wide board into strips and answering inside each of them. From four rows on it doesn't work (see below).
- Sharing the small games of groups between positions, trying all points where two columns can switch, splitting the work by the first move, and a Bloom filter in front of the table.

**The two numbers are a hint, and no more.** On 9×10 `dn` was ahead after a few minutes, and for seven hours it grew slowly, to 87 million. Then `pn` fell from 200,000 to 27,000 within 45 minutes, `dn` rose to
590 million, and after that hardly anything moved for two hours, until the answer was there. But 11×6 from column 4 looked like a win, too: a quarter of an hour before the search said no, `pn` was at 1.7 million and `dn` at 4.2.

### Which first disc

Where the first player wins, this is the column of the first disc in our strategies:

- **Column 1 on boards with six columns.** On 7, 9, 11 and 13 rows the middle doesn't win.
- **The middle** on 7×6, 7×8, 7×10, 7×12, 8×5, 8×7, 8×9, 8×11, 9×5, 9×7, 9×9, 10×5, 10×7, 11×5 and 12×5.
- **Column 3 on 9×8, 9×10, 10×6 and 11×6.** These are the four exceptions to "from eight columns on, the second player wins if the number of rows is even". On 9×8 the first player even loses with a first disc in column 0, 1, 2 or 4. On 10×6
  the middle doesn't win, and on 11×6 the columns 4 and 5 don't.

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

These boards have no answer yet. Each search runs on one machine, with a table of 150 to 170 GB, and looks for a win of the first player. This is how far they were when we wrote this down:

| board | first disc | time | nodes | `pn` | `dn` |
|---|---|---|---|---|---|
| 11×7 | 3 | 16 hours | 96 billion | 0.5 million | 107 million |
| 12×6 | 3 | 22 hours | 156 billion | 0.7 million | 96 million |
| 10×9 | 4 | 13 hours | 93 billion | 1.9 million | 32 million |
| 10×8 | 3 | 23 hours | 240 billion | 2.0 million | 32 million |
| 9×12 | 3 | 11 hours | 95 billion | 2.5 million | 22 million |
| 9×11 | 4 | 14 hours | 115 billion | 5.0 million | 31 million |

## Making strategies smaller

`tools/boards/shrink` starts from any strategy. It takes all positions that can come up with proved answers, chooses few of them, looks for more answers to the chosen ones, and starts over.

- **The choice is the hard part.** Each position needs an answer to each move of the opponent, and answers share positions. A cost that's shared by all who need a position is a good start. The local search does the rest: take a
  position out, cover what's missing as cheaply as possible, and sometimes accept a few positions more. It got the standard board from 3,054 to 2,865 in 40 seconds, after a day without progress.
- **From 20,000 positions on, all threads should work on one choice** instead of each on its own. That brought another 6% on 8×7 in two minutes.
- **Mirror images are one position.** Our first local search counted them twice and left gaps.
- **The first hour brings most of it.** 9×10 went from 6.9 to 3.3 million positions in the first hour, to 3.0 in the second, and to 2.7 in twelve more.
- **Start from a good strategy or from several.** Different searches prove different things. `ALSO` puts two strategies together.
- We don't know how far this is from the smallest strategy. For the standard board, [WeakC4](https://github.com/2swap/WeakC4) gets by with 654 positions and 72 diagrams that say how to play on.

## What makes Lean fast

- **Numbers.** The kernel computes quickly with large natural numbers, and with little else. A set of cells is one number, and all rules are `land`, `lor`, shifts and comparisons, written with `Nat.rec` and `Bool.rec`.
- **Put the answers into the table.** Checking an answer is cheap, and looking for one isn't. When the kernel still had to find the answers inside a group, it took 7 times as long.
- **Stop as soon as possible.** A small game ends when answering on top is enough, and that's usually after a few moves.
- **Many small proofs.** A table is checked in thousands of small pieces, each with a proof of its own, and large tables in 8 to 64 files side by side. With 8 files, 10×4 went from 231 seconds to 53.
- **Watch the memory.** 16 files side by side for a table with 14 million positions took 140 GB together.
- GitHub takes files up to 100 MB. The first strategy for 13×4 had 260 MB, and it was 85 million positions.

## All heights at once

`tools/heights/search` looks for one strategy for the lowest `K` rows and any even number of rows above them, where `p` answers on top. [Connect4/TallChecker.lean](../Connect4/TallChecker.lean) and
[Connect4/TallWins.lean](../Connect4/TallWins.lean) have the rules. A "no" only means that these rules don't do it with that many exact rows.

- **Six columns:** the second player wins at even heights with 8 exact rows (19,539 positions), and not with 6. The first player wins at odd heights from column 1 with 11 rows (493,678 positions), and not with 9.
- **Seven columns, odd heights:** the first player doesn't lose with 5 exact rows (109,006 positions). For the second player it's a no with 5, 7 and 9 rows, and there was no answer with 11 and 13 rows after 80 minutes each. That's with a
  sharper rule than Lean has (`CALM=1`).
- **Seven columns, even heights:** from the empty board it's a no with 6 and 8 exact rows. The way out was to fix the first moves: `p` stays in the middle column as long as the opponent does. If the opponent leaves after 1 or 3 discs, 8 exact rows are enough. After 5 discs it takes 10,
  and after 7 or 9 discs 12 (or 10, if the 7th is followed by column 1). These searches took between a second and two hours. If `p` leaves the middle first, after 2, 4, 6 or 8 discs, it's a no on 7×8 and 7×10, as long as there's room in it.
- **11 discs or more, or a full middle column:** a no with 8 and 10 exact rows, and no answer with 12 after three hours. There `p` needs lines near the top of the board, and this model knows too little about the upper rows.
- **Eight columns:** a no with up to 7 exact rows, and no answer with 8, 9, 10 and 11 rows after 80 minutes each. **Nine columns:** a no with 4 and 5, and no answer with 6 to 10 rows after an hour each. For 10, 11 and 12 columns we only
  tried up to 6 rows.

One yes for eight columns or more would settle many open boards at once.

### Exact rows at the bottom and at the top

`tools/heights/two-ended` is an experiment for the last cases with seven columns. **Nothing from it is proved in Lean.** For these cases we use wugang6812's proof, which has the same idea and came first. The lowest 6 rows and the
highest 4 are exact, and between them is any even number of rows. The new thing is a *free move*: `p` may drop a disc somewhere in the middle of a column, without saying in which row.

- **It works.** With a full middle column it's a yes within a minute, and with one empty cell left in it after 5 to 50 minutes. If the opponent leaves after 11 discs or more, column 2 took 23 minutes and column 0 almost four hours.
- **The centre pair.** Column 1 only got a yes with wugang6812's idea: if the opponent goes on in the middle column, `p` answers on top, and it's the same position with two more discs. That took 45 minutes. But it leaves positions near the top of
  the stack to prove, and with our rules a few of those are a no: 36 of 5,186 for column 2, and 19 of 8,458 for column 0.
- **Strategies are small this way.** wugang6812's 18 strategies for these late cases have 653,092 positions. Our 15 tables for the early ones, with up to 12 exact rows and nothing exact at the top, have 14.5 million.
- **Which rules it takes.** The defaults in `two-ended.cpp` are the smallest set that was enough. Free moves are needed in even and in odd rows: without one of the two it's a no.
- Only one of these answers has been checked with the rules that Lean knows: 11 discs or more and then column 2, with 14.8 million positions.
- For a proof in Lean, someone would have to write a checker for exact rows at both ends.

## All widths, and boards without an end

- **Two rows** worked because the fight stays in a window of 11 to 15 columns, and with pairs of neighbours outside, the opponent never gets two discs side by side there.
- **Three rows:** we found no win in windows of up to 12 columns. So a wide board with three rows may be a draw at every width, or the window has to be larger.
- **Four rows:** we looked for strips of 4, 5 and 6 columns in which the second player answers every disc in its own strip, and in which each line across the border is stopped in one of the two strips. No way to share these lines works, not even
  if a strip can lend another one a spare move. The search tries all of them and is done in seconds.
- **Boards without an end** are easier. There's always an empty strip somewhere for a move that `p` would rather not make at home.

## How we fooled ourselves

- **A rule that looks right.** The first version of the steady columns for wins was wrong in many positions: in the program, a cell above the top row was the lowest cell of the next column. `check-rules` compares every yes with an exact
  solver on small boards, and that takes seconds. Run it after every change.
- **Tests on random boards aren't enough.** A version of the two-ended model forgot one cell of the opponent, in the last exact row. It passed the test on random boards, and it said that a full middle column is won within a second. When we played its
  strategies with the rules that Lean knows, a quarter to a third of the positions failed. Since then we don't believe a yes from that model without a replay.
- **A wrong "no".** Two threads that write the same entry, or numbers that reach their limit, can make a search hang or say no. So a no only counts together with a strategy for the other player. `search` writes one after each no.
- **A wrong test.** When a test fails, it can be the test. Ours once compared a position with boards that don't belong to it.
- **"Our own proof" isn't a goal.** We spent hours on a way of our own through the last cases with seven columns, although there was a proof with a free license. Carrying it over to our definition of the game took one Lean file with
  291 lines ([Seven/Borrowed.lean](../Seven/Borrowed.lean)).
- **Lost work.** Machines end. Keep each strategy in two places as soon as it's written, and save a long search now and then (see `SAVE` in [tools/README.md](../tools/README.md)).

## Open questions

- **Boards up to 12×12:** 20 of 81 are open: 9×11, 9×12, 10×8 to 10×12, 11×7 to 11×12 and 12×6 to 12×12.
- **Seven columns and 15, 17, 19 or more rows:** a draw, or does the first player win? The second player can't.
- **Eight columns or more, all heights:** is it really the second player at even heights and the first one at odd heights, apart from a few exceptions? Boards with two rows show that such a pattern can end.
- **Three rows:** does anybody ever win?
- **How small can a strategy get?**

What we haven't tried:

- One search on several machines. For the open boards that's the obvious way. [Čížek, Balko and Schmid](https://arxiv.org/abs/2511.10339) do it for another game.
- Win chances and the size of the proof together, instead of proof numbers alone ([Expected Work Search](https://arxiv.org/abs/2405.05594)).
- Exact rows at both ends for eight columns, and for draws.
- Sets of positions as finite automata ([Compressed Game Solving](https://arxiv.org/abs/2411.07273)), perhaps for all heights at once.

## Sources

- [Victor Allis's thesis](https://tromp.github.io/c4/connect4_thesis.pdf) (1988) has most of the simple rules, and a way not to lose on six columns at all even heights.
- [John Tromp](https://tromp.github.io/c4/c4.html) and [Christophe Steininger](https://github.com/ChristopheSteininger/c4) computed who wins on many boards. Our results agree with their tables.
- wugang6812's Lean proofs for [five](https://github.com/wugang6812/five-column-connect-four), [six](https://github.com/wugang6812/six-column-connect-four) and
  [seven](https://github.com/wugang6812/seven-column-connect-four) columns: lines that come too late, columns that switch, and exact rows at both ends.
- [WeakC4](https://github.com/2swap/WeakC4): a very small solution of the standard board.
- [Yamaguchi, Yamaguchi, Tanaka and Kaneko](https://doi.org/10.1007/978-3-642-31866-5_18): boards without an end.
- [Markus Böck](https://arxiv.org/abs/2507.05267): the value of every position of the standard board.
