# The programs behind the strategies

These programs found the strategies for the large boards and made all strategies smaller. **No proof depends on them.** They write text files, and Lean checks every position in those. A mistake here can
only give a file that Lean refuses, or a search that misses something.

For a small board you don't need any of this: `lake exe solve` and `by connect4` do the same in Lean, only more slowly.

| program | what it does | |
|---|---|---|
| `boards/search` | who wins on a board, and with which strategy | finished |
| `boards/shrink` | makes strategies smaller, and joins pieces | finished |
| `boards/check-rules` | compares the rules with an exact solver | finished |
| `heights/search` | one strategy for all heights at once | finished |
| `heights/two-ended` | the same with exact rows at the top, too | an experiment: nothing from it is proved |
| `heights/check-two-ended` | compares that experiment with real boards | an experiment |
| `common/fit` | learns first guesses from solved positions | finished |

The [README of the repository](../README.md#what-we-learned) says what worked, what didn't, and what's still open.

## Build

You need Linux, `make`, g++ with C++20 (we used version 14) and a processor with AVX-512 (AMD from Zen 4 on, Intel servers from Ice Lake on). There are no libraries to install.

```
cd tools
make
```

## A board from start to end

This makes a strategy for the standard board, makes it smaller, and has Lean check it. It takes about a minute.

```
boards/search 7 6 first win -1 8 2 /tmp/7x6.txt
echo "7 6 first win /tmp/7x6.txt" > /tmp/list.txt
PSEC=5 boards/shrink /tmp/list.txt 8 2 40 1
```

Then in a Lean file, for example `Try.lean` in the main folder:

```lean
import Connect4
open Connect4

theorem my_board : FirstWins 7 6 := by connect4 "/tmp/7x6.txt"

#print axioms my_board
```

`lake env lean Try.lean` checks it. It's `FirstWins` or `SecondWins` for a win, and `¬SecondWins` if the first player doesn't lose (`¬FirstWins` for the second one). Large boards are split over many files, see
[Large/B9x8](../Large/B9x8).

## `boards/search`

```
search W H first|second win|draw COLUMN THREADS GB FILE
```

`COLUMN` is the first disc of the first player, counted from 0, or -1 for the middle. `GB` is the size of the table. It takes 10 to 15 GB more than that, but most of it only on large boards. If the answer is no, it writes the other
player's strategy to `FILE.flip`.

The numbers it prints every few minutes are `pn` and `dn`, about how much work it still takes to show a yes and a no. The smaller one is a hint at who's going to win, and no more.

Options are environment variables, like `KEEP=2 boards/search …`:

- `ONLY=c`: only the first disc in column `c`, if you look for the second player. That gives one file for each column, and `shrink` joins `FILE.c0`, `FILE.c1` and so on into `FILE`. By symmetry the left half with the middle
  is enough.
- `KEEP` (1): room for that many billion proved positions, 8 GB for each. If it's full, writing the strategy takes much longer.
- `SAVE=folder`: `kill -USR1` writes everything the search knows into that folder, and `RESUME=folder` goes on from there with the same `GB`, `KEEP` and `SB`, on another machine, too.
- `NOWRITE=1`: only the answer, without a file.
- `S1` (2), `S2` (64), `WORK` (1500): when to ask the rule with groups, and how many steps it may take.
- `PLAIN=1`: none of our settings, not even the learned first guesses.

`search pos 7 8 win p3q3p2 8 4` looks at one position: `p` is the player we look for and has moved last.

## `boards/shrink`

```
shrink LIST THREADS GB SECONDS PASSES
```

Each line of `LIST` has a board, a player, a goal and a file, as above. A file is replaced as soon as there's a smaller strategy, so you can stop at any time and go on later. `SECONDS` is for each file and pass.

- For small boards the options don't matter much. For large ones we used `KEEP=2 ASK=1 SMAX=200000 PSEC=120`, 60 GB and passes of 40 to 60 minutes.
- `PSEC` (10): seconds for each round of the local search. `PT` (3): how far uphill it goes in the beginning.
- `SMAX` (100000): the most nodes for a new answer.
- `SEED`: other random choices. A second run with another seed often finds a bit more.
- `ALSO=FILE`: take the positions of another strategy for the same board as well.
- `SIZE` (300): the most positions in the small game of a group. With more, strategies get smaller and Lean gets much slower.

## `boards/check-rules`

```
check-rules W H POSITIONS EMPTY THREADS
```

Plays random positions with at most `EMPTY` empty cells and compares every yes of a rule with an exact solver, for example `boards/check-rules 6 5 1000000 16 8`. Run it after every change to `cells.h` or `groups.h`.

## `heights/search`

```
search W K FIRST MOVES THREADS GB SECONDS
```

One strategy for the lowest `K` rows and any even number of rows above them: `K + 2`, `K + 4` and so on. `FIRST` is the first disc, or -1 for the second player. `WRITE=FILE` writes the strategy, and `WIN=0` looks for one that doesn't lose. For draws
the board can also have just `K` rows.

```
WRITE=/tmp/6x8up.txt heights/search 6 8 -1 "" 8 4 600
WIN=0 WRITE=/tmp/7x5up.txt heights/search 7 5 3 "" 8 4 600
```

```lean
theorem six (j : Nat) : SecondWins 6 (10 + 2 * j) := by connect4 "/tmp/6x8up.txt"
theorem seven (j : Nat) : ¬SecondWins 7 (5 + 2 * j) := by connect4 "/tmp/7x5up.txt"
```

- `MOVES` start later in the game: `35` is a disc of the opponent in column 3 and then one of ours in column 5. `TOWER=O` starts with a middle column that's filled up beyond the exact rows, and `TOWER=D` with a full one.
- `CALM=1` with `WIN=0`, and `TOPW=1` with wins, are sharper rules without a proof in Lean. They can't write a file.
- `PSEC` (10) and `CAP` (3000000): how long to make the strategy smaller, and up to how many positions.

## `heights/two-ended`

This is the experiment for tall boards with seven columns, with exact rows at the bottom and at the top. The comment at the beginning of the file explains the model and its switches. A full middle column with 6 exact rows
below and 4 above:

```
heights/two-ended 7 6 4 "-,-,p,A/pqpq,-,-,-" 8 40 3600
```

Don't believe a yes before `TAIL=1 REPLAY=3600` has played the strategy with the rules that Lean knows. `check-two-ended 4 4 4 100000 1 8 16` compares the model with real boards.

## First guesses

A new position gets its two numbers from a few features and the weights in `weights-*.txt`. To learn new weights, collect solved positions and fit them:

```
SAMPLE=300 SAMPLES=/tmp/8x5.bin NOWRITE=1 boards/search 8 5 first win 3 8 4 /dev/null
SAMPLE=300 SAMPLES=/tmp/7x8.bin NOWRITE=1 boards/search 7 8 first win 3 8 4 /dev/null
common/fit /tmp/weights.txt /tmp/8x5.bin /tmp/7x8.bin
LEARN=/tmp/weights.txt boards/search 8 7 first win 3 8 10 /tmp/8x7.txt
```

## The files

- `common/table.h`: the table that all threads share, the set of proved positions, saving and going on.
- `common/choose.h`: chooses few positions so that each one has an answer to everything.
- `common/samples.h`, `common/fit.cpp`: learned first guesses.
- `boards/cells.h`: a board and the simple rules. `boards/groups.h`: the rule with groups. `boards/features.h`: what a position looks like, in numbers.
- `heights/towers.h`: the game and the rules for all heights at once, as in `Connect4/TallWins.lean` and `Connect4/TallChecker.lean`.
