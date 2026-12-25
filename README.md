# Connect Four in Lean

The rules of Connect Four in [Lean 4](https://lean-lang.org), and proofs of who wins when both players
play as well as they can, for the board you can buy and for others.

```lean
/-- The board you can buy, seven columns and six rows: the first player wins. -/
theorem board_7x6 : FirstWins 7 6
```

Lean's kernel checks everything. There is no `native_decide`, so no compiler has to be trusted: the
theorems rest on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`, and on
nothing else.

It's written and built with [slean](https://github.com/vjeux/slean), a Lean 4 toolchain in Rust, and it
builds with the official Lean 4.36.0 as well.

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

**Which of the three it is,** for these boards (`1` the first player wins, `2` the second player wins,
`=` a draw):

| rows ↓ columns → | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|
| **2** | = | = | = | = | = | = | = |
| **3** | = | = | = | = | = | | |
| **4** | = | = | 2 | | 2 | 2 | |
| **5** | = | = | | | 1 | | |
| **6** | = | | 2 | **1** | | | |
| **7** | = | | 1 | | | | |
| **8** | | | 2 | | | | |

An empty cell isn't proved here yet. The results aren't new; see [below](#what-was-known).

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

`lean-toolchain` names the version of slean, and elan fetches it. The build takes two and a half minutes
if each board gets a processor of its own; the standard board alone takes 50 seconds (`lake build
Boards.B7x6`). The last command prints the axioms.

To use the official Lean instead, put `leanprover/lean4:v4.36.0` into `lean-toolchain`. The standard board
takes two and a half minutes then.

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

**The search** ([Search/](Search/)) finds the strategies. It's a proof-number search, also in Lean, and
nothing depends on it being right. For small boards you don't even need a file:

```lean
theorem board_6x4 : SecondWins 6 4 := by connect4
```

This looks for a strategy while Lean reads the file, and the kernel checks what it found. To write a
strategy down:

```
lake exe solve 7 6 first win strategies/7x6-first-wins.txt
```

## What was known

- James D. Allen and Victor Allis solved the standard board in 1988, independently of each other. The two
  plans above are the first rules in [Allis's thesis](https://tromp.github.io/c4/connect4_thesis.pdf),
  "claimeven" and "baseinverse".
- [John Tromp](https://tromp.github.io/c4/c4.html) computed who wins on all boards with columns + rows ≤ 15,
  and on 8×8. [Christophe Steininger](https://github.com/ChristopheSteininger/c4) went on to
  columns + rows = 16 and some larger ones. The proofs here agree with their tables.
- For boards with up to six columns and any number of rows, there are Lean proofs by
  [wugang6812](https://github.com/wugang6812/six-column-connect-four), and for the standard board there's a
  program with a proof in Rattle by [raid-teyar](https://github.com/raid-teyar/connect-four-proof).

## License

Apache 2.0
