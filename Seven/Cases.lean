import Connect4.Stack

/-!
# Seven columns, every even height from 14 rows on

The first player starts in the middle column and answers there as long as the second player stays. This file puts the cases together.
-/

namespace Connect4

/-- What's left to prove for one stack and one side of the board. -/
def Leaves (h n x : Nat) : Prop :=
  ∃ d, ((stack .first 3 n).drop .second x).Legal 7 h d ∧ Holds 7 h true .first (((stack .first 3 n).drop .second x).drop .first d)

theorem firstWins_7_of {h : Nat} (hh : 14 ≤ h) (he : h % 2 = 0)
    (hleave : ∀ n, n % 2 = 1 → n < h → ∀ x, x < 3 → Leaves h n x)
    (hfull : ∃ d, (stack .first 3 h).Legal 7 h d ∧ Holds 7 h true .first ((stack .first 3 h).drop .first d)) : FirstWins 7 h := by
  refine firstWins_of_stacks (c := 3) (by decide) he (fun n hn hlt x hx hxc => ?_) hfull (by omega)
  rcases Nat.lt_or_ge x 3 with h3 | h3
  · exact hleave n hn hlt x h3
  · have := holds_mirrored (w := 7) (c := 3) (x := 6 - x) (p := .first) (n := n) (h := h) rfl (by omega) (by omega) (by omega) (by omega)
      (hleave n hn hlt (6 - x) (by omega))
    rwa [show 7 - 1 - (6 - x) = x by omega] at this

end Connect4
