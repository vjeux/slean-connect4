import Seven.Cases
import Seven.Borrowed
import Seven.Stack1_0
import Seven.Stack1_1
import Seven.Stack1_2
import Seven.Stack3_0
import Seven.Stack3_1
import Seven.Stack3_2
import Seven.Stack5_0
import Seven.Stack5_1
import Seven.Stack5_2
import Seven.Stack7_0
import Seven.Stack7_1
import Seven.Stack7_2
import Seven.Stack9_0
import Seven.Stack9_1
import Seven.Stack9_2
import C4W7.Stage123Certs
import Boards.B7x6
import Large.B7x8
import Large.B7x10
import Large.B7x12

/-!
# Seven columns and an even number of rows

The first player starts in the middle column and answers there as long as the second player stays. From 14 rows on, that leaves these cases:

* The second player leaves it after 1, 3, 5, 7 or 9 discs. There's a table for each number of discs and each side, for all heights at once (`Seven/Stack1_0.lean` and so on).
* They leave it after 11 discs or more, or the column gets full. That's from [wugang6812's proof](https://github.com/wugang6812/seven-column-connect-four), in the
  folder `C4W7`. `Seven/Borrowed.lean` carries it over to our rules.

The boards with 6, 8, 10 and 12 rows have tables of their own.
-/

namespace Connect4

/-- The second player leaves the middle column after `n` discs. -/
theorem leaves_7 {h : Nat} (hh : 14 ≤ h) (he : h % 2 = 0) {n : Nat} (hn : n % 2 = 1) (hlt : n < h) {x : Nat} (hx : x < 3) : Leaves h n x := by
  have side : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  by_cases h11 : 11 ≤ n
  · exact Seven.leaves_of_won hn hlt hx (C4W7.Stage123Certs.won_side_ge11 hh he hn h11 hlt ⟨x, by omega⟩ (by show x ≤ 2; omega))
  · have few : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 := by omega
    rcases few with rfl | rfl | rfl | rfl | rfl <;> rcases side with rfl | rfl | rfl
    · exact leave_1_0 (by omega) he
    · exact leave_1_1 (by omega) he
    · exact leave_1_2 (by omega) he
    · exact leave_3_0 (by omega) he
    · exact leave_3_1 (by omega) he
    · exact leave_3_2 (by omega) he
    · exact leave_5_0 (by omega) he
    · exact leave_5_1 (by omega) he
    · exact leave_5_2 (by omega) he
    · exact leave_7_0 hh he
    · exact leave_7_1 (by omega) he
    · exact leave_7_2 hh he
    · exact leave_9_0 hh he
    · exact leave_9_1 hh he
    · exact leave_9_2 hh he

/-- **Seven columns: the first player wins with every even number of rows from 6 on.** -/
theorem first_wins_7_even {h : Nat} (hh : 6 ≤ h) (he : h % 2 = 0) : FirstWins 7 h := by
  by_cases h14 : 14 ≤ h
  · exact firstWins_7_of h14 he (fun _ hn hlt _ hx => leaves_7 h14 he hn hlt hx) (Seven.full_of_won he (C4W7.Stage123Certs.won_full_ge14 h14 he))
  · have low : h = 6 ∨ h = 8 ∨ h = 10 ∨ h = 12 := by omega
    rcases low with rfl | rfl | rfl | rfl
    · exact board_7x6
    · exact board_7x8
    · exact board_7x10
    · exact board_7x12

end Connect4
