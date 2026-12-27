import Seven.Stack1_2.Part00
import Seven.Stack1_2.Part01
import Seven.Stack1_2.Part02
import Seven.Stack1_2.Part03

namespace Connect4

connect4_all stack_1_2

/-- **After 1 disc in the middle**, the second player goes to column 2 and the first player to column 5. -/
theorem leave_1_2 {h : Nat} (hh : 10 ≤ h) (he : h % 2 = 0) : ∃ d, ((stack .first 3 1).drop .second 2).Legal 7 h d ∧
    Holds 7 h true .first (((stack .first 3 1).drop .second 2).drop .first d) :=
  holds_low (k := 8) stack_1_2.start stack_1_2.all rfl (by decide) (by decide) (by decide) hh (by omega)

end Connect4
