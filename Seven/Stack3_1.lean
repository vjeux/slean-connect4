import Seven.Stack3_1.Part00

namespace Connect4

connect4_all stack_3_1

/-- **After 3 discs in the middle**, the second player goes to column 1 and the first player to column 3. -/
theorem leave_3_1 {h : Nat} (hh : 10 ≤ h) (he : h % 2 = 0) : ∃ d, ((stack .first 3 3).drop .second 1).Legal 7 h d ∧
    Holds 7 h true .first (((stack .first 3 3).drop .second 1).drop .first d) :=
  holds_low (k := 8) stack_3_1.start stack_3_1.all rfl (by decide) (by decide) (by decide) hh (by omega)

end Connect4
