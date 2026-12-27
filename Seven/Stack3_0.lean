import Seven.Stack3_0.Part00

namespace Connect4

connect4_all stack_3_0

/-- **After 3 discs in the middle**, the second player goes to column 0 and the first player to column 3. -/
theorem leave_3_0 {h : Nat} (hh : 10 ≤ h) (he : h % 2 = 0) : ∃ d, ((stack .first 3 3).drop .second 0).Legal 7 h d ∧
    Holds 7 h true .first (((stack .first 3 3).drop .second 0).drop .first d) :=
  holds_low (k := 8) stack_3_0.start stack_3_0.all rfl (by decide) (by decide) (by decide) hh (by omega)

end Connect4
