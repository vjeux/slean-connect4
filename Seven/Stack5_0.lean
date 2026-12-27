import Seven.Stack5_0.Part00
import Seven.Stack5_0.Part01
import Seven.Stack5_0.Part02
import Seven.Stack5_0.Part03
import Seven.Stack5_0.Part04
import Seven.Stack5_0.Part05
import Seven.Stack5_0.Part06
import Seven.Stack5_0.Part07
import Seven.Stack5_0.Part08
import Seven.Stack5_0.Part09
import Seven.Stack5_0.Part10
import Seven.Stack5_0.Part11
import Seven.Stack5_0.Part12
import Seven.Stack5_0.Part13
import Seven.Stack5_0.Part14
import Seven.Stack5_0.Part15

namespace Connect4

connect4_all stack_5_0

/-- **After 5 discs in the middle**, the second player goes to column 0 and the first player to column 6. -/
theorem leave_5_0 {h : Nat} (hh : 12 ≤ h) (he : h % 2 = 0) : ∃ d, ((stack .first 3 5).drop .second 0).Legal 7 h d ∧
    Holds 7 h true .first (((stack .first 3 5).drop .second 0).drop .first d) :=
  holds_low (k := 10) stack_5_0.start stack_5_0.all rfl (by decide) (by decide) (by decide) hh (by omega)

end Connect4
