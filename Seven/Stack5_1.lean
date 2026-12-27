import Seven.Stack5_1.Part00
import Seven.Stack5_1.Part01
import Seven.Stack5_1.Part02
import Seven.Stack5_1.Part03
import Seven.Stack5_1.Part04
import Seven.Stack5_1.Part05
import Seven.Stack5_1.Part06
import Seven.Stack5_1.Part07
import Seven.Stack5_1.Part08
import Seven.Stack5_1.Part09
import Seven.Stack5_1.Part10
import Seven.Stack5_1.Part11
import Seven.Stack5_1.Part12
import Seven.Stack5_1.Part13
import Seven.Stack5_1.Part14
import Seven.Stack5_1.Part15
import Seven.Stack5_1.Part16
import Seven.Stack5_1.Part17
import Seven.Stack5_1.Part18
import Seven.Stack5_1.Part19
import Seven.Stack5_1.Part20
import Seven.Stack5_1.Part21
import Seven.Stack5_1.Part22
import Seven.Stack5_1.Part23
import Seven.Stack5_1.Part24
import Seven.Stack5_1.Part25
import Seven.Stack5_1.Part26
import Seven.Stack5_1.Part27
import Seven.Stack5_1.Part28
import Seven.Stack5_1.Part29
import Seven.Stack5_1.Part30
import Seven.Stack5_1.Part31

namespace Connect4

connect4_all stack_5_1

/-- **After 5 discs in the middle**, the second player goes to column 1 and the first player to column 1. -/
theorem leave_5_1 {h : Nat} (hh : 12 ≤ h) (he : h % 2 = 0) : ∃ d, ((stack .first 3 5).drop .second 1).Legal 7 h d ∧
    Holds 7 h true .first (((stack .first 3 5).drop .second 1).drop .first d) :=
  holds_low (k := 10) stack_5_1.start stack_5_1.all rfl (by decide) (by decide) (by decide) hh (by omega)

end Connect4
