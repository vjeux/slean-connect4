import Seven.Stack9_1.Part00
import Seven.Stack9_1.Part01
import Seven.Stack9_1.Part02
import Seven.Stack9_1.Part03
import Seven.Stack9_1.Part04
import Seven.Stack9_1.Part05
import Seven.Stack9_1.Part06
import Seven.Stack9_1.Part07
import Seven.Stack9_1.Part08
import Seven.Stack9_1.Part09
import Seven.Stack9_1.Part10
import Seven.Stack9_1.Part11
import Seven.Stack9_1.Part12
import Seven.Stack9_1.Part13
import Seven.Stack9_1.Part14
import Seven.Stack9_1.Part15
import Seven.Stack9_1.Part16
import Seven.Stack9_1.Part17
import Seven.Stack9_1.Part18
import Seven.Stack9_1.Part19
import Seven.Stack9_1.Part20
import Seven.Stack9_1.Part21
import Seven.Stack9_1.Part22
import Seven.Stack9_1.Part23
import Seven.Stack9_1.Part24
import Seven.Stack9_1.Part25
import Seven.Stack9_1.Part26
import Seven.Stack9_1.Part27
import Seven.Stack9_1.Part28
import Seven.Stack9_1.Part29
import Seven.Stack9_1.Part30
import Seven.Stack9_1.Part31
import Seven.Stack9_1.Part32
import Seven.Stack9_1.Part33
import Seven.Stack9_1.Part34
import Seven.Stack9_1.Part35
import Seven.Stack9_1.Part36
import Seven.Stack9_1.Part37
import Seven.Stack9_1.Part38
import Seven.Stack9_1.Part39
import Seven.Stack9_1.Part40
import Seven.Stack9_1.Part41
import Seven.Stack9_1.Part42
import Seven.Stack9_1.Part43
import Seven.Stack9_1.Part44
import Seven.Stack9_1.Part45
import Seven.Stack9_1.Part46
import Seven.Stack9_1.Part47
import Seven.Stack9_1.Part48
import Seven.Stack9_1.Part49
import Seven.Stack9_1.Part50
import Seven.Stack9_1.Part51
import Seven.Stack9_1.Part52
import Seven.Stack9_1.Part53
import Seven.Stack9_1.Part54
import Seven.Stack9_1.Part55
import Seven.Stack9_1.Part56
import Seven.Stack9_1.Part57
import Seven.Stack9_1.Part58
import Seven.Stack9_1.Part59
import Seven.Stack9_1.Part60
import Seven.Stack9_1.Part61
import Seven.Stack9_1.Part62
import Seven.Stack9_1.Part63

namespace Connect4

connect4_all stack_9_1

/-- **After 9 discs in the middle**, the second player goes to column 1 and the first player to column 1. -/
theorem leave_9_1 {h : Nat} (hh : 14 ≤ h) (he : h % 2 = 0) : ∃ d, ((stack .first 3 9).drop .second 1).Legal 7 h d ∧
    Holds 7 h true .first (((stack .first 3 9).drop .second 1).drop .first d) :=
  holds_low (k := 12) stack_9_1.start stack_9_1.all rfl (by decide) (by decide) (by decide) hh (by omega)

end Connect4
