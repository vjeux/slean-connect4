import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_25 : checkSubtree12 dag 5 25 sSub_25 pSub_25 = true := by decide +kernel
theorem chk_89 : checkSubtree12 dag 5 89 sSub_89 pSub_89 = true := by decide +kernel
theorem chk_153 : checkSubtree12 dag 5 153 sSub_153 pSub_153 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
