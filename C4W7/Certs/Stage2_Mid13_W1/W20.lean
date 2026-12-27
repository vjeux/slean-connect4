import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_20 : checkSubtree12 dag 5 20 sSub_20 pSub_20 = true := by decide +kernel
theorem chk_84 : checkSubtree12 dag 5 84 sSub_84 pSub_84 = true := by decide +kernel
theorem chk_148 : checkSubtree12 dag 5 148 sSub_148 pSub_148 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
