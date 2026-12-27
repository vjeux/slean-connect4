import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_12 : checkSubtree12 dag 5 12 sSub_12 pSub_12 = true := by decide +kernel
theorem chk_76 : checkSubtree12 dag 5 76 sSub_76 pSub_76 = true := by decide +kernel
theorem chk_140 : checkSubtree12 dag 5 140 sSub_140 pSub_140 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
