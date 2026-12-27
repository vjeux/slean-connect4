import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_36 : checkSubtree12 dag 5 36 sSub_36 pSub_36 = true := by decide +kernel
theorem chk_100 : checkSubtree12 dag 5 100 sSub_100 pSub_100 = true := by decide +kernel
theorem chk_164 : checkSubtree12 dag 5 164 sSub_164 pSub_164 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
