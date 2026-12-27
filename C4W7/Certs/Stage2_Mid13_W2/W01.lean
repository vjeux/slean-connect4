import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_1 : checkSubtree12 dag 5 1 sSub_1 pSub_1 = true := by decide +kernel
theorem chk_33 : checkSubtree12 dag 5 33 sSub_33 pSub_33 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
