import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_21 : checkSubtree12 dag 5 21 sSub_21 pSub_21 = true := by decide +kernel
theorem chk_53 : checkSubtree12 dag 5 53 sSub_53 pSub_53 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
