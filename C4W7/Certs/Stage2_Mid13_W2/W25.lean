import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_25 : checkSubtree12 dag 5 25 sSub_25 pSub_25 = true := by decide +kernel
theorem chk_57 : checkSubtree12 dag 5 57 sSub_57 pSub_57 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
