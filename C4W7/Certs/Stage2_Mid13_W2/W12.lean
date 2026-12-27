import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_12 : checkSubtree12 dag 5 12 sSub_12 pSub_12 = true := by decide +kernel
theorem chk_44 : checkSubtree12 dag 5 44 sSub_44 pSub_44 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
