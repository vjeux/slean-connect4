import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_8 : checkSubtree12 dag 5 8 sSub_8 pSub_8 = true := by decide +kernel
theorem chk_40 : checkSubtree12 dag 5 40 sSub_40 pSub_40 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
