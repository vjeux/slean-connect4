import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_8 : checkSubtree12 dag 5 8 sSub_8 pSub_8 = true := by decide +kernel
theorem chk_72 : checkSubtree12 dag 5 72 sSub_72 pSub_72 = true := by decide +kernel
theorem chk_136 : checkSubtree12 dag 5 136 sSub_136 pSub_136 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
