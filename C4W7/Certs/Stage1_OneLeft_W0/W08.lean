import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_8 : checkSubtree78 dag 5 8 sSub_8 pSub_8 = true := by decide +kernel
theorem chk_72 : checkSubtree78 dag 5 72 sSub_72 pSub_72 = true := by decide +kernel
theorem chk_136 : checkSubtree78 dag 5 136 sSub_136 pSub_136 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
