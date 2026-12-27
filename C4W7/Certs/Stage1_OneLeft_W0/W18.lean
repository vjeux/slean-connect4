import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_18 : checkSubtree78 dag 5 18 sSub_18 pSub_18 = true := by decide +kernel
theorem chk_82 : checkSubtree78 dag 5 82 sSub_82 pSub_82 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
