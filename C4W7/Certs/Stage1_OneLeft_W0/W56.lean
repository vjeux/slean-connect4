import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_56 : checkSubtree78 dag 5 56 sSub_56 pSub_56 = true := by decide +kernel
theorem chk_120 : checkSubtree78 dag 5 120 sSub_120 pSub_120 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
