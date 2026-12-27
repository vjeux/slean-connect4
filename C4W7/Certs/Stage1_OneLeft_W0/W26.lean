import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_26 : checkSubtree78 dag 5 26 sSub_26 pSub_26 = true := by decide +kernel
theorem chk_90 : checkSubtree78 dag 5 90 sSub_90 pSub_90 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
