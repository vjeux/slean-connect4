import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_53 : checkSubtree78 dag 5 53 sSub_53 pSub_53 = true := by decide +kernel
theorem chk_117 : checkSubtree78 dag 5 117 sSub_117 pSub_117 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
