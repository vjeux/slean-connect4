import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_34 : checkSubtree78 dag 5 34 sSub_34 pSub_34 = true := by decide +kernel
theorem chk_98 : checkSubtree78 dag 5 98 sSub_98 pSub_98 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
