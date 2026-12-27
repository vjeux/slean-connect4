import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_36 : checkSubtree78 dag 5 36 sSub_36 pSub_36 = true := by decide +kernel
theorem chk_100 : checkSubtree78 dag 5 100 sSub_100 pSub_100 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
