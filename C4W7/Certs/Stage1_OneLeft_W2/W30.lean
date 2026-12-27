import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_30 : checkSubtree78 dag 5 30 sSub_30 pSub_30 = true := by decide +kernel
theorem chk_62 : checkSubtree78 dag 5 62 sSub_62 pSub_62 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
