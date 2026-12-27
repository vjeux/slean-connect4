import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_17 : checkSubtree78 dag 5 17 sSub_17 pSub_17 = true := by decide +kernel
theorem chk_49 : checkSubtree78 dag 5 49 sSub_49 pSub_49 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
