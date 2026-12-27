import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_12 : checkSubtree78 dag 5 12 sSub_12 pSub_12 = true := by decide +kernel
theorem chk_44 : checkSubtree78 dag 5 44 sSub_44 pSub_44 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
