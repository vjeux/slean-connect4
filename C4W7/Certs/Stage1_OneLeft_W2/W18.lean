import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_18 : checkSubtree78 dag 5 18 sSub_18 pSub_18 = true := by decide +kernel
theorem chk_50 : checkSubtree78 dag 5 50 sSub_50 pSub_50 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
