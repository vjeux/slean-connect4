import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_22 : checkSubtree78 dag 5 22 sSub_22 pSub_22 = true := by decide +kernel
theorem chk_54 : checkSubtree78 dag 5 54 sSub_54 pSub_54 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
