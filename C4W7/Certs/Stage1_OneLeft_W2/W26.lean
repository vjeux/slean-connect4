import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_26 : checkSubtree78 dag 5 26 sSub_26 pSub_26 = true := by decide +kernel
theorem chk_58 : checkSubtree78 dag 5 58 sSub_58 pSub_58 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
