import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_10 : checkSubtree78 dag 5 10 sSub_10 pSub_10 = true := by decide +kernel
theorem chk_74 : checkSubtree78 dag 5 74 sSub_74 pSub_74 = true := by decide +kernel
theorem chk_138 : checkSubtree78 dag 5 138 sSub_138 pSub_138 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
