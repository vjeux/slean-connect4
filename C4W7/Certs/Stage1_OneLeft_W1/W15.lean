import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_15 : checkSubtree78 dag 5 15 sSub_15 pSub_15 = true := by decide +kernel
theorem chk_79 : checkSubtree78 dag 5 79 sSub_79 pSub_79 = true := by decide +kernel
theorem chk_143 : checkSubtree78 dag 5 143 sSub_143 pSub_143 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
