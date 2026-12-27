import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_17 : checkSubtree78 dag 5 17 sSub_17 pSub_17 = true := by decide +kernel
theorem chk_81 : checkSubtree78 dag 5 81 sSub_81 pSub_81 = true := by decide +kernel
theorem chk_145 : checkSubtree78 dag 5 145 sSub_145 pSub_145 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
