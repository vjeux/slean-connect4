import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_3 : checkSubtree78 dag 5 3 sSub_3 pSub_3 = true := by decide +kernel
theorem chk_67 : checkSubtree78 dag 5 67 sSub_67 pSub_67 = true := by decide +kernel
theorem chk_131 : checkSubtree78 dag 5 131 sSub_131 pSub_131 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
