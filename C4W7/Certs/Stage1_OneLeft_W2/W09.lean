import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_9 : checkSubtree78 dag 5 9 sSub_9 pSub_9 = true := by decide +kernel
theorem chk_41 : checkSubtree78 dag 5 41 sSub_41 pSub_41 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
