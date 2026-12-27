import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_50 : checkSubtree78 dag 5 50 sSub_50 pSub_50 = true := by decide +kernel
theorem chk_114 : checkSubtree78 dag 5 114 sSub_114 pSub_114 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
