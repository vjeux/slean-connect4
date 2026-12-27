import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_12 : checkSubtree78 dag 5 12 sSub_12 pSub_12 = true := by decide +kernel
theorem chk_76 : checkSubtree78 dag 5 76 sSub_76 pSub_76 = true := by decide +kernel
theorem chk_140 : checkSubtree78 dag 5 140 sSub_140 pSub_140 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
