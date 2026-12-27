import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_7 : checkSubtree78 dag 5 7 sSub_7 pSub_7 = true := by decide +kernel
theorem chk_71 : checkSubtree78 dag 5 71 sSub_71 pSub_71 = true := by decide +kernel
theorem chk_135 : checkSubtree78 dag 5 135 sSub_135 pSub_135 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
