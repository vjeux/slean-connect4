import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_6 : checkSubtree78 dag 5 6 sSub_6 pSub_6 = true := by decide +kernel
theorem chk_70 : checkSubtree78 dag 5 70 sSub_70 pSub_70 = true := by decide +kernel
theorem chk_134 : checkSubtree78 dag 5 134 sSub_134 pSub_134 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
