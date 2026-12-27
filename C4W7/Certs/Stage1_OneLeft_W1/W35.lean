import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_35 : checkSubtree78 dag 5 35 sSub_35 pSub_35 = true := by decide +kernel
theorem chk_99 : checkSubtree78 dag 5 99 sSub_99 pSub_99 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
