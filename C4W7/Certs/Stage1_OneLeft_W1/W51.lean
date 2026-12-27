import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_51 : checkSubtree78 dag 5 51 sSub_51 pSub_51 = true := by decide +kernel
theorem chk_115 : checkSubtree78 dag 5 115 sSub_115 pSub_115 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
