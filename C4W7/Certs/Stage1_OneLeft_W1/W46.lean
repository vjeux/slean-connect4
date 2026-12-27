import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_46 : checkSubtree78 dag 5 46 sSub_46 pSub_46 = true := by decide +kernel
theorem chk_110 : checkSubtree78 dag 5 110 sSub_110 pSub_110 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
