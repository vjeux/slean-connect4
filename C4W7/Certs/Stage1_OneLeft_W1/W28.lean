import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_28 : checkSubtree78 dag 5 28 sSub_28 pSub_28 = true := by decide +kernel
theorem chk_92 : checkSubtree78 dag 5 92 sSub_92 pSub_92 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
