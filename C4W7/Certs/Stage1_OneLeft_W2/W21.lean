import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_21 : checkSubtree78 dag 5 21 sSub_21 pSub_21 = true := by decide +kernel
theorem chk_53 : checkSubtree78 dag 5 53 sSub_53 pSub_53 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
