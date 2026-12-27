import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_3 : checkSubtree78 dag 5 3 sSub_3 pSub_3 = true := by decide +kernel
theorem chk_35 : checkSubtree78 dag 5 35 sSub_35 pSub_35 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
