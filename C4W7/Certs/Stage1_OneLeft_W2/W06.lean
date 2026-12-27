import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_6 : checkSubtree78 dag 5 6 sSub_6 pSub_6 = true := by decide +kernel
theorem chk_38 : checkSubtree78 dag 5 38 sSub_38 pSub_38 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
