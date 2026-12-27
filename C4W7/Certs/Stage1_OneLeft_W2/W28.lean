import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_28 : checkSubtree78 dag 5 28 sSub_28 pSub_28 = true := by decide +kernel
theorem chk_60 : checkSubtree78 dag 5 60 sSub_60 pSub_60 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
