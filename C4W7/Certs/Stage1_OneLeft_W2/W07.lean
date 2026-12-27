import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_7 : checkSubtree78 dag 5 7 sSub_7 pSub_7 = true := by decide +kernel
theorem chk_39 : checkSubtree78 dag 5 39 sSub_39 pSub_39 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
