import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_4 : checkSubtree78 dag 5 4 sSub_4 pSub_4 = true := by decide +kernel
theorem chk_36 : checkSubtree78 dag 5 36 sSub_36 pSub_36 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
