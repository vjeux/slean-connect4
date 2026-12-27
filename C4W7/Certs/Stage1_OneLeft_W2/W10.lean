import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_10 : checkSubtree78 dag 5 10 sSub_10 pSub_10 = true := by decide +kernel
theorem chk_42 : checkSubtree78 dag 5 42 sSub_42 pSub_42 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
