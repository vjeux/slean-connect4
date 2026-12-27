import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_2 : checkSubtree78 dag 5 2 sSub_2 pSub_2 = true := by decide +kernel
theorem chk_34 : checkSubtree78 dag 5 34 sSub_34 pSub_34 = true := by decide +kernel
theorem chk_66 : checkSubtree78 dag 5 66 sSub_66 pSub_66 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
