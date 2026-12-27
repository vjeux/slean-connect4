import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_1 : checkSubtree78 dag 5 1 sSub_1 pSub_1 = true := by decide +kernel
theorem chk_33 : checkSubtree78 dag 5 33 sSub_33 pSub_33 = true := by decide +kernel
theorem chk_65 : checkSubtree78 dag 5 65 sSub_65 pSub_65 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
