import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_22 : checkSubtree78 dag 5 22 sSub_22 pSub_22 = true := by decide +kernel
theorem chk_86 : checkSubtree78 dag 5 86 sSub_86 pSub_86 = true := by decide +kernel
theorem chk_150 : checkSubtree78 dag 5 150 sSub_150 pSub_150 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
