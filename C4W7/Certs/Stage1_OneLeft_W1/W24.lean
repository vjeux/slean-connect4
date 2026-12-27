import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_24 : checkSubtree78 dag 5 24 sSub_24 pSub_24 = true := by decide +kernel
theorem chk_88 : checkSubtree78 dag 5 88 sSub_88 pSub_88 = true := by decide +kernel
theorem chk_152 : checkSubtree78 dag 5 152 sSub_152 pSub_152 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
