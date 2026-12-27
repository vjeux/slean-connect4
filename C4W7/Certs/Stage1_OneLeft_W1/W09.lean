import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_9 : checkSubtree78 dag 5 9 sSub_9 pSub_9 = true := by decide +kernel
theorem chk_73 : checkSubtree78 dag 5 73 sSub_73 pSub_73 = true := by decide +kernel
theorem chk_137 : checkSubtree78 dag 5 137 sSub_137 pSub_137 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
