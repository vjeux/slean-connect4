import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_11 : checkSubtree78 dag 5 11 sSub_11 pSub_11 = true := by decide +kernel
theorem chk_75 : checkSubtree78 dag 5 75 sSub_75 pSub_75 = true := by decide +kernel
theorem chk_139 : checkSubtree78 dag 5 139 sSub_139 pSub_139 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
