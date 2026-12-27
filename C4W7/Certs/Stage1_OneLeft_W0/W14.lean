import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_14 : checkSubtree78 dag 5 14 sSub_14 pSub_14 = true := by decide +kernel
theorem chk_78 : checkSubtree78 dag 5 78 sSub_78 pSub_78 = true := by decide +kernel
theorem chk_142 : checkSubtree78 dag 5 142 sSub_142 pSub_142 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
