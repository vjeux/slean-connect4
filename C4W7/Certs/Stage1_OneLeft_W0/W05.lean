import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_5 : checkSubtree78 dag 5 5 sSub_5 pSub_5 = true := by decide +kernel
theorem chk_69 : checkSubtree78 dag 5 69 sSub_69 pSub_69 = true := by decide +kernel
theorem chk_133 : checkSubtree78 dag 5 133 sSub_133 pSub_133 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
