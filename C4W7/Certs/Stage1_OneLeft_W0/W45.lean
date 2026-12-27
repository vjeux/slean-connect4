import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_45 : checkSubtree78 dag 5 45 sSub_45 pSub_45 = true := by decide +kernel
theorem chk_109 : checkSubtree78 dag 5 109 sSub_109 pSub_109 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
