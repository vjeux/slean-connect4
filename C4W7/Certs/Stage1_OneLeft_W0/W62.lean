import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_62 : checkSubtree78 dag 5 62 sSub_62 pSub_62 = true := by decide +kernel
theorem chk_126 : checkSubtree78 dag 5 126 sSub_126 pSub_126 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
