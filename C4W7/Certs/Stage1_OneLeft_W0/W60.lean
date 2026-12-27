import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_60 : checkSubtree78 dag 5 60 sSub_60 pSub_60 = true := by decide +kernel
theorem chk_124 : checkSubtree78 dag 5 124 sSub_124 pSub_124 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
