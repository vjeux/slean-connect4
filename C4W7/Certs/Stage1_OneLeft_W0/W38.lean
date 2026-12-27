import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_38 : checkSubtree78 dag 5 38 sSub_38 pSub_38 = true := by decide +kernel
theorem chk_102 : checkSubtree78 dag 5 102 sSub_102 pSub_102 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
