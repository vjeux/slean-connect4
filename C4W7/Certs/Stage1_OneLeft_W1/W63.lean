import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_63 : checkSubtree78 dag 5 63 sSub_63 pSub_63 = true := by decide +kernel
theorem chk_127 : checkSubtree78 dag 5 127 sSub_127 pSub_127 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
