import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_42 : checkSubtree78 dag 5 42 sSub_42 pSub_42 = true := by decide +kernel
theorem chk_106 : checkSubtree78 dag 5 106 sSub_106 pSub_106 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
