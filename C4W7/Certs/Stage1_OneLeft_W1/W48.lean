import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_48 : checkSubtree78 dag 5 48 sSub_48 pSub_48 = true := by decide +kernel
theorem chk_112 : checkSubtree78 dag 5 112 sSub_112 pSub_112 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
