import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_59 : checkSubtree78 dag 5 59 sSub_59 pSub_59 = true := by decide +kernel
theorem chk_123 : checkSubtree78 dag 5 123 sSub_123 pSub_123 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
