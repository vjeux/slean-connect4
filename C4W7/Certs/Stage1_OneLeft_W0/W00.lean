import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_0 : checkSubtree78 dag 5 0 sSub_0 pSub_0 = true := by decide +kernel
theorem chk_64 : checkSubtree78 dag 5 64 sSub_64 pSub_64 = true := by decide +kernel
theorem chk_128 : checkSubtree78 dag 5 128 sSub_128 pSub_128 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
