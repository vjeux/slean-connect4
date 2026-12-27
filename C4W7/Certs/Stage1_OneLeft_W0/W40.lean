import C4W7.Certs.Stage1_OneLeft_W0.Data

namespace C4W7.Certs.Stage1_OneLeft_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_40 : checkSubtree78 dag 5 40 sSub_40 pSub_40 = true := by decide +kernel
theorem chk_104 : checkSubtree78 dag 5 104 sSub_104 pSub_104 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W0
