import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_52 : checkSubtree78 dag 5 52 sSub_52 pSub_52 = true := by decide +kernel
theorem chk_116 : checkSubtree78 dag 5 116 sSub_116 pSub_116 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
