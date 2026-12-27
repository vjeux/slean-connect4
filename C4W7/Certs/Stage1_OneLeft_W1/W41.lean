import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_41 : checkSubtree78 dag 5 41 sSub_41 pSub_41 = true := by decide +kernel
theorem chk_105 : checkSubtree78 dag 5 105 sSub_105 pSub_105 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
