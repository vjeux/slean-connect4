import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_31 : checkSubtree78 dag 5 31 sSub_31 pSub_31 = true := by decide +kernel
theorem chk_63 : checkSubtree78 dag 5 63 sSub_63 pSub_63 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
