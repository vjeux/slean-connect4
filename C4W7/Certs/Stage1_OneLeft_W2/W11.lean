import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_11 : checkSubtree78 dag 5 11 sSub_11 pSub_11 = true := by decide +kernel
theorem chk_43 : checkSubtree78 dag 5 43 sSub_43 pSub_43 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
