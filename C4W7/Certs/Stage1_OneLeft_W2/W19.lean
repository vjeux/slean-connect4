import C4W7.Certs.Stage1_OneLeft_W2.Data

namespace C4W7.Certs.Stage1_OneLeft_W2
open C4W7.PackTree C4W7.Check78Core

theorem chk_19 : checkSubtree78 dag 5 19 sSub_19 pSub_19 = true := by decide +kernel
theorem chk_51 : checkSubtree78 dag 5 51 sSub_51 pSub_51 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W2
