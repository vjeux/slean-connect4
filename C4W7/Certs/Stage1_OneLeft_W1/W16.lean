import C4W7.Certs.Stage1_OneLeft_W1.Data

namespace C4W7.Certs.Stage1_OneLeft_W1
open C4W7.PackTree C4W7.Check78Core

theorem chk_16 : checkSubtree78 dag 5 16 sSub_16 pSub_16 = true := by decide +kernel
theorem chk_80 : checkSubtree78 dag 5 80 sSub_80 pSub_80 = true := by decide +kernel
theorem chk_144 : checkSubtree78 dag 5 144 sSub_144 pSub_144 = true := by decide +kernel

end C4W7.Certs.Stage1_OneLeft_W1
