import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_7 : checkSubtree78 dag 4 7 sSub_7 pSub_7 = true := by decide +kernel
theorem chk_23 : checkSubtree78 dag 4 23 sSub_23 pSub_23 = true := by decide +kernel
theorem chk_39 : checkSubtree78 dag 4 39 sSub_39 pSub_39 = true := by decide +kernel
theorem chk_55 : checkSubtree78 dag 4 55 sSub_55 pSub_55 = true := by decide +kernel
theorem chk_71 : checkSubtree78 dag 4 71 sSub_71 pSub_71 = true := by decide +kernel
theorem chk_87 : checkSubtree78 dag 4 87 sSub_87 pSub_87 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
