import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_12 : checkSubtree78 dag 4 12 sSub_12 pSub_12 = true := by decide +kernel
theorem chk_28 : checkSubtree78 dag 4 28 sSub_28 pSub_28 = true := by decide +kernel
theorem chk_44 : checkSubtree78 dag 4 44 sSub_44 pSub_44 = true := by decide +kernel
theorem chk_60 : checkSubtree78 dag 4 60 sSub_60 pSub_60 = true := by decide +kernel
theorem chk_76 : checkSubtree78 dag 4 76 sSub_76 pSub_76 = true := by decide +kernel
theorem chk_92 : checkSubtree78 dag 4 92 sSub_92 pSub_92 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
