import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_2 : checkSubtree78 dag 4 2 sSub_2 pSub_2 = true := by decide +kernel
theorem chk_18 : checkSubtree78 dag 4 18 sSub_18 pSub_18 = true := by decide +kernel
theorem chk_34 : checkSubtree78 dag 4 34 sSub_34 pSub_34 = true := by decide +kernel
theorem chk_50 : checkSubtree78 dag 4 50 sSub_50 pSub_50 = true := by decide +kernel
theorem chk_66 : checkSubtree78 dag 4 66 sSub_66 pSub_66 = true := by decide +kernel
theorem chk_82 : checkSubtree78 dag 4 82 sSub_82 pSub_82 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
