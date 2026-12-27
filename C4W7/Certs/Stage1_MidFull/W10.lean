import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_10 : checkSubtree78 dag 4 10 sSub_10 pSub_10 = true := by decide +kernel
theorem chk_26 : checkSubtree78 dag 4 26 sSub_26 pSub_26 = true := by decide +kernel
theorem chk_42 : checkSubtree78 dag 4 42 sSub_42 pSub_42 = true := by decide +kernel
theorem chk_58 : checkSubtree78 dag 4 58 sSub_58 pSub_58 = true := by decide +kernel
theorem chk_74 : checkSubtree78 dag 4 74 sSub_74 pSub_74 = true := by decide +kernel
theorem chk_90 : checkSubtree78 dag 4 90 sSub_90 pSub_90 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
