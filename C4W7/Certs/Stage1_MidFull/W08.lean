import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_8 : checkSubtree78 dag 4 8 sSub_8 pSub_8 = true := by decide +kernel
theorem chk_24 : checkSubtree78 dag 4 24 sSub_24 pSub_24 = true := by decide +kernel
theorem chk_40 : checkSubtree78 dag 4 40 sSub_40 pSub_40 = true := by decide +kernel
theorem chk_56 : checkSubtree78 dag 4 56 sSub_56 pSub_56 = true := by decide +kernel
theorem chk_72 : checkSubtree78 dag 4 72 sSub_72 pSub_72 = true := by decide +kernel
theorem chk_88 : checkSubtree78 dag 4 88 sSub_88 pSub_88 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
