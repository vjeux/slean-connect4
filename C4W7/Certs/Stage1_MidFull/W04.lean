import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_4 : checkSubtree78 dag 4 4 sSub_4 pSub_4 = true := by decide +kernel
theorem chk_20 : checkSubtree78 dag 4 20 sSub_20 pSub_20 = true := by decide +kernel
theorem chk_36 : checkSubtree78 dag 4 36 sSub_36 pSub_36 = true := by decide +kernel
theorem chk_52 : checkSubtree78 dag 4 52 sSub_52 pSub_52 = true := by decide +kernel
theorem chk_68 : checkSubtree78 dag 4 68 sSub_68 pSub_68 = true := by decide +kernel
theorem chk_84 : checkSubtree78 dag 4 84 sSub_84 pSub_84 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
