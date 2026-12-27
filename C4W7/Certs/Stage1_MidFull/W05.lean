import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_5 : checkSubtree78 dag 4 5 sSub_5 pSub_5 = true := by decide +kernel
theorem chk_21 : checkSubtree78 dag 4 21 sSub_21 pSub_21 = true := by decide +kernel
theorem chk_37 : checkSubtree78 dag 4 37 sSub_37 pSub_37 = true := by decide +kernel
theorem chk_53 : checkSubtree78 dag 4 53 sSub_53 pSub_53 = true := by decide +kernel
theorem chk_69 : checkSubtree78 dag 4 69 sSub_69 pSub_69 = true := by decide +kernel
theorem chk_85 : checkSubtree78 dag 4 85 sSub_85 pSub_85 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
