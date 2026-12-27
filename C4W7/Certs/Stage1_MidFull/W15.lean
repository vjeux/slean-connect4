import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_15 : checkSubtree78 dag 4 15 sSub_15 pSub_15 = true := by decide +kernel
theorem chk_31 : checkSubtree78 dag 4 31 sSub_31 pSub_31 = true := by decide +kernel
theorem chk_47 : checkSubtree78 dag 4 47 sSub_47 pSub_47 = true := by decide +kernel
theorem chk_63 : checkSubtree78 dag 4 63 sSub_63 pSub_63 = true := by decide +kernel
theorem chk_79 : checkSubtree78 dag 4 79 sSub_79 pSub_79 = true := by decide +kernel
theorem chk_95 : checkSubtree78 dag 4 95 sSub_95 pSub_95 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
