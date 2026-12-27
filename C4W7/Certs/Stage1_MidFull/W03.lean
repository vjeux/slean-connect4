import C4W7.Certs.Stage1_MidFull.Data

namespace C4W7.Certs.Stage1_MidFull
open C4W7.PackTree C4W7.Check78Core

theorem chk_3 : checkSubtree78 dag 4 3 sSub_3 pSub_3 = true := by decide +kernel
theorem chk_19 : checkSubtree78 dag 4 19 sSub_19 pSub_19 = true := by decide +kernel
theorem chk_35 : checkSubtree78 dag 4 35 sSub_35 pSub_35 = true := by decide +kernel
theorem chk_51 : checkSubtree78 dag 4 51 sSub_51 pSub_51 = true := by decide +kernel
theorem chk_67 : checkSubtree78 dag 4 67 sSub_67 pSub_67 = true := by decide +kernel
theorem chk_83 : checkSubtree78 dag 4 83 sSub_83 pSub_83 = true := by decide +kernel

end C4W7.Certs.Stage1_MidFull
