import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_50 : checkSubtree12 dag 5 50 sSub_50 pSub_50 = true := by decide +kernel
theorem chk_114 : checkSubtree12 dag 5 114 sSub_114 pSub_114 = true := by decide +kernel
theorem chk_178 : checkSubtree12 dag 5 178 sSub_178 pSub_178 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
