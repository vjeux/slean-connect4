import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_2 : checkSubtree12 dag 5 2 sSub_2 pSub_2 = true := by decide +kernel
theorem chk_66 : checkSubtree12 dag 5 66 sSub_66 pSub_66 = true := by decide +kernel
theorem chk_130 : checkSubtree12 dag 5 130 sSub_130 pSub_130 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
