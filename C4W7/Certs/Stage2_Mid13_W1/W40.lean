import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_40 : checkSubtree12 dag 5 40 sSub_40 pSub_40 = true := by decide +kernel
theorem chk_104 : checkSubtree12 dag 5 104 sSub_104 pSub_104 = true := by decide +kernel
theorem chk_168 : checkSubtree12 dag 5 168 sSub_168 pSub_168 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
