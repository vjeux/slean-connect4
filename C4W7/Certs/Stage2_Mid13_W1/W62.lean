import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_62 : checkSubtree12 dag 5 62 sSub_62 pSub_62 = true := by decide +kernel
theorem chk_126 : checkSubtree12 dag 5 126 sSub_126 pSub_126 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
