import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_4 : checkSubtree12 dag 5 4 sSub_4 pSub_4 = true := by decide +kernel
theorem chk_36 : checkSubtree12 dag 5 36 sSub_36 pSub_36 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
