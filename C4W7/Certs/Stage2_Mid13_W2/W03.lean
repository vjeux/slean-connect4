import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_3 : checkSubtree12 dag 5 3 sSub_3 pSub_3 = true := by decide +kernel
theorem chk_35 : checkSubtree12 dag 5 35 sSub_35 pSub_35 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
