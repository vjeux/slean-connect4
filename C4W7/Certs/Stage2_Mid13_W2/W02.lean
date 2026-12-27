import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_2 : checkSubtree12 dag 5 2 sSub_2 pSub_2 = true := by decide +kernel
theorem chk_34 : checkSubtree12 dag 5 34 sSub_34 pSub_34 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
