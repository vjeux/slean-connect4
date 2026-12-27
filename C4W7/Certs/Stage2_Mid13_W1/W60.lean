import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_60 : checkSubtree12 dag 5 60 sSub_60 pSub_60 = true := by decide +kernel
theorem chk_124 : checkSubtree12 dag 5 124 sSub_124 pSub_124 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
