import C4W7.Certs.Stage2_Mid13_W0.Data

namespace C4W7.Certs.Stage2_Mid13_W0
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_35 : checkSubtree12 dag 5 35 sSub_35 pSub_35 = true := by decide +kernel
theorem chk_99 : checkSubtree12 dag 5 99 sSub_99 pSub_99 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W0
