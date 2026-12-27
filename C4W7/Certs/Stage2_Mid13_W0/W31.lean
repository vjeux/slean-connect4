import C4W7.Certs.Stage2_Mid13_W0.Data

namespace C4W7.Certs.Stage2_Mid13_W0
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_31 : checkSubtree12 dag 5 31 sSub_31 pSub_31 = true := by decide +kernel
theorem chk_95 : checkSubtree12 dag 5 95 sSub_95 pSub_95 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W0
