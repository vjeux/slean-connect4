import C4W7.Certs.Stage2_Mid13_W0.Data

namespace C4W7.Certs.Stage2_Mid13_W0
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_5 : checkSubtree12 dag 5 5 sSub_5 pSub_5 = true := by decide +kernel
theorem chk_69 : checkSubtree12 dag 5 69 sSub_69 pSub_69 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W0
