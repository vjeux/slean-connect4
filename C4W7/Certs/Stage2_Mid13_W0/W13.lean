import C4W7.Certs.Stage2_Mid13_W0.Data

namespace C4W7.Certs.Stage2_Mid13_W0
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_13 : checkSubtree12 dag 5 13 sSub_13 pSub_13 = true := by decide +kernel
theorem chk_77 : checkSubtree12 dag 5 77 sSub_77 pSub_77 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W0
