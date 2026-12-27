import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_63 : checkSubtree12 dag 5 63 sSub_63 pSub_63 = true := by decide +kernel
theorem chk_127 : checkSubtree12 dag 5 127 sSub_127 pSub_127 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
