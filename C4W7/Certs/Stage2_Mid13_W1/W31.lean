import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_31 : checkSubtree12 dag 5 31 sSub_31 pSub_31 = true := by decide +kernel
theorem chk_95 : checkSubtree12 dag 5 95 sSub_95 pSub_95 = true := by decide +kernel
theorem chk_159 : checkSubtree12 dag 5 159 sSub_159 pSub_159 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
