import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_16 : checkSubtree12 dag 5 16 sSub_16 pSub_16 = true := by decide +kernel
theorem chk_48 : checkSubtree12 dag 5 48 sSub_48 pSub_48 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
