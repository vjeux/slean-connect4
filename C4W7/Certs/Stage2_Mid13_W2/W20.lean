import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_20 : checkSubtree12 dag 5 20 sSub_20 pSub_20 = true := by decide +kernel
theorem chk_52 : checkSubtree12 dag 5 52 sSub_52 pSub_52 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
