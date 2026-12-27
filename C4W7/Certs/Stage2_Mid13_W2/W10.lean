import C4W7.Certs.Stage2_Mid13_W2.Data

namespace C4W7.Certs.Stage2_Mid13_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_10 : checkSubtree12 dag 5 10 sSub_10 pSub_10 = true := by decide +kernel
theorem chk_42 : checkSubtree12 dag 5 42 sSub_42 pSub_42 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W2
