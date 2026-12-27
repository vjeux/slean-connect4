import C4W7.Certs.Stage2_Mid13_W1.Data

namespace C4W7.Certs.Stage2_Mid13_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_32 : checkSubtree12 dag 5 32 sSub_32 pSub_32 = true := by decide +kernel
theorem chk_96 : checkSubtree12 dag 5 96 sSub_96 pSub_96 = true := by decide +kernel
theorem chk_160 : checkSubtree12 dag 5 160 sSub_160 pSub_160 = true := by decide +kernel

end C4W7.Certs.Stage2_Mid13_W1
