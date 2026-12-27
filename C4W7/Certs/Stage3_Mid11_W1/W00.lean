import C4W7.Certs.Stage3_Mid11_W1.Data

namespace C4W7.Certs.Stage3_Mid11_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_0 : checkSubtree13 dag 5 0 sSub_0 pSub_0 = true := by decide +kernel
theorem chk_64 : checkSubtree13 dag 5 64 sSub_64 pSub_64 = true := by decide +kernel
theorem chk_128 : checkSubtree13 dag 5 128 sSub_128 pSub_128 = true := by decide +kernel

end C4W7.Certs.Stage3_Mid11_W1
