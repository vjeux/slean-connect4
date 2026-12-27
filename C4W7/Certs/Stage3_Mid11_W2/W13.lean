import C4W7.Certs.Stage3_Mid11_W2.Data

namespace C4W7.Certs.Stage3_Mid11_W2
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_13 : checkSubtree13 dag 5 13 sSub_13 pSub_13 = true := by decide +kernel
theorem chk_45 : checkSubtree13 dag 5 45 sSub_45 pSub_45 = true := by decide +kernel

end C4W7.Certs.Stage3_Mid11_W2
