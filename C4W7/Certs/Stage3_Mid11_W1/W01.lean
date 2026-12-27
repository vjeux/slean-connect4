import C4W7.Certs.Stage3_Mid11_W1.Data

namespace C4W7.Certs.Stage3_Mid11_W1
open C4W7.PackTree C4W7.Check78Core C4W7.Check1213Core

theorem chk_1 : checkSubtree13 dag 5 1 sSub_1 pSub_1 = true := by decide +kernel
theorem chk_65 : checkSubtree13 dag 5 65 sSub_65 pSub_65 = true := by decide +kernel
theorem chk_129 : checkSubtree13 dag 5 129 sSub_129 pSub_129 = true := by decide +kernel

end C4W7.Certs.Stage3_Mid11_W1
