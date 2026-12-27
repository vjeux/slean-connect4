import C4W7.Certs.Stage1_Aux13_W0.Data

namespace C4W7.Certs.Stage1_Aux13_W0
open C4W7.PackTree C4W7.Check78Core

theorem chk_2 : checkSubtree78 dag 5 2 sSub_2 pSub_2 = true := by decide +kernel
theorem chk_34 : checkSubtree78 dag 5 34 sSub_34 pSub_34 = true := by decide +kernel

end C4W7.Certs.Stage1_Aux13_W0
