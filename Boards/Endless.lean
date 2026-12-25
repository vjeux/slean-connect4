import Connect4.Kind

/-!
# Endless boards: a draw

Without an end to the side, without a top, or without both, Connect Four is a draw: each player can make sure that
the other one never gets four in a row, however long they play (`draw_plane`, `draw_halfPlane`, `draw_tower`).

The board is cut into strips, and a player answers every disc in the strip where it was dropped. If the board has
no end to the side, the player may also wait, by putting a disc in a fresh strip far to the right. Here are the
tables for the strips. `Connect4/Kind.lean` proves that they work if they pass a check, and the kernel does it.
-/

namespace Connect4.Endless

namespace Kind

/-- One row, and no end to the side. -/
def oneRow : Kind where
  columns := 4
  rows := 1
  guards := [
    [(0, 0), (1, 0)], [(2, 0), (3, 0)]]
  positions := [
    4369, 4370, 4387, 4402, 8977, 8978, 8995, 9010, 12817, 12818, 12835, 12850]

/-- Two rows, and no end to the side. -/
def twoRows : Kind where
  columns := 4
  rows := 2
  guards := [
    [(0, 0), (1, 0)], [(2, 0), (3, 0)], [(0, 1), (1, 1)], [(2, 1), (3, 1)]]
  positions := [
    4369, 4370, 4373, 4387, 4402, 4423, 4438, 4453, 4468, 8977, 8978, 8981, 8995, 9010, 9031, 9046, 9061,
    9076, 12817, 12818, 12821, 12835, 12850, 12871, 12886, 12901, 12916, 18193, 18194, 18197, 18211, 18226,
    18247, 18262, 18277, 18292, 22033, 22034, 22037, 22051, 22066, 22087, 22102, 22117, 22132, 25873, 25874,
    25877, 25891, 25906, 25927, 25942, 25957, 25972, 29713, 29714, 29717, 29731, 29746, 29767, 29782, 29797,
    29812]

/-- Three rows or more, and no end to the side. -/
def endless : Kind where
  columns := 5
  rows := 3
  guards := [
    [(1, 1), (2, 1), (3, 1), (4, 1)], [(0, 0), (1, 1), (2, 2), (3, 3)], [(1, 1), (2, 2), (3, 3), (4, 2)],
    [(1, 3), (2, 2), (3, 3), (4, 2)], [(1, 3), (2, 2), (3, 1), (4, 0)], [(0, 0), (1, 0), (2, 0)], [(3, 0),
    (4, 0)], [(0, 1)], [(0, 2), (1, 2), (2, 2)], [(3, 2), (4, 2)], [(4, 3)], [(0, 2), (1, 3)], [(0, 3)],
    [(2, 3), (3, 2), (4, 1)]]
  positions := [
    69905, 69910, 69917, 70161, 70166, 70173, 70193, 70198, 70205, 70433, 70438, 70445, 72209, 72214, 72221,
    72241, 72246, 72253, 73249, 73254, 73261, 74353, 74358, 74365, 74481, 74486, 74493, 74577, 74582, 74589,
    74673, 74678, 74685, 76401, 76406, 76413, 76529, 76534, 76541, 77393, 77398, 77405, 77489, 77494, 77501,
    107121, 107126, 107133, 107249, 107254, 107261, 107345, 107350, 107357, 107441, 107446, 107453, 109169,
    109174, 109181, 109297, 109302, 109309, 110161, 110166, 110173, 110257, 110262, 110269, 143633, 143638,
    143645, 143889, 143894, 143901, 143921, 143926, 143933, 144161, 144166, 144173, 145937, 145942, 145949,
    145969, 145974, 145981, 146977, 146982, 146989, 188689, 188694, 188701, 188945, 188950, 188957, 188977,
    188982, 188989, 189217, 189222, 189229, 190993, 190998, 191005, 191025, 191030, 191037, 192033, 192038,
    192045, 205073, 205078, 205085, 205329, 205334, 205341, 205361, 205366, 205373, 205601, 205606, 205613,
    207377, 207382, 207389, 207409, 207414, 207421, 208417, 208422, 208429, 237841, 237846, 237853, 238097,
    238102, 238109, 238129, 238134, 238141, 238369, 238374, 238381, 240145, 240150, 240157, 240177, 240182,
    240189, 241185, 241190, 241197, 275057, 275062, 275069, 275185, 275190, 275197, 275281, 275286, 275293,
    275377, 275382, 275389, 277105, 277110, 277117, 277233, 277238, 277245, 278097, 278102, 278109, 278193,
    278198, 278205, 320113, 320118, 320125, 320241, 320246, 320253, 320337, 320342, 320349, 320433, 320438,
    320445, 322161, 322166, 322173, 322289, 322294, 322301, 323153, 323158, 323165, 323249, 323254, 323261,
    340497, 340502, 340509, 340577, 340582, 340589, 340689, 340694, 340701, 340801, 340806, 340813, 340881,
    340886, 340893, 342545, 342550, 342557, 342625, 342630, 342637, 342737, 342742, 342749, 343617, 343622,
    343629, 343697, 343702, 343709, 385553, 385558, 385565, 385633, 385638, 385645, 385745, 385750, 385757,
    385857, 385862, 385869, 385937, 385942, 385949, 387601, 387606, 387613, 387681, 387686, 387693, 387793,
    387798, 387805, 388673, 388678, 388685, 388753, 388758, 388765, 402033, 402038, 402045, 402161, 402166,
    402173, 402257, 402262, 402269, 402353, 402358, 402365, 404081, 404086, 404093, 404209, 404214, 404221,
    405073, 405078, 405085, 405169, 405174, 405181, 434801, 434806, 434813, 434929, 434934, 434941, 435025,
    435030, 435037, 435121, 435126, 435133, 436849, 436854, 436861, 436977, 436982, 436989, 437841, 437846,
    437853, 437937, 437942, 437949, 467473, 467478, 467485, 467553, 467558, 467565, 467665, 467670, 467677,
    467777, 467782, 467789, 467857, 467862, 467869, 469521, 469526, 469533, 469601, 469606, 469613, 469713,
    469718, 469725, 470593, 470598, 470605, 470673, 470678, 470685, 500241, 500246, 500253, 500321, 500326,
    500333, 500433, 500438, 500445, 500545, 500550, 500557, 500625, 500630, 500637, 502289, 502294, 502301,
    502369, 502374, 502381, 502481, 502486, 502493, 503361, 503366, 503373, 503441, 503446, 503453, 602737,
    602742, 602749, 602865, 602870, 602877, 602961, 602966, 602973, 603057, 603062, 603069, 604785, 604790,
    604797, 604913, 604918, 604925, 605777, 605782, 605789, 605873, 605878, 605885, 647793, 647798, 647805,
    647921, 647926, 647933, 648017, 648022, 648029, 648113, 648118, 648125, 649841, 649846, 649853, 649969,
    649974, 649981, 650833, 650838, 650845, 650929, 650934, 650941, 733713, 733718, 733725, 733793, 733798,
    733805, 733905, 733910, 733917, 734017, 734022, 734029, 734097, 734102, 734109, 735761, 735766, 735773,
    735841, 735846, 735853, 735953, 735958, 735965, 736833, 736838, 736845, 736913, 736918, 736925, 778769,
    778774, 778781, 778849, 778854, 778861, 778961, 778966, 778973, 779073, 779078, 779085, 779153, 779158,
    779165, 780817, 780822, 780829, 780897, 780902, 780909, 781009, 781014, 781021, 781889, 781894, 781901,
    781969, 781974, 781981, 860785, 860790, 860797, 860913, 860918, 860925, 861009, 861014, 861021, 861105,
    861110, 861117, 862833, 862838, 862845, 862961, 862966, 862973, 863825, 863830, 863837, 863921, 863926,
    863933, 893553, 893558, 893565, 893681, 893686, 893693, 893777, 893782, 893789, 893873, 893878, 893885,
    895601, 895606, 895613, 895729, 895734, 895741, 896593, 896598, 896605, 896689, 896694, 896701, 991761,
    991766, 991773, 991841, 991846, 991853, 991953, 991958, 991965, 992065, 992070, 992077, 992145, 992150,
    992157, 993809, 993814, 993821, 993889, 993894, 993901, 994001, 994006, 994013, 994881, 994886, 994893,
    994961, 994966, 994973, 1024529, 1024534, 1024541, 1024609, 1024614, 1024621, 1024721, 1024726, 1024733,
    1024833, 1024838, 1024845, 1024913, 1024918, 1024925, 1026577, 1026582, 1026589, 1026657, 1026662,
    1026669, 1026769, 1026774, 1026781, 1027649, 1027654, 1027661, 1027729, 1027734, 1027741]

/-- No top: a strip in the middle of the board. -/
def middle : Kind where
  columns := 5
  rows := 3
  guards := [
    [(1, 1), (2, 1), (3, 1), (4, 1)], [(0, 0), (1, 1), (2, 2), (3, 3)], [(1, 1), (2, 2), (3, 3), (4, 2)],
    [(1, 3), (2, 2), (3, 3), (4, 2)], [(1, 3), (2, 2), (3, 1), (4, 0)], [(0, 0), (1, 0), (2, 0)], [(3, 0),
    (4, 0)], [(0, 1)], [(0, 2), (1, 2), (2, 2)], [(3, 2), (4, 2)], [(4, 3)], [(0, 2), (1, 3)], [(0, 3)],
    [(2, 3), (3, 2), (4, 1)]]
  positions := [
    69905, 69910, 69917, 70193, 70198, 70205, 70433, 70438, 70445, 72241, 72246, 72253, 73249, 73254, 73261,
    74353, 74358, 74365, 74481, 74486, 74493, 74577, 74582, 74589, 74673, 74678, 74685, 76401, 76406, 76413,
    76529, 76534, 76541, 77393, 77398, 77405, 77489, 77494, 77501, 107121, 107126, 107133, 107249, 107254,
    107261, 107345, 107350, 107357, 107441, 107446, 107453, 109169, 109174, 109181, 109297, 109302, 109309,
    110161, 110166, 110173, 110257, 110262, 110269, 143633, 143638, 143645, 143921, 143926, 143933, 144161,
    144166, 144173, 145969, 145974, 145981, 146977, 146982, 146989, 188689, 188694, 188701, 188977, 188982,
    188989, 189217, 189222, 189229, 191025, 191030, 191037, 192033, 192038, 192045, 205073, 205078, 205085,
    205361, 205366, 205373, 205601, 205606, 205613, 207409, 207414, 207421, 208417, 208422, 208429, 237841,
    237846, 237853, 238129, 238134, 238141, 238369, 238374, 238381, 240177, 240182, 240189, 241185, 241190,
    241197, 275057, 275062, 275069, 275185, 275190, 275197, 275281, 275286, 275293, 275377, 275382, 275389,
    277105, 277110, 277117, 277233, 277238, 277245, 278097, 278102, 278109, 278193, 278198, 278205, 320113,
    320118, 320125, 320241, 320246, 320253, 320337, 320342, 320349, 320433, 320438, 320445, 322161, 322166,
    322173, 322289, 322294, 322301, 323153, 323158, 323165, 323249, 323254, 323261, 340497, 340502, 340509,
    340577, 340582, 340589, 340689, 340694, 340701, 340801, 340806, 340813, 340881, 340886, 340893, 342545,
    342550, 342557, 342625, 342630, 342637, 342737, 342742, 342749, 343617, 343622, 343629, 343697, 343702,
    343709, 385553, 385558, 385565, 385633, 385638, 385645, 385745, 385750, 385757, 385857, 385862, 385869,
    385937, 385942, 385949, 387601, 387606, 387613, 387681, 387686, 387693, 387793, 387798, 387805, 388673,
    388678, 388685, 388753, 388758, 388765, 402033, 402038, 402045, 402161, 402166, 402173, 402257, 402262,
    402269, 402353, 402358, 402365, 404081, 404086, 404093, 404209, 404214, 404221, 405073, 405078, 405085,
    405169, 405174, 405181, 434801, 434806, 434813, 434929, 434934, 434941, 435025, 435030, 435037, 435121,
    435126, 435133, 436849, 436854, 436861, 436977, 436982, 436989, 437841, 437846, 437853, 437937, 437942,
    437949, 467473, 467478, 467485, 467553, 467558, 467565, 467665, 467670, 467677, 467777, 467782, 467789,
    467857, 467862, 467869, 469521, 469526, 469533, 469601, 469606, 469613, 469713, 469718, 469725, 470593,
    470598, 470605, 470673, 470678, 470685, 500241, 500246, 500253, 500321, 500326, 500333, 500433, 500438,
    500445, 500545, 500550, 500557, 500625, 500630, 500637, 502289, 502294, 502301, 502369, 502374, 502381,
    502481, 502486, 502493, 503361, 503366, 503373, 503441, 503446, 503453, 602737, 602742, 602749, 602865,
    602870, 602877, 602961, 602966, 602973, 603057, 603062, 603069, 604785, 604790, 604797, 604913, 604918,
    604925, 605777, 605782, 605789, 605873, 605878, 605885, 647793, 647798, 647805, 647921, 647926, 647933,
    648017, 648022, 648029, 648113, 648118, 648125, 649841, 649846, 649853, 649969, 649974, 649981, 650833,
    650838, 650845, 650929, 650934, 650941, 733713, 733718, 733725, 733793, 733798, 733805, 733905, 733910,
    733917, 734017, 734022, 734029, 734097, 734102, 734109, 735761, 735766, 735773, 735841, 735846, 735853,
    735953, 735958, 735965, 736833, 736838, 736845, 736913, 736918, 736925, 778769, 778774, 778781, 778849,
    778854, 778861, 778961, 778966, 778973, 779073, 779078, 779085, 779153, 779158, 779165, 780817, 780822,
    780829, 780897, 780902, 780909, 781009, 781014, 781021, 781889, 781894, 781901, 781969, 781974, 781981,
    860785, 860790, 860797, 860913, 860918, 860925, 861009, 861014, 861021, 861105, 861110, 861117, 862833,
    862838, 862845, 862961, 862966, 862973, 863825, 863830, 863837, 863921, 863926, 863933, 893553, 893558,
    893565, 893681, 893686, 893693, 893777, 893782, 893789, 893873, 893878, 893885, 895601, 895606, 895613,
    895729, 895734, 895741, 896593, 896598, 896605, 896689, 896694, 896701, 991761, 991766, 991773, 991841,
    991846, 991853, 991953, 991958, 991965, 992065, 992070, 992077, 992145, 992150, 992157, 993809, 993814,
    993821, 993889, 993894, 993901, 994001, 994006, 994013, 994881, 994886, 994893, 994961, 994966, 994973,
    1024529, 1024534, 1024541, 1024609, 1024614, 1024621, 1024721, 1024726, 1024733, 1024833, 1024838,
    1024845, 1024913, 1024918, 1024925, 1026577, 1026582, 1026589, 1026657, 1026662, 1026669, 1026769,
    1026774, 1026781, 1027649, 1027654, 1027661, 1027729, 1027734, 1027741]

/-- No top: the left end of the board, three columns. -/
def left₃ : Kind where
  columns := 3
  rows := 3
  guards := [
    [(1, 0), (2, 0)], [(1, 2), (2, 2)], [(2, 3)], [(0, 3), (1, 2), (2, 1)]]
  positions := [
    273, 289, 291, 294, 301, 302, 417, 419, 422, 429, 430, 561, 737, 801, 929, 1075, 1086, 1251, 1262, 1330,
    1338, 1506, 1514, 1569, 1571, 1574, 1581, 1582, 1697, 1699, 1702, 1709, 1710, 1826, 1834, 1954, 1962,
    2355, 2366, 2531, 2542, 2866, 2874, 3042, 3050, 3361, 3363, 3366, 3373, 3374, 3489, 3491, 3494, 3501,
    3502, 3874, 3882, 4002, 4010]

/-- No top: the left end of the board, four columns. -/
def left₄ : Kind where
  columns := 4
  rows := 3
  guards := [
    [(0, 1), (1, 1), (2, 1), (3, 1)], [(0, 1), (1, 2), (2, 3), (3, 2)], [(0, 3), (1, 2), (2, 3), (3, 2)],
    [(0, 3), (1, 2), (2, 1), (3, 0)], [(2, 0), (3, 0)], [(2, 2), (3, 2)], [(3, 3)], [(1, 3), (2, 2), (3, 1)]]
  positions := [
    4369, 4374, 4381, 4402, 4578, 4625, 4630, 4637, 4661, 4662, 4667, 4669, 4705, 4710, 4717, 4817, 4822,
    4829, 4837, 4838, 4843, 4845, 6673, 6678, 6685, 6709, 6710, 6715, 6717, 6753, 6758, 6765, 6865, 6870,
    6877, 6885, 6886, 6891, 6893, 8977, 8982, 8989, 9010, 9186, 11793, 11798, 11805, 11826, 12002, 12817,
    12822, 12829, 12850, 13026, 14865, 14870, 14877, 14898, 15074, 17205, 17206, 17211, 17213, 17381, 17382,
    17387, 17389, 20021, 20022, 20027, 20029, 20197, 20198, 20203, 20205, 21281, 21286, 21293, 21300, 21305,
    21409, 21414, 21421, 21476, 21481, 24097, 24102, 24109, 24116, 24121, 24225, 24230, 24237, 24292, 24297,
    25105, 25110, 25117, 25141, 25142, 25147, 25149, 25185, 25190, 25197, 25297, 25302, 25309, 25317, 25318,
    25323, 25325, 27153, 27158, 27165, 27189, 27190, 27195, 27197, 27233, 27238, 27245, 27345, 27350, 27357,
    27365, 27366, 27371, 27373, 29217, 29222, 29229, 29236, 29241, 29345, 29350, 29357, 29412, 29417, 31265,
    31270, 31277, 31284, 31289, 31393, 31398, 31405, 31460, 31465, 37685, 37686, 37691, 37693, 37861, 37862,
    37867, 37869, 40501, 40502, 40507, 40509, 40677, 40678, 40683, 40685, 45857, 45862, 45869, 45876, 45881,
    45985, 45990, 45997, 46052, 46057, 48673, 48678, 48685, 48692, 48697, 48801, 48806, 48813, 48868, 48873,
    53777, 53782, 53789, 53813, 53814, 53819, 53821, 53857, 53862, 53869, 53969, 53974, 53981, 53989, 53990,
    53995, 53997, 55825, 55830, 55837, 55861, 55862, 55867, 55869, 55905, 55910, 55917, 56017, 56022, 56029,
    56037, 56038, 56043, 56045, 61985, 61990, 61997, 62004, 62009, 62113, 62118, 62125, 62180, 62185, 64033,
    64038, 64045, 64052, 64057, 64161, 64166, 64173, 64228, 64233]

/-- No top: the right end of the board, two columns. -/
def right₂ : Kind where
  columns := 2
  rows := 3
  guards := [
    [(0, 1)], [(0, 2), (1, 3)], [(0, 3)]]
  positions := [
    17, 22, 29, 97, 102, 109, 209, 214, 221]

/-- No top: the right end of the board, four columns. -/
def right₄ : Kind where
  columns := 4
  rows := 3
  guards := [
    [(0, 0), (1, 1), (2, 2), (3, 3)], [(0, 0), (1, 0), (2, 0)], [(0, 1)], [(0, 2), (1, 2), (2, 2)], [(0, 2),
    (1, 3)], [(0, 3)]]
  positions := [
    4369, 4374, 4381, 4657, 4662, 4669, 4897, 4902, 4909, 6705, 6710, 6717, 7713, 7718, 7725, 8817, 8822,
    8829, 8945, 8950, 8957, 9041, 9046, 9053, 9137, 9142, 9149, 10865, 10870, 10877, 10993, 10998, 11005,
    11857, 11862, 11869, 11953, 11958, 11965, 12577, 12582, 12589, 12881, 12886, 12893, 12897, 12902, 12909,
    12977, 12982, 12989, 13009, 13014, 13021, 13121, 13126, 13133, 13201, 13206, 13213, 14929, 14934, 14941,
    14945, 14950, 14957, 15025, 15030, 15037, 15057, 15062, 15069, 15937, 15942, 15949, 16017, 16022, 16029,
    41585, 41590, 41597, 41713, 41718, 41725, 41809, 41814, 41821, 41905, 41910, 41917, 43633, 43638, 43645,
    43761, 43766, 43773, 44625, 44630, 44637, 44721, 44726, 44733, 57633, 57638, 57645, 57937, 57942, 57949,
    57953, 57958, 57965, 58033, 58038, 58045, 58065, 58070, 58077, 58177, 58182, 58189, 58257, 58262, 58269,
    59985, 59990, 59997, 60001, 60006, 60013, 60081, 60086, 60093, 60113, 60118, 60125, 60993, 60998, 61005,
    61073, 61078, 61085]

/-- No top, and a single column. -/
def one : Kind where
  columns := 1
  rows := 3
  guards := [
    ]
  positions := [
    1, 2, 6, 10, 13]

/-- No top, and two columns. -/
def two : Kind where
  columns := 2
  rows := 3
  guards := [
    ]
  positions := [
    17, 18, 22, 26, 29, 97, 98, 102, 106, 109, 209, 210, 214, 218, 221]

/-- No columns at all. -/
def nothing : Kind where
  columns := 0
  rows := 3
  guards := [
    ]
  positions := [
    0]

theorem oneRow_check : oneRow.check true = true := by decide +kernel
theorem twoRows_check : twoRows.check true = true := by decide +kernel
theorem endless_check : endless.check true = true := by decide +kernel
theorem middle_check : middle.check false = true := by decide +kernel
theorem nothing_check : nothing.check false = true := by decide +kernel
theorem middle_middle : middle.covers middle = true := by decide +kernel

end Kind

/-! ## No end to the side -/

/-- The strips all look the same, and there are strips as far to the right as you like. -/
def wideLayout (f : Field) (K : Kind) (hK : K.check true = true) (hc : K.covers K = true) (h4 : 4 ≤ K.columns)
    (hrows : K.rows = 3 ∨ f.height = some K.rows) (hhigh : ∀ h, f.height = some h → K.rows ≤ h)
    (hroom : HasRoom f.height []) (i : Nat) (hi : K.opens i = true)
    (hcol : (∀ c, f.column c) ∨ ∀ c, f.column c ↔ 0 ≤ c) : Layout f (fun _ => K) true where
  width _ := K.columns
  start k := k * K.columns
  strip c := c / K.columns
  inside c _ := by
    have h : (0 : Int) < K.columns := by omega
    have h1 := Int.emod_add_mul_ediv c K.columns
    have h2 := Int.emod_nonneg c (Int.ne_of_gt h)
    have h3 := Int.emod_lt_of_pos c h
    rw [Int.mul_comm] at h1
    omega
  unique k c h1 h2 := by
    have h : (0 : Int) < K.columns := by omega
    have : c = (c - k * K.columns) + k * K.columns := by omega
    rw [this, Int.add_mul_ediv_right _ _ (Int.ne_of_gt h), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  columns _ := rfl
  whole k i j h1 h2 h := by
    rcases hcol with hcol | hcol
    · exact hcol _
    · rw [hcol] at h ⊢
      have : 0 ≤ k := Int.not_lt.1 fun hk => by
        have : k * K.columns ≤ -1 * K.columns := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have := Int.mul_nonneg this (show (0 : Int) ≤ K.columns by omega)
      omega
  next c _ := by rw [Int.add_mul, Int.one_mul]
  near c _ _ := by
    have h : (0 : Int) < K.columns := by omega
    have h1 := Int.emod_add_mul_ediv c K.columns
    have h3 := Int.emod_lt_of_pos c h
    rw [Int.mul_comm] at h1
    omega
  check _ := hK
  covers _ _ := hc
  rows _ := hrows
  top := .inl rfl
  high _ h := hhigh h
  room := hroom
  fresh _ N := by
    refine ⟨max N 0, i, ?_, ?_, hi⟩
    · have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ K.columns by omega) (show 0 ≤ max N 0 by omega)
      omega
    · have := Int.mul_nonneg (show 0 ≤ max N 0 by omega) (show (0 : Int) ≤ K.columns by omega)
      rcases hcol with hcol | hcol
      · exact hcol _
      · rw [hcol]
        omega
  opening := by
    refine ⟨0, i, ?_, hi⟩
    rcases hcol with hcol | hcol
    · exact hcol _
    · rw [hcol]
      omega

theorem draw_wide (f : Field) (h0 : f.height ≠ some 0) (hcol : (∀ c, f.column c) ∨ ∀ c, f.column c ↔ 0 ≤ c) :
    Draw f := by
  have hroom : HasRoom f.height [] := by
    intro h hh
    cases h with
    | zero => exact (h0 hh).elim
    | succ h => simp
  by_cases h1 : f.height = some 1
  · exact (wideLayout f .oneRow Kind.oneRow_check (by decide +kernel) (by decide) (.inr h1)
      (fun h hh => by rw [h1] at hh; simp at hh; subst hh; decide) hroom 0 (by decide +kernel) hcol).draw
  by_cases h2 : f.height = some 2
  · exact (wideLayout f .twoRows Kind.twoRows_check (by decide +kernel) (by decide) (.inr h2)
      (fun h hh => by rw [h2] at hh; simp at hh; subst hh; decide) hroom 0 (by decide +kernel) hcol).draw
  · refine (wideLayout f .endless Kind.endless_check (by decide +kernel) (by decide) (.inl rfl)
      (fun h hh => ?_) hroom 2 (by decide +kernel) hcol).draw
    show 3 ≤ h
    rcases h with _ | _ | _ | h
    · exact (h0 hh).elim
    · exact (h1 hh).elim
    · exact (h2 hh).elim
    · omega

/-- **Without an end on either side it's a draw,** with any number of rows, or without a top. -/
theorem draw_plane {height : Option Nat} (h : height ≠ some 0) : Draw (plane height) :=
  draw_wide _ h (.inl fun _ => trivial)

/-- **With a left end but no right one it's a draw,** with any number of rows, or without a top. -/
theorem draw_halfPlane {height : Option Nat} (h : height ≠ some 0) : Draw (halfPlane height) :=
  draw_wide _ h (.inr fun _ => Iff.rfl)

/-! ## No top -/

section Tower

variable (L R : Kind) (m : Nat)

/-- From left to right: a strip `L`, `m` times the strip `middle`, and a strip `R`. -/
def towerKind (k : Int) : Kind :=
  if k = 0 then L else if 0 < k ∧ k ≤ m then .middle else if k = m + 1 then R else .nothing

def towerStart (k : Int) : Int :=
  if k ≤ 0 then 0 else if k ≤ m + 1 then L.columns + 5 * (k - 1) else L.columns + 5 * m + R.columns

def towerStrip (c : Int) : Int :=
  if c < L.columns then 0 else if c < L.columns + 5 * m then (c - L.columns) / 5 + 1 else m + 1

theorem towerKind_cases (k : Int) : (k = 0 ∧ towerKind L R m k = L) ∨
    (0 < k ∧ k ≤ m ∧ towerKind L R m k = .middle) ∨ (k = m + 1 ∧ towerKind L R m k = R) ∨
    ((k < 0 ∨ m + 1 < k) ∧ towerKind L R m k = .nothing) := by
  unfold towerKind
  by_cases h1 : k = 0
  · exact .inl ⟨h1, ite_eq_left h1⟩
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < k ∧ k ≤ m
    · exact .inr (.inl ⟨h2.1, h2.2, ite_eq_left h2⟩)
    · rw [ite_eq_right h2]
      by_cases h3 : k = m + 1
      · exact .inr (.inr (.inl ⟨h3, ite_eq_left h3⟩))
      · exact .inr (.inr (.inr ⟨by omega, ite_eq_right h3⟩))

theorem towerColumns (k : Int) : (k = 0 ∧ (towerKind L R m k).columns = L.columns) ∨
    (0 < k ∧ k ≤ m ∧ (towerKind L R m k).columns = 5) ∨
    (k = m + 1 ∧ (towerKind L R m k).columns = R.columns) ∨
    ((k < 0 ∨ m + 1 < k) ∧ (towerKind L R m k).columns = 0) := by
  rcases towerKind_cases L R m k with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · exact .inl ⟨h, rfl⟩
  · exact .inr (.inl ⟨h, h', rfl⟩)
  · exact .inr (.inr (.inl ⟨h, rfl⟩))
  · exact .inr (.inr (.inr ⟨h, rfl⟩))

theorem towerStart_cases (k : Int) : (k ≤ 0 ∧ towerStart L R m k = 0) ∨
    (0 < k ∧ k ≤ m + 1 ∧ towerStart L R m k = L.columns + 5 * (k - 1)) ∨
    (m + 1 < k ∧ towerStart L R m k = L.columns + 5 * m + R.columns) := by
  unfold towerStart
  repeat' split
  all_goals omega

theorem towerStrip_cases (c : Int) : (c < L.columns ∧ towerStrip L m c = 0) ∨
    (L.columns ≤ c ∧ c < L.columns + 5 * m ∧ towerStrip L m c = (c - L.columns) / 5 + 1) ∨
    (L.columns ≤ c ∧ L.columns + 5 * m ≤ c ∧ towerStrip L m c = m + 1) := by
  unfold towerStrip
  repeat' split
  all_goals omega

/-- The cut of a board without a top. -/
def towerLayout (hL : L.check false = true) (hR : R.check false = true) (hL3 : L.rows = 3) (hR3 : R.rows = 3)
    (h0 : 0 < L.columns) (h1 : m = 0 ∨ L.covers .middle = true) (h2 : L.covers R = true)
    (h3 : m = 0 ∨ Kind.middle.covers R = true) (h4 : R.covers .nothing = true) (i : Nat)
    (hi : L.opens i = true) :
    Layout (tower (L.columns + 5 * m + R.columns)) (towerKind L R m) false where
  width k := (towerKind L R m k).columns
  start := towerStart L R m
  strip := towerStrip L m
  inside c hc := by
    obtain ⟨h1, h2⟩ := hc
    have := towerStrip_cases L m c
    have := towerStart_cases L R m (towerStrip L m c)
    have := towerColumns L R m (towerStrip L m c)
    omega
  unique k c h1 h2 := by
    have := towerStrip_cases L m c
    have := towerStart_cases L R m k
    have := towerColumns L R m k
    omega
  columns _ := rfl
  whole k i j h1 h2 h := by
    have := towerStart_cases L R m k
    have := towerColumns L R m k
    show 0 ≤ _ ∧ _ < _
    omega
  next c hc := by
    obtain ⟨h1, h2⟩ := hc
    have := towerStrip_cases L m c
    have := towerStart_cases L R m (towerStrip L m c)
    have := towerStart_cases L R m (towerStrip L m c + 1)
    have := towerColumns L R m (towerStrip L m c)
    omega
  near c h1 h2 := by
    obtain ⟨h1, _⟩ := h1
    obtain ⟨_, h2⟩ := h2
    have := towerStrip_cases L m c
    have := towerStart_cases L R m (towerStrip L m c)
    have := towerColumns L R m (towerStrip L m c)
    have := towerColumns L R m (towerStrip L m c + 1)
    omega
  check k := by
    rcases towerKind_cases L R m k with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact hL
    · exact Kind.middle_check
    · exact hR
    · exact Kind.nothing_check
  covers c hc := by
    obtain ⟨hc, hc'⟩ := hc
    have hs := towerStrip_cases L m c
    rcases towerKind_cases L R m (towerStrip L m c) with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · rcases towerKind_cases L R m (towerStrip L m c + 1) with ⟨k, e⟩ | ⟨k, k', e⟩ | ⟨k, e⟩ | ⟨k, e⟩ <;> rw [e]
      · omega
      · exact h1.resolve_left (by omega)
      · exact h2
      · omega
    · rcases towerKind_cases L R m (towerStrip L m c + 1) with ⟨k, e⟩ | ⟨k, k', e⟩ | ⟨k, e⟩ | ⟨k, e⟩ <;> rw [e]
      · omega
      · exact Kind.middle_middle
      · exact h3.resolve_left (by omega)
      · omega
    · rcases towerKind_cases L R m (towerStrip L m c + 1) with ⟨k, e⟩ | ⟨k, k', e⟩ | ⟨k, e⟩ | ⟨k, e⟩ <;> rw [e]
      · omega
      · omega
      · omega
      · exact h4
    · omega
  rows k := by
    left
    rcases towerKind_cases L R m k with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact hL3
    · rfl
    · exact hR3
    · rfl
  top := .inr rfl
  high _ h hh := by simp [tower] at hh
  room h hh := by simp [tower] at hh
  fresh h := by simp at h
  opening := by
    have hc : i < L.columns := by
      simp only [Kind.opens, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.1.1
    refine ⟨0, i, ?_, hi⟩
    have := towerStart_cases L R m 0
    show 0 ≤ _ ∧ _ < _
    omega

end Tower

/-- **Without a top it's a draw,** with any number of columns. -/
theorem draw_tower {w : Nat} (h : 0 < w) : Draw (tower w) := by
  by_cases h1 : w = 1
  · subst h1
    exact (towerLayout .one .nothing 0 (by decide +kernel) Kind.nothing_check rfl rfl (by decide) (.inl rfl)
      (by decide +kernel) (.inl rfl) (by decide +kernel) 0 (by decide +kernel)).draw
  by_cases h2 : w = 2
  · subst h2
    exact (towerLayout .two .nothing 0 (by decide +kernel) Kind.nothing_check rfl rfl (by decide) (.inl rfl)
      (by decide +kernel) (.inl rfl) (by decide +kernel) 0 (by decide +kernel)).draw
  obtain ⟨m, hm⟩ : ∃ m, w = 3 + 5 * m + 0 ∨ w = 4 + 5 * m + 0 ∨ w = 3 + 5 * m + 2 ∨ w = 4 + 5 * m + 2 ∨
      w = 3 + 5 * m + 4 := ⟨(w - 3) / 5, by omega⟩
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (towerLayout .left₃ .nothing m (by decide +kernel) Kind.nothing_check rfl rfl (by decide)
      (.inr (by decide +kernel)) (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel) 1
      (by decide +kernel)).draw
  · exact (towerLayout .left₄ .nothing m (by decide +kernel) Kind.nothing_check rfl rfl (by decide)
      (.inr (by decide +kernel)) (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel) 2
      (by decide +kernel)).draw
  · exact (towerLayout .left₃ .right₂ m (by decide +kernel) (by decide +kernel) rfl rfl (by decide)
      (.inr (by decide +kernel)) (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel) 1
      (by decide +kernel)).draw
  · exact (towerLayout .left₄ .right₂ m (by decide +kernel) (by decide +kernel) rfl rfl (by decide)
      (.inr (by decide +kernel)) (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel) 2
      (by decide +kernel)).draw
  · exact (towerLayout .left₃ .right₄ m (by decide +kernel) (by decide +kernel) rfl rfl (by decide)
      (.inr (by decide +kernel)) (by decide +kernel) (.inr (by decide +kernel)) (by decide +kernel) 1
      (by decide +kernel)).draw

end Connect4.Endless
