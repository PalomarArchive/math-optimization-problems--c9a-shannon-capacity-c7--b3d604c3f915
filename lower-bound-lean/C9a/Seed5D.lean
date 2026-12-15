module

public import C9a.Grid5D

@[expose] public section

/-!
5-dimensional base regions (`regChunks0`–`regChunks7`) indexed by `Fin 8`:
`0 = B (359)`, `1 = N (322)`, `2 = A (19)`, `3 = D (26)`, `4 = O (8)`, `5 = H (8)`,
`6 = V (8)`, `7 = Z (322)`.

Attribution & Modifications (Apache-2.0 §4(b)):
- Regions `0..6` (`B, N, A, D, O, H, V`) are adapted from `ShannonBounds/BaseC7Data.lean`
  in `spectra-research/shannon-capacity-lean` (Copyright (c) 2026 Pjotr Buys, Sven Polak,
  Jeroen Zuiddam, Apache-2.0, commit `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`), modified
  and transcribed into chunked Lean 4.36.0 lists by G. Du (2026).
- Region `7` (`Z = (N \ {4092, 15643}) ∪ {6494, 15685}`, parity profile `(322, 322, 208, 204)`)
  is the 322-point factor previously appearing in `[C7Edit2026]` and `[LVfa2026]`.
-/

namespace ShannonC7C9aLB

open scoped Classical
def regChunks0 : List (List ℕ) := [
  [
    45, 56, 137, 148, 215, 229, 289, 314, 373, 404, 440, 464, 525, 556, 617, 655,
    700, 781, 792, 859, 873, 884, 951, 983, 1035, 1048, 1109, 1169, 1200, 1261, 1292, 1360,
    1376, 1393, 1485, 1566, 1577, 1644, 1728, 1741, 1802, 1813, 1894, 1954, 1985, 2053, 2069, 2129,
    2161, 2197
],
  [
    2221, 2282, 2313, 2380, 2433, 2493, 2524, 2585, 2603, 2677, 2695, 2760, 2821, 2852, 2912, 2944,
    3004, 3043, 3079, 3088, 3169, 3229, 3247, 3321, 3332, 3420, 3465, 3496, 3557, 3588, 3648, 3680,
    3747, 3781, 3862, 3873, 3940, 4014, 4025, 4106, 4158, 4189, 4250, 4281, 4342, 4373, 4409, 4440,
    4506, 4517
],
  [
    4584, 4609, 4669, 4750, 4768, 4820, 4881, 4912, 4948, 4972, 5033, 5064, 5132, 5148, 5208, 5289,
    5300, 5367, 5381, 5392, 5466, 5525, 5543, 5556, 5617, 5677, 5708, 5769, 5807, 5852, 5884, 5944,
    6012, 6025, 6036, 6135, 6218, 6236, 6249, 6310, 6321, 6402, 6462, 6545, 6577, 6637, 6669, 6705,
    6729, 6790
],
  [
    6828, 6880, 6954, 6965, 7046, 7057, 7138, 7156, 7208, 7244, 7268, 7329, 7360, 7420, 7452, 7519,
    7585, 7596, 7677, 7737, 7755, 7829, 7847, 7912, 7973, 8004, 8065, 8096, 8195, 8231, 8240, 8321,
    8332, 8399, 8473, 8491, 8572, 8606, 8666, 8697, 8758, 8789, 8850, 8875, 8888, 8933, 9014, 9025,
    9092, 9117
],
  [
    9177, 9216, 9261, 9342, 9402, 9433, 9494, 9512, 9525, 9593, 9631, 9656, 9716, 9797, 9808, 9889,
    9907, 9972, 10033, 10051, 10064, 10125, 10185, 10217, 10284, 10300, 10360, 10392, 10452, 10520, 10533, 10551,
    10612, 10677, 10695, 10769, 10780, 10861, 10879, 10960, 10993, 11054, 11085, 11145, 11177, 11213, 11237, 11305,
    11321, 11388
],
  [
    11402, 11462, 11473, 11554, 11565, 11653, 11698, 11729, 11790, 11821, 11857, 11881, 11942, 11980, 12012, 12093,
    12095, 12104, 12185, 12245, 12263, 12344, 12360, 12420, 12512, 12573, 12604, 12672, 12737, 12739, 12748, 12824,
    12829, 12840, 12907, 12981, 12999, 13156, 13248, 13266, 13347, 13381, 13441, 13522, 13533, 13600, 13625, 13692,
    13758, 13769
],
  [
    13850, 13910, 13941, 14002, 14040, 14085, 14117, 14177, 14238, 14269, 14368, 14415, 14482, 14507, 14567, 14648,
    14659, 14747, 14792, 14823, 14884, 14902, 14976, 15036, 15120, 15151, 15211, 15243, 15303, 15371, 15384, 15402,
    15468, 15528, 15546, 15620, 15631, 15712, 15730, 15795, 15813, 15887, 15905, 16064, 16161, 16172, 16239, 16313,
    16324, 16329
],
  [
    16405, 16423, 16488, 16549, 16580, 16641, 16708, 16732, 16800
]
]
def regList0 : List ℕ := regChunks0.flatten
def regChunks1 : List (List ℕ) := [
  [
    37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720,
    796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680,
    1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334,
    2476, 2489
],
  [
    2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125, 3152, 3165,
    3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054,
    4092, 4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781, 4845,
    4872, 4892
],
  [
    4968, 4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528,
    5604, 5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254, 6281, 6321, 6521,
    6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193,
    7208, 7297
],
  [
    7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789, 7816, 7829, 7933, 7960, 7973, 8069,
    8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862,
    8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342, 9369, 9409, 9505, 9576, 9596, 9604,
    9749, 9776
],
  [
    9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452,
    10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917, 11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465,
    11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145,
    12179, 12241
],
  [
    12268, 12385, 12412, 12425, 12459, 12548, 12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048,
    13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177,
    14190, 14217, 14426, 14488, 14515, 14555, 14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151,
    15191, 15267
],
  [
    15287, 15480, 15520, 15547, 15643, 15683, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402,
    16460, 16609, 16636, 16649, 16676, 16767
]
]
def regList1 : List ℕ := regChunks1.flatten
def regChunks2 : List (List ℕ) := [
  [
    24, 8007, 8505, 8706, 10219, 10652, 10665, 11048, 11062, 12281, 13068, 13425, 15124, 15363, 15376, 15507,
    16040, 16104, 16204
]
]
def regList2 : List ℕ := regChunks2.flatten
def regChunks3 : List (List ℕ) := [
  [
    972, 1192, 1589, 1609, 1700, 2385, 3555, 3568, 4254, 5824, 6466, 9829, 11632, 12864, 13300, 13364,
    13554, 13937, 14028, 14048, 14313, 14631, 14722, 16000, 16091, 16464
]
]
def regList3 : List ℕ := regChunks3.flatten
def regChunks4 : List (List ℕ) := [
  [
    1553, 6110, 10708, 13065, 13677, 14329, 15075, 15996
]
]
def regList4 : List ℕ := regChunks4.flatten
def regChunks5 : List (List ℕ) := [
  [
    1553, 3716, 13158, 13358, 14027, 14329, 14733, 15996
]
]
def regList5 : List ℕ := regChunks5.flatten
def regChunks6 : List (List ℕ) := [
  [
    6110, 10708, 12277, 13065, 13677, 15075, 15910, 16046
]
]
def regList6 : List ℕ := regChunks6.flatten
def regChunks7 : List (List ℕ) := [
  [
    37, 64, 77, 111, 200, 289, 340, 344, 440, 516, 529, 556, 596, 647, 700, 720,
    796, 836, 912, 925, 952, 1003, 1016, 1076, 1152, 1165, 1232, 1323, 1433, 1473, 1562, 1680,
    1762, 1789, 1802, 1829, 1842, 1869, 1960, 1965, 2069, 2109, 2198, 2232, 2294, 2321, 2323, 2334,
    2476, 2489
],
  [
    2516, 2529, 2556, 2603, 2743, 2756, 2796, 2885, 2912, 2932, 3008, 3021, 3112, 3125, 3152, 3165,
    3192, 3288, 3377, 3432, 3521, 3644, 3658, 3684, 3735, 3789, 3802, 3829, 3925, 4014, 4041, 4054,
    4105, 4158, 4192, 4281, 4294, 4321, 4412, 4472, 4561, 4650, 4677, 4690, 4768, 4781, 4845, 4872,
    4892, 4968
],
  [
    4981, 5008, 5048, 5099, 5152, 5248, 5337, 5364, 5377, 5404, 5424, 5455, 5468, 5515, 5528, 5604,
    5617, 5644, 5684, 5884, 5973, 6000, 6013, 6047, 6138, 6214, 6241, 6254, 6281, 6321, 6494, 6521,
    6610, 6637, 6650, 6684, 6746, 6773, 6775, 6877, 6890, 6917, 6964, 7102, 7129, 7142, 7180, 7193,
    7208, 7297
],
  [
    7324, 7337, 7364, 7384, 7460, 7564, 7577, 7604, 7644, 7789, 7816, 7829, 7933, 7960, 7973, 8069,
    8096, 8136, 8187, 8240, 8287, 8425, 8452, 8465, 8492, 8543, 8556, 8596, 8610, 8733, 8773, 8862,
    8913, 8924, 9062, 9089, 9102, 9129, 9142, 9220, 9329, 9342, 9369, 9409, 9505, 9576, 9596, 9604,
    9749, 9776
],
  [
    9789, 9816, 9856, 9907, 9967, 10029, 10056, 10096, 10185, 10263, 10276, 10281, 10385, 10412, 10425, 10452,
    10465, 10499, 10590, 10692, 10732, 10828, 10904, 10917, 11022, 11088, 11102, 11185, 11225, 11329, 11369, 11465,
    11541, 11554, 11581, 11594, 11645, 11685, 11698, 11725, 11745, 11821, 11861, 11950, 12001, 12023, 12056, 12145,
    12179, 12241
],
  [
    12268, 12385, 12412, 12425, 12459, 12548, 12637, 12646, 12692, 12788, 12877, 12904, 12917, 12944, 13002, 13048,
    13144, 13184, 13273, 13320, 13514, 13541, 13581, 13672, 13781, 13794, 13821, 13910, 13957, 14110, 14150, 14177,
    14190, 14217, 14426, 14488, 14515, 14555, 14644, 14735, 14844, 14871, 14884, 14911, 14958, 15049, 15111, 15151,
    15191, 15267
],
  [
    15287, 15480, 15520, 15547, 15683, 15685, 15788, 15828, 15924, 16013, 16144, 16157, 16184, 16280, 16320, 16402,
    16460, 16609, 16636, 16649, 16676, 16767
]
]
def regList7 : List ℕ := regChunks7.flatten
def regChunksAD : List (List ℕ) := [
  [
    24, 972, 1192, 1589, 1609, 1700, 2385, 3555, 3568, 4254, 5824, 6466, 8007, 8505, 8706, 9829,
    10219, 10652, 10665, 11048, 11062, 11632, 12281, 12864, 13068, 13300, 13364, 13425, 13554, 13937, 14028, 14048,
    14313, 14631, 14722, 15124, 15363, 15376, 15507, 16000, 16040, 16091, 16104, 16204, 16464
]
]
def regListAD : List ℕ := regChunksAD.flatten
def regChunks8 (a : Fin 8) : List (List ℕ) :=
  match a with
  | ⟨0, _⟩ => regChunks0
  | ⟨1, _⟩ => regChunks1
  | ⟨2, _⟩ => regChunks2
  | ⟨3, _⟩ => regChunks3
  | ⟨4, _⟩ => regChunks4
  | ⟨5, _⟩ => regChunks5
  | ⟨6, _⟩ => regChunks6
  | ⟨7, _⟩ => regChunks7

def regList8 (a : Fin 8) : List ℕ := (regChunks8 a).flatten
def grid0 : Grid3 :=
⟨
  ⟨⟨[9261],[13769],[1813],[6321,10780],[15631],[3332],[2695]⟩,⟨[12012],[56],[6965],[11473],[16324],[4025],[7847]⟩,⟨[700],[5208],[9716],[14567],[4669],[8491,9177],[12999]⟩,⟨[1393,5852],[10360],[15211],[2912],[7420],[],[13692]⟩,⟨[6545,15120],[2821],[7329],[14238],[2282],[6790],[2380,10612]⟩,⟨[3465,15813],[7973],[12824],[525],[5033],[11942],[11305]⟩,⟨[4158],[8666],[1169],[5677],[10185],[15036],[16800]⟩⟩,
  ⟨⟨[3088],[7596],[12104],[148],[7057],[10879,11565],[15730]⟩,⟨[3781,8240],[12748],[792],[5300],[9808],[14659],[16423]⟩,⟨[8933],[13441],[1485,5944],[10452],[15303],[3004],[4768]⟩,⟨[14085],[2129],[6637],[11145],[3648],[],[7519]⟩,⟨[],[11054],[3557,15905],[8065],[12573],[617],[]⟩,⟨[11698],[16549],[4250],[8758],[1261,13266],[5769],[5132]⟩,⟨[14792],[2493],[9402],[13910],[1954],[6462],[10284]⟩⟩,
  ⟨⟨[11321],[16172],[3873,8332],[12840],[884],[5392],[7156]⟩,⟨[14415],[4517],[9025],[13533],[1577,6036],[],[9907]⟩,⟨[2760],[7268],[14177],[2221],[6729],[10551,11237],[15402]⟩,⟨[7912],[12420],[464],[4972],[11881],[16732],[3747]⟩,⟨[373],[4881],[11790],[16641],[4342],[8850],[4440,12672]⟩,⟨[5525],[10033],[14884],[2585],[9494],[14002],[1360]⟩,⟨[6218,10677],[15528],[3229],[7737],[12245],[289],[2053]⟩⟩,
  ⟨⟨[5148],[9656],[14507],[4609],[9117],[13625],[983]⟩,⟨[10300],[15151],[2852],[7360],[14269],[2313],[6135]⟩,⟨[10993,15795],[3496],[8004],[12512],[556],[5064],[6828]⟩,⟨[16488],[4189],[8697,13156],[1200],[5708],[],[11980]⟩,⟨[8606],[1109],[5617],[10125],[14976],[2677],[]⟩,⟨[13758],[1802],[6310,10769],[15620],[3321],[7829],[9593]⟩,⟨[45],[6954],[11462],[16313],[4014,8473],[12981],[12344]⟩⟩,
  ⟨⟨[1376,13381],[5884],[10392],[15243],[2944],[7452],[9216]⟩,⟨[2069],[6577],[11085,15887],[3588],[8096],[12604],[14368]⟩,⟨[4820],[11729],[16580],[4281],[8789,13248],[1292],[655]⟩,⟨[9972],[14823],[2524],[9433],[13941],[1985,10217],[5807]⟩,⟨[2433],[9342],[13850],[1894],[6402,10861],[15712],[]⟩,⟨[7585],[12093],[137],[7046],[11554],[16405],[3420,4106]⟩,⟨[12737],[781],[5289],[9797],[14648],[4750],[8572]⟩⟩,
  ⟨⟨[7208],[14117],[2161],[6669],[11177],[3680],[3043]⟩,⟨[12360],[404],[4912],[11821],[16329],[4373],[8195]⟩,⟨[1048],[5556],[10064],[],[215],[9525],[8888,13347]⟩,⟨[1741],[6249],[],[859],[5367],[],[14040]⟩,⟨[15468],[3169],[7677],[12185],[229],[7138],[10960]⟩,⟨[16161],[3862,8321],[12829],[873],[5381],[9889],[11653]⟩,⟨[4506],[9014],[13522],[1566,6025],[10533],[15384],[14747]⟩⟩,
  ⟨⟨[1035],[5543],[10051],[14902],[2603],[9512],[8875]⟩,⟨[1728],[6236,10695],[15546],[3247],[7755],[12263],[]⟩,⟨[6880],[11388],[16239],[3940,8399],[12907],[951],[314]⟩,⟨[9631],[14482],[4584],[9092],[13600],[1644],[5466]⟩,⟨[],[11402],[],[6012],[10520],[15371],[]⟩,⟨[7244],[12095],[2197],[6705],[11213],[16064],[3079]⟩,⟨[12739],[440],[4948],[11857],[16708],[4409],[8231]⟩⟩
⟩
def grid1 : Grid3 :=
⟨
  ⟨⟨[9604],[],[7644],[6321],[5684],[1960],[1323]⟩,⟨[5152],[3829],[3192],[1869,14217],[1232],[9856],[]⟩,⟨[700,13048],[11725,16184],[11088,15547],[7364],[],[5404],[1680]⟩,⟨[8596],[4872],[],[2912],[],[952],[9576]⟩,⟨[],[77,12425],[11102],[10465,15267],[9142],[],[4781]⟩,⟨[8610],[7973],[6650],[6013],[4690],[],[10276,14735]⟩,⟨[4158],[3521],[2198,12145],[],[10185,14644],[8862],[]⟩⟩,
  ⟨⟨[344,12692],[11369,15828],[10732,15191],[9409],[],[5048],[13672]⟩,⟨[8240],[6917],[],[2556],[13581],[596,12944],[9220]⟩,⟨[],[64,12412],[],[10452,14911],[9129],[8492],[4768]⟩,⟨[],[7960],[6637],[6000],[4677],[],[10263]⟩,⟨[3802],[3165],[1842,14190],[],[],[],[5468]⟩,⟨[11698,16157],[15520],[7337],[],[5377],[4054,16402],[1016]⟩,⟨[4845],[],[2885],[1562,13910],[925,13273],[11950],[]⟩⟩,
  ⟨⟨[3432],[2109,12056],[],[10096,14555],[8773],[8136],[4412]⟩,⟨[],[7604],[6281],[5644],[4321],[3684],[9907,16767]⟩,⟨[3789],[3152],[1829,14177],[],[9816,16676],[],[5455]⟩,⟨[11685,16144],[],[7324],[],[5364],[4041],[1003]⟩,⟨[6890],[],[2529],[],[912,12917],[11594],[8556]⟩,⟨[37,12385],[],[10425,14884],[9102],[8465],[7142],[]⟩,⟨[7933],[6610],[5973],[4650],[],[289,12637],[8913]⟩⟩,
  ⟨⟨[],[2796],[1473,13821],[836,13184],[11861,16320],[15683],[5099]⟩,⟨[11329,15788],[10692,15151],[9369],[],[5008],[],[647]⟩,⟨[6877],[],[2516],[13541],[556,12904],[11581],[8543,13002]⟩,⟨[],[],[10412,14871],[9089],[8452],[7129],[]⟩,⟨[7577],[6254],[5617],[4294],[],[2334],[]⟩,⟨[3125],[1802,14150],[1165],[9789,16649],[],[7829],[4105]⟩,⟨[15480],[7297],[],[5337],[4014],[3377],[12001,16460]⟩⟩,
  ⟨⟨[6521],[5884],[4561],[],[200,12548],[11225],[8187,12646]⟩,⟨[2069],[],[10056,14515],[8733],[8096],[6773],[3735]⟩,⟨[7564,12023],[6241],[5604],[4281],[3644],[2321,12268],[]⟩,⟨[3112],[1789,13794],[1152],[9776,16636],[],[7816],[4092]⟩,⟨[],[9342],[],[4981],[3658],[3021],[11645]⟩,⟨[],[2489],[13514],[529,12877],[11554,16013],[10917],[7193]⟩,⟨[11022],[10385,14844],[9062],[8425],[7102],[],[340]⟩⟩,
  ⟨⟨[7208],[],[5248],[3925],[3288],[1965],[]⟩,⟨[2756],[1433,13781],[796,13144],[11821,16280],[15643],[7460],[]⟩,⟨[15111],[9329],[],[4968],[],[3008],[]⟩,⟨[],[2476],[],[516],[11541],[10904],[7180]⟩,⟨[],[10029,14488],[],[8069],[6746],[],[]⟩,⟨[5528,6214],[],[],[],[2294,12241],[],[10281]⟩,⟨[1076,1762,14110],[],[9749,16609],[],[7789],[],[]⟩⟩,
  ⟨⟨[8924],[8287],[6964],[],[2603],[],[10590,15049]⟩,⟨[4472],[],[111,12459],[],[10499,11185,14958],[6775],[6138]⟩,⟨[9967,14426],[],[],[6684],[6047],[2323],[]⟩,⟨[5515],[4192],[],[2232,12179],[],[],[]⟩,⟨[720],[11745],[],[7384],[],[5424],[]⟩,⟨[],[4892],[],[2932],[13957],[13320],[9596]⟩,⟨[],[440,12788],[11465,15924],[10828,15287],[9505],[],[2743]⟩⟩
⟩
def grid2 : Grid3 :=
⟨
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[8505],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[11048,15507],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[11062],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[16040],[]⟩,⟨[24],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[12281],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[10665,15124],[],[],[],[],[],[16104]⟩,⟨[],[],[],[],[],[15376],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[10652],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[15363],[]⟩,⟨[],[],[8706],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[8007],[],[],[],[]⟩,⟨[],[],[],[],[],[10219],[]⟩,⟨[13068],[16204],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[13425],[],[],[],[],[],[]⟩⟩
⟩
def grid3 : Grid3 :=
⟨
  ⟨⟨[16464],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[14028]⟩,⟨[],[],[],[],[1589,13937],[13300],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[5824]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[14722]⟩,⟨[],[],[],[],[9829,14631],[],[]⟩,⟨[],[],[],[],[],[],[13364]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[1192],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[13554],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[14313],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[11632,16091]⟩,⟨[],[],[],[12864],[16000],[],[]⟩,⟨[],[],[],[],[],[],[2385]⟩,⟨[],[],[3568,4254],[],[],[],[]⟩,⟨[],[],[],[],[],[6466],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[3555],[],[],[],[]⟩,⟨[],[],[],[],[],[],[1700,14048]⟩,⟨[],[],[],[],[1609],[972],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩
⟩
def grid4 : Grid3 :=
⟨
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[14329],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[15996],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[13065],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[15075]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[10708],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[13677]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[1553],[],[6110],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩
⟩
def grid5 : Grid3 :=
⟨
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[14329],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[15996],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[13358]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[13158],[],[],[],[]⟩,⟨[],[],[],[],[],[],[14733]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[14027]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[1553],[],[],[]⟩,⟨[],[],[],[],[],[3716],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩
⟩
def grid6 : Grid3 :=
⟨
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[16046],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[13065],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[15075]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[10708],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[13677]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[12277],[]⟩,⟨[],[],[15910],[],[],[6110],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩
⟩
def grid7 : Grid3 :=
⟨
  ⟨⟨[9604],[],[7644],[6321],[5684],[1960],[1323]⟩,⟨[5152],[3829],[3192],[1869,14217],[1232],[9856],[]⟩,⟨[700,13048],[11725,16184],[11088,15547],[7364],[],[5404],[1680]⟩,⟨[8596],[4872],[],[2912],[],[952],[9576]⟩,⟨[],[77,12425],[11102],[10465,15267],[9142],[],[4781]⟩,⟨[8610],[7973],[6650],[6013],[4690],[],[10276,14735]⟩,⟨[4158],[3521],[2198,12145],[],[10185,14644],[8862],[]⟩⟩,
  ⟨⟨[344,12692],[11369,15828],[10732,15191],[9409],[],[5048],[13672]⟩,⟨[8240],[6917],[],[2556],[13581],[596,12944],[9220]⟩,⟨[],[64,12412],[],[10452,14911],[9129],[8492],[4768]⟩,⟨[],[7960],[6637],[6000],[4677],[],[10263]⟩,⟨[3802],[3165],[1842,14190],[],[],[],[5468]⟩,⟨[11698,16157],[15520],[7337],[],[5377],[4054,16402],[1016]⟩,⟨[4845],[],[2885],[1562,13910],[925,13273],[11950],[]⟩⟩,
  ⟨⟨[3432],[2109,12056],[],[10096,14555],[8773],[8136],[4412]⟩,⟨[],[7604],[6281],[5644],[4321],[3684],[9907,16767]⟩,⟨[3789],[3152],[1829,14177],[],[9816,16676],[],[5455]⟩,⟨[11685,16144],[],[7324],[],[5364],[4041],[1003]⟩,⟨[6890],[],[2529],[],[912,12917],[11594],[8556]⟩,⟨[37,12385],[],[10425,14884],[9102],[8465],[7142],[]⟩,⟨[7933],[6610],[5973],[4650],[],[289,12637],[8913]⟩⟩,
  ⟨⟨[],[2796],[1473,13821],[836,13184],[11861,16320],[15683],[5099]⟩,⟨[11329,15788],[10692,15151],[9369],[],[5008],[],[647]⟩,⟨[6877],[],[2516],[13541],[556,12904],[11581],[8543,13002]⟩,⟨[],[],[10412,14871],[9089],[8452],[7129],[]⟩,⟨[7577],[6254],[5617],[4294],[],[2334],[]⟩,⟨[3125],[1802,14150],[1165],[9789,16649],[],[7829],[4105]⟩,⟨[15480],[7297],[],[5337],[4014],[3377],[12001,16460]⟩⟩,
  ⟨⟨[6521],[5884],[4561],[],[200,12548],[11225],[8187,12646]⟩,⟨[2069],[],[10056,14515],[8733],[8096],[6773],[3735]⟩,⟨[7564,12023],[6241],[5604],[4281],[3644],[2321,12268],[]⟩,⟨[3112],[1789,13794],[1152],[9776,16636],[],[7816],[]⟩,⟨[],[9342],[],[4981],[3658],[3021],[11645]⟩,⟨[],[2489],[13514],[529,12877],[11554,16013],[10917],[7193]⟩,⟨[11022],[10385,14844],[9062],[8425],[7102],[],[340]⟩⟩,
  ⟨⟨[7208],[],[5248],[3925],[3288],[1965,15685],[]⟩,⟨[2756],[1433,13781],[796,13144],[11821,16280],[],[7460],[]⟩,⟨[15111],[9329],[],[4968],[],[3008],[]⟩,⟨[],[2476],[],[516],[11541],[10904],[6494,7180]⟩,⟨[],[10029,14488],[],[8069],[6746],[],[]⟩,⟨[5528,6214],[],[],[],[2294,12241],[],[10281]⟩,⟨[1076,1762,14110],[],[9749,16609],[],[7789],[],[]⟩⟩,
  ⟨⟨[8924],[8287],[6964],[],[2603],[],[10590,15049]⟩,⟨[4472],[],[111,12459],[],[10499,11185,14958],[6775],[6138]⟩,⟨[9967,14426],[],[],[6684],[6047],[2323],[]⟩,⟨[5515],[4192],[],[2232,12179],[],[],[]⟩,⟨[720],[11745],[],[7384],[],[5424],[]⟩,⟨[],[4892],[],[2932],[13957],[13320],[9596]⟩,⟨[],[440,12788],[11465,15924],[10828,15287],[9505],[],[2743]⟩⟩
⟩
def gridAD : Grid3 :=
⟨
  ⟨⟨[16464],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[14028]⟩,⟨[],[],[],[],[1589,13937],[13300],[]⟩,⟨[],[],[],[],[],[8505],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[5824]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[14722]⟩,⟨[],[],[],[],[9829,14631],[],[]⟩,⟨[],[],[],[],[],[],[13364]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[1192],[],[],[]⟩,⟨[],[11048,15507],[],[],[],[],[]⟩,⟨[],[],[],[13554],[],[],[]⟩,⟨[],[11062],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[16040],[]⟩,⟨[24],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[12281],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[10665,15124],[],[],[],[],[],[16104]⟩,⟨[],[],[],[],[],[15376],[]⟩,⟨[],[],[],[],[],[],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[14313],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[10652],[],[],[],[],[],[11632,16091]⟩,⟨[],[],[],[12864],[16000],[15363],[]⟩,⟨[],[],[8706],[],[],[],[2385]⟩,⟨[],[],[3568,4254],[],[],[],[]⟩,⟨[],[],[],[],[],[6466],[]⟩⟩,
  ⟨⟨[],[],[],[],[],[],[]⟩,⟨[],[],[],[],[],[],[]⟩,⟨[],[],[8007],[],[],[],[]⟩,⟨[],[],[3555],[],[],[10219],[]⟩,⟨[13068],[16204],[],[],[],[],[1700,14048]⟩,⟨[],[],[],[],[1609],[972],[]⟩,⟨[13425],[],[],[],[],[],[]⟩⟩
⟩
def grid8 (a : Fin 8) : Grid3 :=
  match a with
  | ⟨0, _⟩ => grid0
  | ⟨1, _⟩ => grid1
  | ⟨2, _⟩ => grid2
  | ⟨3, _⟩ => grid3
  | ⟨4, _⟩ => grid4
  | ⟨5, _⟩ => grid5
  | ⟨6, _⟩ => grid6
  | ⟨7, _⟩ => grid7

private lemma regChunks0_sorted : checkChunksSortedNat 0 regChunks0 = true := by decide
private lemma regChunks0_lt : regChunks0.all (fun c => c.all fun v => v < 16807) = true := by decide
private lemma grid0_complete_chk : regChunks0.all (fun c => gridComplete grid0 c) = true := by decide
private lemma regChunks1_sorted : checkChunksSortedNat 0 regChunks1 = true := by decide
private lemma regChunks1_lt : regChunks1.all (fun c => c.all fun v => v < 16807) = true := by decide
private lemma grid1_complete_chk : regChunks1.all (fun c => gridComplete grid1 c) = true := by decide
private lemma regChunks2_sorted : checkChunksSortedNat 0 regChunks2 = true := by decide
private lemma regChunks2_lt : regChunks2.all (fun c => c.all fun v => v < 16807) = true := by decide
private lemma grid2_complete_chk : regChunks2.all (fun c => gridComplete grid2 c) = true := by decide
private lemma regChunks3_sorted : checkChunksSortedNat 0 regChunks3 = true := by decide
private lemma regChunks3_lt : regChunks3.all (fun c => c.all fun v => v < 16807) = true := by decide
private lemma grid3_complete_chk : regChunks3.all (fun c => gridComplete grid3 c) = true := by decide
private lemma regChunks4_sorted : checkChunksSortedNat 0 regChunks4 = true := by decide
private lemma regChunks4_lt : regChunks4.all (fun c => c.all fun v => v < 16807) = true := by decide
private lemma grid4_complete_chk : regChunks4.all (fun c => gridComplete grid4 c) = true := by decide
private lemma regChunks5_sorted : checkChunksSortedNat 0 regChunks5 = true := by decide
private lemma regChunks5_lt : regChunks5.all (fun c => c.all fun v => v < 16807) = true := by decide
private lemma grid5_complete_chk : regChunks5.all (fun c => gridComplete grid5 c) = true := by decide
private lemma regChunks6_sorted : checkChunksSortedNat 0 regChunks6 = true := by decide
private lemma regChunks6_lt : regChunks6.all (fun c => c.all fun v => v < 16807) = true := by decide
private lemma grid6_complete_chk : regChunks6.all (fun c => gridComplete grid6 c) = true := by decide
private lemma regChunks7_sorted : checkChunksSortedNat 0 regChunks7 = true := by decide
private lemma regChunks7_lt : regChunks7.all (fun c => c.all fun v => v < 16807) = true := by decide
private lemma grid7_complete_chk : regChunks7.all (fun c => gridComplete grid7 c) = true := by decide
lemma regList8_nodup (a : Fin 8) : (regList8 a).Nodup := by
  fin_cases a
  · exact nodup_flatten_of_checkChunksSortedNat regChunks0_sorted
  · exact nodup_flatten_of_checkChunksSortedNat regChunks1_sorted
  · exact nodup_flatten_of_checkChunksSortedNat regChunks2_sorted
  · exact nodup_flatten_of_checkChunksSortedNat regChunks3_sorted
  · exact nodup_flatten_of_checkChunksSortedNat regChunks4_sorted
  · exact nodup_flatten_of_checkChunksSortedNat regChunks5_sorted
  · exact nodup_flatten_of_checkChunksSortedNat regChunks6_sorted
  · exact nodup_flatten_of_checkChunksSortedNat regChunks7_sorted

lemma regList8_lt (a : Fin 8) : (regList8 a).all (fun v => v < 16807) = true := by
  fin_cases a
  · exact all_flatten_of_chunks regChunks0_lt
  · exact all_flatten_of_chunks regChunks1_lt
  · exact all_flatten_of_chunks regChunks2_lt
  · exact all_flatten_of_chunks regChunks3_lt
  · exact all_flatten_of_chunks regChunks4_lt
  · exact all_flatten_of_chunks regChunks5_lt
  · exact all_flatten_of_chunks regChunks6_lt
  · exact all_flatten_of_chunks regChunks7_lt

private lemma regListAD_eq : regChunksAD.all (fun c => c.all fun v => regChunks2.any (·.contains v) || regChunks3.any (·.contains v)) = true ∧
    regChunks2.all (fun c => c.all fun v => regChunksAD.any (·.contains v)) = true ∧
    regChunks3.all (fun c => c.all fun v => regChunksAD.any (·.contains v)) = true := by decide
private lemma gridN_complete : gridComplete grid1 regList1 = true := gridComplete_flatten grid1_complete_chk
private lemma gridN_s0 : gridSoundSlice grid1.v0 regChunks1 = true := by decide
private lemma gridN_s1 : gridSoundSlice grid1.v1 regChunks1 = true := by decide
private lemma gridN_s2 : gridSoundSlice grid1.v2 regChunks1 = true := by decide
private lemma gridN_s3 : gridSoundSlice grid1.v3 regChunks1 = true := by decide
private lemma gridN_s4 : gridSoundSlice grid1.v4 regChunks1 = true := by decide
private lemma gridN_s5 : gridSoundSlice grid1.v5 regChunks1 = true := by decide
private lemma gridN_s6 : gridSoundSlice grid1.v6 regChunks1 = true := by decide
private lemma gridN_sound : gridSound grid1 regList1 = true :=
  gridSound_of_chunks (by simp only [gridSoundChunks, Vec7.all, gridN_s0, gridN_s1, gridN_s2, gridN_s3, gridN_s4, gridN_s5, gridN_s6]; rfl)
private lemma gridAD_complete : gridComplete gridAD regListAD = true :=
  gridComplete_flatten (by decide : regChunksAD.all (fun c => gridComplete gridAD c) = true)
private lemma gridAD_sound : gridSound gridAD regListAD = true :=
  gridSound_of_chunks (by decide : gridSoundChunks gridAD regChunksAD = true)
private lemma indep_chk_0 : checkIndepGrid grid0 regList0 = true :=
  checkIndepGrid_flatten (by decide : regChunks0.all (fun c => checkIndepGrid grid0 c) = true)
private lemma indep_chk_1 : checkIndepGrid grid1 regList1 = true :=
  checkIndepGrid_flatten (by decide : regChunks1.all (fun c => checkIndepGrid grid1 c) = true)
private lemma indep_chk_2 : checkIndepGrid grid2 regList2 = true :=
  checkIndepGrid_flatten (by decide : regChunks2.all (fun c => checkIndepGrid grid2 c) = true)
private lemma indep_chk_3 : checkIndepGrid grid3 regList3 = true :=
  checkIndepGrid_flatten (by decide : regChunks3.all (fun c => checkIndepGrid grid3 c) = true)
private lemma indep_chk_4 : checkIndepGrid grid4 regList4 = true :=
  checkIndepGrid_flatten (by decide : regChunks4.all (fun c => checkIndepGrid grid4 c) = true)
private lemma indep_chk_5 : checkIndepGrid grid5 regList5 = true :=
  checkIndepGrid_flatten (by decide : regChunks5.all (fun c => checkIndepGrid grid5 c) = true)
private lemma indep_chk_6 : checkIndepGrid grid6 regList6 = true :=
  checkIndepGrid_flatten (by decide : regChunks6.all (fun c => checkIndepGrid grid6 c) = true)
private lemma indep_chk_7 : checkIndepGrid grid7 regList7 = true :=
  checkIndepGrid_flatten (by decide : regChunks7.all (fun c => checkIndepGrid grid7 c) = true)
private lemma sep_chk_0_4 : checkSepGrid grid4 regList0 regList4 = true :=
  checkSepGrid_flatten grid4_complete_chk (by decide : regChunks0.all (fun c => c.all fun v => !(gridAnyNbr grid4 v (adjNat5 v))) = true)
private lemma sep_chk_0_5 : checkSepGrid grid5 regList0 regList5 = true :=
  checkSepGrid_flatten grid5_complete_chk (by decide : regChunks0.all (fun c => c.all fun v => !(gridAnyNbr grid5 v (adjNat5 v))) = true)
private lemma sep_chk_0_6 : checkSepGrid grid6 regList0 regList6 = true :=
  checkSepGrid_flatten grid6_complete_chk (by decide : regChunks0.all (fun c => c.all fun v => !(gridAnyNbr grid6 v (adjNat5 v))) = true)
private lemma sep_chk_1_2 : checkSepGrid grid2 regList1 regList2 = true :=
  checkSepGrid_flatten grid2_complete_chk (by decide : regChunks1.all (fun c => c.all fun v => !(gridAnyNbr grid2 v (adjNat5 v))) = true)
private lemma sep_chk_1_3 : checkSepGrid grid3 regList1 regList3 = true :=
  checkSepGrid_flatten grid3_complete_chk (by decide : regChunks1.all (fun c => c.all fun v => !(gridAnyNbr grid3 v (adjNat5 v))) = true)
private lemma sep_chk_1_4 : checkSepGrid grid4 regList1 regList4 = true :=
  checkSepGrid_flatten grid4_complete_chk (by decide : regChunks1.all (fun c => c.all fun v => !(gridAnyNbr grid4 v (adjNat5 v))) = true)
private lemma sep_chk_1_5 : checkSepGrid grid5 regList1 regList5 = true :=
  checkSepGrid_flatten grid5_complete_chk (by decide : regChunks1.all (fun c => c.all fun v => !(gridAnyNbr grid5 v (adjNat5 v))) = true)
private lemma sep_chk_1_6 : checkSepGrid grid6 regList1 regList6 = true :=
  checkSepGrid_flatten grid6_complete_chk (by decide : regChunks1.all (fun c => c.all fun v => !(gridAnyNbr grid6 v (adjNat5 v))) = true)
private lemma sep_chk_2_3 : checkSepGrid grid3 regList2 regList3 = true :=
  checkSepGrid_flatten grid3_complete_chk (by decide : regChunks2.all (fun c => c.all fun v => !(gridAnyNbr grid3 v (adjNat5 v))) = true)
private lemma sep_chk_2_5 : checkSepGrid grid5 regList2 regList5 = true :=
  checkSepGrid_flatten grid5_complete_chk (by decide : regChunks2.all (fun c => c.all fun v => !(gridAnyNbr grid5 v (adjNat5 v))) = true)
private lemma sep_chk_2_7 : checkSepGrid grid7 regList2 regList7 = true :=
  checkSepGrid_flatten grid7_complete_chk (by decide : regChunks2.all (fun c => c.all fun v => !(gridAnyNbr grid7 v (adjNat5 v))) = true)
private lemma sep_chk_3_6 : checkSepGrid grid6 regList3 regList6 = true :=
  checkSepGrid_flatten grid6_complete_chk (by decide : regChunks3.all (fun c => c.all fun v => !(gridAnyNbr grid6 v (adjNat5 v))) = true)
private lemma sep_chk_3_7 : checkSepGrid grid7 regList3 regList7 = true :=
  checkSepGrid_flatten grid7_complete_chk (by decide : regChunks3.all (fun c => c.all fun v => !(gridAnyNbr grid7 v (adjNat5 v))) = true)
private lemma sep_chk_5_7 : checkSepGrid grid7 regList5 regList7 = true :=
  checkSepGrid_flatten grid7_complete_chk (by decide : regChunks5.all (fun c => c.all fun v => !(gridAnyNbr grid7 v (adjNat5 v))) = true)

noncomputable def reg5 (a : Fin 8) : Finset V5 := toFinset5 (regList8 a)

noncomputable def reg5N : Finset V5 := reg5 1
noncomputable def reg5AD : Finset V5 := toFinset5 regListAD

lemma reg5AD_eq_union : reg5AD = reg5 2 ∪ reg5 3 := by
  ext x
  simp only [reg5AD, reg5, regList8, regChunks8, regListAD, toFinset5, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 := List.all_eq_true.mp (all_flatten_of_chunks regListAD_eq.1) v hv
    simp only [Bool.or_eq_true] at h1
    rcases h1 with h2 | h3
    · left; exact ⟨v, mem_flatten_of_any_contains h2, rfl⟩
    · right; exact ⟨v, mem_flatten_of_any_contains h3, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, mem_flatten_of_any_contains (List.all_eq_true.mp (all_flatten_of_chunks regListAD_eq.2.1) v hv), rfl⟩
    · exact ⟨v, mem_flatten_of_any_contains (List.all_eq_true.mp (all_flatten_of_chunks regListAD_eq.2.2) v hv), rfl⟩

lemma reg5_indep (a : Fin 8) : IsIndep1 (reg5 a) := by
  fin_cases a
  · exact indep1_of_checkIndepGrid indep_chk_0
  · exact indep1_of_checkIndepGrid indep_chk_1
  · exact indep1_of_checkIndepGrid indep_chk_2
  · exact indep1_of_checkIndepGrid indep_chk_3
  · exact indep1_of_checkIndepGrid indep_chk_4
  · exact indep1_of_checkIndepGrid indep_chk_5
  · exact indep1_of_checkIndepGrid indep_chk_6
  · exact indep1_of_checkIndepGrid indep_chk_7

lemma reg5_sep (a b : Fin 8) (hab : sep8b a b = true) : Sep1 (reg5 a) (reg5 b) := by
  have symm1 : ∀ {X Y : Finset V5}, Sep1 X Y → Sep1 Y X :=
    fun h u hu v hv hadj => h v hv u hu (adj5_symm hadj)
  fin_cases a <;> fin_cases b <;> simp only [sep8b] at hab
  all_goals try exact Bool.noConfusion hab
  · exact sep1_of_checkSepGrid sep_chk_0_4
  · exact sep1_of_checkSepGrid sep_chk_0_5
  · exact sep1_of_checkSepGrid sep_chk_0_6
  · exact sep1_of_checkSepGrid sep_chk_1_2
  · exact sep1_of_checkSepGrid sep_chk_1_3
  · exact sep1_of_checkSepGrid sep_chk_1_4
  · exact sep1_of_checkSepGrid sep_chk_1_5
  · exact sep1_of_checkSepGrid sep_chk_1_6
  · exact symm1 (sep1_of_checkSepGrid sep_chk_1_2)
  · exact sep1_of_checkSepGrid sep_chk_2_3
  · exact sep1_of_checkSepGrid sep_chk_2_5
  · exact sep1_of_checkSepGrid sep_chk_2_7
  · exact symm1 (sep1_of_checkSepGrid sep_chk_1_3)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_2_3)
  · exact sep1_of_checkSepGrid sep_chk_3_6
  · exact sep1_of_checkSepGrid sep_chk_3_7
  · exact symm1 (sep1_of_checkSepGrid sep_chk_0_4)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_1_4)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_0_5)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_1_5)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_2_5)
  · exact sep1_of_checkSepGrid sep_chk_5_7
  · exact symm1 (sep1_of_checkSepGrid sep_chk_0_6)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_1_6)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_3_6)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_2_7)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_3_7)
  · exact symm1 (sep1_of_checkSepGrid sep_chk_5_7)

lemma reg5_card (a : Fin 8) : (reg5 a).card = ((regChunks8 a).map List.length).sum := by
  have h := card_toFinset5_eq (regList8_nodup a) (regList8_lt a)
  rw [regList8, List.length_flatten] at h
  exact h

private lemma decode5_surj : Function.Surjective (fun i : Fin 16807 => decode5 i.val) := by
  intro x
  have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt
  have h3 := (x 3).isLt; have h4 := (x 4).isLt
  refine ⟨⟨(x 0).val + 7 * (x 1).val + 49 * (x 2).val + 343 * (x 3).val + 2401 * (x 4).val, by omega⟩, ?_⟩
  funext i
  fin_cases i
  · exact Fin.ext (by show ((x 0).val + 7 * (x 1).val + 49 * (x 2).val + 343 * (x 3).val + 2401 * (x 4).val) % 7 = (x 0).val; omega)
  · exact Fin.ext (by show (((x 0).val + 7 * (x 1).val + 49 * (x 2).val + 343 * (x 3).val + 2401 * (x 4).val) / 7) % 7 = (x 1).val; omega)
  · exact Fin.ext (by show (((x 0).val + 7 * (x 1).val + 49 * (x 2).val + 343 * (x 3).val + 2401 * (x 4).val) / 49) % 7 = (x 2).val; omega)
  · exact Fin.ext (by show (((x 0).val + 7 * (x 1).val + 49 * (x 2).val + 343 * (x 3).val + 2401 * (x 4).val) / 343) % 7 = (x 3).val; omega)
  · exact Fin.ext (by show (((x 0).val + 7 * (x 1).val + 49 * (x 2).val + 343 * (x 3).val + 2401 * (x 4).val) / 2401) % 7 = (x 4).val; omega)

lemma finite_V5 : Finite V5 := Finite.of_surjective _ decode5_surj

noncomputable def evenSet5 : Finset V5 :=
  (haveI : Finite V5 := finite_V5; Set.toFinite {y : V5 | ∃ x ∈ reg5N, adj5 y x}).toFinset

noncomputable def oddSet5 : Finset V5 :=
  (haveI : Finite V5 := finite_V5; Set.toFinite {y : V5 | ∃ x ∈ reg5AD, adj5 y x}).toFinset

private lemma mem_evenSet5_iff (y : V5) : y ∈ evenSet5 ↔ ∃ x ∈ reg5N, adj5 y x := by
  simp only [evenSet5, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma mem_oddSet5_iff (y : V5) : y ∈ oddSet5 ↔ ∃ x ∈ reg5AD, adj5 y x := by
  simp only [oddSet5, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

lemma mem_evenSet5_of_adj {x : V5} (hx : x ∈ reg5N) {y : V5} (h : adj5 y x) : y ∈ evenSet5 :=
  (mem_evenSet5_iff y).mpr ⟨x, hx, h⟩

lemma mem_oddSet5_of_adj {x : V5} (hx : x ∈ reg5AD) {y : V5} (h : adj5 y x) : y ∈ oddSet5 :=
  (mem_oddSet5_iff y).mpr ⟨x, hx, h⟩

def inEvenGrid (v : ℕ) : Bool := gridAnyNbr grid1 v (adjNat5 v)

def inOddGrid (v : ℕ) : Bool := gridAnyNbr gridAD v (adjNat5 v)

lemma mem_evenSet5_iff_grid (v : ℕ) : decode5 v ∈ evenSet5 ↔ inEvenGrid v = true := by
  rw [mem_evenSet5_iff]
  constructor
  · rintro ⟨x, hx, hadj⟩
    simp only [reg5N, reg5, regList8, regChunks8, toFinset5, List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hadjB := (adjNat5_eq_true_iff v y).mpr hadj
    exact gridAnyNbr_eq_true_of_mem gridN_complete hy hadjB hadjB
  · intro h
    rcases mem_of_gridAnyNbr gridN_sound h with ⟨y, hy, hadjB⟩
    refine ⟨decode5 y, ?_, (adjNat5_eq_true_iff v y).mp hadjB⟩
    simp only [reg5N, reg5, regList8, regChunks8, toFinset5, List.mem_toFinset, List.mem_map]
    exact ⟨y, hy, rfl⟩

lemma mem_oddSet5_iff_grid (v : ℕ) : decode5 v ∈ oddSet5 ↔ inOddGrid v = true := by
  rw [mem_oddSet5_iff]
  constructor
  · rintro ⟨x, hx, hadj⟩
    simp only [reg5AD, toFinset5, List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hadjB := (adjNat5_eq_true_iff v y).mpr hadj
    exact gridAnyNbr_eq_true_of_mem gridAD_complete hy hadjB hadjB
  · intro h
    rcases mem_of_gridAnyNbr gridAD_sound h with ⟨y, hy, hadjB⟩
    refine ⟨decode5 y, ?_, (adjNat5_eq_true_iff v y).mp hadjB⟩
    simp only [reg5AD, toFinset5, List.mem_toFinset, List.mem_map]
    exact ⟨y, hy, rfl⟩

def single5Equiv : V5 ≃ (Fin 1 → V5) where
  toFun v _ := v
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i; rfl

noncomputable def lift1 (S : Finset V5) : Finset (Fin 1 → V5) :=
  S.map single5Equiv.toEmbedding

lemma lift1_card (S : Finset V5) : (lift1 S).card = S.card := Finset.card_map _

lemma lift1_indep {S : Finset V5} (h : IsIndep1 S) : IsIndep5 1 (lift1 S) := by
  intro u hu v hv hne hadj
  rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
  exact h a ha b hb (fun heq => hne (by subst heq; rfl)) (hadj 0)

lemma lift1_sep {A B : Finset V5} (h : Sep1 A B) : Sep5 1 (lift1 A) (lift1 B) := by
  intro u hu v hv hadj
  rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
  exact h a ha b hb (hadj 0)

noncomputable def baseSys : ColoredSys 1 where
  reg c := lift1 (reg5 ⟨c.val, by omega⟩)
  indep c := lift1_indep (reg5_indep ⟨c.val, by omega⟩)
  sep a b hab := lift1_sep (reg5_sep ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (by
    fin_cases a <;> fin_cases b <;> simp only [reqSep, sep8b] at hab ⊢ <;> exact hab))

lemma baseSys_cards :
    (baseSys.reg 0).card = 359 ∧ (baseSys.reg 1).card = 322 ∧ (baseSys.reg 2).card = 19 ∧
    (baseSys.reg 3).card = 26 ∧ (baseSys.reg 4).card = 8 ∧ (baseSys.reg 5).card = 8 ∧
    (baseSys.reg 6).card = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [baseSys]; rw [lift1_card, reg5_card]; decide)

lemma baseSys_isFlat : IsFlat reg5N reg5AD baseSys := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    have hnotAD : a ∉ reg5AD := by
      intro hAD
      rw [reg5AD_eq_union, Finset.mem_union] at hAD
      rcases hAD with hA | hD
      · exact reg5_sep 1 2 rfl a ha a hA (adj5_refl a)
      · exact reg5_sep 1 3 rfl a ha a hD (adj5_refl a)
    refine ⟨fun i => by fin_cases i; exact Or.inl ha, ?_⟩
    have hemp : (Finset.univ.filter fun i : Fin 1 => single5Equiv.toEmbedding a i ∈ reg5AD) = ∅ := by
      ext i; fin_cases i; simp [single5Equiv, hnotAD]
    rw [hemp]; simp
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    have hAD : a ∈ reg5AD := by rw [reg5AD_eq_union]; exact Finset.mem_union_left _ ha
    refine ⟨fun i => by fin_cases i; exact Or.inr hAD, ?_⟩
    have huniv : (Finset.univ.filter fun i : Fin 1 => single5Equiv.toEmbedding a i ∈ reg5AD) = Finset.univ := by
      ext i; fin_cases i; simp [single5Equiv, hAD]
    rw [huniv]; simp
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    have hAD : a ∈ reg5AD := by rw [reg5AD_eq_union]; exact Finset.mem_union_right _ ha
    refine ⟨fun i => by fin_cases i; exact Or.inr hAD, ?_⟩
    have huniv : (Finset.univ.filter fun i : Fin 1 => single5Equiv.toEmbedding a i ∈ reg5AD) = Finset.univ := by
      ext i; fin_cases i; simp [single5Equiv, hAD]
    rw [huniv]; simp

noncomputable def starFamily : Seed8Family where
  reg a := (reg5 a).image isoStarV5
  indep a := by
    intro u hu v hv hne hadj
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact reg5_indep a x hx y hy (fun h => hne (by subst h; rfl)) ((adj5_isoStarV5_iff x y).mp hadj)
  sep a b hab := by
    intro u hu v hv hadj
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact reg5_sep a b hab x hx y hy ((adj5_isoStarV5_iff x y).mp hadj)

lemma card_filter_toFinset5_image (f : ℕ → ℕ) (fV : V5 → V5)
    (hfV : ∀ v, decode5 (f v) = fV (decode5 v)) (hfInj : Function.Injective fV)
    (P : V5 → Prop) [DecidablePred P] (p : ℕ → Bool) (hPp : ∀ v, P (decode5 v) ↔ p v = true)
    (cs : List (List ℕ)) (hnd : cs.flatten.Nodup) (hlt : cs.flatten.all (fun v => v < 16807) = true) :
    (((toFinset5 cs.flatten).image fV).filter P).card =
      (cs.map fun c => (c.filter fun v => p (f v)).length).sum := by
  have h1 : ((toFinset5 cs.flatten).image fV).filter P =
      (((cs.flatten.filter fun v => p (f v)).map (fun v => fV (decode5 v)))).toFinset := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, toFinset5, List.mem_toFinset, List.mem_map,
      List.mem_filter]
    constructor
    · rintro ⟨⟨x, ⟨v, hv, rfl⟩, rfl⟩, hP⟩
      refine ⟨v, ⟨hv, (hPp (f v)).mp ?_⟩, rfl⟩
      rwa [hfV v]
    · rintro ⟨v, ⟨hv, hpv⟩, rfl⟩
      refine ⟨⟨decode5 v, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
      rw [← hfV v]
      exact (hPp (f v)).mpr hpv
  rw [h1, List.toFinset_card_of_nodup, List.length_map, length_filter_flatten]
  refine List.Nodup.map_on (fun a ha b hb heq => decode5_inj ?_ ?_ (hfInj heq)) (hnd.filter _)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp hlt a (List.mem_filter.mp ha).1)
  · exact decide_eq_true_eq.mp (List.all_eq_true.mp hlt b (List.mem_filter.mp hb).1)

def profStar (a : Fin 8) : Profile5 :=
  match a with
  | ⟨0, _⟩ => ⟨359, 359, 359, (281 : ℤ)⟩
  | ⟨1, _⟩ => ⟨322, 322, 206, (206 : ℤ)⟩
  | ⟨2, _⟩ => ⟨19, 19, 4, (4 : ℤ)⟩
  | ⟨3, _⟩ => ⟨26, 26, 0, (0 : ℤ)⟩
  | ⟨4, _⟩ => ⟨8, 8, 8, (-4 : ℤ)⟩
  | ⟨5, _⟩ => ⟨8, 8, 8, (-4 : ℤ)⟩
  | ⟨6, _⟩ => ⟨8, 8, 8, (-4 : ℤ)⟩
  | ⟨7, _⟩ => ⟨322, 322, 208, (204 : ℤ)⟩

def checkStarProf (a : Fin 8) : Bool :=
  let cs := regChunks8 a
  let pr := profStar a
  let c0 := (cs.map List.length).sum
  let c1 := (cs.map fun c => (c.filter fun v => inEvenGrid (isoStarNat v) || inOddGrid (isoStarNat v)).length).sum
  let cE := (cs.map fun c => (c.filter fun v => inEvenGrid (isoStarNat v) && !inOddGrid (isoStarNat v)).length).sum
  let cO := (cs.map fun c => (c.filter fun v => !inEvenGrid (isoStarNat v) && inOddGrid (isoStarNat v)).length).sum
  c0 == pr.n0 && c1 == pr.n1 && (cE + cO == pr.n2) && ((cE : ℤ) - (cO : ℤ) == pr.n3)
private lemma checkStarProf_0 : checkStarProf 0 = true := by decide
private lemma checkStarProf_1 : checkStarProf 1 = true := by decide
private lemma checkStarProf_2 : checkStarProf 2 = true := by decide
private lemma checkStarProf_3 : checkStarProf 3 = true := by decide
private lemma checkStarProf_4 : checkStarProf 4 = true := by decide
private lemma checkStarProf_5 : checkStarProf 5 = true := by decide
private lemma checkStarProf_6 : checkStarProf 6 = true := by decide
private lemma checkStarProf_7 : checkStarProf 7 = true := by decide

lemma profStar_matches (a : Fin 8) : ProfileMatches evenSet5 oddSet5 (starFamily.reg a) (profStar a) := by
  have hchk : checkStarProf a = true := by
    fin_cases a
    · exact checkStarProf_0
    · exact checkStarProf_1
    · exact checkStarProf_2
    · exact checkStarProf_3
    · exact checkStarProf_4
    · exact checkStarProf_5
    · exact checkStarProf_6
    · exact checkStarProf_7
  simp only [checkStarProf, Bool.and_eq_true, beq_iff_eq] at hchk
  have hnd := regList8_nodup a
  have hlt := regList8_lt a
  have hcard : (starFamily.reg a).card = ((regChunks8 a).map List.length).sum := by
    dsimp only [starFamily]
    rw [Finset.card_image_of_injective _ isoStarV5_inj, reg5_card]
  have h1 : ((starFamily.reg a).filter fun y => y ∈ evenSet5 ∨ y ∈ oddSet5).card =
      ((regChunks8 a).map fun c => (c.filter fun v => inEvenGrid (isoStarNat v) || inOddGrid (isoStarNat v)).length).sum := by
    dsimp only [starFamily, reg5, regList8]
    exact card_filter_toFinset5_image isoStarNat isoStarV5 decode5_isoStarNat isoStarV5_inj
      (fun y => y ∈ evenSet5 ∨ y ∈ oddSet5) (fun v => inEvenGrid v || inOddGrid v)
      (fun v => by simp [mem_evenSet5_iff_grid, mem_oddSet5_iff_grid]) (regChunks8 a) hnd hlt
  have hE : ((starFamily.reg a).filter fun y => y ∈ evenSet5 ∧ y ∉ oddSet5).card =
      ((regChunks8 a).map fun c => (c.filter fun v => inEvenGrid (isoStarNat v) && !inOddGrid (isoStarNat v)).length).sum := by
    dsimp only [starFamily, reg5, regList8]
    exact card_filter_toFinset5_image isoStarNat isoStarV5 decode5_isoStarNat isoStarV5_inj
      (fun y => y ∈ evenSet5 ∧ y ∉ oddSet5) (fun v => inEvenGrid v && !inOddGrid v)
      (fun v => by simp [mem_evenSet5_iff_grid, mem_oddSet5_iff_grid]) (regChunks8 a) hnd hlt
  have hO : ((starFamily.reg a).filter fun y => y ∉ evenSet5 ∧ y ∈ oddSet5).card =
      ((regChunks8 a).map fun c => (c.filter fun v => !inEvenGrid (isoStarNat v) && inOddGrid (isoStarNat v)).length).sum := by
    dsimp only [starFamily, reg5, regList8]
    exact card_filter_toFinset5_image isoStarNat isoStarV5 decode5_isoStarNat isoStarV5_inj
      (fun y => y ∉ evenSet5 ∧ y ∈ oddSet5) (fun v => !inEvenGrid v && inOddGrid v)
      (fun v => by simp [mem_evenSet5_iff_grid, mem_oddSet5_iff_grid]) (regChunks8 a) hnd hlt
  refine ⟨hcard.trans hchk.1.1.1, h1.trans hchk.1.1.2, ?_, ?_⟩
  · rw [hE, hO]; exact hchk.1.2
  · rw [hE, hO]; exact hchk.2

end ShannonC7C9aLB
