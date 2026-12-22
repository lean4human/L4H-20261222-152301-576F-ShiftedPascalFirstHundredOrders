import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor187
def F : Digits := (encodedSized 2 4 87 0x6760670067600000676067)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 7 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 7 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 7 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 2 17 0x10000)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf []) 7 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 3 33 0x100000000)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf []) 7 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 4 65 0x10000000000000000)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (Digits.leaf []) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 4 86 0x275709fd5460010026561f)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 43 0x7955ee5c9c9) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 85 0x1d32f936f92b972e418b8a)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 4 85 0x1e3590fc2dc4da9bcc5e89) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 85 0x15a554a4cb363b58f8c6e3)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 83 0x60ed033f6c71bd461e941) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 85 0x17973bdf2556c1ada0fb25)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 83 0x7ea65290c71405456fe60) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 85 0x17ccdca7a106da016b17b1)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 83 0x7f4298c8dda28db1507e0) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 86 0x304a19cf0e33cf3cc10f0e)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 83 0x7f456b128c8a513a57e79) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 86 0x2196bd778cec49c5bccf7f)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 4 85 0x19c05ddc04060aab0842f5) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 84 0xebe67c7083be2d9355ca2)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 85 0x1e530c6dd8e0453d5d2d31) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 84 0x882be85d384db8ce58b08)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 81 0x183aa3915847985e42c34) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 85 0x10517f28a745bee28a4010)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 81 0x1e4b2f1636fb228773d70) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 86 0x286fbe668c16e81a338a40)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 83 0x79520228d3e43b81cdbc0) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 86 0x233a89c05d2a0be5dd8175)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 85 0x1fb04aaafff9a5af269ec7) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 84 0x93118967d5bb89cc7ddf9)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 4 85 0x1e4ca38896cd957051b5f8) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 85 0x1893c01ae565a9edf93ad6)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 81 0x1e2db2021e65049a87e91) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 82 0x2db3ae8bda353c351199f)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 83 0x671eb86000b04a6399915) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 84 0xb6ceba38ca45f67062454)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 77 0x1fcf10114aa426ff743b) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 86 0x2a406f3c1540b664badb90)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 81 0x1fcf10114aa4268037380) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 79 0x45fe1fe05a005a5fba00)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 85 0x1fae00004aab1ab0050500) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 86 0x33b033914d20017fcd315d)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 71 0x792aaaac06aaac007f) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 65 0x116fee80000000000)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 85 0x19d819c019d80792b3754b) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 85 0x1e4ab4ffe1b555554b1fe3)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 43 0x792ad3ff86d) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 85 0x1264563321577777651325)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 83 0x617716660711111170660) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 85 0x16b006b7a107a7a7b117b1)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 83 0x78b6ce7e06c8c8c8b07e0) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 83 0x6e106e69b079de79b079b)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 83 0x7f3a2e79e143cf43b079e) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 86 0x3fc03ffca8a171fca8a14e)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 79 0x6682c5723a1766e33c95) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 85 0x1cc01ddd4c0994bc3df51e)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 85 0x18447b02fd84f6016f266e) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 86 0x38b53a53e906292d2b9f3c)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 83 0x608c0b0b606bfe203c278) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 84 0xa9001230c58a65404da9a)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 4 85 0x18248e22d817773d8ac5ee) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 80 0xa0bfb43620e144a00909)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 4 81 0x1fae00002c56e4703c0cf) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 80 0xbeda5e80e000e0ed0800)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 73 0x1fb033ff6f7c2f515fb) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 63 0x5a9a8001b6dadac4)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 73 0x1fd14514051140001ac) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 65 0x17cda100000000000)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 39 0x7f3a5143b0) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 86 0x2787b9db4a31451476c2af)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 43 0x7f456b6dc99) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 86 0x35328c2fe7cf96f95aa471)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 85 0x1e340b6ad8987f87e64b8c) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 86 0x3221aeed43bd718ccf5032)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 85 0x19befc1dc379f86180469d) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 85 0x1c1d9fc84e495254cd811c)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 85 0x19de6e5a6d8181999e4668) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 86 0x383b3e9389422dfadb0038)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 83 0x6095abdcd8db8099d8b78) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 83 0x7450df7e999a7ba8be954)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 85 0x18256af736317561542b5c) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 86 0x355cd45a9ab077e053dd49)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 79 0x60ece00104474ff89393) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 80 0xf160e16ced60ec016ce0)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 85 0x19be9a9f7ebb7dfac6dddb) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 86 0x2ba17bdc2bf5019cab2979)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 73 0x185c58003f25bf19ff3) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 82 0x2422b38026a026842022e)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 85 0x1fa8170e116876001fa8d9) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 84 0x908ae8a0b800b8b0808b8)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 77 0x1e2c3033a9d800001514) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 71 0x72202200b8a0101110)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 81 0x1e2c3033a83b380016170) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 79 0x72c462a0100010111000)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 3 55 0x608b8000808b00) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 3 64 0xe844000162c4e8a0)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 71 0x608a022e80888002e0) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 65 0x1cac4400000000000)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 3 41 0x183b2022c00) 7 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 86 0x2a81592c723011406f804f)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 3 43 0x608a62c5eb9) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 86 0x29cfa7bd038a458bbf6bfb)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 85 0x1faf9c05917c33ecfe6ca2) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 84 0x9c6a80677ce18b9790969)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 85 0x1fb624f6dea33f7c2c3654) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 86 0x33b1ae97cfb0fd70323032)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 81 0x1e35e833ae700f0fe135d) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 79 0x6170fd809c0101166170)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 85 0x19d819c66fdf92a3efdafc) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 65 0x13420000020202002)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 71 0x670760011106700176) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 66 0x3a110000101110004)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 3 43 0x78ce78b0000) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 68 0xcec00000444044010)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 3 45 0x183b2022c000) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 72 0xc04440004044000100)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 3 49 0x19d819c000000) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 80 0xc08a8000400040450000)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 3 57 0x19c022e022c0000) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 3 64 0xc08a8001c08a4044)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 4 73 0x19c03b383b00000022c) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 65 0x1808a000000000000)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 3 41 0x19c03b383b0) 7 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 84 0xe441702204045400f4500)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 3 43 0x67008b81700) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 77 0x1d2e040045ca018b8a00)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 81 0x1822e00058ecb8b1c2e00) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 86 0x284dc01202454117061350)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 67 0x60ed63b2e2c000070) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 86 0x2644ad3286de1aea62a404)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 85 0x1fb054e1b002e940278bec) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 86 0x3dfbc06a232e81c4f6fad7)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 4 85 0x1e32022fadb7a2d40b64e1) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 86 0x20bc52297ceccb0137673c)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 85 0x185a36445c0b6d6efb3783) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 86 0x3707767c017fa43f7f79e7)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 4 85 0x1e54869cc7aedf22a8e4f1) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 86 0x22cea2d20d597f74232b5d)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 4 85 0x19a0b0d935a5860b9cbe18) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 86 0x3534602e9fcffeb960639d)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 4 85 0x1e4ab36d4b1feb800a2074) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 86 0x3235eefedcf9319defec72)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 85 0x19befc7b40271d332a8d2d) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 4 84 0xf78d8e5e83d1617186fd9)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 85 0x19de69b61fdffd1d04c8ff) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 81 0x1350115c8a089f0206442)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 4 81 0x185a3035ae4d504d4024d) 8 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (encodedSized 2 4 82 0x33803e1115043f1019a84)
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 4 75 0x78ce0000c0cea08b380) 8 77 78 (by decide) frob77 (by decide)
def R79 : Digits := (encodedSized 2 4 84 0xe8a0f2c41010d044682b0)
theorem frob79 : FrobClaim 2 F 79 R79 :=
  squareStep F R78 R79 (encodedSized 2 4 77 0x19d800003d309b22cce0) 8 78 79 (by decide) frob78 (by decide)
def R80 : Digits := (encodedSized 2 4 86 0x2660384a1ed0cac4ac61ce)
theorem frob80 : FrobClaim 2 F 80 R80 :=
  squareStep F R79 R80 (encodedSized 2 4 81 0x183b38003fc8a2e02cc02) 8 79 80 (by decide) frob79 (by decide)
def R81 : Digits := (encodedSized 2 4 79 0x5ed010009a908a01a8a0)
theorem frob81 : FrobClaim 2 F 81 R81 :=
  squareStep F R80 R81 (encodedSized 2 4 85 0x1e321c0261729f397f437c) 8 80 81 (by decide) frob80 (by decide)
def R82 : Digits := (encodedSized 2 4 85 0x19a0d728b920457ce95cd7)
theorem frob82 : FrobClaim 2 F 82 R82 :=
  squareStep F R81 R82 (encodedSized 2 4 71 0x7f437c02e2c0000151) 8 81 82 (by decide) frob81 (by decide)
def R83 : Digits := (encodedSized 2 4 80 0xce01b8b076007670ce00)
theorem frob83 : FrobClaim 2 F 83 R83 :=
  squareStep F R82 R83 (encodedSized 2 4 83 0x6766701076083b3867567) 8 82 83 (by decide) frob82 (by decide)
def R84 : Digits := (encodedSized 2 4 86 0x33b0337152c001803231ae)
theorem frob84 : FrobClaim 2 F 84 R84 :=
  squareStep F R83 R84 (encodedSized 2 4 73 0x19d8000043f033c02a2) 8 83 84 (by decide) frob83 (by decide)
def R85 : Digits := (encodedSized 2 4 65 0x19d819c0000000000)
theorem frob85 : FrobClaim 2 F 85 R85 :=
  squareStep F R84 R85 (encodedSized 2 4 85 0x19d819c019d985c599dd9c) 8 84 85 (by decide) frob84 (by decide)
def R86 : Digits := (Digits.leaf [0, 1])
theorem frob86 : FrobClaim 2 F 86 R86 :=
  squareStep F R85 R86 (encodedSized 2 3 43 0x67606700676) 8 85 86 (by decide) frob85 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 85 0x116fee80116fffffee9011) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x9f9800009fffff980000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 4 83 0x6a24f8006a2492494eb6b) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x804980008049249089690) frob2 (by decide) (by decide)⟩
theorem coprime43 : FrobCoprime 2 F 43 := by
  refine ⟨coprimeStep 2 43 F R43 (encodedSized 2 4 86 0x383b3e9389422dfadb003a) (encodedSized 2 4 85 0x186368c3b134a90cbc0af4) (encoded 2 4 0xefb058c6d9efb7f829a63) (encoded 4 5 0x695a4000101400100829190050000000009044000080000000840402054460000041500006d54401015) (encoded 8 5 0x400400024c824000000000104020048100b48a20004108a491400242363452a4111005000100100020224b240000002008000000049000000) frob43 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 86 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 86 (by decide) (by decide) (by decide) R86 frob86 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 43 at hle
  change d ∣ 86 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he43 : d = 43
  · subst d; exact coprime43
  interval_cases d <;> norm_num at *
end Factor187

namespace Factor188
def F : Digits := (encodedSized 2 3 61 0x10cd07a6c3a809a1)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 6 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 6 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 6 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 2 17 0x10000)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf []) 6 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 3 33 0x100000000)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf []) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 3 60 0xcd07a6c3a809a10)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (Digits.leaf [0, 0, 0, 0, 1]) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 57 0x1431f997883efbc)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 59 0x53ba284f3e9cb3c) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 60 0xfa6f88e7653e819)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 53 0x11c4ec396e45e9) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 60 0xb8768cf27d806f1)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 59 0x56914687b9bd9b0) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 59 0x402560ed440a4b8)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 59 0x465d49c25054f19) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 58 0x294e6d7b57010b3)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 57 0x10c83827981f513) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 60 0xf5f62247ab3e7b9)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 55 0x47033ed32e073c) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 58 0x2a515f530cf9f08)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 59 0x56c7d2a975452e9) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 60 0xc1662d325a75d64)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 55 0x4750c3ba30ffa4) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 58 0x3201d1d4cad16ad)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 59 0x53e9d4785726a9d) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 58 0x2534feeef571a41)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 55 0x53abecf0ad4410) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 60 0xad20316d4effa42)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 55 0x423ce90c7a94a3) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 57 0x11d007db74e66f1)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 59 0x47401f6dd399bd5) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 60 0xb8c7402915dc0df)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 53 0x10ddda7cbf171e) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 59 0x7a80926e014b263)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 59 0x465d0fdd73bc0f6) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 58 0x38102998dae2ed4)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 57 0x15b1e11ab0cd571) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 59 0x5c0d77398f678bf)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 55 0x57dad3dc30e0cf) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 60 0xa5633e23e121b34)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 57 0x1197575ae7d8fc1) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 57 0x185ba153ac13830)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 59 0x47032f50c05a920) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 58 0x380acce6392aceb)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 53 0x14fb2b2b3c3e0b) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 59 0x667e345bee8d9ed)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 55 0x57dac7605fa4a8) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 59 0x41241a46f38ea7b)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 57 0x14eedc973cf3c6a) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 59 0x67494170b48411f)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 57 0x10c934a5416901a) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 59 0x5726f48a957c42f)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 57 0x14efd53f932153a) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 59 0x50921bd8e44c249)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 57 0x11d14d5265c879c) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 60 0xc8a7e66ac8c4ab6)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 57 0x11c4fdec43bac97) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 58 0x2c51ec99d7323d3)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 59 0x53ababe21547ea7) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 59 0x712ad829893b52f)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 55 0x461f608e04266a) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 59 0x71f5fa55c8ed341)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 57 0x15f7b8339de5b94) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 58 0x230e33a6d6775fb)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 57 0x15f7ea8100465ba) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 60 0xce07755cea2c5c0)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 55 0x43731da0f7bba5) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 59 0x408a0529ad1627a)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 59 0x53bf16c3ad2823a) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 59 0x689d02887035e18)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 57 0x10c87f63a5a42dc) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 60 0x9cc3d94b6100949)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 57 0x14b9518bd00a8a9) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 59 0x6872eae2f49cd79)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 3 59 0x427fc8f0ec7fe38) 7 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 3 60 0xdc8cee617128c23)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 57 0x14b9060792c7e22) 7 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 3 60 0xc3a6d390d2da10e)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 59 0x52b7e46a444beeb) 7 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 3 60 0xe936c1c50f88675)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 3 59 0x53edb59fcca3f81) 7 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 3 60 0xdea81f8d9d0ad76)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 59 0x5798ea4dbfa0407) 7 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 3 60 0xb16d09641e3aa74)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 3 59 0x52b3d247d4b0360) 7 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 3 56 0xaf33b164385f80)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 59 0x461f64fb5f80090) 7 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 3 60 0xe93bfa6e5cd2fe1)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 51 0x47442c6b2ce41) 7 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 3 60 0xaf94b1b27bced09)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 3 59 0x5798ea1f5e97408) 7 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 3 57 0x11a28b28d62f719)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 3 59 0x47446b6c2544858) 7 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 3 60 0xce88c74adf47b81)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 3 53 0x10dc8550a482c0) 7 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 3 58 0x30c964d9f21c851)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 3 59 0x53bf55b5cd63a50) 7 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 3 60 0xe7db46f2a83378f)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 3 55 0x53edf6ba12f64e) 7 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 3 58 0x24b86e4676aa10c)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 3 59 0x57cf6706cf853f9) 7 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 3 57 0x1d50bf247b17483)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 3 55 0x42281605d1c033) 7 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 3 59 0x54a5e313b1607a1)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 3 53 0x15e764b68e7524) 7 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 3 59 0x7f050a0ddc4f35b)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 3 57 0x11d430fb6b1931a) 7 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 3 60 0xf053017e4d0985a)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 3 57 0x15a06694020fe7f) 7 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 3 59 0x78696bacb366b8c)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 3 59 0x56d651158edefc8) 7 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 3 60 0xb1c6bcaf92893b1)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 3 57 0x15b5848d082f241) 7 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (Digits.leaf [0, 1])
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 3 59 0x461f23aff8e33e3) 7 59 60 (by decide) frob59 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 59 0x7dd814edf4c03b0) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0xf3200193c100640) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 57 0x129edc22919b650) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x212d80010136400) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 60 0x82530ab0a0d16d2) (encoded 2 0 0x85) (encoded 2 3 0x428516a1c2a00081) (encoded 2 3 0x200000120000) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 60 0xf7fe4d890b0d862) (encoded 2 1 0xf3e5) (encoded 4 4 0x555a64ba96bbebafaaea569869569554401) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 3 60 0xb0a392c925b2c87) (encoded 2 2 0xb7bdf46f) (encoded 8 4 0x4924a68a4da71c72c96d926db5b6cb25b5daed922adb72469a449251289248001) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 3 60 0xcd07a6c3a809a12) (encodedSized 2 3 59 0x441a3ea8335bd31) (encoded 2 3 0x3124b256c126393) (encoded 4 4 0x40400004100140030400810104080080000418214000001000014001) (encoded 4 4 0x4000010804a0005809286383460b2061c655042440440504500000000) frob6 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 3 59 0x402560ed440a4ba) (encodedSized 2 3 60 0xb8fd35fb58660e5) (encoded 2 3 0x2ff4b227eeb0e73) (encoded 4 4 0x155559505608344825728d0890a564620101200202419400100400001) (encoded 4 4 0x10000000410010400000000000c2040000011040104040) frob10 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 2 F 12 := by
  refine ⟨coprimeStep 2 12 F R12 (encodedSized 2 3 60 0xf5f62247ab3e7bb) (encodedSized 2 3 59 0x75e02606dfa0c7e) (encoded 2 3 0x2e301e8709e9eb3) (encoded 4 4 0x102500000000000000000001000000000000000000000001) (encoded 8 4 0x124928a4c92922482000002ca499492a9264a9134503236d36c06490014922a48d9ad329a489290489289240) frob12 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 2 F 15 := by
  refine ⟨coprimeStep 2 15 F R15 (encodedSized 2 3 58 0x3201d1d4cad16af) (encodedSized 2 3 59 0x7dc58d51f413c8e) (encoded 2 3 0x8fdecc912d00fb) (encoded 4 4 0x155414000904404152400000000008001100000001000000000001) (encoded 4 4 0x1541400100000040001400266362ca19526e845e7e5a44669959100150) frob15 (by decide) (by decide)⟩
theorem coprime20 : FrobCoprime 2 F 20 := by
  refine ⟨coprimeStep 2 20 F R20 (encodedSized 2 3 59 0x7a80926e014b261) (encodedSized 2 3 59 0x5101cec97119951) (encoded 2 3 0x19d032c4abdbb30) (encoded 8 4 0x4008924000000024901000a24168824828144d6822522820900c8241242041400400201000000000000) (encoded 4 4 0x1404000040440010000000020000040000004104044001040400001000) frob20 (by decide) (by decide)⟩
theorem coprime30 : FrobCoprime 2 F 30 := by
  refine ⟨coprimeStep 2 30 F R30 (encodedSized 2 3 59 0x50921bd8e44c24b) (encodedSized 2 3 59 0x7801f28244c9562) (encoded 2 3 0x191cde92eb00657) (encoded 8 4 0x402402400510400514d021265220940921148c2010814830402404000c0408010000008000008000001) (encoded 4 4 0x1400000000004000000000000000100004020815000001109140000000) frob30 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 60 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 60 (by decide) (by decide) (by decide) R60 frob60 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 30 at hle
  change d ∣ 60 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he12 : d = 12
  · subst d; exact coprime12
  by_cases he15 : d = 15
  · subst d; exact coprime15
  by_cases he20 : d = 20
  · subst d; exact coprime20
  by_cases he30 : d = 30
  · subst d; exact coprime30
  interval_cases d <;> norm_num at *
end Factor188

namespace Factor189
def F : Digits := (encodedSized 4 4 88 0x49440000000000000000000000049440000049480046)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 3 F 0 R0 := rootStep 3 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem u1 : PowerClaim 3 F R0 1 R0 := powOneStep 3 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 3 F R0 2 r1_2 := by
  exact mulStep 3 F R0 R0 r1_2 (Digits.leaf []) R0 7 1 1 2 (by decide) u1 u1 (by decide)
theorem p1_3 : PowerClaim 3 F R0 3 R1 := by
  exact mulStep 3 F r1_2 R0 R1 (Digits.leaf []) R0 7 2 1 3 (by decide) p1_2 u1 (by decide)
theorem frob1 : FrobClaim 3 F 1 R1 :=
  powerStepAt 3 F R0 R1 0 1 (by decide) frob0 p1_3
def R2 : Digits := (encodedSized 2 1 10 0x200)
theorem u2 : PowerClaim 3 F R1 1 R1 := powOneStep 3 _ _
def r2_2 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p2_2 : PowerClaim 3 F R1 2 r2_2 := by
  exact mulStep 3 F R1 R1 r2_2 (Digits.leaf []) R1 7 1 1 2 (by decide) u2 u2 (by decide)
theorem p2_3 : PowerClaim 3 F R1 3 R2 := by
  exact mulStep 3 F r2_2 R1 R2 (Digits.leaf []) R1 7 2 1 3 (by decide) p2_2 u2 (by decide)
theorem frob2 : FrobClaim 3 F 2 R2 :=
  powerStepAt 3 F R1 R2 1 2 (by decide) frob1 p2_3
def R3 : Digits := (encodedSized 2 2 28 0x8000000)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 7 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf []) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 2 4 82 0x200000000000000000000)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 7 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (Digits.leaf []) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 4 83 0x10891668a0111806a1505540844219868441926600)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 4 87 0x24048584545aa0249659a54254891856265580664118)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 4 76 0x461a0826210881998294640506094564244008) R4 8 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 4 81 0x26a211552481882251aa26441996468186901a200) R4 8 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 4 87 0x2646442185521a24641661a6210584602125a9509098)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 4 87 0x11126a6409a6602082646910a0804924499551a45559)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 4 78 0x44046a61425801a5682a52a40549844921a1111) R5 8 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 4 82 0x49864690558466455004066a9041a680549a68288) R5 8 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 4 87 0x2aa20a52a15869586261152465665198859251542aa6)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 4 87 0x25458520581522a860a06909a55444904a085a490919)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 4 86 0x56a065891950218194601a592a5225a66195a205901) R6 8 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 4 86 0x59626192a206a4929a1a608145094a664692a544896) R6 8 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 4 87 0x11955468280a940601998a1158949a8510645a18215a)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 4 87 0x216a5240a242a959125859210a1028805521a10654a6)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 4 86 0x66041848aa990125042a58695444868108059898805) R7 8 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 4 86 0x56820552565869222a25455a1a21546514898058689) R7 8 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 4 85 0x2482649a869185688a02166152806244189591a4610)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 4 87 0x214211514269142019a0424a00554646988a981252a4)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 4 86 0x408058498559914a41096a05960095aa42008590416) R8 8 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 4 86 0x8801840822a955692164160209a16884526542900a4) R8 8 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 4 87 0x181241148a2881a495199484012aa58460a222558a1a)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 4 87 0x22a012644a94105886982162a6681a12152201461592)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 4 82 0x5a685669504a4aa0a8965540a5846442508a2244a) R9 8 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 4 84 0x6a996618441859666400928154402aa58a828a0486) R9 8 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 4 84 0x590a8022088299946159996624a94842a2a006049a)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 4 86 0x6218281641818590681a2449628689a164a68851a81)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 4 86 0x5892194945a9560502985920158a206184914255024) R10 8 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 4 85 0x16a8a86411890628a98881124816a9a845a56aa8440) R10 8 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 4 86 0xa205582905149864a9251aa64a645614110449444a4)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 4 87 0x115666868055511002a8596006a28a4665512a928294)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 4 80 0x6102680492551886629256620581918180589946) R11 8 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 4 83 0x1500609000546541869a5101988008540194058148) R11 8 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 4 86 0x8a655964a44090891605009aa5564992459a0292946)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 4 87 0x12a16461248124229a89080aaa5489a5a868019214a1)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 4 84 0x68612a89a4a161810a659940905115aa5825528465) R12 8 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 4 85 0x285600842105000952a9a014a51184044011181868a) R12 8 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 4 87 0x16524940060845982148996584a504804a9681286929)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 4 87 0x2a6a558968a42a905681458291880a6495119a5a6a81)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 4 84 0x416946159644495051a0aa00159044915949692898) R13 8 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 4 85 0x144520992805646a694652250209a1495a428a196a2) R13 8 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 4 86 0x54844001126961215a58a5915a20aa225405a62a509)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 4 87 0x2aa04a40492801189698829a059aaa151a09669a8658)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 4 86 0x61a262854148a04954286466914a4a9452159212222) R14 8 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 4 86 0x94661482128a8aa2a858a60520151155106445645a5) R14 8 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 4 87 0x10656a941168a058a146652462599999840858a61921)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 4 84 0x40a68242960a4aa080006a2a042598099615129568)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 4 84 0x6415594a8844425216599515aa6924514081616852) R15 8 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 4 82 0x5855549592629459562aa24a69512469118559419) R15 8 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 4 86 0xa9952445a90a5692161192a24160549522000a0a965)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 4 87 0x2625111426a46809541822aa81a01260a460916a6a18)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 4 86 0x456446414145855a9188892012a4202228196091816) R16 8 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 4 86 0x958042528428480495a849000504062298a626a4691) R16 8 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 4 87 0x2014564a0185564051491160922900248011641a094a)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 4 87 0x1261559825a4898448502551956916844062096940a9)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 4 84 0x65a5469144a0962a656a9021605128062096224880) R17 8 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 4 85 0x2a52409684114825a91916805461061a19a11a66481) R17 8 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 4 87 0x1a61659a291a852a8286501228081129881195659944)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 4 87 0x144222065962544a2848166115522a82414a89250892)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 4 86 0x46606244965964a5aa4a26848181411068659498969) R18 8 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 4 86 0xaa865160520521194a6226206a6442058114511114a) R18 8 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 4 87 0x240a288a689504a91612852848201588089850400081)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 4 84 0xa0150a5a014aa42a0281a88106158500562269a450)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 4 86 0x514540a21269995a95468821084a60956004251a640) R19 8 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 4 83 0x216886094522482a556451520126a8021624894015) R19 8 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 4 87 0x141aa0490a6555a48961454949a2a61459106188a586)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 4 87 0x2991125aa60111805a2429021a049a20905021aa6995)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 4 86 0x58224688029160a4a19211029194094a0126a205224) R20 8 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 4 86 0x499a122884909094216522a48116aa091149080a585) R20 8 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 4 87 0x10581808a0088060a092650a10022095964a8481859a)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 4 87 0x2a044816a181805aa625911862805124a59819a2a269)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 4 86 0x69498286608468022260020a441225895199a26a664) R21 8 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 4 86 0x91958165546222a486516195a244008a46190892810) R21 8 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 4 87 0x209854501a4186aa26294a64a8a629845010049458a1)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 4 87 0x1268969619649a5194a15956494a90192564526490a5)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 4 86 0x459009a458941458a941298560a9459865a86986668) R22 8 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 4 86 0x4191a252a01a28222219429990a2981148911500666) R22 8 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 4 87 0x14a0482858201954185a480411014494890158520602)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 4 87 0x191844a4558125680292a512894a8850860640465005)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 4 86 0x456aa8425114882820588611aa05165044692066a84) R23 8 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 4 86 0x95808009192a2218a14451822052026616221909551) R23 8 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 4 87 0x1484126098a21a980a94249145000110149061929062)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 4 87 0x20619290a401508616150606161240609496a04508a0)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 4 86 0x6a6155a6808614aa2286a01a406aa10501a2189869a) R24 8 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 4 86 0xaa8aa94214116a212089061968642848a226990a18a) R24 8 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 4 85 0x268840a581a6a84a815a8820468469108496585a246)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 4 87 0x1a90a1a224aa55566a655a66419152984286226806a1)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 4 86 0x6a0695212092106441229056942a259090a6a985a40) R25 8 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 4 86 0x4a822a040a85618a86640829001916562628a145114) R25 8 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 4 86 0x6a81908140240092519502280048644a15614122846)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 4 87 0x281050982a4268295a898626408462a9605a94190946)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 4 82 0x546454a8900a1685a919910aa2685249a45949245) R26 8 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 4 84 0x452188a8a6a08468924a8a194a18241149966a0445) R26 8 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 4 87 0x2a94a44946491246a0a199444121a5a49601a6020a16)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 4 87 0x2509a80106085000460458a154980122609544014105)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 4 84 0x5085a8506009154a9911896584615a6a00a4090060) R27 8 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 4 85 0x2891a88242080095048510629499001226400502014) R27 8 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 4 87 0x28a6668a05a58169845a08615469880a6192419958a9)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 4 87 0x262018819982664045856248a8888481a65562229252)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 4 86 0x6685622440924a980820a160196210890a8122a11a1) R28 8 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 4 86 0x48482a190a69256a6446919905a154022906086a610) R28 8 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 4 87 0x1854994612a0260294258845251a698a510516a06209)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 4 87 0x1090964a2019aa8648822822498151126aa858199a40)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 4 86 0x6826a116a85a85480414a1521655a022a9a004512a6) R29 8 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 4 86 0xa82a65880a0115a8a4805094096a56aa46624826901) R29 8 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 4 87 0x248548141986042099960242592529095996848854a4)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 4 87 0x16a911a152155581568401a0198192a1546845004295)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 4 86 0x5a2225449a185581546a6491a5a4510152494a1a480) R30 8 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 4 86 0x4824668a864a8a82059052608956a29602a214560a2) R30 8 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 4 87 0x1112a0421560112289a889692a682842491488226a96)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 4 86 0xa1491528986aa94a26581a094085001285a6829501a)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 4 86 0x5a42000659551859409582552615686042600828196) R31 8 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 4 85 0x1089489a19262250a646482611288628494a6999026) R31 8 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 4 87 0x181042a1245512402055522689890666951a18186802)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 4 87 0x25049548168684a50012266529641462646251221649)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 4 86 0x42aa418528189869064895680610158a551a24011a4) R32 8 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 4 86 0x98a22018429a6614a6928a5a104018140aa82920454) R32 8 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 4 87 0x1051245912228a5969615008282885029009a688620a)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 4 87 0x222a08656856499041490810aa18a040489225612a14)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 4 86 0x58988a69891414aa8091655a9a80009165600664212) R33 8 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 4 86 0x9495aa910461989229890196555a8a562520240668a) R33 8 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 4 87 0x2a6021246111422651494440908592a01484914a00a2)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 4 86 0x611651522180152421059911812422926945021a51a)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 4 86 0x458a4015252a509a99a862682699195266996049a95) R34 8 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 4 85 0x1912918198454640908918482042a48146a85806199) R34 8 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 4 86 0x66a1a4865524191089589a255195455508246109986)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 4 85 0x1a0220a201855a4a1a692882585948525482a15a914)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 4 86 0x65985162884466951081aa08a8615220548005296a2) R35 8 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 4 84 0x811992902010209a1424141261804164122a494466) R35 8 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 4 87 0x20199620898aaaa8a1028498188028869a585a489980)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 4 87 0x261885a211a895882955a228869aa4a46291421980a5)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 4 84 0x56101692101461a26518194986269aa95588158a50) R36 8 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 4 85 0x2a16510686140902009004454a0a5481014aa6a9025) R36 8 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 4 87 0x2621605406440a5421440824a1010451666506489a49)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 4 87 0x10666082828180121849a8425096440404a10a052598)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 4 86 0x4646582a889a5989246a8494929a86610a842564288) R37 8 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 4 86 0x88a21022596a45655154999508616616450506a5481) R37 8 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 4 86 0x4099091a8021a80a221aa0a52011024945984146922)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 4 86 0x458088a912a9950126a05888a25921801409a410569)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 4 86 0x558a9a0888a010804a4465508088128282522124564) R38 8 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 4 85 0x24888aa52052a6642a19046901559a8a548450a1821) R38 8 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 4 86 0x501aa2050a1855802052a4a6105548162204649899a)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 4 86 0xa291aa1196105910025545680098104a14a29125559)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 4 84 0x46460286680654885451a22a1649aa642859004098) R39 8 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 4 84 0xaa66122064a6092514a9225088a969aa1a29826414) R39 8 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 4 87 0x1259561088628802012528158861a4905898150aa918)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 4 86 0x64966491888a02856100219666828554489804a8146)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 4 84 0x69a601a51141892551414096018856545092259011) R40 8 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 4 84 0x4482828209aa98a2a4195a4254a205049546906296) R40 8 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 4 86 0x48a5295106a560145291a804a6689a0254021669158)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 4 87 0x286260892524544014052906411964902208124640a9)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 4 86 0x4956a840144182920146928655201615a2899455a11) R41 8 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 4 86 0xa191800524990656261412452645665126244241820) R41 8 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 4 87 0x1a1a0522262161a88aa0618156881225a58904514001)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 4 86 0x42a82455450884010118a80480a2248184a25025084)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 4 84 0x4a186802a899598948288a085084012a6489002044) R42 8 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 4 84 0x410a959a6a549284549898691905969965828201a5) R42 8 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 4 85 0x10a8191886a500a0aa8844880215821a4aa95602954)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 4 85 0x122092a2a64a001281125a46042809a62142a668019)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 4 86 0x52486254656698209481802424829a12096a6606a08) R43 8 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 4 84 0x6a10a8869490056461511aa488a451206522150056) R43 8 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 4 85 0x20010955184aa522105a106806a2660290945654644)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 4 87 0x2588296a2505429916aa4a65a2251a5286551106a948)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 4 82 0x444115825a56806864a282925820a882506964818) R44 8 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 4 84 0x9226a0202a05a9126512160241588a822988952164) R44 8 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 4 87 0x25669aa285599942a2846a9611144044448906a0288a)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 4 87 0x210229900aa004540526a929662906454215221a109a)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 4 82 0x4612512901a10841420aa145829194a14a4625596) R45 8 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 4 84 0x42a90a6818aa698a10099a02a612204889aa54694a) R45 8 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 4 87 0x24a5526a10a8044148005141914660952128582969a1)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 4 87 0x261094416091a85184164922964a695685604214421a)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 4 86 0x500a94655502a646190411641a85419220a25665115) R46 8 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 4 86 0x5a09869988962081298a65555105a5416802992a284) R46 8 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 4 87 0x15241189940a6a0448402a06095a5a60a4264055aa25)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 4 87 0x259124a1aa646145a45aa09846a88a0111615500a421)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 4 86 0x5a186449012999659a560a56262a408868a98065810) R47 8 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 4 86 0x54200a88646526422a4985581a255165a8549800524) R47 8 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 4 87 0x10646012896551842a0009608a152648940428901a19)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 4 86 0x45526069840414516051a682a5416815a0154a05801)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 4 86 0x640426825a08456a26816100aa50409a126a4620864) R48 8 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 4 85 0x1489885a140a95226a2595098104195600194151904) R48 8 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 4 87 0x29a01041201012a966429a8a9a21559895a00a4a5466)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 4 86 0x9820a06566a05908459aa26584a0485961288049684)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 4 86 0x4568a88055001919a521505592189606502494125aa) R49 8 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 4 85 0x2545252a22916945152a16549485a415942089445aa) R49 8 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 4 87 0x2869149a64094a1550114459a929666959909a456959)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 4 87 0x2025a044815290518a21659a2688a606146561890840)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 4 86 0x61aa1a688409682089401060491a601040a25166496) R50 8 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 4 86 0x510426054156041a9980484aa222214064209129551) R50 8 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 4 85 0x244900451828aa4999520520548a2a429a128924604)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 4 86 0x4890869a584046080494a85918aa65012294410a805)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 4 86 0x6aa560245542194914585626904411986421922a200) R51 8 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 4 85 0x28a6664846665018a514188aa21a266161514001802) R51 8 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 4 85 0x252901a5a81084848118202929a2906119090925660)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 4 83 0x16a62625a215206264915422a62654864001a46594)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 4 82 0x5985556102a2a126218011501a296402102280214) R52 8 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 4 80 0x8609000a904a49a6982060681449501651199150) R52 8 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 4 86 0x96812a2a499248920585a150210a600154481951a21)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 4 87 0x1a809a20866819896650a602221080a0848682440a00)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 4 82 0x525490aa0a886260545094a464549294aa5666900) R53 8 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 4 84 0xa2a56921a5899616924421a6948499564901a49145) R53 8 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 4 86 0xa85444808949a190191695549981928228625586994)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 4 87 0x1922a6a20166080845421020014290a0596912606528)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 4 84 0x51a94156989a8a54986811a0a82a8a54918a11a166) R54 8 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 4 85 0x29a60a810826496909a0450026828914495a9662498) R54 8 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 4 87 0x2049aa68092646a628022464669a85a10142152a1269)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 4 87 0x208005099a95a2541146962aa960429152a52a2a0a81)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 4 84 0x642660858808146552a08a5a1a56a0960941001645) R55 8 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 4 85 0x1645685891658866445694866a25912081115859509) R55 8 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (encodedSized 4 4 87 0x192a51169aa969561294a0140a29059846049a8258a4)
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 4 87 0x111250622a9155a4221088894489256290446a89480a)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 4 86 0x44104960590aa85408a41a948619605851921522609) R56 8 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 4 86 0x86560828a6a2a55a801508a948405612994818929a9) R56 8 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
def R58 : Digits := (encodedSized 4 4 86 0x6260599618a82949552988901448490252169666605)
theorem u58 : PowerClaim 3 F R57 1 R57 := powOneStep 3 _ _
def r58_2 : Digits := (encodedSized 4 4 87 0x11601844649a0565210406211488954a54251584a550)
theorem p58_2 : PowerClaim 3 F R57 2 r58_2 := by
  exact mulStep 3 F R57 R57 r58_2 (encodedSized 4 4 86 0x5569126081184246845aa085aa68651496695685600) R57 8 1 1 2 (by decide) u58 u58 (by decide)
theorem p58_3 : PowerClaim 3 F R57 3 R58 := by
  exact mulStep 3 F r58_2 R57 R58 (encodedSized 4 4 86 0x614984a15158841624915a82a54165100a0248084a9) R57 8 2 1 3 (by decide) p58_2 u58 (by decide)
theorem frob58 : FrobClaim 3 F 58 R58 :=
  powerStepAt 3 F R57 R58 57 58 (by decide) frob57 p58_3
def R59 : Digits := (encodedSized 4 4 86 0x940a18618a1aaa689815556508aa6905a9656626094)
theorem u59 : PowerClaim 3 F R58 1 R58 := powOneStep 3 _ _
def r59_2 : Digits := (encodedSized 4 4 87 0x2214204508924a900299a145566205a210a12a609994)
theorem p59_2 : PowerClaim 3 F R58 2 r59_2 := by
  exact mulStep 3 F R58 R58 r59_2 (encodedSized 4 4 84 0x5941909026551244582910954a44615a4080958096) R58 8 1 1 2 (by decide) u59 u59 (by decide)
theorem p59_3 : PowerClaim 3 F R58 3 R59 := by
  exact mulStep 3 F r59_2 R58 R59 (encodedSized 4 4 85 0x255565181aa2098456a86a949829196a6529a829560) R58 8 2 1 3 (by decide) p59_2 u59 (by decide)
theorem frob59 : FrobClaim 3 F 59 R59 :=
  powerStepAt 3 F R58 R59 58 59 (by decide) frob58 p59_3
def R60 : Digits := (encodedSized 4 4 87 0x16a998a068566992a82855602a4a2a256098852041a5)
theorem u60 : PowerClaim 3 F R59 1 R59 := powOneStep 3 _ _
def r60_2 : Digits := (encodedSized 4 4 87 0x25919168812a86a291a9a248641960a08266455a1a88)
theorem p60_2 : PowerClaim 3 F R59 2 r60_2 := by
  exact mulStep 3 F R59 R59 r60_2 (encodedSized 4 4 84 0x5296086198528889a52608419169a65990a0a08858) R59 8 1 1 2 (by decide) u60 u60 (by decide)
theorem p60_3 : PowerClaim 3 F R59 3 R60 := by
  exact mulStep 3 F r60_2 R59 R60 (encodedSized 4 4 85 0x1408109564528915656518926002860585209a96429) R59 8 2 1 3 (by decide) p60_2 u60 (by decide)
theorem frob60 : FrobClaim 3 F 60 R60 :=
  powerStepAt 3 F R59 R60 59 60 (by decide) frob59 p60_3
def R61 : Digits := (encodedSized 4 4 86 0x8a60861204956a8468a5016688a199644065500086a)
theorem u61 : PowerClaim 3 F R60 1 R60 := powOneStep 3 _ _
def r61_2 : Digits := (encodedSized 4 4 86 0x4052900000a8614008a8888084659a0196000298942)
theorem p61_2 : PowerClaim 3 F R60 2 r61_2 := by
  exact mulStep 3 F R60 R60 r61_2 (encodedSized 4 4 86 0x602966622a009aa1aa1028448028a14a6814a949209) R60 8 1 1 2 (by decide) u61 u61 (by decide)
theorem p61_3 : PowerClaim 3 F R60 3 R61 := by
  exact mulStep 3 F r61_2 R60 R61 (encodedSized 4 4 85 0x149a260892910612029a858250a58952a9690950210) R60 8 2 1 3 (by decide) p61_2 u61 (by decide)
theorem frob61 : FrobClaim 3 F 61 R61 :=
  powerStepAt 3 F R60 R61 60 61 (by decide) frob60 p61_3
def R62 : Digits := (encodedSized 4 4 85 0x16851125426199a1689a8510842a042401108a60146)
theorem u62 : PowerClaim 3 F R61 1 R61 := powOneStep 3 _ _
def r62_2 : Digits := (encodedSized 4 4 86 0x90a1555a22a25221254416606415121110498415690)
theorem p62_2 : PowerClaim 3 F R61 2 r62_2 := by
  exact mulStep 3 F R61 R61 r62_2 (encodedSized 4 4 84 0x41640a00a41210601a2011aa816552521a20889692) R61 8 1 1 2 (by decide) u62 u62 (by decide)
theorem p62_3 : PowerClaim 3 F R61 3 R62 := by
  exact mulStep 3 F r62_2 R61 R62 (encodedSized 4 4 84 0x69402a16081421016a422899290010a1042a280152) R61 8 2 1 3 (by decide) p62_2 u62 (by decide)
theorem frob62 : FrobClaim 3 F 62 R62 :=
  powerStepAt 3 F R61 R62 61 62 (by decide) frob61 p62_3
def R63 : Digits := (encodedSized 4 4 87 0x18224228211a050956869692609454282a4a0561a410)
theorem u63 : PowerClaim 3 F R62 1 R62 := powOneStep 3 _ _
def r63_2 : Digits := (encodedSized 4 4 87 0x2664152a5522600a480a9a904568622965a080165456)
theorem p63_2 : PowerClaim 3 F R62 2 r63_2 := by
  exact mulStep 3 F R62 R62 r63_2 (encodedSized 4 4 82 0x60a12589196088426940998940462009511806095) R62 8 1 1 2 (by decide) u63 u63 (by decide)
theorem p63_3 : PowerClaim 3 F R62 3 R63 := by
  exact mulStep 3 F r63_2 R62 R63 (encodedSized 4 4 84 0x8149160480252606646241aaa60a504011012506a6) R62 8 2 1 3 (by decide) p63_2 u63 (by decide)
theorem frob63 : FrobClaim 3 F 63 R63 :=
  powerStepAt 3 F R62 R63 62 63 (by decide) frob62 p63_3
def R64 : Digits := (encodedSized 4 4 87 0x1229846660926a26200a698000509409449862291a4a)
theorem u64 : PowerClaim 3 F R63 1 R63 := powOneStep 3 _ _
def r64_2 : Digits := (encodedSized 4 4 86 0x920460001aa042990656400a4a58226a1148408492a)
theorem p64_2 : PowerClaim 3 F R63 2 r64_2 := by
  exact mulStep 3 F R63 R63 r64_2 (encodedSized 4 4 86 0x5869858094406002448508925a444586a4815851886) R63 8 1 1 2 (by decide) u64 u64 (by decide)
theorem p64_3 : PowerClaim 3 F R63 3 R64 := by
  exact mulStep 3 F r64_2 R63 R64 (encodedSized 4 4 85 0x29a6885180068101119154816228a46818211894126) R63 8 2 1 3 (by decide) p64_2 u64 (by decide)
theorem frob64 : FrobClaim 3 F 64 R64 :=
  powerStepAt 3 F R63 R64 63 64 (by decide) frob63 p64_3
def R65 : Digits := (encodedSized 4 4 87 0x2005455aa12848588968814800915694688505058a88)
theorem u65 : PowerClaim 3 F R64 1 R64 := powOneStep 3 _ _
def r65_2 : Digits := (encodedSized 4 4 87 0x2205a80a81055696a0468a24281604401868a01a6891)
theorem p65_2 : PowerClaim 3 F R64 2 r65_2 := by
  exact mulStep 3 F R64 R64 r65_2 (encodedSized 4 4 86 0x4a1a4a01a19186282a598664a9605960499218a6894) R64 8 1 1 2 (by decide) u65 u65 (by decide)
theorem p65_3 : PowerClaim 3 F R64 3 R65 := by
  exact mulStep 3 F r65_2 R64 R65 (encodedSized 4 4 86 0x89958219a4a26a08a525116484491a06a010a695565) R64 8 2 1 3 (by decide) p65_2 u65 (by decide)
theorem frob65 : FrobClaim 3 F 65 R65 :=
  powerStepAt 3 F R64 R65 64 65 (by decide) frob64 p65_3
def R66 : Digits := (encodedSized 4 4 86 0x9a054aa10854054a8590a0a882544421aa045245119)
theorem u66 : PowerClaim 3 F R65 1 R65 := powOneStep 3 _ _
def r66_2 : Digits := (encodedSized 4 4 85 0x209a1026a64a688254586a962818084665154000285)
theorem p66_2 : PowerClaim 3 F R65 2 r66_2 := by
  exact mulStep 3 F R65 R65 r66_2 (encodedSized 4 4 86 0x46211566992610a1a64405616a919592616a4914859) R65 8 1 1 2 (by decide) u66 u66 (by decide)
theorem p66_3 : PowerClaim 3 F R65 3 R66 := by
  exact mulStep 3 F r66_2 R65 R66 (encodedSized 4 4 84 0x44a2a849655919464042010911a629a09a01908285) R65 8 2 1 3 (by decide) p66_2 u66 (by decide)
theorem frob66 : FrobClaim 3 F 66 R66 :=
  powerStepAt 3 F R65 R66 65 66 (by decide) frob65 p66_3
def R67 : Digits := (encodedSized 4 4 86 0x6191986905824aa984040241259a0541aa6a5568528)
theorem u67 : PowerClaim 3 F R66 1 R66 := powOneStep 3 _ _
def r67_2 : Digits := (encodedSized 4 4 87 0x1a562a15a54a599806652a22062a6a88990524a925a4)
theorem p67_2 : PowerClaim 3 F R66 2 r67_2 := by
  exact mulStep 3 F R66 R66 r67_2 (encodedSized 4 4 84 0x5445159949a454a5220649a190611004998825995a) R66 8 1 1 2 (by decide) u67 u67 (by decide)
theorem p67_3 : PowerClaim 3 F R66 3 R67 := by
  exact mulStep 3 F r67_2 R66 R67 (encodedSized 4 4 85 0x2966965018a6460a01521811965002191a128956a64) R66 8 2 1 3 (by decide) p67_2 u67 (by decide)
theorem frob67 : FrobClaim 3 F 67 R67 :=
  powerStepAt 3 F R66 R67 66 67 (by decide) frob66 p67_3
def R68 : Digits := (encodedSized 4 4 87 0x14a466246559490a84a94441064255608161a5620095)
theorem u68 : PowerClaim 3 F R67 1 R67 := powOneStep 3 _ _
def r68_2 : Digits := (encodedSized 4 4 87 0x2516a54a952aa1509204184182491556095560064065)
theorem p68_2 : PowerClaim 3 F R67 2 r68_2 := by
  exact mulStep 3 F R67 R67 r68_2 (encodedSized 4 4 84 0x5a89225592082a52442562a216514604a4a1199109) R67 8 1 1 2 (by decide) u68 u68 (by decide)
theorem p68_3 : PowerClaim 3 F R67 3 R68 := by
  exact mulStep 3 F r68_2 R67 R68 (encodedSized 4 4 85 0x2a588a5021142282986986a6692a4524a2a01885601) R67 8 2 1 3 (by decide) p68_2 u68 (by decide)
theorem frob68 : FrobClaim 3 F 68 R68 :=
  powerStepAt 3 F R67 R68 67 68 (by decide) frob67 p68_3
def R69 : Digits := (encodedSized 4 4 87 0x2a196552a2629500612a0a0a0a052926068156816624)
theorem u69 : PowerClaim 3 F R68 1 R68 := powOneStep 3 _ _
def r69_2 : Digits := (encodedSized 4 4 85 0x260a655086914144928a65229686612a05aa0180529)
theorem p69_2 : PowerClaim 3 F R68 2 r69_2 := by
  exact mulStep 3 F R68 R68 r69_2 (encodedSized 4 4 86 0x6a582a64a545601022991690a199209a228505191a0) R68 8 1 1 2 (by decide) u69 u69 (by decide)
theorem p69_3 : PowerClaim 3 F R68 3 R69 := by
  exact mulStep 3 F r69_2 R68 R69 (encodedSized 4 4 84 0x89048804458a842918489905655296005a2a924482) R68 8 2 1 3 (by decide) p69_2 u69 (by decide)
theorem frob69 : FrobClaim 3 F 69 R69 :=
  powerStepAt 3 F R68 R69 68 69 (by decide) frob68 p69_3
def R70 : Digits := (encodedSized 4 4 86 0x54689a945522641000545091212a024581859a95885)
theorem u70 : PowerClaim 3 F R69 1 R69 := powOneStep 3 _ _
def r70_2 : Digits := (encodedSized 4 4 87 0x19051609a082a509885aa151aa602a40459aa5196640)
theorem p70_2 : PowerClaim 3 F R69 2 r70_2 := by
  exact mulStep 3 F R69 R69 r70_2 (encodedSized 4 4 86 0x640a209504419260841148040aa8666a599604a68a0) R69 8 1 1 2 (by decide) u70 u70 (by decide)
theorem p70_3 : PowerClaim 3 F R69 3 R70 := by
  exact mulStep 3 F r70_2 R69 R70 (encodedSized 4 4 86 0x8588a954640a8266542015a648195816880429690a9) R69 8 2 1 3 (by decide) p70_2 u70 (by decide)
theorem frob70 : FrobClaim 3 F 70 R70 :=
  powerStepAt 3 F R69 R70 69 70 (by decide) frob69 p70_3
def R71 : Digits := (encodedSized 4 4 87 0x1840926a546a0254a000a12405919a49958108625216)
theorem u71 : PowerClaim 3 F R70 1 R70 := powOneStep 3 _ _
def r71_2 : Digits := (encodedSized 4 4 87 0x1216a501600aa4aa4aa8685909109a1504288a060558)
theorem p71_2 : PowerClaim 3 F R70 2 r71_2 := by
  exact mulStep 3 F R70 R70 r71_2 (encodedSized 4 4 84 0x644244a2a1526a8a80015968256a100156214a686a) R70 8 1 1 2 (by decide) u71 u71 (by decide)
theorem p71_3 : PowerClaim 3 F R70 3 R71 := by
  exact mulStep 3 F r71_2 R70 R71 (encodedSized 4 4 85 0x1585422a12a58a080a11510448215629968a145a2a6) R70 8 2 1 3 (by decide) p71_2 u71 (by decide)
theorem frob71 : FrobClaim 3 F 71 R71 :=
  powerStepAt 3 F R70 R71 70 71 (by decide) frob70 p71_3
def R72 : Digits := (encodedSized 4 4 87 0x19091229092450215206608a14041658022825281a66)
theorem u72 : PowerClaim 3 F R71 1 R71 := powOneStep 3 _ _
def r72_2 : Digits := (encodedSized 4 4 87 0x1809568164a2aa2405286580609455a1650182aa0256)
theorem p72_2 : PowerClaim 3 F R71 2 r72_2 := by
  exact mulStep 3 F R71 R71 r72_2 (encodedSized 4 4 86 0x5a62a691502106295689a89645a9a88810204540805) R71 8 1 1 2 (by decide) u72 u72 (by decide)
theorem p72_3 : PowerClaim 3 F R71 3 R72 := by
  exact mulStep 3 F r72_2 R71 R72 (encodedSized 4 4 86 0x5981068a51906a84a280629994095550a9404016995) R71 8 2 1 3 (by decide) p72_2 u72 (by decide)
theorem frob72 : FrobClaim 3 F 72 R72 :=
  powerStepAt 3 F R71 R72 71 72 (by decide) frob71 p72_3
def R73 : Digits := (encodedSized 4 4 86 0x444201800409280262624a009a1a045a4262945682a)
theorem u73 : PowerClaim 3 F R72 1 R72 := powOneStep 3 _ _
def r73_2 : Digits := (encodedSized 4 4 87 0x21a18a19a9921160a8600568584402448a661066a24a)
theorem p73_2 : PowerClaim 3 F R72 2 r73_2 := by
  exact mulStep 3 F R72 R72 r73_2 (encodedSized 4 4 86 0x55046524a2a129a2a04802a8544a50a9259501499a9) R72 8 1 1 2 (by decide) u73 u73 (by decide)
theorem p73_3 : PowerClaim 3 F R72 3 R73 := by
  exact mulStep 3 F r73_2 R72 R73 (encodedSized 4 4 86 0x9814654981a915268a416411619861a5a98a4980261) R72 8 2 1 3 (by decide) p73_2 u73 (by decide)
theorem frob73 : FrobClaim 3 F 73 R73 :=
  powerStepAt 3 F R72 R73 72 73 (by decide) frob72 p73_3
def R74 : Digits := (encodedSized 4 4 85 0x2951aa0a0a61442460012084648aa89888419981880)
theorem u74 : PowerClaim 3 F R73 1 R73 := powOneStep 3 _ _
def r74_2 : Digits := (encodedSized 4 4 87 0x1980929a05aa846a404591a694280956514a649918a1)
theorem p74_2 : PowerClaim 3 F R73 2 r74_2 := by
  exact mulStep 3 F R73 R73 r74_2 (encodedSized 4 4 84 0x42a65a210a665a2441584445a429aa6466a0114004) R73 8 1 1 2 (by decide) u74 u74 (by decide)
theorem p74_3 : PowerClaim 3 F R73 3 R74 := by
  exact mulStep 3 F r74_2 R73 R74 (encodedSized 4 4 85 0x18a4681069985490a04948264a445a9584614a62029) R73 8 2 1 3 (by decide) p74_2 u74 (by decide)
theorem frob74 : FrobClaim 3 F 74 R74 :=
  powerStepAt 3 F R73 R74 73 74 (by decide) frob73 p74_3
def R75 : Digits := (encodedSized 4 4 87 0x24a5650619898a4019882854a492a8aa9082154685a1)
theorem u75 : PowerClaim 3 F R74 1 R74 := powOneStep 3 _ _
def r75_2 : Digits := (encodedSized 4 4 87 0x201a0184921125024a41189662a510a16a20601a4624)
theorem p75_2 : PowerClaim 3 F R74 2 r75_2 := by
  exact mulStep 3 F R74 R74 r75_2 (encodedSized 4 4 82 0x601115405929550940aa9919a4a550962aa424404) R74 8 1 1 2 (by decide) u75 u75 (by decide)
theorem p75_3 : PowerClaim 3 F R74 3 R75 := by
  exact mulStep 3 F r75_2 R74 R75 (encodedSized 4 4 84 0x529560129aa48a55890285a4809890129524151005) R74 8 2 1 3 (by decide) p75_2 u75 (by decide)
theorem frob75 : FrobClaim 3 F 75 R75 :=
  powerStepAt 3 F R74 R75 74 75 (by decide) frob74 p75_3
def R76 : Digits := (encodedSized 4 4 87 0x295a015062169958608126a99612482526a01852aa66)
theorem u76 : PowerClaim 3 F R75 1 R75 := powOneStep 3 _ _
def r76_2 : Digits := (encodedSized 4 4 87 0x2010806864496a5916168844604491264149049661a5)
theorem p76_2 : PowerClaim 3 F R75 2 r76_2 := by
  exact mulStep 3 F R75 R75 r76_2 (encodedSized 4 4 86 0x5a18a0165192012984249851819519629216a120224) R75 8 1 1 2 (by decide) u76 u76 (by decide)
theorem p76_3 : PowerClaim 3 F R75 3 R76 := by
  exact mulStep 3 F r76_2 R75 R76 (encodedSized 4 4 86 0x666a2a5a4a89426125a246846481504066a48114a65) R75 8 2 1 3 (by decide) p76_2 u76 (by decide)
theorem frob76 : FrobClaim 3 F 76 R76 :=
  powerStepAt 3 F R75 R76 75 76 (by decide) frob75 p76_3
def R77 : Digits := (encodedSized 4 4 87 0x244a25a062a59626104289aaa629486840a568624505)
theorem u77 : PowerClaim 3 F R76 1 R76 := powOneStep 3 _ _
def r77_2 : Digits := (encodedSized 4 4 87 0x25261889465005562402a48581a5919a5095a416640a)
theorem p77_2 : PowerClaim 3 F R76 2 r77_2 := by
  exact mulStep 3 F R76 R76 r77_2 (encodedSized 4 4 86 0x6000200151125855aa6028824201184818590008169) R76 8 1 1 2 (by decide) u77 u77 (by decide)
theorem p77_3 : PowerClaim 3 F R76 3 R77 := by
  exact mulStep 3 F r77_2 R76 R77 (encodedSized 4 4 86 0x458a8868440922946429165a0a28004406150281454) R76 8 2 1 3 (by decide) p77_2 u77 (by decide)
theorem frob77 : FrobClaim 3 F 77 R77 :=
  powerStepAt 3 F R76 R77 76 77 (by decide) frob76 p77_3
def R78 : Digits := (encodedSized 4 4 84 0x4841a2560a82204518065211566110158940402288)
theorem u78 : PowerClaim 3 F R77 1 R77 := powOneStep 3 _ _
def r78_2 : Digits := (encodedSized 4 4 87 0x295458518599814218566258a5aa2a45858896956145)
theorem p78_2 : PowerClaim 3 F R77 2 r78_2 := by
  exact mulStep 3 F R77 R77 r78_2 (encodedSized 4 4 86 0x5988445189899081996614909522408225854a56098) R77 8 1 1 2 (by decide) u78 u78 (by decide)
theorem p78_3 : PowerClaim 3 F R77 3 R78 := by
  exact mulStep 3 F r78_2 R77 R78 (encodedSized 4 4 86 0x4910164460a462a2226065859a69a592a642496025a) R77 8 2 1 3 (by decide) p78_2 u78 (by decide)
theorem frob78 : FrobClaim 3 F 78 R78 :=
  powerStepAt 3 F R77 R78 77 78 (by decide) frob77 p78_3
def R79 : Digits := (encodedSized 4 4 87 0x264624558a6a42958884aa9810125a585622a849a219)
theorem u79 : PowerClaim 3 F R78 1 R78 := powOneStep 3 _ _
def r79_2 : Digits := (encodedSized 4 4 86 0x64191a601112925984a656a1200206618981641528a)
theorem p79_2 : PowerClaim 3 F R78 2 r79_2 := by
  exact mulStep 3 F R78 R78 r79_2 (encodedSized 4 4 80 0x4a42a40694a21695002004591896929882001246) R78 8 1 1 2 (by decide) u79 u79 (by decide)
theorem p79_3 : PowerClaim 3 F R78 3 R79 := by
  exact mulStep 3 F r79_2 R78 R79 (encodedSized 4 4 82 0x666161a2502a0a289161564985982885452a4a0a9) R78 8 2 1 3 (by decide) p79_2 u79 (by decide)
theorem frob79 : FrobClaim 3 F 79 R79 :=
  powerStepAt 3 F R78 R79 78 79 (by decide) frob78 p79_3
def R80 : Digits := (encodedSized 4 4 87 0x25102208409849082154945a9658296286a960896642)
theorem u80 : PowerClaim 3 F R79 1 R79 := powOneStep 3 _ _
def r80_2 : Digits := (encodedSized 4 4 87 0x245049a80281a1660928558902040a2965068a022226)
theorem p80_2 : PowerClaim 3 F R79 2 r80_2 := by
  exact mulStep 3 F R79 R79 r80_2 (encodedSized 4 4 86 0x56a25805125a562245640098424264a520099592905) R79 8 1 1 2 (by decide) u80 u80 (by decide)
theorem p80_3 : PowerClaim 3 F R79 3 R80 := by
  exact mulStep 3 F r80_2 R79 R80 (encodedSized 4 4 86 0x509000a6815aa82521666464aa55659662118002114) R79 8 2 1 3 (by decide) p80_2 u80 (by decide)
theorem frob80 : FrobClaim 3 F 80 R80 :=
  powerStepAt 3 F R79 R80 79 80 (by decide) frob79 p80_3
def R81 : Digits := (encodedSized 4 4 87 0x1826a619065141806448009695a466442111a4219959)
theorem u81 : PowerClaim 3 F R80 1 R80 := powOneStep 3 _ _
def r81_2 : Digits := (encodedSized 4 4 87 0x1aaa162594250204108a916496244869a80252142696)
theorem p81_2 : PowerClaim 3 F R80 2 r81_2 := by
  exact mulStep 3 F R80 R80 r81_2 (encodedSized 4 4 86 0x5208825819a92449616692584194544506a22896589) R80 8 1 1 2 (by decide) u81 u81 (by decide)
theorem p81_3 : PowerClaim 3 F R80 3 R81 := by
  exact mulStep 3 F r81_2 R80 R81 (encodedSized 4 4 86 0xa299658165198025aa05a5554555299094aa9a99520) R80 8 2 1 3 (by decide) p81_2 u81 (by decide)
theorem frob81 : FrobClaim 3 F 81 R81 :=
  powerStepAt 3 F R80 R81 80 81 (by decide) frob80 p81_3
def R82 : Digits := (encodedSized 4 4 87 0x2a550951099a46a41a616519aa62441a48245a061660)
theorem u82 : PowerClaim 3 F R81 1 R81 := powOneStep 3 _ _
def r82_2 : Digits := (encodedSized 4 4 87 0x2866945564010459118002155a20005085a162049499)
theorem p82_2 : PowerClaim 3 F R81 2 r82_2 := by
  exact mulStep 3 F R81 R81 r82_2 (encodedSized 4 4 86 0x58520a922460a68080aa6a6892a59889a1020409164) R81 8 1 1 2 (by decide) u82 u82 (by decide)
theorem p82_3 : PowerClaim 3 F R81 3 R82 := by
  exact mulStep 3 F r82_2 R81 R82 (encodedSized 4 4 86 0x82108105491a4420165486551a921a29901619a8886) R81 8 2 1 3 (by decide) p82_2 u82 (by decide)
theorem frob82 : FrobClaim 3 F 82 R82 :=
  powerStepAt 3 F R81 R82 81 82 (by decide) frob81 p82_3
def R83 : Digits := (encodedSized 4 4 87 0x1a4aa606565a24168242605942456441421a121a5010)
theorem u83 : PowerClaim 3 F R82 1 R82 := powOneStep 3 _ _
def r83_2 : Digits := (encodedSized 4 4 87 0x164aa69810805068a50a46826a8568418a8626405414)
theorem p83_2 : PowerClaim 3 F R82 2 r83_2 := by
  exact mulStep 3 F R82 R82 r83_2 (encodedSized 4 4 86 0x6559098204609a62984086519645598a0a99a0296a4) R82 8 1 1 2 (by decide) u83 u83 (by decide)
theorem p83_3 : PowerClaim 3 F R82 3 R83 := by
  exact mulStep 3 F r83_2 R82 R83 (encodedSized 4 4 86 0x961aa8406606500402142080490804a1a4212048290) R82 8 2 1 3 (by decide) p83_2 u83 (by decide)
theorem frob83 : FrobClaim 3 F 83 R83 :=
  powerStepAt 3 F R82 R83 82 83 (by decide) frob82 p83_3
def R84 : Digits := (encodedSized 4 4 87 0x15a96014156a69205115598550088555a8542a1a0916)
theorem u84 : PowerClaim 3 F R83 1 R83 := powOneStep 3 _ _
def r84_2 : Digits := (encodedSized 4 4 87 0x2a98a684899942a9a0659061044581a064452a684100)
theorem p84_2 : PowerClaim 3 F R83 2 r84_2 := by
  exact mulStep 3 F R83 R83 r84_2 (encodedSized 4 4 86 0x512a182698546208aa55908868a56880166191a4000) R83 8 1 1 2 (by decide) u84 u84 (by decide)
theorem p84_3 : PowerClaim 3 F R83 3 R84 := by
  exact mulStep 3 F r84_2 R83 R84 (encodedSized 4 4 86 0x8104600921a161541a9604822569286020010114512) R83 8 2 1 3 (by decide) p84_2 u84 (by decide)
theorem frob84 : FrobClaim 3 F 84 R84 :=
  powerStepAt 3 F R83 R84 83 84 (by decide) frob83 p84_3
def R85 : Digits := (encodedSized 4 4 87 0x28881a41aa820a495414808226640956615628560496)
theorem u85 : PowerClaim 3 F R84 1 R84 := powOneStep 3 _ _
def r85_2 : Digits := (encodedSized 4 4 87 0x11248a81a01192509445915408682842010a8522aa5a)
theorem p85_2 : PowerClaim 3 F R84 2 r85_2 := by
  exact mulStep 3 F R84 R84 r85_2 (encodedSized 4 4 86 0x6551a6048496218906a9102a298182aaaa040452859) R84 8 1 1 2 (by decide) u85 u85 (by decide)
theorem p85_3 : PowerClaim 3 F R84 3 R85 := by
  exact mulStep 3 F r85_2 R84 R85 (encodedSized 4 4 86 0x500844612209612a016491018999644a480a1821549) R84 8 2 1 3 (by decide) p85_2 u85 (by decide)
theorem frob85 : FrobClaim 3 F 85 R85 :=
  powerStepAt 3 F R84 R85 84 85 (by decide) frob84 p85_3
def R86 : Digits := (encodedSized 4 4 87 0x150a5a219a080489541918a664485066214809512925)
theorem u86 : PowerClaim 3 F R85 1 R85 := powOneStep 3 _ _
def r86_2 : Digits := (encodedSized 4 4 85 0x25215a26849a0a9264a620255182416060400424980)
theorem p86_2 : PowerClaim 3 F R85 2 r86_2 := by
  exact mulStep 3 F R85 R85 r86_2 (encodedSized 4 4 86 0x685529a224406462566889520655a201224259146a6) R85 8 1 1 2 (by decide) u86 u86 (by decide)
theorem p86_3 : PowerClaim 3 F R85 3 R86 := by
  exact mulStep 3 F r86_2 R85 R86 (encodedSized 4 4 84 0x4a529569419929908045162a865598450269165859) R85 8 2 1 3 (by decide) p86_2 u86 (by decide)
theorem frob86 : FrobClaim 3 F 86 R86 :=
  powerStepAt 3 F R85 R86 85 86 (by decide) frob85 p86_3
def R87 : Digits := (Digits.leaf [0, 1])
theorem u87 : PowerClaim 3 F R86 1 R86 := powOneStep 3 _ _
def r87_2 : Digits := (encodedSized 4 4 87 0x295665419269512a0619a10414a8a440069101225045)
theorem p87_2 : PowerClaim 3 F R86 2 r87_2 := by
  exact mulStep 3 F R86 R86 r87_2 (encodedSized 4 4 86 0x649902945200216a42468a2a52068184248628a0a08) R86 8 1 1 2 (by decide) u87 u87 (by decide)
theorem p87_3 : PowerClaim 3 F R86 3 R87 := by
  exact mulStep 3 F r87_2 R86 R87 (encodedSized 4 4 86 0x94644a055828264621a14a1a466a411406589a1a616) R86 8 2 1 3 (by decide) p87_2 u87 (by decide)
theorem frob87 : FrobClaim 3 F 87 R87 :=
  powerStepAt 3 F R86 R87 86 87 (by decide) frob86 p87_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 4 85 0x105666666666666666666666666468999999a921112) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 4 4 0x159999999999999999999999951626666665444444) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 2 28 0x40000000000008) (encodedSized 4 4 87 0x21154a0682486a4a64a0682486a68492a62a51056082) (encoded 4 2 0x20682a55891041) (encoded 8 4 0x2494914da4932912400000000000000000000000000110522520916894898e175351b2d248b410040201) (encoded 4 4 0x4055281a0921a9200000000000000000000000004104) frob3 (by decide) (by decide)⟩
theorem coprime29 : FrobCoprime 3 F 29 := by
  refine ⟨coprimeStep 3 29 F R29 (encodedSized 4 4 87 0x28a6668a05a58169845a08615469880a6192419958a5) (encodedSized 4 4 87 0x15aa58a1068681aaa55415211aa26615110644209404) (encoded 4 4 0x911a908968699891118498a5600a195005042098261) (encoded 2 0 0x3d) (encoded 32 5 0x802319084294c841d2641d273b1685a96b736338c6329c634aca0f94251ade57adb77beb39b5ef9ce757d6f98d6337bd37acdf5ade759f6295ccab0b4eac846518ceb27be2f8b58c7ad895a92a6a92b31d27420e649888210c3118a220c411084200401008010040000000) frob29 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 87 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 87 (by decide) (by decide) (by decide) R87 frob87 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 43 at hle
  change d ∣ 87 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he29 : d = 29
  · subst d; exact coprime29
  interval_cases d <;> norm_num at *
end Factor189
