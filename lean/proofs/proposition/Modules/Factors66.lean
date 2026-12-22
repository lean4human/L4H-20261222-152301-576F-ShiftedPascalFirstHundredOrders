import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor196
def F : Digits := (encodedSized 2 4 91 0x76007670760000007600767)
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
def R7 : Digits := (encodedSized 2 4 90 0x38351acda400001038250ba)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 39 0x6a459c58fe) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 88 0xb87ad5c4cd08b60e626bb8)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 4 89 0x1d9c34fb0bb07b1823394a4) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 79 0x45f62000be6c1edb2840)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 85 0x1b48a2e03c99adc662af00) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 90 0x2479c3d6ae514516ff16fd9)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 67 0x6a28a28b7e78b0013) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 90 0x2646023b1fe5be4ad2e848a)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 89 0x1afb5554b4b1adc940bbdd5) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 88 0xc53f1355ae018bca80f485)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 89 0x1ae1d9d839dac680720977b) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 90 0x293f0744805cb96ffe0c75b)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 4 85 0x1c33f1114c76f4eb449e6e) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 88 0xc5cb53a50fd6b9722000c5)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 89 0x1b3ec8d4c1a1544df209680) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 89 0x1b3f17d9e358ed63aeb1c1c)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 85 0x1c33ece183b5fe1994ed0f) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 87 0x7023514602361574534202)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 87 0x7116760617166701007006) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 89 0x12116a294152423b0268404)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 83 0x7670b806700ece7eb6c00) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 88 0xcd4fc60777c3a6c4d10777)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 87 0x6bece00152c3b3efdb0001) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 89 0x13845c0d9158a65e9fcced7)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 4 85 0x1c2967114c385148fe0636) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 90 0x288b3e82fa2c58a8289244e)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 87 0x6b9c5870585cbece44c3e5) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 90 0x382c60bf76a818b15ae9ebb)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 89 0x1b39d9c41399e1b8913bf59) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 86 0x385cd9143c0cf033f893d8)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 89 0x1d9c33f0979e01739f5ed3f) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 89 0x1d800000580181981d9819c)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 81 0x1d9c458181980018041c4) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 89 0x14350021213400140115000)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 87 0x7600767000000006760670) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 90 0x286a0051106a002a002a000)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 87 0x6ce00000800080e06ce000) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 84 0x908aece0b800b8b0908b8)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 89 0x1b380000200026801b38088) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 88 0x908ae0a81000b0b8308b80)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 77 0x1afb380025bb00001140) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 79 0x70220000b0a8b0111000)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 85 0x1afb380025a73380117000) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 89 0x14291532160101161607117)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 67 0x7670b800b8b000011) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 90 0x268e22f82e2e044a2c0e22e)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 87 0x6ce076704e0025a7676045) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 84 0xe0453c2aa4045c0858545)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 89 0x1ae01b22d8000585d16008b) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 84 0xe19ce2c2045c08b8f0ece)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 77 0x1d9c2e0045b6fb390b89) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 77 0x1d9c580045c19d801d9c)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 77 0x1d9c580045c19d801d98) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 65 0x14200000002000202)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 63 0x7600000676067006) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 66 0x3b000000110011104)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 39 0x6ce06c8b00) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 68 0xc4400000444044010)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 41 0x1d801d9c000) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 72 0xca8000004000404500)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 45 0x1c339c2e2c00) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 80 0xca444000404400010000)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 53 0x1c2e1c33b00000) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 88 0xc440c48ac440018ac4ca44)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 4 69 0x1c2e00002c2e2c002c) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 88 0xc48a4500c48a804080ca44)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 85 0x1c339c2e303380001c339c) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 90 0x2de93a3a6808a8188df92b4)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 85 0x1c3380002c0040cfdf0c0c) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 89 0x1254768644beea94472ba1a)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 89 0x1b5548cfe4aaa4432db58ae) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 90 0x3badd226cf693da71c007e7)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 87 0x6bea4296fd7e0b414ac8ad) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 90 0x3da701d642954f9ddb3bf0a)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 89 0x1d81afdf242c047d62c5fc9) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 89 0x121cbe481fd67174fbd9227)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 89 0x1df17a9628110682bf207ed) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 89 0x1ba11ba940297b35d5b623d)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 87 0x6becfc42705440552efcb8) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 90 0x28b51a7051236e51b24dffb)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 87 0x710c90b8a9e1b12b15f54e) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 90 0x3d282b26d8ec1963ba06779)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 89 0x1b39c428f53a813e65203e4) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 87 0x549b87930c76b1f811f831)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 89 0x1df0d25f24822b7c5fba510) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 89 0x1360e5b34006a6dca20a881)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 83 0x6c8a2e078b151a83ff280) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 87 0x6bdebaaf47945a73a5f71b)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 87 0x6b81c2e7eb9e1756dac31e) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 90 0x30eea62cb5436417d9f4bdd)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 83 0x71601c2eb38626a6731e8) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 90 0x2df6cc72d49fe1b03c99339)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 89 0x1c34e6c94b1aa8beda7fe78) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 90 0x281bd7cbcdffffe1880597d)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 89 0x1b554fb504aaafe1b1ae1e4) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 90 0x2dffd2392de917ffd2002dd)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 89 0x1b387677e352c792b192db4) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 90 0x36aa9c3563ffffffc95563e)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 89 0x1b554e1ab1fff92ab72c1d9) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 89 0x1c44581dc199999985ddc1c)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 89 0x1c44581dc199999985ddc18) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 89 0x15011414213535352034202)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 87 0x7676007006060606707006) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 90 0x3800283b007b287b107b104)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 87 0x6c8b806b00e080e0ec6b00) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 88 0xc100c1cfcd48bfcfcd487e)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 89 0x1d9c28a2c888268035140e2) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 89 0x160016071b58afb390a4497)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 85 0x1c3554963027d169c4100d) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 86 0x2a45dc1d22be6c3a3bb2ea)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 4 87 0x6d48d3ec7fd1039dd423e9) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 89 0x1169f8d5e645a9b366444e1)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 4 81 0x1b228a28f3cedfd0f7237) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 90 0x23cd9536ef6db6cc9501352)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 4 87 0x6a28ce6ddcf3b07f56a43d) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 90 0x22db4f5cf9a7a6db4f6d942)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 89 0x1a8c90bf5943b6ddd5b065a) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 90 0x38517d7e41b6db6d8e8a10e)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 89 0x1a8a3233d5b6ddcf20ddaae) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 89 0x1d9c4445c5c1dc1ddc4059c)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 89 0x1d9c4445c5c1dc1ddc40598) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 89 0x15153534013514212001150)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 87 0x7600000600707000067000) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 90 0x383b386a006a28511000280)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 87 0x6c8bec8b6c006c6b6ce080) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 88 0xcec0d58bc908b6cec000ce)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 4 89 0x1d9c3522d3b013a2db38202) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 90 0x22502917af18a68a2cd472f)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 85 0x1c28bece3013c885ea1285) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 88 0xe0f2b4942a684400e14c48)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 4 89 0x1a8b9a90f73ed3ed20e82bf) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 90 0x374d3fd9964c08b7dcc1d3d)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 4 85 0x1d9c35550ccc3a15099c1f) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 87 0x6c8bed547ccfc0f0907bec)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 4 89 0x1c4325f14d033a2c1e6d25f) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 81 0x135217770222122003437)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 83 0x711600017006607160101) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 4 90 0x3b3b0302401150397b13295)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 71 0x6b800000e70c6b6c80) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 84 0xece0fccad450d4006c6b0)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 4 89 0x1d80001c1d80352400303db) 8 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (encodedSized 2 4 88 0xe044be785044901060cf40)
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 4 77 0x1d8000003548979e20c0) 8 77 78 (by decide) frob77 (by decide)
def R79 : Digits := (encodedSized 2 4 90 0x268bc34f680d0de8269c2a4)
theorem frob79 : FrobClaim 2 F 79 R79 :=
  squareStep F R78 R79 (encodedSized 2 4 85 0x1d9c2e003563afae137c0c) 8 78 79 (by decide) frob78 (by decide)
def R80 : Digits := (encodedSized 2 4 90 0x2de569cf6ce0001fcc4fc34)
theorem frob80 : FrobClaim 2 F 80 R80 :=
  squareStep F R79 R80 (encodedSized 2 4 89 0x1ae01b4fe00003d51936f8c) 8 79 80 (by decide) frob79 (by decide)
def R81 : Digits := (encodedSized 2 4 88 0xca80cb2a4aaaa8ce4ac48a)
theorem frob81 : FrobClaim 2 F 81 R81 :=
  squareStep F R80 R81 (encodedSized 2 4 89 0x1b55490cdbbbb0ee1b5549e) 8 80 81 (by decide) frob80 (by decide)
def R82 : Digits := (encodedSized 2 4 90 0x23ddfe5b9c08a01023cdef2)
theorem frob82 : FrobClaim 2 F 82 R82 :=
  squareStep F R81 R82 (encodedSized 2 4 85 0x1c2e1c33ac2e6d55497bca) 8 81 82 (by decide) frob81 (by decide)
def R83 : Digits := (encodedSized 2 4 90 0x28065c2e2bf2f3f2dbf4b9d)
theorem frob83 : FrobClaim 2 F 83 R83 :=
  squareStep F R82 R83 (encodedSized 2 4 89 0x1a8c961b71e790256aa95d3) 8 82 83 (by decide) frob82 (by decide)
def R84 : Digits := (encodedSized 2 4 90 0x205828d68ba957da8fed77a)
theorem frob84 : FrobClaim 2 F 84 R84 :=
  squareStep F R83 R84 (encodedSized 2 4 89 0x1b387117e5813d72b3824f5) 8 83 84 (by decide) frob83 (by decide)
def R85 : Digits := (encodedSized 2 4 89 0x1a011b0ef6e6776fa998c69)
theorem frob85 : FrobClaim 2 F 85 R85 :=
  squareStep F R84 R85 (encodedSized 2 4 89 0x1a910a5ef77775c82bacd6f) 8 84 85 (by decide) frob84 (by decide)
def R86 : Digits := (encodedSized 2 4 90 0x3517ece5d2725c1da201fbe)
theorem frob86 : FrobClaim 2 F 86 R86 :=
  squareStep F R85 R86 (encodedSized 2 4 87 0x717ded5596585d96676be9) 8 85 86 (by decide) frob85 (by decide)
def R87 : Digits := (encodedSized 2 4 77 0x1d9d7c1d819c019d9d9c)
theorem frob87 : FrobClaim 2 F 87 R87 :=
  squareStep F R86 R87 (encodedSized 2 4 89 0x1c59d9c5dc5c006f842fa98) 8 86 87 (by decide) frob86 (by decide)
def R88 : Digits := (encodedSized 2 4 88 0xd9c0d9c100000116d8d7d8)
theorem frob88 : FrobClaim 2 F 88 R88 :=
  squareStep F R87 R88 (encodedSized 2 3 63 0x7600006d9c287658) 8 87 88 (by decide) frob87 (by decide)
def R89 : Digits := (encodedSized 2 4 65 0x1d801d9c000000000)
theorem frob89 : FrobClaim 2 F 89 R89 :=
  squareStep F R88 R89 (encodedSized 2 4 85 0x1c459c5840459c581c45c0) 8 88 89 (by decide) frob88 (by decide)
def R90 : Digits := (Digits.leaf [0, 1])
theorem frob90 : FrobClaim 2 F 90 R90 :=
  squareStep F R89 R90 (encodedSized 2 3 39 0x7600767076) 8 89 90 (by decide) frob89 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 89 0x16ffe917e900000016ffe91) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x9ff800f8000000009ff800) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 4 87 0x7924eb12300000007924eb) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x9248902000000000924890) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 4 90 0x3bede0626f4489121fa5714) (encoded 2 0 0x83) (encoded 2 4 0x3c302000000040003c7) (encoded 2 4 0x1c00004008912040140000) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 4 84 0x89413bec284075f6d9c1d) (encoded 2 2 0x3600545) (encoded 4 4 0x1564400066b5a65466b6a651514000000464000016b5a6541151665011) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 4 65 0x10000000000000002) (encodedSized 2 4 90 0x2b6f628348dac7433e43146) (encoded 2 3 0xeb1dad541073d28f) (encoded 8 5 0x124944904925369b6dc71b6e46ed92476596d9246db71c924b646eb71c97ed35d6d92596c6e34d36db71b4d32914936db71a29a44a492249249) (Digits.leaf []) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 4 79 0x45f62000be6c1edb2842) (encodedSized 2 4 76 0xece170022e045c005c5) (encoded 2 3 0x8b6db6da10017cd5) (encoded 4 5 0x8199bef5524001400000000000000002815a3d654000000250000001516a7655511) (encoded 4 5 0x5455150000000000005000111bee2a7f69658804000000199599000001484400000000000) frob9 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 4 90 0x2479c3d6ae514516ff16fdb) (encodedSized 2 4 90 0x3b003b479b00002a9b2ab39) (encoded 2 4 0x123ce1c9e66da28e7805686) (encoded 4 5 0x5404007800100000000000000000000000000000000000000000000000000000000000010) (encoded 8 5 0x2002410000990084400422480500080490e329124812392ed2457455a8fb8e572829a72165a0280086537244e24da52389c4a2492291209049000) frob10 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 2 F 15 := by
  refine ⟨coprimeStep 2 15 F R15 (encodedSized 2 4 89 0x1b3f17d9e358ed63aeb1c1e) (encodedSized 2 4 88 0xdaaa70d58fffffff255585) (encoded 2 4 0x3867d9c3076b1dac4ed601) (encoded 2 5 0x20000000000000000000000000000000000000108001) (encoded 16 5 0x1001112211110001222022213232201231122334234576757757788998aab9ab7a889a876abb9a88aa98a8a9679999a8686787788978889ba67477685776665453423331313123421110000000000011100000011000) frob15 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 2 F 18 := by
  refine ⟨coprimeStep 2 18 F R18 (encodedSized 2 4 88 0xcd4fc60777c3a6c4d10775) (encodedSized 2 4 90 0x30e7a88098451679df7bdfe) (encoded 2 4 0x76c4270c34c8461bde2b41) (encoded 4 5 0x1550400000015001416040000000000000000000000000000000000000000000000000000000000000000001) (encoded 16 5 0x1122321111002000101220012000100120145333431144222245333243134635434865448435656675658666865365555655567688668768555744453446553555222331122312222201222123221121111000) frob18 (by decide) (by decide)⟩
theorem coprime30 : FrobCoprime 2 F 30 := by
  refine ⟨coprimeStep 2 30 F R30 (encodedSized 2 4 90 0x268e22f82e2e044a2c0e22c) (encodedSized 2 4 88 0xad6b3466ecb48de1dfd6df) (encoded 2 4 0x7dfbc8e5ad295da85f6977) (encoded 4 5 0x5555440045051a05980500000000000000050000100000000011000000000000001100001150100014615015) (encoded 8 5 0x4000000000000004228020149130b4da84a400285723a0921944a49a64a2102a48db60a2124d32a3a91000048292408008000008200000000000) frob30 (by decide) (by decide)⟩
theorem coprime45 : FrobCoprime 2 F 45 := by
  refine ⟨coprimeStep 2 45 F R45 (encodedSized 2 4 89 0x121cbe481fd67174fbd9225) (encodedSized 2 4 90 0x35f888b32f0843770d473c5) (encoded 2 4 0xb4454865f2ec34ee10f810) (encoded 2 5 0xb4000019a00000800000000000000000000000002000) (encoded 16 5 0x11111111212100222201200020000111322442143021222332013322532246858445532662445464576665456554456565244215545535534436440345333334422300033412223122210002000000101110000100) frob45 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 90 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 90 (by decide) (by decide) (by decide) R90 frob90 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 45 at hle
  change d ∣ 90 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he9 : d = 9
  · subst d; exact coprime9
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he15 : d = 15
  · subst d; exact coprime15
  by_cases he18 : d = 18
  · subst d; exact coprime18
  by_cases he30 : d = 30
  · subst d; exact coprime30
  by_cases he45 : d = 45
  · subst d; exact coprime45
  interval_cases d <;> norm_num at *
end Factor196

namespace Factor197
def F : Digits := (encodedSized 2 3 61 0x13fffffff3fff3f3)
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
def R6 : Digits := (encodedSized 2 3 60 0xbffffff2bff2b25)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (Digits.leaf [1, 1, 0, 0, 1]) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 59 0x7987e6193d94556)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 59 0x4b162c58826d3ad) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 58 0x2914341cb508880)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 57 0x163b001622ee34c) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 60 0xa5cc45dd15e425b)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 55 0x4a675c006fff19) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 60 0xca6ee8b04af4b33)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 59 0x4a66298ebd70072) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 60 0xf17ff490509ba1d)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 59 0x5d7017172bf0788) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 59 0x77549d17de4b32d)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 59 0x58e8ffffc0bb994) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 60 0xe40000136e09ed4)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 57 0x16628fb4a9d4173) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 58 0x31fbbff6fff6f64)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 59 0x59c000003fc03ec) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 60 0x8570e47bb94f8ea)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 55 0x5d2c598a1094b6) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 60 0x9bb95d775021fdf)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 59 0x4e8fb13a1dd9c59) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 60 0xb4b468c72cc73b4)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 59 0x4fec4b0118b9c6f) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 58 0x28c0c1ae91ae9c9)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 59 0x4b5d7129f79bd07) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 59 0x703cc0f32079a25)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 55 0x4a713a7109931c) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 59 0x622c0ece0de5142)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 57 0x1674ec5d68bdc61) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 59 0x72866acb3135177)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 57 0x174a705d351e981) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 60 0x8e5d812284da395)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 57 0x16704e8a6c1d580) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 60 0x9bd4fb407727800)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 59 0x4ec4fb12e36543f) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 59 0x46095aa3115db7b)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 59 0x4fec5c13cfe01f9) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 60 0xb11744417ddae12)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 57 0x13b0004fb9a995d) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 54 0x39db354bb3ef4e)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 59 0x4b4fa662bdbe826) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 60 0xd276bcfb13709b2)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 47 0x59c5c4b48a02) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 54 0x2407ff608ce7e6)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 59 0x5c04ffb07710c3e) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 48 0x9f6b1fff9f98)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 47 0x4fa74fffcfc4) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 60 0xeaaaaaa4400ee49)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 35 0x4fffb04b7) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 60 0xdddddddb6660db0)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 59 0x59999999a66659f) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 59 0x480808099bda499)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 59 0x5c5c5c5c60605c7) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 59 0x4a0a8a0aa3de4a3)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 57 0x13e9d3e9dfe613e) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 60 0xf57ffff5bcab2b4)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 57 0x13ed3a3edfe1f5f) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 58 0x3ff5f575ec5f9ff)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 59 0x58fb58b15dc68b5) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 58 0x3162c5863be7cfa)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 55 0x58b16662fe1875) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 59 0x6732a6b8dff3ffe)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 55 0x5d28a705ee4576) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 58 0x3c8051d31ff64c1)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 57 0x1758ec04ac8f483) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 60 0xc3712400fff533c)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 55 0x58ed3a75ff1a9b) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 57 0x199e19fe7575f4e)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 3 59 0x5d3fb13b76a742a) 7 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 3 59 0x634d2dc6f013c28)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 53 0x1759c59d221394) 7 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 3 60 0xf286c6adc02f2d2)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 57 0x174b5d667f6f6ee) 7 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 3 59 0x540a1a81b09b31c)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 3 59 0x58ed74feff1bc88) 7 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 3 56 0xaa0a9d0c9d9b1b)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 57 0x128e9d700d80be9) 7 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 3 57 0x1ef7817168a730d)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 3 51 0x4a3e9d707c3b8) 7 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 3 60 0xbe86e81678aed6b)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 53 0x163ffb17414ff6) 7 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 3 60 0xcd0da4456c09cd6)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 59 0x4b170017240f321) 7 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 3 59 0x6af8dec2ca82c98)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 3 59 0x5d6674b5a53fdc4) 7 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 3 60 0x93bf7e8cfe06706)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 3 57 0x1704b174ba89162) 7 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 3 59 0x7017ffea7e1cb1d)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 3 59 0x4fa2d62c26118b7) 7 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 3 60 0xada9a809c009c97)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 3 57 0x1674e8fff00cfe2) 7 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 3 60 0x9451451436db0a6)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 3 59 0x4a28a3e89026dc1) 7 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 3 59 0x4fb4fb4f84c87cc)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 3 59 0x4fb4fb4f84c87c8) 7 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 3 60 0xe5d48ea5900e641)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 3 57 0x13ffec13f3ec13f) 7 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 3 58 0x21f67dd6f9309e5)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 3 59 0x59c166673f9959c) 7 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 3 59 0x77613990cfcc9a6)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 3 55 0x4e8b12d2f536fd) 7 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 3 60 0xba69f0e47a6bb71)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 3 57 0x16628a75d9c7fd3) 7 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 3 57 0x1bfc001a117a0a8)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 3 59 0x4b04fed2f6d0cd7) 7 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 3 49 0x17160f000f0fc)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 3 53 0x17162c000f0fd4) 7 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (Digits.leaf [0, 1])
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 3 37 0x12c012d3ae) 7 59 60 (by decide) frob59 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 59 0x755555557555757) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0xc0000000c000c0c) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 57 0x11c71c71caaaa71) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x8000400) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 58 0x227b09ec3c476af) (encoded 2 0 0x25) (encoded 2 3 0x5bfffffe7bff52e1) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 60 0x8ebc2287d72cfc1) (encoded 2 1 0x92d1) (encoded 4 4 0x10566afffffffffefeefbafabafeaae555501) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 3 60 0xdc4dbc83d286e6f) (encoded 2 2 0xcd784da5) (encoded 16 4 0x1112223333444544555666777877777788787887777887678767766676566655544443333322212211100001) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 3 60 0xbffffff2bff2b27) (encodedSized 2 3 59 0x422222216003415) (encoded 2 3 0x2888888a5ffd2a6) (encoded 16 4 0x1000100010001000100010110201101232345456655664677666756875577346634674586656644656444445443332231200011111000000) (Digits.leaf [0, 0, 0, 0, 1]) frob6 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 3 60 0xca6ee8b04af4b31) (encodedSized 2 3 57 0x1c998650d4e91dc) (encoded 2 3 0x8430c57e0f14fb) (encoded 16 4 0x1000110110121233333335134434334544146545566656556765685746567454565544332243222233221221122111210011) (encoded 4 4 0x1404105409040000000000000000000000000000000000000000000000) frob10 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 2 F 12 := by
  refine ⟨coprimeStep 2 12 F R12 (encodedSized 2 3 59 0x77549d17de4b32f) (encodedSized 2 3 58 0x37433956f025f32) (encoded 2 3 0x906aaaa10a0ed5) (encoded 8 4 0x820024045145000800a29044820221b64244b6da519689241000201013451281400201200001) (encoded 4 4 0x1465511000000000210000010410000000000000010040000004000000) frob12 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 2 F 15 := by
  refine ⟨coprimeStep 2 15 F R15 (encodedSized 2 3 60 0x8570e47bb94f8e8) (encodedSized 2 3 60 0xcd79286d2137b4e) (encoded 2 3 0x6c6bce8499997df) (encoded 16 4 0x11011210113222224333563444444444313545455544556465467557787876677777754565435533323433343145333322232122232221111111) (Digits.leaf []) frob15 (by decide) (by decide)⟩
theorem coprime20 : FrobCoprime 2 F 20 := by
  refine ⟨coprimeStep 2 20 F R20 (encodedSized 2 3 59 0x622c0ece0de5140) (encodedSized 2 3 58 0x2a04c929ded25d2) (encoded 2 3 0xefb5750a6f4a4f) (encoded 16 4 0x11223243344446655665666686667764785667788899995888798999a9798796574555454453364452332442543333423211222222111111) (Digits.leaf []) frob20 (by decide) (by decide)⟩
theorem coprime30 : FrobCoprime 2 F 30 := by
  refine ⟨coprimeStep 2 30 F R30 (encodedSized 2 3 60 0xeaaaaaa4400ee4b) (encodedSized 2 3 59 0x5999999a0ccf5a3) (encoded 2 3 0x377777757331354) (encoded 16 4 0x1011212232334344545565666778787889899a99998998889a99a889989877876676556756564354334322332012100200001001000000000) (encoded 2 4 0x8000000000000000000000008c802) frob30 (by decide) (by decide)⟩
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
end Factor197

namespace Factor198
def F : Digits := (encodedSized 4 3 34 0x5940586698428a49a)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 3 F 0 R0 := rootStep 3 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem u1 : PowerClaim 3 F R0 1 R0 := powOneStep 3 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 3 F R0 2 r1_2 := by
  exact mulStep 3 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
theorem p1_3 : PowerClaim 3 F R0 3 R1 := by
  exact mulStep 3 F r1_2 R0 R1 (Digits.leaf []) R0 6 2 1 3 (by decide) p1_2 u1 (by decide)
theorem frob1 : FrobClaim 3 F 1 R1 :=
  powerStepAt 3 F R0 R1 0 1 (by decide) frob0 p1_3
def R2 : Digits := (encodedSized 2 1 10 0x200)
theorem u2 : PowerClaim 3 F R1 1 R1 := powOneStep 3 _ _
def r2_2 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p2_2 : PowerClaim 3 F R1 2 r2_2 := by
  exact mulStep 3 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
theorem p2_3 : PowerClaim 3 F R1 3 R2 := by
  exact mulStep 3 F r2_2 R1 R2 (Digits.leaf []) R1 6 2 1 3 (by decide) p2_2 u2 (by decide)
theorem frob2 : FrobClaim 3 F 2 R2 :=
  powerStepAt 3 F R1 R2 1 2 (by decide) frob1 p2_3
def R3 : Digits := (encodedSized 2 2 28 0x8000000)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 6 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf []) R2 6 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 3 33 0x22260562426096242)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 2 31 0x2121608800a90a61)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 2 22 0x6a155694059) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 25 0x2619469442096) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 3 33 0x216989926212690a8)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 32 0xa446496622060815)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 2 32 0x644608a8a4622804) R4 7 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 2 31 0x1186256614a88429) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 33 0x20948a64a9050a122)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 3 33 0x22941291888a29808)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 2 32 0x624aaaaa82809908) R5 7 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 2 32 0x6a841008066002a6) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 2 31 0x2aa05a6855841249)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 3 33 0x1624249818452aaa9)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 2 32 0x69a5254551485a18) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 2 32 0x808956aa5615598a) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 2 32 0x40582a586a290440)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 2 32 0x651626a28aa69442)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 28 0x51a8124a599a25) R7 6 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 29 0x2419a810a42a545) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 33 0x2592a11a5049096a9)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 33 0x225299055800a1601)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 2 30 0x6a9696a816148a9) R8 6 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 2 31 0x24058159424581a5) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 2 32 0x46805a48948a6a12)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 2 32 0x5a8a4612616a9466)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 2 32 0x409052640aa44629) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 2 31 0x2562894886665954) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 33 0x12849801064269049)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 33 0x128a18a48a2104081)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 2 30 0x658890a621a2220) R10 6 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 2 31 0x1a05192446985612) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 33 0x122021662081a4964)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 2 32 0x929965605646aaa4)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 2 32 0x62a9949258020226) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 2 31 0x2949aa9154185510) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 2 32 0x58866182a49a218a)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 33 0x22455545549695801)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 2 32 0x615580a512682499) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 2 32 0x966429985445a21a) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 33 0x24102888854286912)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 33 0x25909459926a545a4)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 2 30 0x5a0119525608042) R13 6 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 2 31 0x251625421140691a) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 2 29 0x12a8165aa9a9226)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 33 0x1144919064510a014)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 2 32 0x48985645a401a60a) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 2 32 0xa98594a210655662) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 33 0x1882a84a8881a5814)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 2 32 0x80aa251809966028)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 2 24 0x620545a4082a) R15 6 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 2 27 0x26516122608590) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 33 0x14a446a5106652a12)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 3 33 0x10820660a81968151)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 2 32 0x4986895885880669) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 2 32 0x5160406a85850562) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 2 32 0x6989612159151840)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 3 33 0x10981686a5a081aa9)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 2 32 0x5440a6a9119150a8) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 2 32 0x4624425885646515) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 33 0x28658041186089085)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 2 31 0x221026129a92222a)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 2 30 0x409a80996459412) R18 6 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 2 29 0x282061658148151) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 2 32 0x5914a02512646451)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 33 0x12694aa2818a92182)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 2 32 0x54aa285a11520401) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 2 32 0x8249110100018a1a) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 2 32 0x421155690512a088)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 33 0x224999544881460a1)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 2 30 0x59a84585154a200) R20 6 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 2 31 0x2251061a899a5262) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 2 32 0xa6a1612a22a15681)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 33 0x2a005105a60122160)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 2 30 0x68a81460894a810) R21 6 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 2 31 0x2165a902520a0029) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 33 0x1518a192a5099a0a9)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 2 32 0x52820149211856a4)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 2 30 0x59611888615aaaa) R22 6 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 2 30 0xa161a5522a44651) R22 6 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 2 32 0xa2a5655281926910)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 33 0x24860825221420181)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 2 32 0x52a6045600089aa8) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 2 32 0x95444115a694222a) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 2 32 0xa06a86211566a658)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 33 0x25418492919615422)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 2 30 0x559289221891286) R24 6 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 2 31 0x182658188052a608) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 33 0x11281541100a5a916)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 33 0x261621a469a2058aa)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 2 30 0x56605a49022a282) R25 6 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 2 31 0x1a0912601644a566) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 33 0x2149a5a5945088405)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 33 0x10406091509a455a9)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 2 32 0x641810a4521489a4) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 2 32 0x6204a61180815652) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 2 32 0xa25660699212a681)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 33 0x115694825805588a9)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 2 32 0x62a1911802198050) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 2 32 0x95226a61555954a0) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 2 32 0x5882566985682095)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 33 0x1819255906904a699)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 2 30 0x5548818448a0468) R28 6 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 2 31 0x26966a4608616598) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 33 0x249a1a49040986820)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 33 0x2195041519aa6265a)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 2 30 0x5a05101452a4689) R29 6 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 2 31 0x212199a469106a45) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 3 33 0x286a5651646101802)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 33 0x1a58a1a0a00651a92)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 2 32 0x4a459208122a44a6) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 2 32 0x8a15029820120186) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 2 32 0x5a40488211852011)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 33 0x1418451920251964a)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 2 32 0x5482845951691445) R31 7 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 2 32 0xaa54aa181a419568) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (Digits.leaf [0, 1])
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 33 0x200a109245056426a)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 2 30 0x584619999220245) R32 6 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 2 31 0x2090201162025265) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 3 33 0x22965561645a2665a) (Digits.leaf [1, 1, 2]) (encoded 4 3 0x110004125440110051) (encoded 2 2 0x78006000) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 2 28 0x40000000000008) (encodedSized 4 2 32 0x842496221124529a) (encoded 4 2 0x98849062a89a5) (encoded 16 3 0x12231212242435578978688aaa9a8baddabb7a9a877778687644323101) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 3 F 11 := by
  refine ⟨coprimeStep 3 11 F R11 (encodedSized 4 3 33 0x12849801064269045) (encodedSized 4 3 33 0x25019a18a84a59212) (encoded 4 2 0xa942a6551440546a) (encoded 8 3 0x24a24009a68a64b6502ab48a8cb2c36e44000012124d26d1) (encoded 4 3 0x44000000100000000000020000000) frob11 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 33 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 33 (by decide) (by decide) (by decide) R33 frob33 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 16 at hle
  change d ∣ 33 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he11 : d = 11
  · subst d; exact coprime11
  interval_cases d <;> norm_num at *
end Factor198
