import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor229
def F : Digits := (encodedSized 2 4 99 0x7000707600000000700070767)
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
def R7 : Digits := (encodedSized 2 4 96 0xdb6d6d6100000001db6c6c77)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 31 0x6db6b6b1) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 92 0xd6d6d61dc1dc1d850ecf160)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 4 93 0x1dc1c1c044044045d99a9ec7) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 97 0x1940000011588808801011402)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 85 0x1ddc001c584045ec007076) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 98 0x26a0000036b10404000022804)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 95 0x76b076c0b8b00000ce00b800) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 96 0xa80909af0ec5010ba28309b9)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 97 0x1b1adb002022c0003d8ee0003) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 88 0x909af0ec5010a0a8309b90)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 93 0x1ac01ac022c0002722fb1acb) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 96 0x909af0001010a00030333000)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 4 77 0x1b00000027003b382b00) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 95 0x70000000b000b0b9b0000000)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 93 0x1b0000002700272587000000) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 97 0x1200121352000000100010117)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 91 0x70007076700000010001011) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 66 0x38000000100010115)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 95 0x6c006c6b8000000000000000) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 98 0x240024264400000060006067e)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 33 0x1c001c1d9) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 72 0xca0000004000404500)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 97 0x1b001b1ae0000001c001c1d9c) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 80 0xcac40000404440014044)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 45 0x1dac1db02e2c) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 96 0xcac4ca004044000100000000)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 61 0x1dac0000338033b0) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 65 0x18a808a0000000000)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 93 0x1dac00002e2c2e0000000000) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 98 0x36c1db421404440026c1cb535)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 31 0x76c1db07) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 96 0xb7b5717c94cb7eb99c238c0c)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 97 0x1dc1c6b72ec2e79546240f9bf) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 97 0x10f244335bf5d09c933b17717)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 93 0x1ab1db7748d80585d3371761) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 96 0x89c35003deba66e1e5e87915)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 95 0x6daadaab84e4bce015d4c800) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 96 0x8bad8665b66fb387d983c27e)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 93 0x1b76b0004bce4b816d656dd9) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 97 0x1ea557135e671b86ac23f34c3)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 93 0x1b7701ab3d7b381564656d91) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 96 0xce1a5fa61a906b442fb3487e)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 95 0x71ac776bae2c156d96e46b85) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 95 0x6ddc1dc09eecb0b93a408ac0)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 93 0x1daac6ac2e55e725b0e837dc) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 97 0x1456321357752570130330117)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 91 0x77077076106760017076011) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 97 0x113840003a6a4268031250115)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 95 0x6b6b6c6b8ce00cec0c8c0000) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 97 0x10e154507c9bb8a07c6b90119)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 95 0x6ddac000833883b14289c1d8) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 98 0x2404f4a939ab9a06aca8f0f2f)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 95 0x6daab6c633883b12f39b1ae2) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 96 0xa1a817fe1100686ec9a9e9e4)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 4 97 0x1b001b768b00012b8b9b18e6b) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 96 0xb6fe4a00f8f4b80108a0a0a8)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 4 93 0x1adb0000228a88003e752488) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 96 0x909a1001fe1aaaa8f4105440)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 93 0x1ab1b00022022222d033b000) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 97 0x1fbb8ed81e044e0a8fbb9ec96)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 93 0x1b0000003b003b386aaaaaaa) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 98 0x2df4cee031d594951169fac2c)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 4 95 0x71c1b07675c5c5c098316a08) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 97 0x1908ab1afb5c6e61eb5c7b919)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 4 97 0x1ab1dc1d9219ce1727c1ea823) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 97 0x12aa9a1177e6d40fb5c7320e1)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 95 0x76b6b6dcbfcf003fa08241e0) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 98 0x3ecc96ee7c5e85bcd36588978)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 95 0x6c1aaddcf73804f3822a8cf3) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 96 0xfd2c0d0873449a915af4782a)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 97 0x1c771db0310ddeff1e79f170e) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 96 0xce1a1a11c35291ca35227054)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 93 0x1c70707030c0f03393bf7fb0) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 98 0x35368a281def8f4aa3d292914)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 93 0x1daac6ac28882022a3c6e8ec) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 97 0x19873b83dccaf4b97d4cba94f)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 97 0x1dddb6db28339022baef9dc09) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 94 0x3210cb536fca1cb8caf500c5)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 95 0x76adc707b92e045438202e30) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 98 0x2b9705e245cb8e4432e5e029e)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 89 0x1dadadb04544db19bd272f9) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 96 0xd63b8e0fc33f0cfce5cb41ce)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 97 0x1ac771c1f867e19f9bd272f9e) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 93 0x1ddc1c019980181985dd9d9c)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 93 0x1ddc1c019980181985dd9d98) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 89 0x15142001213520140020202)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 87 0x7070000606060000767006) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 90 0x383b1011107b002a1051104)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 79 0x6b000000e000e0808b00) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 98 0x288ac4005450c400b81054010)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 81 0x1c000000300036ee2c000) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 96 0xcae026da9adac490506027a4)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 97 0x1adac0003838380372e2c000c) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 98 0x2a002fc949a8090122089022e)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 93 0x1dac01b0338036aaed9f8f92) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 95 0x5e10c4ca9010100130b8208a)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 97 0x1ac01adb386aaddadbf934db2) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 95 0x7afcda813efce4408e44ca80)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 91 0x6aaddac15383b003d92ddac) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 98 0x27d71c88120a82089fd70c994)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 91 0x71ac0001022d033f6c71ddc) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 97 0x156d06fbf0c7f0dfed02efec3)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 97 0x1b1c701b3c37fc33e3138f1bd) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 97 0x18f810513a16656cc351a7225)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 95 0x6b071b064dd60799f8f21160) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 98 0x2dbbb6e323d65a389142cf11e)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 95 0x76c76dda09bb4a2883f62e79) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 98 0x3e97d4f6bb5ebd72d3ed213d1)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 97 0x1ab1b06d8fb4fed6236520357) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 97 0x145cacad9372e1932372f014f)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 4 97 0x1c777776ed663b5d7a14c2f82) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 97 0x1022b0b97a6f49bd36f48bc31)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 4 95 0x6b6b76abe7972e5cd4113d4c) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 95 0x5ce97b078b73c4f9fad4349b)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 4 95 0x6db701c79e6781f9e0cec49e) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 97 0x1d41c17157be34e9d3dce6237)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 91 0x6ab77007fe61f983ef7d766) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 97 0x12c93594317e69d3a8a16d255)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 95 0x706b1ddbaa20e80890f05fc0) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 98 0x374eaa406c58a9caea74dea99)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 95 0x6c1dc1aced83eee32a20d958) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 93 0x1db06b6d83b60ed826d086ec)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 97 0x1dc6aac035b8d6e34127de2ef) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 97 0x1507770015602341430543152)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 87 0x7077700676170067110776) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 98 0x2a137a002b4153021303122a4)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 4 95 0x6b006c6b8b006760870787e0) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 98 0x386bfc9ab8016c2a7c2a7c111)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 97 0x1ac01c1d8ec012d3aac686f3b) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 96 0xcaca0ed9106620cf8a418fcf)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 4 97 0x1c006b6c2c01160321d9f8002) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 95 0x6bc4bc208b80cf80a58520a2)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 4 93 0x1dac001c338033f0456c2f31) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 93 0x1342284067608b018ec00444)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 4 91 0x7771ac0111045003340cec0) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 95 0x6ba8a1015382e2c433a01110)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 87 0x6c6b000141514004683b00) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 4 97 0x1200d8d616220e844aa8c0677)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 91 0x7771db016173800592d83b1) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 98 0x236c22db290404588b7493b9e)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 4 95 0x6c006c762c000058eb34b615) 8 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (encodedSized 2 4 98 0x37985772a652245422bab29b9)
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 4 97 0x1b706c6ae1760b1db77be752f) 8 77 78 (by decide) frob77 (by decide)
def R79 : Digits := (encodedSized 2 4 96 0xdda04de9976e9a1ab4cea4e8)
theorem frob79 : FrobClaim 2 F 79 R79 :=
  squareStep F R78 R79 (encodedSized 2 4 97 0x1dc777002eba533afc9cff803) 8 78 79 (by decide) frob78 (by decide)
def R80 : Digits := (encodedSized 2 4 98 0x26492fd21c86e8003c4935c9d)
theorem frob80 : FrobClaim 2 F 80 R80 :=
  squareStep F R79 R80 (encodedSized 2 4 93 0x1dc6b1dae9d380004c1c51ff) 8 79 80 (by decide) frob79 (by decide)
def R81 : Digits := (encodedSized 2 4 95 0x5fa5fffe5e41a001fe1a0000)
theorem frob81 : FrobClaim 2 F 81 R81 :=
  squareStep F R80 R81 (encodedSized 2 4 97 0x1b1b1ab1fae0051ab50554e4b) 8 80 81 (by decide) frob80 (by decide)
def R82 : Digits := (encodedSized 2 4 65 0x17ffe816e80000000)
theorem frob82 : FrobClaim 2 F 82 R82 :=
  squareStep F R81 R82 (encodedSized 2 4 91 0x6aaaaaad5552ad380000000) 8 81 82 (by decide) frob81 (by decide)
def R83 : Digits := (encodedSized 2 4 97 0x1aaab01b555555554fffe54e3)
theorem frob83 : FrobClaim 2 F 83 R83 :=
  squareStep F R82 R83 (encodedSized 2 2 31 0x6aaac06d) 8 82 83 (by decide) frob82 (by decide)
def R84 : Digits := (encodedSized 2 4 97 0x1444501577777777633327625)
theorem frob84 : FrobClaim 2 F 84 R84 :=
  squareStep F R83 R84 (encodedSized 2 4 95 0x777700711111111166661160) 8 83 84 (by decide) frob83 (by decide)
def R85 : Digits := (encodedSized 2 4 97 0x110110107a7a7a7a6b7b6a6b1)
theorem frob85 : FrobClaim 2 F 85 R85 :=
  squareStep F R84 R85 (encodedSized 2 4 95 0x6b6b006c8c8c8c8ce7e78ce0) 8 84 85 (by decide) frob84 (by decide)
def R86 : Digits := (encodedSized 2 4 97 0x101010117cdb7cdb6ccb6cda1)
theorem frob86 : FrobClaim 2 F 86 R86 :=
  squareStep F R85 R86 (encodedSized 2 4 95 0x6ddb006a428a428a2f5142e0) 8 85 86 (by decide) frob85 (by decide)
def R87 : Digits := (encodedSized 2 4 97 0x100000117da7a6db6da7b6ca1)
theorem frob87 : FrobClaim 2 F 87 R87 :=
  squareStep F R86 R87 (encodedSized 2 4 95 0x6db6db07f3a579e79e13a2e0) 8 86 87 (by decide) frob86 (by decide)
def R88 : Digits := (encodedSized 2 4 97 0x100010117db6cb7cdb6da6ca1)
theorem frob88 : FrobClaim 2 F 88 R88 :=
  squareStep F R87 R88 (encodedSized 2 4 95 0x6db6b6b128a2e7f43cf3a2e0) 8 87 88 (by decide) frob87 (by decide)
def R89 : Digits := (encodedSized 2 4 96 0xb6dbdbd3cf3cf3cf8a2814ed)
theorem frob89 : FrobClaim 2 F 89 R89 :=
  squareStep F R88 R89 (encodedSized 2 4 95 0x6db6b6b14514514514514514) 8 88 89 (by decide) frob88 (by decide)
def R90 : Digits := (encodedSized 2 4 95 0x5fa5a5a1fe1fe1fe40445bba)
theorem frob90 : FrobClaim 2 F 90 R90 :=
  squareStep F R89 R90 (encodedSized 2 4 93 0x1ab1b1b0550550551fe1e4b5) 8 89 90 (by decide) frob89 (by decide)
def R91 : Digits := (encodedSized 2 4 98 0x2fe8383a16fee816d1002ec5d)
theorem frob91 : FrobClaim 2 F 91 R91 :=
  squareStep F R90 R91 (encodedSized 2 4 91 0x6aaaaaad3f92ad3ff807953) 8 90 91 (by decide) frob90 (by decide)
def R92 : Digits := (encodedSized 2 4 98 0x3eaa8578bbefd55550103e875)
theorem frob92 : FrobClaim 2 F 92 R92 :=
  squareStep F R91 R92 (encodedSized 2 4 97 0x1aaab6b1fff92c06c9554948c) 8 91 92 (by decide) frob91 (by decide)
def R93 : Digits := (encodedSized 2 4 98 0x3bbba89ad677777720003b832)
theorem frob93 : FrobClaim 2 F 93 R93 :=
  squareStep F R92 R93 (encodedSized 2 4 97 0x1c776b1df7ccccccd8889a02d) 8 92 93 (by decide) frob92 (by decide)
def R94 : Digits := (encodedSized 2 4 96 0xd170a1d91c1d1d1646edb6d8)
theorem frob94 : FrobClaim 2 F 94 R94 :=
  squareStep F R93 R94 (encodedSized 2 4 97 0x1c1c001d874747477f62eacc4) 8 93 94 (by decide) frob93 (by decide)
def R95 : Digits := (encodedSized 2 4 95 0x777000018cf1600107717160)
theorem frob95 : FrobClaim 2 F 95 R95 :=
  squareStep F R94 R95 (encodedSized 2 4 93 0x1ddb1ac742e7600060776760) 8 94 95 (by decide) frob94 (by decide)
def R96 : Digits := (encodedSized 2 4 96 0xe0ed800161716001819d8000)
theorem frob96 : FrobClaim 2 F 96 R96 :=
  squareStep F R95 R96 (encodedSized 2 4 91 0x7070000676067007c7adc00) 8 95 96 (by decide) frob95 (by decide)
def R97 : Digits := (encodedSized 2 4 65 0x1c001c1d9c0000000)
theorem frob97 : FrobClaim 2 F 97 R97 :=
  squareStep F R96 R97 (encodedSized 2 4 93 0x1c0000004000404580000000) 8 96 97 (by decide) frob96 (by decide)
def R98 : Digits := (Digits.leaf [0, 1])
theorem frob98 : FrobClaim 2 F 98 R98 :=
  squareStep F R97 R98 (encodedSized 2 2 31 0x70007076) 8 97 98 (by decide) frob97 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 97 0x17ffe816ffffffffe80017e91) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0xfff8009ffffffff80000f800) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 4 95 0x7fff807924924924edb6a4eb) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0xfff8009249249248db684890) frob2 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 2 F 7 := by
  refine ⟨coprimeStep 2 7 F R7 (encodedSized 2 4 96 0xdb6d6d6100000001db6c6c75) (encodedSized 2 4 98 0x3b4c8fe70555b2bd7e193e15b) (encoded 2 4 0x6a950c0c61c8ef66dac5fffa) (encoded 4 3 0x10004000000185169a984000) (encoded 8 5 0x124a2994d16935248e32e369b69a9137226cc49811c6db51c9647f3b1a8ee7b49757b49256e37016a370a46235b4db31350931a44801a04808a4c8249248000000000000000000) frob7 (by decide) (by decide)⟩
theorem coprime14 : FrobCoprime 2 F 14 := by
  refine ⟨coprimeStep 2 14 F R14 (encodedSized 2 4 95 0x70000000b000b0b9b0000002) (encodedSized 2 4 98 0x22970c20af5cbb5e9fe5e952d) (encoded 2 4 0x22972e97975cc625bae5cae5) (encoded 8 5 0x24825124a71924a49128949240129024000044000000000820024960829900028a20a4990002800000000010400012010004894914db49269c8d249b68a48a448041) (encoded 4 5 0x400000005a5180111000000150000000400405194041004000000000000000000000000) frob14 (by decide) (by decide)⟩
theorem coprime49 : FrobCoprime 2 F 49 := by
  refine ⟨coprimeStep 2 49 F R49 (encodedSized 2 4 93 0x1ddc1c019980181985dd9d9e) (encodedSized 2 4 97 0x108414a9cc1fb5c59834025b5) (encoded 2 4 0x467343fa8657081f98bc3e1) (encoded 2 5 0x1c0010000000000000000000000000020303030001) (encoded 8 5 0x4900000000029100000928a6d24cb95a6c975051b68391bb4904191195c91c6934526ca95b71ed5c69496c71a681293880202200002280002000002200001200) frob49 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 98 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 98 (by decide) (by decide) (by decide) R98 frob98 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 49 at hle
  change d ∣ 98 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he7 : d = 7
  · subst d; exact coprime7
  by_cases he14 : d = 14
  · subst d; exact coprime14
  by_cases he49 : d = 49
  · subst d; exact coprime49
  interval_cases d <;> norm_num at *
end Factor229

namespace Factor230
def F : Digits := (encodedSized 2 4 100 0xb000b0b800000000b000b0b8b)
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
def R7 : Digits := (encodedSized 2 4 94 0x2e5c9701000000012e5d9616)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 30 0x2e5c9702) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 96 0xcb950200585dd8014a088202)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 4 88 0xb0bb000808880017a4ac02) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 90 0x3a39101b9a7380281051104)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 92 0x979e7001819980040606700) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 98 0x2eece4405054e0009e5454410)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 80 0x9c000001000124419c00) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 96 0xe46c2e5c184c40b8547c2f2c)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 96 0xb0b000017171701319c00004) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 96 0xc4ca1c00f4f818006c6b6c00)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 92 0x9c97970101173b018a97cb0) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 95 0x58000000b800b8b138000000)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 4 92 0x970000013b013a2e0b00000) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 99 0x6200626516000000600060674)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 90 0x2c002c2e2c000000c000c0c) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 98 0x31003132b100000020002022e)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 98 0x25c025e76000000027002725a) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 68 0xe8000000400040454)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 96 0x9700979d8000000000000000) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 99 0x7400747c44000004300434663)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 36 0x9c009c969) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 80 0xe4a80000440044410000)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 98 0x270027258000009cb09c2624b) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 96 0xe4a8e4404400000144004440)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 60 0x9c9700019d819c0) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 96 0xe4a80001e4a8e440a0a80000)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 92 0x9c970001011600009c97000) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 98 0x2fd71c881a0a8a0035dd8c995)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 92 0x9c9700019d819c03caacbbb) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 99 0x6244fe0d90e3d4f9bc2d311bc)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 96 0xb09ec0b15d289d14a2338793) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 98 0x29498c26b056697b1883df1ee)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 98 0x25c00b95109598912088c20da) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 99 0x630cdc50c25e8bec9834ac9f4)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 96 0xb2c9cb240561444187dcca60) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 99 0x75f9732eb532ea4592e43b901)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 98 0x25c2c0b98e774f5c8cc8b3367) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 99 0x5386f78ed17d834cad48ed1fe)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 98 0x27025c0b40288b7144669d80d) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 95 0x4f76176094ceb8b1b2608ae0)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 98 0x2cb095c99d7163fa03f021d4c) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 99 0x6452426513316534634300674)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 90 0x2ec2ec2e0c22e000ec2e00c) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 98 0x21317132b3e2c2e03293e022e)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 98 0x25e5c2e760458045e7476725a) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 99 0x40c50000daa13290226540454)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 96 0xb95c979df600767076b00000) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 98 0x28ec80cf7e03290646e8c0d2d)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 98 0x2e5c000076007670e379ec963) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 96 0xca4496883210eca08e050a0a)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 96 0xb2ecbb2f07701adb9c2ca431) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 95 0x5c08e440eca0a8012c2a0404)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 92 0x979c0001adb3f0007b7d9c0) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 95 0x652281013522a404b1a81110)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 4 90 0x2c2e7000c0cfc001edf6700) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 99 0x698a810113a282a0738011100)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 4 90 0x25e70000fcf0fc03e617000) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 92 0xe8e517e80ce41a00f2fee80)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 98 0x25709c97fd716003ec0a96180) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 98 0x3bbfda8d441a000a20503427f)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 84 0x9c000003c9569d3ffda8d) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 99 0x56661e90b56feaae902afad4f)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 4 96 0x9c25c9e600611111e9f855e6) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 97 0x1f6fc0161a1a0a1a85f5da877)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 4 98 0x2c9cb02e9d9d9d9dafdfe46ce) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 98 0x29bee02c3c9c3c951422d50ee)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 94 0x27bb002e33ae33b064152c51) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 97 0x1d400918d310e265cb10fdb1b)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 96 0xb2c02c96ccb8e0edeb010a1d) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 99 0x6288c2ed39073e4daf26887a6)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 94 0x2702c2ecdc9919d414608499) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 98 0x372e7707b158e5c397a4e03de)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 98 0x25c09c2cfcb1d942871d8b7d6) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 96 0xdb361e4aff10a1a9a8900090)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 96 0x955c9c0a8d25f7a82047711c) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 95 0x7ca00001fb8cb6da07cca100)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 92 0x957b0b9da88a28a0fe8a000) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 98 0x310c7d8817cda10026c1cb535)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 90 0x27b9e79cd6d9c002166b6db) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 98 0x3db6e6e5a8001ec4236d8b535)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 96 0x97009eed800036eed1458abc) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 98 0x279e5e5cf3cf3cf3e8a2ad93c)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 96 0x9e797973cf3cf3cf8514e813) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 99 0x5d8585819819819844041d980)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 96 0xbb0b0b033033033088083b30) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 89 0x16161617011617010001160)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 98 0x2c2c2c2e022c2e0200022e020) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 97 0x1140000011502000201011402)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 78 0x2c00002e2c2e2c002c2e) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 98 0x2280000032910000400022a04)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 94 0x2e702e5c7670000058007600) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 96 0x8a0b0b8da44101092a03a39b)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 96 0xb9c0b971d9c000014e5dd801) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 98 0x3a0bbb354ca5410932a3bb23b)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 92 0xb9c0b9c1d9c001e644b0b9a) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 96 0xb8a07cda5400808a38a11010)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 96 0x9c00979d9c001e668b0091fb) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 96 0xc4ca8000808a0001288a28a0)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 92 0xb0b97001e6600001a7b8660) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 96 0xb8100001fc50b8a054504400)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 92 0x970000018001819d1700000) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 99 0x75be2e281808a8006db69e391)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 92 0xb0b9c00171617003b83e5e7) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 98 0x3984eab7d46bbfd5533a3fca5)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 98 0x27027270d57da8d57684d723c) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 99 0x7b9bec3db4f4dcb6a8489ee6a)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 96 0x9c9c27945f5f8851cdcc5ad1) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 98 0x3c5b503edf36df32f9ed8b535)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 98 0x279ec0251452145230abd4747) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 99 0x6f143e39b6f3cf3c9cf3a068a)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 4 96 0x9e5ee72d93e8a28ab451d971) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 99 0x40224247faf5af5aa48c19b26)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 4 98 0x2555ec2ea3fc3fc3dba19da0e) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 95 0x52fdfdf7b58633b1d48a0c6b)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 4 98 0x2e5c9c9e98e67e98c152b4c8d) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 99 0x6bd9366d175c78954010652f4)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 90 0x2cb2579e96e1f9e343b0c07) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 98 0x3fae0c22bc952e2860003f92e)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 98 0x257b2702a1495a2826847e35a) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 98 0x287a5400f704919a53d29ec54)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 96 0x9ec02eedb556ed6063641800) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 97 0x1d8f12dd922dd3a74ba352c4f)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 96 0xb2e70003b583b60e5232556d) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 99 0x7f8a7ee52d58a658d9c4e3df3)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 94 0x270bb9e58b160ef85b8fae12) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 98 0x3b1617768c58a0102a74d2fdb)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 4 98 0x27b09e55817387095e521edfa) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 93 0x17384bcf033c0cf024f884ce)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 96 0x9c2eec019e0678195239fa01) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 97 0x1147334011202301034503516)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 4 86 0x2c2eec022e0ec022ccc2ee) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 98 0x2292f38023c15282928393a2c)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 4 94 0x2e702c2e06702a5872720228) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 98 0x3a657ab89a116220d220d219b)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 4 96 0xb9c0979dd9c0ce01aeedafc1) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 99 0x72eca819b006b28466a6a282a)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 96 0x9c02c2e45c0d9170b2471afd) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 4 99 0x74caf54fc7aec8b2fedae4223)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 98 0x272570b917d8d6db4a09c9745) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 96 0x9e78f4a840a8e04588a02022)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 4 98 0x2700b0b917036db2e79a41c85) 8 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (encodedSized 2 4 96 0xb0b8a0019c58d48a48084844)
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 4 92 0xbb0b0b016c1d71611d0a1c0) 8 77 78 (by decide) frob77 (by decide)
def R79 : Digits := (encodedSized 2 4 98 0x3b1606045d010908831616150)
theorem frob79 : FrobClaim 2 F 79 R79 :=
  squareStep F R78 R79 (encodedSized 2 4 92 0xb0000001c001c1da5c2c2c0) 8 78 79 (by decide) frob78 (by decide)
def R80 : Digits := (encodedSized 2 4 99 0x54a9f36db422d4db3000527b1)
theorem frob80 : FrobClaim 2 F 80 R80 :=
  squareStep F R79 R80 (encodedSized 2 4 96 0x9c2eec01b076c1dbc1835c07) 8 79 80 (by decide) frob79 (by decide)
def R81 : Digits := (encodedSized 2 4 99 0x68a46e325ace416ee905d06dd)
theorem frob81 : FrobClaim 2 F 81 R81 :=
  squareStep F R80 R81 (encodedSized 2 4 98 0x2c97b0bb561d9c28f94c8fed4) 8 80 81 (by decide) frob80 (by decide)
def R82 : Digits := (encodedSized 2 4 96 0xe517fffe97e900019ae97e90)
theorem frob82 : FrobClaim 2 F 82 R82 :=
  squareStep F R81 R82 (encodedSized 2 4 98 0x257272558d58d5557213da557) 8 81 82 (by decide) frob81 (by decide)
def R83 : Digits := (encodedSized 2 4 96 0xdf2e8001a1be5ffe816e8000)
theorem frob83 : FrobClaim 2 F 83 R83 :=
  squareStep F R82 R83 (encodedSized 2 4 92 0x9c9555569ffc36a9d9e5700) 8 82 83 (by decide) frob82 (by decide)
def R84 : Digits := (encodedSized 2 4 99 0x6fff90681bffe41a74006f979)
theorem frob84 : FrobClaim 2 F 84 R84 :=
  squareStep F R83 R84 (encodedSized 2 4 92 0x95555556aaa9569ffffffff) 8 83 84 (by decide) frob83 (by decide)
def R85 : Digits := (encodedSized 2 4 99 0x4aaae04fffffffffb5551fb06)
theorem frob85 : FrobClaim 2 F 85 R85 :=
  squareStep F R84 R85 (encodedSized 2 4 98 0x25557027ffffffffd8ffd8da5) 8 84 85 (by decide) frob84 (by decide)
def R86 : Digits := (encodedSized 2 4 99 0x6444206333333333577713502)
theorem frob86 : FrobClaim 2 F 86 R86 :=
  squareStep F R85 R86 (encodedSized 2 4 98 0x2eeec02ccccccccce2220ce02) 8 85 86 (by decide) frob85 (by decide)
def R87 : Digits := (encodedSized 2 4 98 0x21012023f3f3f3f3d2f2d3d12)
theorem frob87 : FrobClaim 2 F 87 R87 :=
  squareStep F R86 R87 (encodedSized 2 4 98 0x25e5c0274747474762a287602) 8 86 87 (by decide) frob86 (by decide)
def R88 : Digits := (encodedSized 2 4 99 0x40104045dae5dae59af59ab04)
theorem frob88 : FrobClaim 2 F 88 R88 :=
  squareStep F R87 R88 (encodedSized 2 4 96 0xb95c00b1f6b1f6b14fedf600) 8 87 88 (by decide) frob87 (by decide)
def R89 : Digits := (encodedSized 2 4 99 0x600070673e4ddb975e4dbbf06)
theorem frob89 : FrobClaim 2 F 89 R89 :=
  squareStep F R88 R89 (encodedSized 2 4 98 0x2e5c95e7e3788867cd241d802) 8 88 89 (by decide) frob88 (by decide)
def R90 : Digits := (encodedSized 2 4 98 0x20002022f5cb873f1e5c99502)
theorem frob90 : FrobClaim 2 F 90 R90 :=
  squareStep F R89 R90 (encodedSized 2 4 98 0x25cbb2c2a26f4b5a0fc31ae02) 8 89 90 (by decide) frob89 (by decide)
def R91 : Digits := (encodedSized 2 4 96 0xe5cb720cfc33f0cf26f47ef2)
theorem frob91 : FrobClaim 2 F 91 R91 :=
  squareStep F R90 R91 (encodedSized 2 4 96 0xb9725c08a822a08a1504c3a2) 8 90 91 (by decide) frob90 (by decide)
def R92 : Digits := (encodedSized 2 4 93 0x1a5be401e1ffe01e05a5e5e4)
theorem frob92 : FrobClaim 2 F 92 R92 :=
  squareStep F R91 R92 (encodedSized 2 4 92 0x9c95c00a0aaa00a03635ca0) 8 91 92 (by decide) frob91 (by decide)
def R93 : Digits := (encodedSized 2 4 99 0x4abea065547ec12af55535306)
theorem frob93 : FrobClaim 2 F 93 R93 :=
  squareStep F R92 R93 (encodedSized 2 4 86 0x25700002a802aaaa8d7002) 8 92 93 (by decide) frob92 (by decide)
def R94 : Digits := (encodedSized 2 4 98 0x2edcd387667613bbb5cda65ac)
theorem frob94 : FrobClaim 2 F 94 R94 :=
  squareStep F R93 R94 (encodedSized 2 4 98 0x2eeec2e7777772aa819ec73a8) 8 93 94 (by decide) frob93 (by decide)
def R95 : Digits := (encodedSized 2 4 95 0x76702e5d5917979c6067385c)
theorem frob95 : FrobClaim 2 F 95 R95 :=
  squareStep F R94 R95 (encodedSized 2 4 96 0xb0b0972f2f2e3938b0ec5ce4) 8 94 95 (by decide) frob94 (by decide)
def R96 : Digits := (encodedSized 2 4 96 0x979c0001385d8001f79d6170)
theorem frob96 : FrobClaim 2 F 96 R96 :=
  squareStep F R95 R96 (encodedSized 2 4 90 0x270b972e173800029e792e0) 8 95 96 (by decide) frob95 (by decide)
def R97 : Digits := (encodedSized 2 4 95 0x585d8001d9c1d801819d8000)
theorem frob97 : FrobClaim 2 F 97 R97 :=
  squareStep F R96 R97 (encodedSized 2 4 92 0xbbb0000338033b03330bb00) 8 96 97 (by decide) frob96 (by decide)
def R98 : Digits := (encodedSized 2 4 65 0x16001617160000000)
theorem frob98 : FrobClaim 2 F 98 R98 :=
  squareStep F R97 R98 (encodedSized 2 4 90 0x2c0000020002022e0000000) 8 97 98 (by decide) frob97 (by decide)
def R99 : Digits := (Digits.leaf [0, 1])
theorem frob99 : FrobClaim 2 F 99 R99 :=
  squareStep F R98 R99 (encodedSized 2 2 30 0x2c002c2e) 8 98 99 (by decide) frob98 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 98 0x37ffc8340000000037ffc8343) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x4fff0040000000004fff00404) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 4 98 0x3458850de3c78f1e082074ee1) (encoded 2 0 0x79) (encoded 2 4 0xf800eb78000000007800f17af9) (encoded 2 4 0x48800003c78f1e00004040000) frob3 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 4 90 0x3a39101b9a7380281051106) (encodedSized 2 4 99 0x5f9cd82e2d3b022c01ee8b1b7) (encoded 2 4 0x1c093b6c8090c3f725d9c29) (encoded 4 3 0x8106642b96155024d001800001) (encoded 8 5 0x2524524d24414412012d26d391a6dbb736e589c4e49644936dc6ec74a50c51d4d25194748db4a9292294a9325c8622ec448040040000000000000001000000000008000040) frob9 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 2 F 11 := by
  refine ⟨coprimeStep 2 11 F R11 (encodedSized 2 4 96 0xe46c2e5c184c40b8547c2f2e) (encodedSized 2 4 97 0x1576a5ec7536bf28644445a9a) (encoded 2 4 0x1e61b43311f3d5e6fdfcbab3) (encoded 4 5 0x100000000000000000000000000000000000000000000000000000000000000000100004c0569212621052100014005) (encoded 16 5 0x11112221111003133221221133415423123244424464564323545644323262434222954544214735542446365564554532637544346455542345463321322232002031111000100000000000000000010000000100100000001000000) frob11 (by decide) (by decide)⟩
theorem coprime33 : FrobCoprime 2 F 33 := by
  refine ⟨coprimeStep 2 33 F R33 (encodedSized 2 4 95 0x5c08e440eca0a8012c2a0406) (encodedSized 2 4 99 0x47c239e04fd5e3ccebdc737a1) (encoded 2 4 0x2134e800a1b020eab1713725) (encoded 4 5 0x1010000001000000000000000000000000000000000000000000000000000000001012200144055d4709450441) (encoded 8 5 0x104924000820a4d244220000a4eb6924e3ae5b338e34e34ddbfcd2c93485ddb3d6e92a8ce79ab4b92ab2ead9d248e16dd6c86534c8009400201080000080000000000000000000) frob33 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 99 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 99 (by decide) (by decide) (by decide) R99 frob99 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 49 at hle
  change d ∣ 99 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he9 : d = 9
  · subst d; exact coprime9
  by_cases he11 : d = 11
  · subst d; exact coprime11
  by_cases he33 : d = 33
  · subst d; exact coprime33
  interval_cases d <;> norm_num at *
end Factor230

namespace Factor231
def F : Digits := (encodedSized 2 3 34 0x320837069)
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
def R6 : Digits := (encodedSized 2 2 32 0x9a69443c)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 32 0xf5bb8a5c) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 31 0x43392999)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 30 0x3da5eda1) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 33 0x1ee72989f)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 28 0xf5898ee) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 33 0x154facf9d)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 32 0xc469d188) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 33 0x14063a90a)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 32 0xfa1ae3e3) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 33 0x11f05ceab)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 32 0xfae03e77) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 31 0x62f77263)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 32 0xf57f27d6) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 33 0x1316bdfbd)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 28 0xc8eb178) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 33 0x11994673e)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 32 0xf69826f7) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 31 0x42941f37)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 32 0xf573971b) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 33 0x129819412)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 28 0xf5853df) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 31 0x58d4e996)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 32 0xf650c242) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 33 0x1982226c6)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 28 0xf935f02) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 33 0x1b2126e92)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 32 0xc81dbe76) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 2 29 0x1f5c43f4)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 32 0xcbf5eb70) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 33 0x10317d2a1)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 24 0xc4a219) 6 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 2 31 0x678be071)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 32 0xf5b8a9f0) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 31 0x76a545d8)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 28 0xc811331) 6 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 33 0x14579cdbf)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 28 0xc745ee7) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 33 0x17aa6b832)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 32 0xfaef90bf) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 33 0x1baea4f36)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 32 0xf9fde1e2) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 33 0x11f5a5d05)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 32 0xcbc8b4b9) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 2 29 0x1e3c8170)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 32 0xf57f2849) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 2 30 0x2d97e977)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 2 24 0xc45b2f) 6 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 33 0x170ebf092)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 2 26 0x3e4135f) 6 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 2 32 0xf876829b)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 2 32 0xf9c35687) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 2 31 0x437af55a)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 2 30 0x312b6d07) 6 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (Digits.leaf [0, 1])
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 28 0xf5897b6) 6 32 33 (by decide) frob32 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 32 0x8fc097ec) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x1f000f90) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 33 0x1787e3c83) (encoded 2 0 0xdf) (encoded 4 3 0x41550001415a5514a541) (encoded 2 2 0x10000000) frob3 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 2 F 11 := by
  refine ⟨coprimeStep 2 11 F R11 (encodedSized 2 3 33 0x11f05cea9) (encodedSized 2 3 33 0x11ff2a936) (encoded 2 2 0xf52dd19f) (encoded 4 3 0x54000000010000000001084410005041) (encoded 4 3 0x156691055e9455aa4610000800000) frob11 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 33 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 33 (by decide) (by decide) (by decide) R33 frob33 (by rfl)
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
end Factor231
