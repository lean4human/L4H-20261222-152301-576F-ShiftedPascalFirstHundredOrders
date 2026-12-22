import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor178
def F : Digits := (encodedSized 2 4 79 0x6fbf33b016953422b011)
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
def R7 : Digits := (encodedSized 2 4 77 0x1489fcd1f15d6761e7cb)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 51 0x72b140459b07b) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 78 0x2913e0fa9463a37716d6)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 4 75 0x7586e4d5162ccae5ca3) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 78 0x2e4a79814b2d9c180b63)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 77 0x1d61b935436dbcffea07) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 76 0xb6eeb7672c89edd3632)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 77 0x1d08fb6765be89bc5647) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 76 0xe540f34fcc124f324ec)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 73 0x1d12dfd6e1fea45d768) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 76 0xf2ab748c7b22ba39b76)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 73 0x1a4adf9a633b75ddb46) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 78 0x2dd402ea18848adcc742)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 4 73 0x1a3ee7eaea3094d6136) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 76 0xf424dd67a366da82463)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 77 0x1d12b069d565a6cc7517) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 78 0x3f0d3b156edd7c2273c8)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 73 0x1a381a8d9d242bbf61d) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 78 0x3f25330db8f7207883f5)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 77 0x1a24b6af3cbaa8807de5) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 72 0xe95290d0f9ba79cec1)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 77 0x1a24abc9a8601bccf6d0) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 77 0x1f40e8eb702dbea284ec)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 65 0x1a5158ad0b613573d) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 76 0xee2c6136cbb657a51fd)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 4 75 0x68895b1fa2ef9dbd27d) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 78 0x38ced340459298f3eced)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 73 0x1a57cd44799034d1e7c) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 76 0xe19762b0feead69c2bc)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 77 0x1a4c38c50f1b9d2a353d) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 78 0x3fc7a95cee25366ba161)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 73 0x1a4def7d1d897383621) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 77 0x15a07e4faaa24fbf58a8)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 77 0x1a250f0cd94a92ac8f39) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 78 0x2b408653cc85366b9170)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 75 0x75f583921e7692db630) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 77 0x187dc569b5def7132f7f)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 77 0x1d7d60e4ef7c707a828f) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 78 0x3a69ed576784dcc9b738)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 75 0x6e1b98dacd822b8c9bd) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 77 0x1fe8fa2166ce0f242166)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 77 0x1a514295635d9dfa8046) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 77 0x101d88d4da869f99a729)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 75 0x6894212691ee49e9ded) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 75 0x72b1296f5be1e0a2bd1)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 75 0x72b1291d9ef0e484690) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 78 0x367eb7ec568cac23684d)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 71 0x692b7945c66667618c) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 73 0x1701160100161716170)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 77 0x1be9319666e76000e231) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 65 0x11402000000020002)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 67 0x74222072545000722) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 66 0x32b10000101110004)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 51 0x72c4da1010000) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 68 0xe8444000404400010)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 53 0x1b9a3900400000) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 72 0xe4e800004440440100)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 57 0x1a512a680040000) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 78 0x3b7e2320692a68446022)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 65 0x1a4ab051000000002) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 78 0x3a287fae09999c95aea2)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 77 0x1a566ec2fcd4d48866c6) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 73 0x1bfb8cec05a10d0ce80)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 4 77 0x1a513022c5ff19d826c4) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 78 0x28481dd025d83d82e00c)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 4 67 0x6fbf462d69c0f2ccc) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 73 0x15b6f608a7ee4e59a7a)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 77 0x1d66e66bf37c8a08528a) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 78 0x347287600bd15ee3ea22)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 67 0x75f5f7de3fcd2af06) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 77 0x121e0e8f3a0a1461df7b)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 77 0x1bf59c7e18467d72738f) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 78 0x2a15fd707b592004202d)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 75 0x737bedb8566b2d60be8) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 78 0x256a07911a72ec1f91eb)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 77 0x1d7a3e1f4dd719d7341a) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 78 0x256b4f2e527313e1900f)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 77 0x1cd9a58e5e6e5b5a8aea) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 78 0x39b34b1ff6f748144aa2)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 77 0x1cd9a58906000aa67287) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 77 0x1a4b7b599c637aa28444)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 77 0x1a4b7b599c637aa28440) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 77 0x1193c8c0660fc9bfa116)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 75 0x6fd0e35345d0e4c6766) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 77 0x1b3c8f1261e898ef1075)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 75 0x72df2e47600d7a1c671) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 78 0x3a458521a23bbe26309d)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 75 0x6fa4c7fa1d18d82714c) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 78 0x366973e3a4d7b8df8856)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 77 0x1a515f8128da14c03e77) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 77 0x1b73603c9fc90de40d40)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 77 0x1be936d5fce198a50d14) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 78 0x37b78ba0be353423309b)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 75 0x6fa3f6cb7eaaf03522b) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 72 0xd1f4788bae2c458067)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 77 0x1befa33bd7c7760bb102) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 77 0x1b3f3760a92ebccf3472)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 65 0x1bf59ddc2760b2117) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 78 0x3a375d0a0dd99434a702)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 75 0x6fa4c65f61d71945466) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 77 0x1260b482691e15d18ec4)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 77 0x1a5136aa3e4f2cfaa2c0) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 78 0x20f8610c8919cf583059)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 75 0x737d64889b379dc8dd9) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 78 0x31c05890525b79adb59b)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 77 0x1cadf228c89c094b737a) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 73 0x1a0439c3d35a8de2404)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 77 0x1b81d7750e2a8d17d051) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 77 0x11bfbcb84320191b0dec)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 67 0x6fd7d27f5b1f3ae3c) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 77 0x174bb95b10ad76b6266f)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 4 75 0x72deff03b143f7b0ecf) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 78 0x2ca617ac21a9f317f595)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 4 75 0x7425161db9b4a443dc0) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 74 0x2acccef08b561225502)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 4 77 0x1d15f2577e625f28a623) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 78 0x2fa4d4835f3e06dafe40)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 69 0x1d7b808ded08acde04) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 78 0x347ab1770e9ddb9f85bb)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 77 0x1d0e750e7f62e4c0950b) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 78 0x3a5636b855d81ca9db38)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 77 0x1bf59db4c6ae355924ad) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 77 0x17002c2e67008b818b00)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 77 0x1a5158b06ac2562a2a40) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 76 0xd28ea1132aadeec1160)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 75 0x7422200140034156760) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 77 0x1a501c22edd535d822c0)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 4 73 0x1bf423267b0a6849ac0) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 67 0x720022209a0010111)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 75 0x6fd08cf0c681a18f101) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 71 0x7c40282a1000101110)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 3 55 0x692aa800a9a001) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 77 0x15b4f801af4c67618b00)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 3 63 0x688e02a0aaa22a00) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 77 0x1bf42320e9a104a548a8)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 4 75 0x75f5f614e081a156a28) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 76 0x8c01090c7bfa0976833)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 75 0x6fbf5c0f252522b7843) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 3 63 0x59c1d8018001819c)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 73 0x1cb7d7550153029f409) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 65 0x17161700000000000)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 3 47 0x745602260450) 7 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (Digits.leaf [0, 1])
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 3 51 0x7422545074222) 8 77 78 (by decide) frob77 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 77 0x12b5774806c6760f37f8) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x40cc000908c81c4fe0) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 4 78 0x3ba76085bf130e1597f5) (Digits.leaf [1, 1, 0, 1]) (encoded 2 4 0x4db937a0048920048001) (encoded 2 3 0xb400000080f40) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 4 78 0x35c7d27b6d45529993bf) (encoded 2 0 0x8f) (encoded 4 4 0x556a55a9151554000055445511500105050004001) (encoded 2 3 0x4000000000700) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 4 65 0x10000000000000002) (encodedSized 2 4 75 0x7d754b5bddd19c51386) (encoded 2 3 0x17e8e4f003ff7add) (encoded 16 5 0x1122323333444445444455656644443345446676787889a8899998baabb8a998887977586657777575656645455345444544443433332323223222222111100011010001) (Digits.leaf []) frob6 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 2 F 13 := by
  refine ⟨coprimeStep 2 13 F R13 (encodedSized 2 4 78 0x2dd402ea18848adcc740) (encodedSized 2 4 76 0xb5e2a263c08894a9428) (encoded 2 4 0x75b60158d0e565b5311) (encoded 8 5 0x20104804965149129209004105025141c8dbad444a508a985186d04a10cb02100c05a00a402244450602080040010040008009001001001001) (encoded 4 4 0x400010000000010000000000000040200008010044001144401000400000) frob13 (by decide) (by decide)⟩
theorem coprime26 : FrobCoprime 2 F 26 := by
  refine ⟨coprimeStep 2 26 F R26 (encodedSized 2 4 78 0x3a69ed576784dcc9b73a) (encodedSized 2 4 75 0x4682bfb04d6d4cba088) (encoded 2 4 0x2be6c907dc390b158c1) (encoded 4 5 0x1156beaed149055041120440080100100040000000000000000000000000000000000000001) (encoded 8 5 0x10000000004000080002110492142d00405428d344051b2ad7323232da4586916986d14c16d0290281249000001000000) frob26 (by decide) (by decide)⟩
theorem coprime39 : FrobCoprime 2 F 39 := by
  refine ⟨coprimeStep 2 39 F R39 (encodedSized 2 4 78 0x28481dd025d83d82e00e) (encodedSized 2 4 76 0xad061154bf7befe2171) (encoded 2 4 0x701baae87570d10295f) (encoded 8 5 0x2082410514924d32d44dd29a8dc7134516694d1200018418000001008001085040000000000000000000000000000000000009209000001001) (encoded 8 4 0xa00108300840000020840841a68c31328a89b30b692201691449200289200000008200000) frob39 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 78 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 78 (by decide) (by decide) (by decide) R78 frob78 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 39 at hle
  change d ∣ 78 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he13 : d = 13
  · subst d; exact coprime13
  by_cases he26 : d = 26
  · subst d; exact coprime26
  by_cases he39 : d = 39
  · subst d; exact coprime39
  interval_cases d <;> norm_num at *
end Factor178

namespace Factor179
def F : Digits := (encodedSized 8 1 16 0x233341ce008c)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 7 F 0 R0 := rootStep 7 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 7 F R0 1 R0 := powOneStep 7 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 7 F R0 2 r1_2 := by
  exact mulStep 7 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 7 F R0 3 r1_3 := by
  exact mulStep 7 F r1_2 R0 r1_3 (Digits.leaf []) R0 4 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 7 F R0 6 r1_6 := by
  exact mulStep 7 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 4 3 3 6 (by decide) p1_3 p1_3 (by decide)
theorem p1_7 : PowerClaim 7 F R0 7 R1 := by
  exact mulStep 7 F r1_6 R0 R1 (Digits.leaf []) R0 4 6 1 7 (by decide) p1_6 u1 (by decide)
theorem frob1 : FrobClaim 7 F 1 R1 :=
  powerStepAt 7 F R0 R1 0 1 (by decide) frob0 p1_7
def R2 : Digits := (encodedSized 8 1 14 0x10372a4d2ee)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 4 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 8 1 14 0xcad5a0ec8b)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf [1, 3, 0, 4, 1, 0, 1]) R1 5 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 8 1 15 0x19211041210e)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (encodedSized 8 1 12 0x272da936e) R1 5 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [2, 0, 0, 5, 1, 2, 6]) R1 5 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 1 15 0x694e8222312)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 1 15 0xb19360ca640)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 1 12 0x8092ea3a2) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 1 13 0x67a0173911)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 1 13 0x4a5d396145) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 1 15 0x10a913388395)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 1 10 0x9b6c136) R2 5 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 1 13 0x1486a93880) R2 5 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 1 15 0x98154a55850)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 1 15 0xa973345dba2)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 1 14 0xb019c50d44) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 1 15 0x750b5053c19)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 1 14 0x1156aac39b6) R3 5 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 1 15 0x622153a8035)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 1 14 0xdba34a3316) R3 5 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 1 14 0xa6837ae4c6) R3 5 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 1 15 0x5ba95a5d274)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 1 15 0x5e499730ba6)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 1 14 0x25c02945352) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 1 15 0x9c67631bce1)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 1 14 0x125113aa335) R4 5 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 1 15 0xec0708b15b3)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 1 14 0x25276aa80eb) R4 5 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 1 14 0x353a0c5a216) R4 5 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 1 15 0x9b20d5122ca)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 1 15 0x430d90a9d2a)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 1 14 0xe4ec551390) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 1 14 0x21948c95895)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 1 14 0xb020b31236) R5 5 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 1 15 0xaba14a52b4a)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 1 12 0x441321114) R5 5 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 1 14 0x14a95890535) R5 5 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 1 15 0x183c210cc3a3)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 1 15 0x6d771425c50)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 1 14 0x25842408691) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 1 15 0x14621a7897a4)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 1 14 0x1648160e8d6) R6 5 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 1 15 0x6306841a48a)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 1 14 0x2036b755830) R6 5 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 1 14 0x1459b82b4da) R6 5 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 1 15 0xe40d459cd8e)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 1 15 0x141005695540)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 1 14 0x859a63096c) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 1 15 0x15039ace516e)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 1 14 0x104ded0e142) R7 5 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 1 15 0x12192d398956)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 1 14 0x26309aab15c) R7 5 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 1 14 0x1b162815b1b) R7 5 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 1 15 0x6bdab3581ae)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 1 14 0x36d5a5a0795)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 1 14 0x13053d6aace) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 1 15 0xae8c3a74c80)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 1 13 0x401425c06c) R8 5 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 1 15 0xa19a946aa9a)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 1 14 0x26805585253) R8 5 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 1 14 0x36ba57a96f5) R8 5 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 1 15 0x16bce66b5b63)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 1 15 0x9a55642e0c8)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 1 14 0xb82a4a4a52) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 1 15 0x10c535353a8b)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 1 14 0x16941d5ca49) R9 5 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 1 15 0x4385c32c1b2)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 1 14 0x1116b61ca00) R9 5 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 1 14 0xd1b458d5b4) R9 5 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 1 15 0x13211805d316)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 1 15 0x1b43b5b28100)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 1 14 0x216a19868ac) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 1 15 0x6086c2c640e)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 1 14 0x1401b26960a) R10 5 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 1 15 0x129111914861)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 1 14 0x97aa20bad0) R10 5 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 1 14 0x33c43310369) R10 5 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 1 15 0x106555a498e6)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 1 15 0x14c49d708691)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 1 14 0x16ac2346950) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 1 15 0x14d241401c2e)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 1 14 0x366736e0b20) R11 5 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 1 15 0xac1692f6302)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 1 14 0x23d1391816d) R11 5 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 1 14 0xc4252058a5) R11 5 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 1 15 0x4905d21191e)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 1 15 0x192765d5bca4)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 1 14 0x102ea34e651) R12 5 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 1 15 0x106872690db3)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 1 14 0x19a1120b6a8) R12 5 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 1 15 0xa98a4a98188)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 1 14 0x1034c2a8bb4) R12 5 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 1 14 0xe726c81512) R12 5 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 1 15 0x16ed5a8e3cd6)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 1 15 0x82ab5c9dd23)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 1 14 0xa844218193) R13 5 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 1 15 0x1a62ec33111a)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 1 14 0x12cd64832dc) R13 5 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 1 15 0xb162a200c05)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 1 14 0xea1856b885) R13 5 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 1 14 0x1196a7a96c6) R13 5 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (Digits.leaf [0, 1])
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 1 15 0x6d98c283900)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 1 14 0x21b21403912) R14 5 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 1 14 0x235933813ae)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 1 14 0x2ab636a6c02) R14 5 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 1 15 0x70ccdbb5a93)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 1 12 0x4f14b442b) R14 5 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 1 14 0x28c5d0c46e1) R14 5 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 1 15 0xca923510d50) (encoded 8 0 0xcd6e5) (encoded 16 2 0x32573894754656500233) (Digits.leaf [0, 0, 0, 1, 1]) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 7 F 3 := by
  refine ⟨coprimeStep 7 3 F R3 (encodedSized 8 1 15 0x694e822230a) (encodedSized 8 1 15 0x9389c1b0c1a) (encoded 8 1 0x156c4963126) (encoded 16 2 0x20100424601178402174010323) (encoded 8 2 0x200048004000040008400) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 7 F 5 := by
  refine ⟨coprimeStep 7 5 F R5 (encodedSized 8 1 15 0x5ba95a5d26c) (encodedSized 8 1 15 0x1959810d6b76) (encoded 8 1 0x360599a3c54) (encoded 8 2 0x40002800000000000000) (encoded 16 2 0x200444900231aa18c578547a4661) frob5 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 15 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 15 (by decide) (by decide) (by decide) R15 frob15 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 7 at hle
  change d ∣ 15 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he5 : d = 5
  · subst d; exact coprime5
  interval_cases d <;> norm_num at *
end Factor179

namespace Factor180
def F : Digits := (encodedSized 8 3 56 0x252a09a6b99ea10172960c0d4ec070290b5a68a519)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 7 F 0 R0 := rootStep 7 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 7 F R0 1 R0 := powOneStep 7 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 7 F R0 2 r1_2 := by
  exact mulStep 7 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 7 F R0 3 r1_3 := by
  exact mulStep 7 F r1_2 R0 r1_3 (Digits.leaf []) R0 6 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 7 F R0 6 r1_6 := by
  exact mulStep 7 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 6 3 3 6 (by decide) p1_3 p1_3 (by decide)
theorem p1_7 : PowerClaim 7 F R0 7 R1 := by
  exact mulStep 7 F r1_6 R0 R1 (Digits.leaf []) R0 6 6 1 7 (by decide) p1_6 u1 (by decide)
theorem frob1 : FrobClaim 7 F 1 R1 :=
  powerStepAt 7 F R0 R1 0 1 (by decide) frob0 p1_7
def R2 : Digits := (encodedSized 2 3 50 0x2000000000000)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 2 22 0x200000)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf []) R1 6 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 2 3 43 0x40000000000)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (Digits.leaf []) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf []) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 54 0x18623c615b665e008a1aa5a964daa5b323637544d)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 55 0x164c2a5a260a2f109bca18884ae7026aed32b88015)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 44 0x3b1a3053346376e9a62d38345486d12b2) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 55 0x14b624a85ce37334f1ca5733188b0e52b8088a5524)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 49 0x5c9d5066aeb44c9580695c70848988171568b) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 55 0x1a5a6eb724851a019bb722ced1c76b30b0ed2e4c08)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 54 0x267b47404924c1aa5cc976a7428ebcdb446254222) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 49 0x6a946d4ac1ae8361329ca42028148ed4b6142) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 55 0x19acaac8a70c234b72303d12b9a94cba05ac91ab4a)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 55 0x7678e284a14711cdec9309d3596aeb8eb6c731a30)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 52 0x5558f00eb2ee78086b6c34c91b65b0a018a6b74) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 55 0xb3c053594c5712474d92b299332a8511b2d6eda10)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 53 0x322cc525a8630bb6d15ca4af14987b658572c380) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 55 0x15bd2cd8406532542e126a2d330b687200b550bab1)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 54 0x26d9880098348450d01e63252dd9a21d08436bc66) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 53 0x1214a52576b53ae970077311a80446b5acb21603) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 55 0xe14160c1464b6905a860a36c86b6d24202d4a4953)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 55 0x118da2c0ecf336d2ca75a4282ced5e11c0d04a6369)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 54 0x86909236ae8546d53282a8a40d9454a6f3b0c7a3) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 55 0x11531484c25e995c5b164b2c188591cb3c9838e6e8)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 54 0x1ea43d1ea59901c264cad463362487b402668b682) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 54 0x127930f6742b81d22da9a3312ec882d3ce234392d)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 54 0x10b4815a69a51216d568d01ac16ea50b41880ab1a) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 53 0x5d7674974bd72af18dc64481a89628e886541670) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 55 0x19e50490171015ba8d0920147a36a534bd84cc8489)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 55 0xe4133183d5d951b22644489962a95a4929145ec55)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 54 0x117128f4b90a6a552b4908b04c480a6c3633888ac) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 55 0x1218ee72521bc14d50b34c1c19e98075a22312da2d)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 54 0x11a4a4100c58d24de12cad0c54566cd456286c613) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 55 0x1817b346554a84d8eb2d051d305a19d458614c8359)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 54 0x12805c8032a6b39a0bae32c98e46921b536a04d9b) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 54 0x264f629c3983a44b1446d69c01bac1aa64e368b22) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 55 0x615652d5843c5c961971c5432bd40ab048ccf3420)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 55 0x19130988d224b2a1a07008b528dc6059409e72339b)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 54 0x841e1ab40188524811eb017238667b025d3583ad) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 55 0xb0b15d34c4c91035a8a178b69e5ad2cab30c76290)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 54 0x974d4702d9c0d48e0d14d0bb448c59501005ca93) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 55 0x19dc6451c6e13239084ac4733b42529305ac636a9b)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 54 0x2638c11b8ed52b2a875e00b67690b35e82dda88f4) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 54 0x87a0c9a6ea2c50448ddaaad298a3784a68352183) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 55 0x1b02532da56e22c545015968dab69b263304431822)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 55 0x12ab084f106172b4f334ba259259433b209ab2aade)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 54 0x84593ae365ba9cf552052430bc02aa1ad3b73d89) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 55 0x86369380d68643934b521050926c424a38538e6b6)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 54 0x2331cd5256bd08b1298801826d79868419b634cc9) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 55 0x19e0595668735552cb4c05454a9615b9aa51cf6480)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 54 0x23d73d22881949968bad7700d58d06117439a9271) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 54 0x30a52b309ae93280e0f358a73399a50385e09b295) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 55 0x14ba1971a4aeb9b1566c20c3d51add428724d2d416)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 55 0x6d04a0a6a98aedb6965851c4e829689bc9c08d069)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 54 0x9ae460e8083888c22b274125530b9732346c0913) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 55 0x1906dc8847146e24518f615402cd1c0a09963620e2)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 54 0x3290c76e3483b455b30d808719a68bacac91412d8) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 55 0x11dad9d9d18b8f3141080d103a48c9b50c6b68dc4c)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 54 0xa09407235970200d08639d296620852d7022cac8) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 54 0x1c74226e70962c94a689d55933d48c68245b28ada) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 55 0x18d86949a2262921860f32a551d65e45310bad2083)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 55 0xb441844b71888520072c69eb724ae8a634360b74c)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 54 0x2676322349a319cb5812cdca58a4694dc6224c1a4) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 55 0x186188bb68cdd539064ad04540b5a8749cf4629ad9)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 54 0x1989e2f5d868a14247042aa46dada373165dad7aa) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 55 0x8200d2d60281b67a4b23361696160ad96e6d22016)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 54 0xe3b476a6418e18494dc960c1d8f0d136ad4491aa) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 54 0x1e911d708b2a2a17584894e8d26e692cc5d40d715) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 55 0x1745b532d3867ab6711327ad34916e561616308d9e)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 55 0x41c8a630060c2888c433c40321a4a25e98d834222)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 54 0xcc3196ac99ba6d36759728249a902551a86c4cd8) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 55 0x18e39ec220aa1a9b612704dd5a444c40c305af4a62)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 54 0x3281daf02e86e8082d2d80ad65a50ac105863079c) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 55 0x11d972cedc322c2d1db6530b552ca90b6259204c1e)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 54 0xc8d3ba160979d9b2c7615c06d29e496cd414b5ad) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 54 0x1d0b640e456625c4a3a2ce5051c237aa6ebad8bad) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 55 0xb2911a1091e1992922c284ec24d0b4a07a83234e4)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 55 0x746c15368516d47a0cacb733aaaa2b4b44ac01564)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 54 0x20b8ed1c4e412eae4d44489d0900392a39d8ac834) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 55 0xe90dcb9e5947194e0c238d462dc548698e068ac22)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 54 0x2ba9e0e0b994a237633532376134c014bb25a5ac9) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 55 0x6911e86c9a84094b19964063265326d6a2530b980)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 54 0x10c24435a404f5314304cb21888b39a28d8c092e4) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 54 0x2d7487743647199726ab05a884ce690807629e90b) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 55 0x98aa1099b10054334ad44c1b45ad6233318d6d4f3)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 55 0x4b6cc09ba5c5836700e258865d431d148c80450d4)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 54 0x265022a6c696cc46134e198d866f154c72cb63a0d) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 55 0xf113126d15b994aec72e10a125c6bb3540256aa43)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 54 0x168ea11c928d59a30c83b64211718aae2408a28f6) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 54 0x106d526415b298a044058243a1a5c5a660830d2c0)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 54 0x1699b2058028558ce674a3058083164d76157478a) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 53 0x424593520560644c220b0d86a6a5c9082326915c) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 55 0x4901e400aa8a0dd05ae20162404606939a1263b12)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 55 0x11c40ba697a2ba5c696ed08b6158f302eade56da09)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 54 0x210f4c4b6de6b3b0b709ae9820cd9432c734ea4e1) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 52 0x419c542d1c02913455cb2664c6872365292920e)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 54 0xbab2daad8ac65cae95e291494c4d4b47aaa6ab5c) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 55 0x156449d280ca202a66559645ba5c66105990c0cb31)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 48 0x8cb5b4c68942cb02706ac6d998d29eca8830) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 54 0x1a7a6785319c4cc2681974c99b49c2cb6081b2829) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 55 0xd47b2953b347b07552016eb7423867106a945ac41)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 55 0x98cc2a5b170a9b15e05c22aa254686d86a36d1c32)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 54 0x915ac062a38b3515635609a9a69dd22c46513ada) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 55 0x16322995d66d86dab1c0d31eba28c9370d986c5330)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 54 0x13a5ec8d7416686ae482d9c3a41686c330e416dac) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 55 0x54a6584a39cb16164db0b161417b0a98671d42318)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 54 0x214661957964e0689da02f230b361c2d885d6cda0) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 54 0xa6804ceb20d65a231b441370c6ce081813062b16) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 55 0x1b4ac32aaa45976a0282b79b044c4bac981a4cd563)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 55 0x5ba00b53a65b462a98a5368929cd51ae38a349814)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 54 0x130dca2384da22af015ca95186c6db9848eb63004) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 55 0x10242daaa04ba76b4d54621ccc27b622ab6e6f509d)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 54 0x19a8d1529490355b5b4580897246ad2c905635616) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 55 0x8a546d1a6cab691222a2b19af6d545880092b0403)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 54 0x1509a4ca2e4d9c0ed2a0ca62b131e80c359ce4a31) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 54 0x316cbc48c30c6560c3b059e363b6d4ca96a22e8d8) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 55 0x1630c091980d3a3381782c4ec40206859ad30c5049)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 55 0x1a8b8401826baa370ba92141434d493495900c8351)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 54 0x98a682ccdc21a315488c50116c8168526e65da69) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 54 0x2d56ac30ae09430c3702ce5b1432b880a31ce6661)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 54 0xa2e0206916c22b54c6907406249385aa2d5acd42) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 55 0x183a86db20cb666c6e94cad3a51c656719257420ec)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 52 0x92866e8de852db5a145b52006820a28cc540d6c) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 54 0x8a40a6441b501353351b269a0a4cda121aa947a4) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 54 0x2570ed66ac110e77647698ec254432d84c0315ba5)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 55 0xd396344ba7388d1b269ec2ad24da650699ac84526)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 54 0x2154c548c7180c928cc37a861dca006a16cd63872) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 55 0x17591b480231d404a000c1aa1b334eaed69d10a6d4)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 54 0x859550a42051d53341314589c55891c76b65a912) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 55 0x15311d41c02b50eda0603cae5aba822555163b256a)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 54 0x2020491e869a6dce8cca865809d9a4f5290210d20) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 54 0x258dad6ea2551962d5421b2c46371068a0c514aec) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 55 0x12128e40c11bd027a69239a5c4a28a7183302c909b)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 55 0x4d6a6491c51a143599a6916aa6d188d8211464c63)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 52 0x4c3690bb1805311b58765ab4c90b1eda6d35029) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 55 0x118db24714ee80c210240cc822c1b12324dd10eb0b)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 53 0x4a60c2d6c97a816945c769da3820b0b15cd2a495) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 55 0xd56b2c6e90a470d23195870c20182b26ba0d52d94)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 54 0x118ec92ca1c3b0855ca8b894430d98d360ec36b1d) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 53 0x592b0500e886c20475862a901099af0115602d83) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 55 0x1b1821658aab01598d70381a516980873c026189a5)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 55 0xdbc8aaed735d6955dbb52452e6419b038cd9ad986)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 54 0x12931833d358546c32e0181d0040ab853ae445713) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 55 0x15dd60b748503004056e54856cac862b058539ec86)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 54 0x2dad8b9ca2e8d33a603499cd99a1d8b43a1665b9d) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 55 0x15082468b84539aa62b615554e2acad42742218c5e)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 54 0x2596da10c5c90911d37351098ac72ac205a73602a) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 54 0x3108d4e428134e3169111530e2c9931052251ba2e) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 55 0xcba28d01795db571a3121527b4d55d340308ca658)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 55 0x637968c46d6402cf4c6c6ed18c343a1bda0c806d8)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 54 0x97259548565a63050d96d59300ca831c4c9236e4) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 54 0x21bb52588056f2170db2db48015ab12436438e25e)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 54 0x3316305941634eaa3c62d36b5d1827128e2919091) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 55 0x859a0d636de411a4d6c6b0076339e02e72db63068)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 52 0x59c8582a6512cddc332f2829d4cc76141da9681) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 54 0x2828976d452ba37680d5ca82eccc89066a660dc08) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 55 0x91b2130c148c05843c9d18291461d29c5008de3ac)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 55 0x10e52685168692205c13601d7b2ce6c94c30563728)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 54 0x1498d2f13a4aa96641a012d1431aa526824559b90) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 55 0x141cdeb5395ed916213a475e0b1b2bd6e59bace068)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 54 0x2aa9bdb0ad306b622a76061a462842638f5acbc50) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 55 0x18d8cd716c156b22704ad2466ae0864b35940aa0a3)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 54 0x23d53598200358860308c61cd06ca942b595b2dac) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 54 0x25136d86b44008728a8e77410c605a8e08981b753) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 55 0x120bb0d418b215932cd42985b5a4b461a81e8ae349)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 54 0x208158986cbb29aca6a4a254658290e2c96b2e0d9)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 54 0x24769d45776261c40832b4164d78e13498bc0e7b1) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 55 0x19c40e84245e1812d62ecd912e6c9b95470ec5aa75)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 53 0x10d430834c71a062864c2920d418272369775046) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 55 0x1ab4d3d60210750d348d10d6492c6dd1c3813244b1)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 54 0x8d703360e26f229a68a384846b03409ca944529b) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 54 0x2b5852c1854353c6840cd03a909a974e59a524d6b) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 55 0x1192d064bcdbcce274d20050592651c662c06a5c55)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 55 0x183b11768882cd152e56356b5b255b62818064a61d)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 54 0x126641963a88a100225eca1a90276b6308a844a63) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 55 0x711454cb6863587066c338e29a6b256b21890a1b2)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 54 0x18c53d5186ed123282a6006491d23792663b512c3) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 55 0x16a8a456311a324456a18321720773b99c4cd8206e)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 54 0xc972664b90c69488c82360440d3192118b7181a5) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 54 0x36655c2da338764d5b95c66a9c0dcb6a3b68737b1) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 54 0x19d5338dc2809080384423652b8858f37107912ad)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 55 0x114266c1b4602304cd356531a28ba58060e3650901)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 54 0x11af201c3aca710ca6cb4a3d0c55b0164c309b623) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 55 0xc145e105969d22213c608b13a0574d04c466032b4)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 54 0x149852a318b1a66216c450ba1298dae4d73889041) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 53 0x6d9901d8880962c301415b594a32558780849663)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 3 54 0x158729981a5a40460914a6baa47aa7a584161276e) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 52 0x71c7655495116885950cb2410f3b1090ad0346b) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 55 0xadb6a8add1d3034308582abd4b23319bc15ad80e8)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 55 0x141959a85d582ae4949613436544ec6aa1600a04ce)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 52 0x509433700528c1d6580244cb0ceb94b10a75735) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 55 0xee75496aa02c429a838e3acc13992955a94780a22)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 53 0x198a319671c0318d6a691282915e2b6d1b620698) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 55 0x18c0256b3362aa5161153c83ca8ac1ab432b570895)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 54 0x102e2da28d1b0c0ad4358deb3059313115423009e) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 53 0x4a4240055c433662624d5484162d3988cdd509a4) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 55 0x70843d524166f19ab04ab6411d8b44da429b1638b)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 55 0x14d6132c4d252e9ca160045dc92adb39e58c949692)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 54 0x220b2c2ab4e33070231c298b9116b68d58e21d165) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 55 0xe1b5420c9a49367ae46652c752969b0da1c1828d0)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 54 0x1b7267622067add0a0568e81068ca2026a0871cc8) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 54 0x190a8c34985ba8485334616b82a8ccd009005ad80)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 54 0x1165c8f32cd8134963a214652a958940aaa782b40) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 53 0x6901b211b16b0d2461e8c4a4937666e73638b2cc) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 55 0x68556ab3621a6c2e5588210a32236653828a08248)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 54 0x162ad076709ad551e00bd6d87250c14cd4cacca16)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 54 0xc4d1092d898348696ad228919af425982d944b53) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 55 0x1b555e461184025ba6502d1560ca2858ba46226555)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 53 0x24ec2ad126485b985264c9b96caa9ac590c2a376) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 55 0x123a04719ce00ce568c28c32a36c1daf6360188ab0)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 54 0x94716c3535a3159bb80aa2cf6d9632eb6900ec94) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 54 0x234a37a9bb1b31a86a1dd2db0cb8cd56013285c98) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 55 0xe3d260ca40e08a329700089d24540b32542d40c50)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 55 0xc80e3c6c94276bce020c6468f09aaa1e1453b1c28)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 54 0xa154751202152b134a830bc223b000bc4852a690) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 53 0x50012d54ab8618129b6113c46120d48b950dc022)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 54 0x1e0ad08589cb16a631262ada09ac2516c91384215) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 55 0xf6b2cd24c604b0a949a65508b3706d1cd9a310265)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 3 50 0x23710d35ad92592b31243a026b24b505ad8a8e) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 54 0x1ca4dc588ae7035765b1c0214c48171d9b688d598) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 55 0xf16c1a3648b9b599361551d432a25d6384d89271d)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 55 0x62386b99dae23209e98d8da36238e151a6d36125b)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 54 0x1130034cb1ac5b455655b2e71e41ba90612da6334) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 55 0x13475bc9411ba0318078b9530002ce4aba0968eb2a)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 54 0x1ed6a72d27094b663769a92535db6ac495c2ac985) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 55 0x10c94064b08b4a4ba0b4c29356e0892e658486a906)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 54 0x148188f66a0af201aba4c22923d2860a346cc0cad) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 54 0x289aac554d5c4b259ce986222884188ecc9a2c19a) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 55 0x121c291a36b25aab56dac2b248221860e8aa326373)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 55 0x188998234a345950f126272545ca70130c321548de)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 54 0x168cc35e0a290225615d599340b6dd1e6b3c4c32d) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 55 0x168c46c926d9612d6d08d452c2d86961b9711828a5)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 54 0x2095416e86488e6decb1911ccb925648cf3bb001c) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 55 0x589a579631a5ae661399085783aa1a6082560d702)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 54 0x24cf12c3a0c204782a0c80bb2e88c5b31017041b2) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 54 0x1d26e831905318164c43acd38054bd31b6e60ca80) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 55 0xce96d62eada3aa6305a84ccaf49855a244546939e)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 55 0x19b04db58968d8a19acd3093603008492a0e3a8b86)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 54 0x128a572accbadd6c3d8d8da696cc248e5758d88b3) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 55 0x163799c9066eced751626d6baf5cda7ab122cda619)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 54 0x1da9151b96842dd20ad84b0c858f381392392499b) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 55 0x12c8ab54aa596b2240ae14eaa2394ccdd2e1d48069)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 54 0x214265139b2da0441802804829d0e623c5c51c348) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 54 0x1645a49e02231a87590030ac09b23cb02b6a92b74) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 55 0x76599a55cdbb2054186d745d1621220465412080b)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 55 0xb080856acd68c385e4748c85b50c1318ac538b2b4)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 54 0x1429bb2300312a5a0c8a814d9252e1b04f59546a4) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 55 0xd5269c6c468cf6ae526cb447565038dc8a569c528)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 54 0x30cc031c24ecde591315a243a4693c8cd6541d5b3) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 55 0x98d260a605c8a865324033206311238ea15c84405)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 54 0x13ce0af2b952242c9472a6bce87b30e53548ae40a) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 54 0x35ac81996ad3554940c89b47662e078d76ed68b1e) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 55 0x1ae750124b48d8389ea5d0558d22dc6b40d8ad250a)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 54 0x2b45469254c3ab16555a1a0200236accdad66224d)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 54 0xc0c6775a326653800a2154553286ca94c3d96144) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 55 0xc1b3429e991924ad89685a52f5591c75c1162114c)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 53 0x516a40cd9dcaeb360d136832e85959151e12e154) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 54 0x2505dcb092a0d6601949c6e019ac688bd31674265)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 54 0x1597451a894500815db0ade021b29d2c69cc8b3b4) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 53 0x4816c064e0a016593ab31cc31b8a925119a1a1ae) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 55 0x1acb58cb0d72710041ab08ad96a12a90bb925b5995)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 55 0x149632540da2d7071c569ad54322da835d43c43c05)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 54 0xb2edcb69a4691cc9736689d136408e847090da06) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 53 0x296316b569d80d65d7016368ebb5d6ecd5d1aa0c)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 54 0x112a846e01c7aab1e14e084ae3c64d254222816c6) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 54 0x20d558b445338dd69ba3506630a94b6d2a9763ba5)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 50 0x254768344094ec3324d6c5c670acc0930f22f4) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 53 0x36931842ae990ad85b03b582623034b441793c5d) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (encodedSized 8 3 55 0x133246d5b491183c5acb6c6864ca5159d44c0eb186)
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 55 0x15c448c835282c9383694566965aea06cc1c998b8d)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 3 54 0xbae0c5458e9a9816bb6d24b56a59294c8cb62cce) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 55 0xc562bdb6b83573d6dab466b59522504249915a988)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 54 0x1612670106d6f1c88a1cb3462a15dd894812e4994) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 54 0x1ac2811042234a690ca6a6d46b91674ac3100bc91)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 54 0x1510d694aac39e9910c40a02f1b361219b4b5980e) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 3 53 0x458153391924243419d68b070681546062d7164e) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
def R37 : Digits := (encodedSized 8 3 55 0x12e0decce69b034330b0dcd57580d569c69d828105)
theorem u37 : PowerClaim 7 F R36 1 R36 := powOneStep 7 _ _
def r37_2 : Digits := (encodedSized 8 3 55 0x8d953ad5c21c61761154d986f0b5c85bb9d8caca1)
theorem p37_2 : PowerClaim 7 F R36 2 r37_2 := by
  exact mulStep 7 F R36 R36 r37_2 (encodedSized 8 3 54 0x1466015316e70c60414b269a818b006d6cd72b558) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 8 3 55 0x94940d23985761b99098c28b0c28297025b653121)
theorem p37_3 : PowerClaim 7 F R36 3 r37_3 := by
  exact mulStep 7 F r37_2 R36 r37_3 (encodedSized 8 3 54 0x9306b0a392a448d5c92034615522632c0d72d42d) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 8 3 54 0x1573182b0ab721d5d3035600abc2bd1b06d658c25)
theorem p37_6 : PowerClaim 7 F R36 6 r37_6 := by
  exact mulStep 7 F r37_3 r37_3 r37_6 (encodedSized 8 3 54 0x24240781306c608d6d4b04cab40e6101721c6e393) R36 7 3 3 6 (by decide) p37_3 p37_3 (by decide)
theorem p37_7 : PowerClaim 7 F R36 7 R37 := by
  exact mulStep 7 F r37_6 R36 R37 (encodedSized 8 3 53 0x1642c56a5e13340351e2958d616809078bd82aac) R36 7 6 1 7 (by decide) p37_6 u37 (by decide)
theorem frob37 : FrobClaim 7 F 37 R37 :=
  powerStepAt 7 F R36 R37 36 37 (by decide) frob36 p37_7
def R38 : Digits := (encodedSized 8 3 55 0xc304275d651123ada8dcc4ea50291c18771bb52c4)
theorem u38 : PowerClaim 7 F R37 1 R37 := powOneStep 7 _ _
def r38_2 : Digits := (encodedSized 8 3 55 0x69ccc8c3724220664129c8d14966574ca1512c029)
theorem p38_2 : PowerClaim 7 F R37 2 r38_2 := by
  exact mulStep 7 F R37 R37 r38_2 (encodedSized 8 3 54 0x1376c698d1a8f111591d48e25ac2591a7b504b203) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 8 3 55 0x1116c4b11312b75a2e906af5922c432cc46d0f54ed)
theorem p38_3 : PowerClaim 7 F R37 3 r38_3 := by
  exact mulStep 7 F r38_2 R37 r38_3 (encodedSized 8 3 54 0x20cd4311a53ca5a6dc931699a2c6e3a149d056730) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 8 3 55 0x1410db46835315bcdd4ecc01735d820f5753c31700)
theorem p38_6 : PowerClaim 7 F R37 6 r38_6 := by
  exact mulStep 7 F r38_3 r38_3 r38_6 (encodedSized 8 3 54 0x1029329a00293048ca184a40d2a6a410b346d9b5c) R37 7 3 3 6 (by decide) p38_3 p38_3 (by decide)
theorem p38_7 : PowerClaim 7 F R37 7 R38 := by
  exact mulStep 7 F r38_6 R37 R38 (encodedSized 8 3 54 0x35642860a9215014a8d1a82a54698353d092b092b) R37 7 6 1 7 (by decide) p38_6 u38 (by decide)
theorem frob38 : FrobClaim 7 F 38 R38 :=
  powerStepAt 7 F R37 R38 37 38 (by decide) frob37 p38_7
def R39 : Digits := (encodedSized 8 3 55 0xc486d54958d22d2b0b99682262b831aa585a6a920)
theorem u39 : PowerClaim 7 F R38 1 R38 := powOneStep 7 _ _
def r39_2 : Digits := (encodedSized 8 3 55 0x15334672ab62a3089a2c208c0aa9863113806354b2)
theorem p39_2 : PowerClaim 7 F R38 2 r39_2 := by
  exact mulStep 7 F R38 R38 r39_2 (encodedSized 8 3 54 0x155430691a4360281ad1024b1450026ec8389d348) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 8 3 55 0x17681839408cc3395185c943b2309a8c16aeb72918)
theorem p39_3 : PowerClaim 7 F R38 3 r39_3 := by
  exact mulStep 7 F r39_2 R38 r39_3 (encodedSized 8 3 54 0xd6401320464183b153024e58d97366a27078b661) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 8 3 55 0x9938219d48a1282c1731d5536616b30e5500492f1)
theorem p39_6 : PowerClaim 7 F R38 6 r39_6 := by
  exact mulStep 7 F r39_3 r39_3 r39_6 (encodedSized 8 3 54 0x208ad4d1382aee49aad4894a332d9158a608b3366) R38 7 3 3 6 (by decide) p39_3 p39_3 (by decide)
theorem p39_7 : PowerClaim 7 F R38 7 R39 := by
  exact mulStep 7 F r39_6 R38 R39 (encodedSized 8 3 54 0x332344c478123623584c09d98b52d37639b52078c) R38 7 6 1 7 (by decide) p39_6 u39 (by decide)
theorem frob39 : FrobClaim 7 F 39 R39 :=
  powerStepAt 7 F R38 R39 38 39 (by decide) frob38 p39_7
def R40 : Digits := (encodedSized 8 3 54 0xc28d8f4ab54426ebb820a4b13636926071b553b2)
theorem u40 : PowerClaim 7 F R39 1 R39 := powOneStep 7 _ _
def r40_2 : Digits := (encodedSized 8 3 55 0x1886dca96ca9c95b28d8b6ecb13226b9ca2119bac6)
theorem p40_2 : PowerClaim 7 F R39 2 r40_2 := by
  exact mulStep 7 F R39 R39 r40_2 (encodedSized 8 3 54 0x152ad0944c9b9079564c54a910892b72d6c868921) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 8 3 54 0x26d213416de640b21386a46c081980f552370b903)
theorem p40_3 : PowerClaim 7 F R39 3 r40_3 := by
  exact mulStep 7 F r40_2 R39 r40_3 (encodedSized 8 3 54 0x26610d086418cb9669707b5cb1cf0018b9e4d54ec) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 8 3 55 0x1a4015ada6c258e18064a28552e6dcb622822ddc18)
theorem p40_6 : PowerClaim 7 F R39 6 r40_6 := by
  exact mulStep 7 F r40_3 r40_3 r40_6 (encodedSized 8 3 52 0x53214e5aa42880942cc09c902e9ba3a4c8f3a6a) R39 7 3 3 6 (by decide) p40_3 p40_3 (by decide)
theorem p40_7 : PowerClaim 7 F R39 7 R40 := by
  exact mulStep 7 F r40_6 R39 R40 (encodedSized 8 3 54 0x21ccc44d4c1aa97aa660c0b2b1d32db156b3b4205) R39 7 6 1 7 (by decide) p40_6 u40 (by decide)
theorem frob40 : FrobClaim 7 F 40 R40 :=
  powerStepAt 7 F R39 R40 39 40 (by decide) frob39 p40_7
def R41 : Digits := (encodedSized 8 3 55 0x1ae13386c730ceb311acd39e853053d4c0f2c74d4b)
theorem u41 : PowerClaim 7 F R40 1 R40 := powOneStep 7 _ _
def r41_2 : Digits := (encodedSized 8 3 55 0x8594356268c49d004903043d9b6aec354e9ce6000)
theorem p41_2 : PowerClaim 7 F R40 2 r41_2 := by
  exact mulStep 7 F R40 R40 r41_2 (encodedSized 8 3 52 0x2114158c832e251ccac23a90604271448a6366c) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 8 3 54 0xd7552002b392acd8d05c68b5e59564880c42cd15)
theorem p41_3 : PowerClaim 7 F R40 3 r41_3 := by
  exact mulStep 7 F r41_2 R40 r41_3 (encodedSized 8 3 53 0x2d0c135daa386550383562285888b1119e048172) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 8 3 55 0xa18d8155260ad295ac31054a01561655383aea9a4)
theorem p41_6 : PowerClaim 7 F R40 6 r41_6 := by
  exact mulStep 7 F r41_3 r41_3 r41_6 (encodedSized 8 3 52 0x2b00f3acd32678d4ddb645b1c4318e34acc8710) R40 7 3 3 6 (by decide) p41_3 p41_3 (by decide)
theorem p41_7 : PowerClaim 7 F R40 7 R41 := by
  exact mulStep 7 F r41_6 R40 R41 (encodedSized 8 3 53 0x274bb502d909b9b04daae19609a850d8a4d31655) R40 7 6 1 7 (by decide) p41_6 u41 (by decide)
theorem frob41 : FrobClaim 7 F 41 R41 :=
  powerStepAt 7 F R40 R41 40 41 (by decide) frob40 p41_7
def R42 : Digits := (encodedSized 8 3 55 0x6d6d5ad5293b125a38c93304d9841d24845913960)
theorem u42 : PowerClaim 7 F R41 1 R41 := powOneStep 7 _ _
def r42_2 : Digits := (encodedSized 8 3 55 0xc268114125075439d08016d4a4782bb0005a84696)
theorem p42_2 : PowerClaim 7 F R41 2 r42_2 := by
  exact mulStep 7 F R41 R41 r42_2 (encodedSized 8 3 54 0xb2b1451d2ad739216a38b4665c9b79cb85361713) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 8 3 55 0x181c0a6e628280b43335040d92e23088c9613a4c4a)
theorem p42_3 : PowerClaim 7 F R41 3 r42_3 := by
  exact mulStep 7 F r42_2 R41 r42_3 (encodedSized 8 3 54 0x248420ca65d01a7928c4852658aee77576c414c2a) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 8 3 55 0x160af0d74dac6e3d546ee0ec618a0464c5069a4cce)
theorem p42_6 : PowerClaim 7 F R41 6 r42_6 := by
  exact mulStep 7 F r42_3 r42_3 r42_6 (encodedSized 8 3 54 0xe975a0a40a3934b3c5503616431a459459a8c915) R41 7 3 3 6 (by decide) p42_3 p42_3 (by decide)
theorem p42_7 : PowerClaim 7 F R41 7 R42 := by
  exact mulStep 7 F r42_6 R41 R42 (encodedSized 8 3 54 0x15da474336ed5bb350f6b74188ce4d908b2d34144) R41 7 6 1 7 (by decide) p42_6 u42 (by decide)
theorem frob42 : FrobClaim 7 F 42 R42 :=
  powerStepAt 7 F R41 R42 41 42 (by decide) frob41 p42_7
def R43 : Digits := (encodedSized 8 3 55 0xae52a782546996ac624ca6eca5a9a80961d09690c)
theorem u43 : PowerClaim 7 F R42 1 R42 := powOneStep 7 _ _
def r43_2 : Digits := (encodedSized 8 3 55 0x5c5a35a56720886059296e9c5902dc2d191b8186b)
theorem p43_2 : PowerClaim 7 F R42 2 r43_2 := by
  exact mulStep 7 F R42 R42 r43_2 (encodedSized 8 3 54 0xa774c96a852540cc1b27646e1933620523d8a464) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_3 : Digits := (encodedSized 8 3 55 0x19228e948b1bb0a1416334ccb224ac43238d0d6333)
theorem p43_3 : PowerClaim 7 F R42 3 r43_3 := by
  exact mulStep 7 F r43_2 R42 r43_3 (encodedSized 8 3 54 0x82a11415554889b5572744469b1271b2c3dabd4c) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
def r43_6 : Digits := (encodedSized 8 3 55 0x54c13356358815ac352026e40c545a5daec749c73)
theorem p43_6 : PowerClaim 7 F R42 6 r43_6 := by
  exact mulStep 7 F r43_3 r43_3 r43_6 (encodedSized 8 3 54 0xa731c8b191808103972c9234c49d022076952bae) R42 7 3 3 6 (by decide) p43_3 p43_3 (by decide)
theorem p43_7 : PowerClaim 7 F R42 7 R43 := by
  exact mulStep 7 F r43_6 R42 R43 (encodedSized 8 3 54 0xe8318012b3ce856442d7448c474e6120a99adad3) R42 7 6 1 7 (by decide) p43_6 u43 (by decide)
theorem frob43 : FrobClaim 7 F 43 R43 :=
  powerStepAt 7 F R42 R43 42 43 (by decide) frob42 p43_7
def R44 : Digits := (encodedSized 8 3 55 0x144a53b6bdb2d8cda3d0635592cb158f4926a1ed52)
theorem u44 : PowerClaim 7 F R43 1 R43 := powOneStep 7 _ _
def r44_2 : Digits := (encodedSized 8 3 55 0x19ed8c37442e80a86511d4ec8534896304090a18db)
theorem p44_2 : PowerClaim 7 F R43 2 r44_2 := by
  exact mulStep 7 F R43 R43 r44_2 (encodedSized 8 3 54 0x228d296eba43a5775db2b2b5adaad8ce216aa58ce) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_3 : Digits := (encodedSized 8 3 55 0x19a6ac35c96414c6e0b4858dd13708c698a6bab5b6)
theorem p44_3 : PowerClaim 7 F R43 3 r44_3 := by
  exact mulStep 7 F r44_2 R43 r44_3 (encodedSized 8 3 54 0x2b3b3a73a0441001275204e1a58a93b5725a1e0ee) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
def r44_6 : Digits := (encodedSized 8 3 54 0x156a320b352c19175548602b512a696e6082c1784)
theorem p44_6 : PowerClaim 7 F R43 6 r44_6 := by
  exact mulStep 7 F r44_3 r44_3 r44_6 (encodedSized 8 3 54 0x86705ac0841886b50c09004cd295d1b181144324) R43 7 3 3 6 (by decide) p44_3 p44_3 (by decide)
theorem p44_7 : PowerClaim 7 F R43 7 R44 := by
  exact mulStep 7 F r44_6 R43 R44 (encodedSized 8 3 53 0x454db72a2d0542c510195a8a462389cd244ec650) R43 7 6 1 7 (by decide) p44_6 u44 (by decide)
theorem frob44 : FrobClaim 7 F 44 R44 :=
  powerStepAt 7 F R43 R44 43 44 (by decide) frob43 p44_7
def R45 : Digits := (encodedSized 8 3 55 0x1259ab23671ba44c499b1a887ac2e3ccaa32b34883)
theorem u45 : PowerClaim 7 F R44 1 R44 := powOneStep 7 _ _
def r45_2 : Digits := (encodedSized 8 3 55 0xd274d6684d8c4d309b7059292bcc5251cf1026a54)
theorem p45_2 : PowerClaim 7 F R44 2 r45_2 := by
  exact mulStep 7 F R44 R44 r45_2 (encodedSized 8 3 54 0x2322bd524e673140088b79d241b84691151840170) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_3 : Digits := (encodedSized 8 3 55 0xf02c16f30463580a36606b0540c1b782049664aa0)
theorem p45_3 : PowerClaim 7 F R44 3 r45_3 := by
  exact mulStep 7 F r45_2 R44 r45_3 (encodedSized 8 3 54 0xa80a396449081552d3489aa8d02521bcf1d99969) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
def r45_6 : Digits := (encodedSized 8 3 55 0x1aa681686b29ca235daa056e1a272bc5c42112179c)
theorem p45_6 : PowerClaim 7 F R44 6 r45_6 := by
  exact mulStep 7 F r45_3 r45_3 r45_6 (encodedSized 8 3 54 0x16bb6cf5624c51d2dceb93014d36d16422a72b593) R44 7 3 3 6 (by decide) p45_3 p45_3 (by decide)
theorem p45_7 : PowerClaim 7 F R44 7 R45 := by
  exact mulStep 7 F r45_6 R44 R45 (encodedSized 8 3 54 0x120700361632687558ea0257b2413ca636b0a1975) R44 7 6 1 7 (by decide) p45_6 u45 (by decide)
theorem frob45 : FrobClaim 7 F 45 R45 :=
  powerStepAt 7 F R44 R45 44 45 (by decide) frob44 p45_7
def R46 : Digits := (encodedSized 8 3 55 0x6b35eb0486ecde090a833a3b1dd942f5972223930)
theorem u46 : PowerClaim 7 F R45 1 R45 := powOneStep 7 _ _
def r46_2 : Digits := (encodedSized 8 3 55 0x9a20676d81171101d349a6e44dd832e4832676615)
theorem p46_2 : PowerClaim 7 F R45 2 r46_2 := by
  exact mulStep 7 F R45 R45 r46_2 (encodedSized 8 3 54 0x1222ea66973aa8185099a4a29e75aa44c52c0c8c4) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_3 : Digits := (encodedSized 8 3 55 0x4a435b4e8d972875b6d9b9c39570d0495742b6210)
theorem p46_3 : PowerClaim 7 F R45 3 r46_3 := by
  exact mulStep 7 F r46_2 R45 r46_3 (encodedSized 8 3 54 0xd428a090115ad7b6b34330360af3384d441616c9) R45 7 2 1 3 (by decide) p46_2 u46 (by decide)
def r46_6 : Digits := (encodedSized 8 3 55 0x1ada98ae896eadcc1e90eaf3496b7088015d04ba25)
theorem p46_6 : PowerClaim 7 F R45 6 r46_6 := by
  exact mulStep 7 F r46_3 r46_3 r46_6 (encodedSized 8 3 54 0x949549070eaa3a1ea55c3482c92e93677280d562) R45 7 3 3 6 (by decide) p46_3 p46_3 (by decide)
theorem p46_7 : PowerClaim 7 F R45 7 R46 := by
  exact mulStep 7 F r46_6 R45 R46 (encodedSized 8 3 54 0x1e590520aeb403b93564ae4113b3224dd12909819) R45 7 6 1 7 (by decide) p46_6 u46 (by decide)
theorem frob46 : FrobClaim 7 F 46 R46 :=
  powerStepAt 7 F R45 R46 45 46 (by decide) frob45 p46_7
def R47 : Digits := (encodedSized 8 3 54 0x2d5118e628ed68b812e1c758730c4d34b96ba2c8b)
theorem u47 : PowerClaim 7 F R46 1 R46 := powOneStep 7 _ _
def r47_2 : Digits := (encodedSized 8 3 55 0x12133580e170acdc32a8270d254811b0b26a0ce180)
theorem p47_2 : PowerClaim 7 F R46 2 r47_2 := by
  exact mulStep 7 F R46 R46 r47_2 (encodedSized 8 3 54 0xad950b56836b6ac16ac96a231996d810e24a1080) R46 7 1 1 2 (by decide) u47 u47 (by decide)
def r47_3 : Digits := (encodedSized 8 3 55 0x8e02064cc40762a8e8c1ba5a1498d50d2cad4468e)
theorem p47_3 : PowerClaim 7 F R46 3 r47_3 := by
  exact mulStep 7 F r47_2 R46 r47_3 (encodedSized 8 3 54 0x26b23d2c6d132c7237b6ca9a31d748cbd469ae399) R46 7 2 1 3 (by decide) p47_2 u47 (by decide)
def r47_6 : Digits := (encodedSized 8 3 55 0xd845b06c5512300db64a5496488ed8c6256b438a8)
theorem p47_6 : PowerClaim 7 F R46 6 r47_6 := by
  exact mulStep 7 F r47_3 r47_3 r47_6 (encodedSized 8 3 54 0x20656a9230d0767811569000000c8c9ad1d44d821) R46 7 3 3 6 (by decide) p47_3 p47_3 (by decide)
theorem p47_7 : PowerClaim 7 F R46 7 R47 := by
  exact mulStep 7 F r47_6 R46 R47 (encodedSized 8 3 54 0x196dc540d2ba4335841db4d312d1dd12c1194928c) R46 7 6 1 7 (by decide) p47_6 u47 (by decide)
theorem frob47 : FrobClaim 7 F 47 R47 :=
  powerStepAt 7 F R46 R47 46 47 (by decide) frob46 p47_7
def R48 : Digits := (encodedSized 8 3 55 0x17295c91a4edc2395e2562c06c9c2da848006e6400)
theorem u48 : PowerClaim 7 F R47 1 R47 := powOneStep 7 _ _
def r48_2 : Digits := (encodedSized 8 3 55 0x12d288c93398d9d88116b871b6b44a1b3ca3a02a15)
theorem p48_2 : PowerClaim 7 F R47 2 r48_2 := by
  exact mulStep 7 F R47 R47 r48_2 (encodedSized 8 3 52 0x92c2049582b04062f216a14569e335654cac634) R47 7 1 1 2 (by decide) u48 u48 (by decide)
def r48_3 : Digits := (encodedSized 8 3 55 0x15950c6938e872211282562e716344cda5755846f4)
theorem p48_3 : PowerClaim 7 F R47 3 r48_3 := by
  exact mulStep 7 F r48_2 R47 r48_3 (encodedSized 8 3 53 0x680823284291811a26e605b715337626e62ed604) R47 7 2 1 3 (by decide) p48_2 u48 (by decide)
def r48_6 : Digits := (encodedSized 8 3 55 0x150d66306cb5ca211d662308b1b8c444244a0a2928)
theorem p48_6 : PowerClaim 7 F R47 6 r48_6 := by
  exact mulStep 7 F r48_3 r48_3 r48_6 (encodedSized 8 3 54 0x25c920e5da605bd254e52638ea5acb8230e3ad412) R47 7 3 3 6 (by decide) p48_3 p48_3 (by decide)
theorem p48_7 : PowerClaim 7 F R47 7 R48 := by
  exact mulStep 7 F r48_6 R47 R48 (encodedSized 8 3 53 0x469d35a9736b10ce31a34945c062044291d51c08) R47 7 6 1 7 (by decide) p48_6 u48 (by decide)
theorem frob48 : FrobClaim 7 F 48 R48 :=
  powerStepAt 7 F R47 R48 47 48 (by decide) frob47 p48_7
def R49 : Digits := (encodedSized 8 3 55 0x5ea04581408998653710c5c915cf26497812c3286)
theorem u49 : PowerClaim 7 F R48 1 R48 := powOneStep 7 _ _
def r49_2 : Digits := (encodedSized 8 3 55 0x9e885c4945275025c0008a88adb5b26b1931ac0e5)
theorem p49_2 : PowerClaim 7 F R48 2 r49_2 := by
  exact mulStep 7 F R48 R48 r49_2 (encodedSized 8 3 54 0x20c72d03d50b9838814a16044469319214e276162) R48 7 1 1 2 (by decide) u49 u49 (by decide)
def r49_3 : Digits := (encodedSized 8 3 55 0xe80e695a9ae740c2b2cd265c022c4a716308f685c)
theorem p49_3 : PowerClaim 7 F R48 3 r49_3 := by
  exact mulStep 7 F r49_2 R48 r49_3 (encodedSized 8 3 54 0x1b252cf4753aaacb46e66d9d51aeccab412168093) R48 7 2 1 3 (by decide) p49_2 u49 (by decide)
def r49_6 : Digits := (encodedSized 8 3 55 0xd816e56b954761225db1086091c44cc601b0d360d)
theorem p49_6 : PowerClaim 7 F R48 6 r49_6 := by
  exact mulStep 7 F r49_3 r49_3 r49_6 (encodedSized 8 3 54 0x100e9340ae062024c8b4d160156ab97552bca94e4) R48 7 3 3 6 (by decide) p49_3 p49_3 (by decide)
theorem p49_7 : PowerClaim 7 F R48 7 R49 := by
  exact mulStep 7 F r49_6 R48 R49 (encodedSized 8 3 54 0xc932d32772213a6ad537b29696e995acdd12d6e1) R48 7 6 1 7 (by decide) p49_6 u49 (by decide)
theorem frob49 : FrobClaim 7 F 49 R49 :=
  powerStepAt 7 F R48 R49 48 49 (by decide) frob48 p49_7
def R50 : Digits := (encodedSized 8 3 55 0x11522cc5270d5720e579220516bc14ae07b52ad484)
theorem u50 : PowerClaim 7 F R49 1 R49 := powOneStep 7 _ _
def r50_2 : Digits := (encodedSized 8 3 55 0x18a8a28c81a6b2271b8735592c962894bd9e0c5502)
theorem p50_2 : PowerClaim 7 F R49 2 r50_2 := by
  exact mulStep 7 F R49 R49 r50_2 (encodedSized 8 3 54 0xd19e26255554648149501164246ada1c669b185e) R49 7 1 1 2 (by decide) u50 u50 (by decide)
def r50_3 : Digits := (encodedSized 8 3 55 0x17291d324a0a3428355b40b6054b9c71cc540e1075)
theorem p50_3 : PowerClaim 7 F R49 3 r50_3 := by
  exact mulStep 7 F r50_2 R49 r50_3 (encodedSized 8 3 54 0x3658558657619bdada86249ad4b862c9b9a26d2c8) R49 7 2 1 3 (by decide) p50_2 u50 (by decide)
def r50_6 : Digits := (encodedSized 8 3 55 0x106cb5b9a2d37435b1da8a367560351b2b92931c8b)
theorem p50_6 : PowerClaim 7 F R49 6 r50_6 := by
  exact mulStep 7 F r50_3 r50_3 r50_6 (encodedSized 8 3 54 0x20c58c8acd55b5d76065ba6ac17a672b0494d0741) R49 7 3 3 6 (by decide) p50_3 p50_3 (by decide)
theorem p50_7 : PowerClaim 7 F R49 7 R50 := by
  exact mulStep 7 F r50_6 R49 R50 (encodedSized 8 3 54 0x21185915a6481a491574aab4946601b2150784170) R49 7 6 1 7 (by decide) p50_6 u50 (by decide)
theorem frob50 : FrobClaim 7 F 50 R50 :=
  powerStepAt 7 F R49 R50 49 50 (by decide) frob49 p50_7
def R51 : Digits := (encodedSized 8 3 53 0x61425ab05300e4b335455e98955c492a9b336c2c)
theorem u51 : PowerClaim 7 F R50 1 R50 := powOneStep 7 _ _
def r51_2 : Digits := (encodedSized 8 3 55 0xa001892555889538a41181c7045a6b35b110f318a)
theorem p51_2 : PowerClaim 7 F R50 2 r51_2 := by
  exact mulStep 7 F R50 R50 r51_2 (encodedSized 8 3 54 0x10b656c44c6d2c7a6ce34ed3835252f18692765b0) R50 7 1 1 2 (by decide) u51 u51 (by decide)
def r51_3 : Digits := (encodedSized 8 3 55 0x8390045bd8e230b9491291604b14e451a0079ab00)
theorem p51_3 : PowerClaim 7 F R50 3 r51_3 := by
  exact mulStep 7 F r51_2 R50 r51_3 (encodedSized 8 3 54 0xd99a181d5628505a26e62bb4c2b146b928c740c9) R50 7 2 1 3 (by decide) p51_2 u51 (by decide)
def r51_6 : Digits := (encodedSized 8 3 55 0x186ced4a087219252582eac102498025b652a598e4)
theorem p51_6 : PowerClaim 7 F R50 6 r51_6 := by
  exact mulStep 7 F r51_3 r51_3 r51_6 (encodedSized 8 3 54 0x2325a10d283522ab18561068c4d30da282e719acb) R50 7 3 3 6 (by decide) p51_3 p51_3 (by decide)
theorem p51_7 : PowerClaim 7 F R50 7 R51 := by
  exact mulStep 7 F r51_6 R50 R51 (encodedSized 8 3 54 0x1a83506b8444e37b33323637110b20b5d5651975d) R50 7 6 1 7 (by decide) p51_6 u51 (by decide)
theorem frob51 : FrobClaim 7 F 51 R51 :=
  powerStepAt 7 F R50 R51 50 51 (by decide) frob50 p51_7
def R52 : Digits := (encodedSized 8 3 55 0x82145a4450bda5a884537a260c213b16d991622d8)
theorem u52 : PowerClaim 7 F R51 1 R51 := powOneStep 7 _ _
def r52_2 : Digits := (encodedSized 8 3 55 0xc9a5cb9a5729297524638187a09ac311909b024b0)
theorem p52_2 : PowerClaim 7 F R51 2 r52_2 := by
  exact mulStep 7 F R51 R51 r52_2 (encodedSized 8 3 50 0xe7087b3876521cd215612e1765308628ea842) R51 7 1 1 2 (by decide) u52 u52 (by decide)
def r52_3 : Digits := (encodedSized 8 3 54 0x2c12930188aad3ce5463a6e445dad705859744401)
theorem p52_3 : PowerClaim 7 F R51 3 r52_3 := by
  exact mulStep 7 F r52_2 R51 r52_3 (encodedSized 8 3 52 0x8a5241b455ad9830aeceb0f1040b5457478bcf6) R51 7 2 1 3 (by decide) p52_2 u52 (by decide)
def r52_6 : Digits := (encodedSized 8 3 55 0x4c4612b08026366f236408159c69e42917577061a)
theorem p52_6 : PowerClaim 7 F R51 6 r52_6 := by
  exact mulStep 7 F r52_3 r52_3 r52_6 (encodedSized 8 3 52 0x84252176888bcd384b59931b1b28ac9ab850b06) R51 7 3 3 6 (by decide) p52_3 p52_3 (by decide)
theorem p52_7 : PowerClaim 7 F R51 7 R52 := by
  exact mulStep 7 F r52_6 R51 R52 (encodedSized 8 3 52 0xc1a8e804025123542435e3a1436091a56759091) R51 7 6 1 7 (by decide) p52_6 u52 (by decide)
theorem frob52 : FrobClaim 7 F 52 R52 :=
  powerStepAt 7 F R51 R52 51 52 (by decide) frob51 p52_7
def R53 : Digits := (encodedSized 8 3 54 0x2ad3162d2a1704ccc05a6d91521055891656c2043)
theorem u53 : PowerClaim 7 F R52 1 R52 := powOneStep 7 _ _
def r53_2 : Digits := (encodedSized 8 3 55 0x74c62420c2cdb42acd65ad9c72550b558008a934d)
theorem p53_2 : PowerClaim 7 F R52 2 r53_2 := by
  exact mulStep 7 F R52 R52 r53_2 (encodedSized 8 3 54 0x238cd720c1131189b1606844f0d6e2667092588c2) R52 7 1 1 2 (by decide) u53 u53 (by decide)
def r53_3 : Digits := (encodedSized 8 3 55 0x1aa22835978048e28a1862c572008d70c0f6d58a18)
theorem p53_3 : PowerClaim 7 F R52 3 r53_3 := by
  exact mulStep 7 F r53_2 R52 r53_3 (encodedSized 8 3 54 0x1371c60acd039ea41864aa9b76aac9b248bd8d6e8) R52 7 2 1 3 (by decide) p53_2 u53 (by decide)
def r53_6 : Digits := (encodedSized 8 3 55 0xd8c953a642ac1082bb6052c303272b959b096605a)
theorem p53_6 : PowerClaim 7 F R52 6 r53_6 := by
  exact mulStep 7 F r53_3 r53_3 r53_6 (encodedSized 8 3 54 0xb46b8c0880759782c3458a9b29a27a196baecc1d) R52 7 3 3 6 (by decide) p53_3 p53_3 (by decide)
theorem p53_7 : PowerClaim 7 F R52 7 R53 := by
  exact mulStep 7 F r53_6 R52 R53 (encodedSized 8 3 54 0x3035a11e78416e436d04d4b4a96ed1238588aa68c) R52 7 6 1 7 (by decide) p53_6 u53 (by decide)
theorem frob53 : FrobClaim 7 F 53 R53 :=
  powerStepAt 7 F R52 R53 52 53 (by decide) frob52 p53_7
def R54 : Digits := (encodedSized 8 3 55 0x1ab22a6c8ce21a525dae4cc4ae18654495006a9028)
theorem u54 : PowerClaim 7 F R53 1 R53 := powOneStep 7 _ _
def r54_2 : Digits := (encodedSized 8 3 55 0xc509b10ea81b8130638a108841020822a6618b512)
theorem p54_2 : PowerClaim 7 F R53 2 r54_2 := by
  exact mulStep 7 F R53 R53 r54_2 (encodedSized 8 3 52 0x8ad6008422502a12f2cf5111c28a6c46b581668) R53 7 1 1 2 (by decide) u54 u54 (by decide)
def r54_3 : Digits := (encodedSized 8 3 55 0x153b5848bb9eb250584e9d627502e346229d454219)
theorem p54_3 : PowerClaim 7 F R53 3 r54_3 := by
  exact mulStep 7 F r54_2 R53 r54_3 (encodedSized 8 3 53 0x1a5414984c392d98a0129b1704a52ecaa01b0895) R53 7 2 1 3 (by decide) p54_2 u54 (by decide)
def r54_6 : Digits := (encodedSized 8 3 55 0xcd0d3671584c869a46ec6f21340aa74175300c16a)
theorem p54_6 : PowerClaim 7 F R53 6 r54_6 := by
  exact mulStep 7 F r54_3 r54_3 r54_6 (encodedSized 8 3 54 0x227536b00c002ac2a381194830519d5b18929e0e6) R53 7 3 3 6 (by decide) p54_3 p54_3 (by decide)
theorem p54_7 : PowerClaim 7 F R53 7 R54 := by
  exact mulStep 7 F r54_6 R53 R54 (encodedSized 8 3 53 0x174b20d191700461385aac08a72e2c5d344464f6) R53 7 6 1 7 (by decide) p54_6 u54 (by decide)
theorem frob54 : FrobClaim 7 F 54 R54 :=
  powerStepAt 7 F R53 R54 53 54 (by decide) frob53 p54_7
def R55 : Digits := (Digits.leaf [0, 1])
theorem u55 : PowerClaim 7 F R54 1 R54 := powOneStep 7 _ _
def r55_2 : Digits := (encodedSized 8 3 55 0xd8485d0c730248186cf48d119946e9201ab9a4d48)
theorem p55_2 : PowerClaim 7 F R54 2 r55_2 := by
  exact mulStep 7 F R54 R54 r55_2 (encodedSized 8 3 54 0xb19208e72434b9356c474121eb9a59619ad48cb0) R54 7 1 1 2 (by decide) u55 u55 (by decide)
def r55_3 : Digits := (encodedSized 8 3 55 0x1482dec6406b302508b9b5320740869b0a86296c71)
theorem p55_3 : PowerClaim 7 F R54 3 r55_3 := by
  exact mulStep 7 F r55_2 R54 r55_3 (encodedSized 8 3 54 0x21393694d63aec8a2383614428b13d03641adc6e6) R54 7 2 1 3 (by decide) p55_2 u55 (by decide)
def r55_6 : Digits := (encodedSized 8 3 55 0x1142b4b0668b96c2f135d36a850d0066bce33768e5)
theorem p55_6 : PowerClaim 7 F R54 6 r55_6 := by
  exact mulStep 7 F r55_3 r55_3 r55_6 (encodedSized 8 3 54 0x262d37664107026547196e0223ca9a1a86ab6c773) R54 7 3 3 6 (by decide) p55_3 p55_3 (by decide)
theorem p55_7 : PowerClaim 7 F R54 7 R55 := by
  exact mulStep 7 F r55_6 R54 R55 (encodedSized 8 3 54 0x198da01b920951735528b19873a48b68ad436ab18) R54 7 6 1 7 (by decide) p55_6 u55 (by decide)
theorem frob55 : FrobClaim 7 F 55 R55 :=
  powerStepAt 7 F R54 R55 54 55 (by decide) frob54 p55_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 55 0x11aa08c5a633733c715601167a62710d6a68a5e6ec) (encoded 8 0 0x1328b6) (encoded 32 3 0x110cc7110e75254a7b64c7a0ea490e6731cc32d4a524e83a8a820d29424a761d255184420801) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 7 F 5 := by
  refine ⟨coprimeStep 7 5 F R5 (encodedSized 8 3 55 0xe14160c1464b6905a860a36c86b6d24202d4a494b) (encodedSized 8 3 55 0x75c2d6e0c248ed926b4e4022200e1d0a96152980a) (encoded 8 3 0x1d2756024a9a1a7496d84620c90d38a9615234c25) (encoded 4 4 0x4000c0000004000000000000000008000000000d100000606778) (encoded 32 4 0x11081014c2200a000020419644158c1840a1b18f62cd4a521592e2882e4f8238fc536f8218e2a006305cf7a9ac335662ad0311000500234046000043000430000000000) frob5 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 7 F 11 := by
  refine ⟨coprimeStep 7 11 F R11 (encodedSized 8 3 55 0x1745b532d3867ab6711327ad34916e561616308d96) (encodedSized 8 3 55 0x16891321185886c54b8ae4193ae750195ada190c54) (encoded 8 3 0x22b58ab0c1dacdd5b886972b6d78e60b4f3352d42) (encoded 16 4 0x404010000010003000000300100000000040000100300b2001008000000008000100400000000000020050020020000) (encoded 32 4 0x3394865a0e558ca2280c030107304003052018804184034802012065010406188a02cc04140020408000233b0a82a80049410101250b128214e41b803280a601c4038c43) frob11 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 55 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 55 (by decide) (by decide) (by decide) R55 frob55 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 27 at hle
  change d ∣ 55 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he11 : d = 11
  · subst d; exact coprime11
  interval_cases d <;> norm_num at *
end Factor180
