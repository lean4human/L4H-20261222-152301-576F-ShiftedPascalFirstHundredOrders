import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor124
def F : Digits := (encodedSized 2 3 61 0x130224df6644538b)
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
def R6 : Digits := (encodedSized 2 3 59 0x5242097ce89cc2d)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (Digits.leaf [1, 1, 0, 0, 1]) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 59 0x7987dad12b1e93f)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 57 0x126d0c6973f80ea) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 60 0xdd4f269f0dbe378)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 57 0x16f2c2992a77613) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 60 0xd3c783577c0af07)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 59 0x5f46e03e9ba49a5) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 55 0x537bce6992edd2)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 59 0x5f1c562bf6d9725) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 58 0x2813f44576b26d3)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 49 0x126c3c0721055) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 60 0x97632af05239380)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 55 0x49a733c99173cb) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 60 0xaece79703c944af)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 59 0x4c534b2f79dafbd) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 60 0x9cd53ae8f92895e)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 59 0x49fd8590b9b3181) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 60 0xbae34ec67fa402f)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 59 0x4c1b914a56283d1) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 60 0xabc4d14b29142f2)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 59 0x48db1d9b9fa3105) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 60 0xd08a395b3ef79ba)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 59 0x49efec1164fb8da) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 55 0x7e1842066876b4)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 59 0x5f19a7ea0ad04d0) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 60 0xdcc5254b9b0af97)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 49 0x16e4304d577e5) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 60 0xe7ee49795d9b9a7)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 59 0x5f4798c795e1c3e) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 60 0xaca358ea6ccd389)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 59 0x5aedcc1dd7db714) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 60 0x8ee95b7d19c918e)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 59 0x49f94546801939d) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 59 0x7f03ff0db61de62)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 59 0x4d2a837f010fde2) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 60 0x93044b93d169aef)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 57 0x16e504f0c658421) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 60 0xebd01c5804345de)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 59 0x4c4000ba620ee01) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 60 0x99b5f18a3f781ff)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 59 0x5ab3e58fa427be1) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 54 0x3bf870cf76eac4)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 59 0x4c09ef0931589e7) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 60 0xb54178c96828b06)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 47 0x5aa0bc64b402) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 59 0x48809ad090104ac)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 59 0x48809ad090104a8) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 53 0x131135ea8cc88b)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 57 0x131135ea8cc89b1) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 54 0x271248a8cc89a6)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 45 0x130237dd5199) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 59 0x4312095ce89cc2f)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 47 0x4c1bdd519911) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 60 0xd4560a8539a5473)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 57 0x1359eb4bb069692) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 60 0x871aeeb79b63d0b)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 59 0x5f0aa4a571cccca) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 60 0xc1a03532ba0ba22)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 59 0x4d669d562838b45) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 60 0xdbf70e7ed5ecaa9)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 59 0x5e2d563fa422593) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 60 0xd5f3446edbf26e9)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 59 0x5f5123eb995b7d8) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 54 0x336b0d5667a4e8)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 59 0x5f0bd8d0a04c7cf) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 60 0x93df49b24820356)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 47 0x5e737a4bd002) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 60 0xc803c8cba61c9bd)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 3 59 0x4c405feb1a39fcf) 7 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 3 59 0x57829ecf1f4f28c)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 59 0x5e615a7f5637cc3) 7 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 3 59 0x715e080e1360b99)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 57 0x127f3b8d26711ef) 7 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 3 60 0xcbb2e717501fd90)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 3 57 0x16bfedee3a53527) 7 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 3 54 0x2b06efa06e2712)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 59 0x5e64f02e22bef5e) 7 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 3 60 0xf793408fdcbd522)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 3 47 0x49f90d994a92) 7 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 3 60 0xf5a464b7069e796)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 59 0x5bd81a778442fde) 7 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 3 58 0x24da8b20493fa38)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 59 0x5bdcc881d2e9b04) 7 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 3 60 0xc9dc2f1e8d6b8ab)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 3 55 0x4c40176b842d21) 7 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 3 59 0x5556b087852e9f4)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 3 59 0x5e6030fda361507) 7 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 3 58 0x2d5d48f107f6b47)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 3 57 0x127bb385ba274d5) 7 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 3 60 0xbd23122b006b92d)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 3 55 0x48809f211c9c28) 7 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 3 60 0xfbc0a2ae31b96b9)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 3 59 0x48cdfd7dba4e218) 7 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 3 60 0xe30fab517bf6c3a)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 3 59 0x5b862431ac46bd1) 7 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 3 60 0xa62835e2d7fb854)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 3 59 0x5afecaef2890270) 7 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 3 60 0xbb7711f353215cd)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 3 59 0x49b0af5ee9c55c3) 7 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 3 58 0x37a52c7699caff7)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 3 59 0x48da640db872012) 7 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 3 59 0x45c1d80419dc1d8)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 3 55 0x5f435dad0a44b3) 7 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 3 58 0x26235ae1724538b)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 3 57 0x134e3f5d71622c1) 7 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 3 54 0x260448a8cd9fa6)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 3 55 0x4c08df66445399) 7 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (Digits.leaf [0, 1])
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 3 47 0x4c08937d9902) 7 59 60 (by decide) frob59 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 59 0x77f0e256ee1e743) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0xcfc180099838c04) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 57 0x1126fbaa2204cad) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x24db2000008850) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 57 0x16df31c6c43970b) (Digits.leaf [1, 0, 1, 0, 1]) (encoded 2 3 0x100001d7244050a9) (encoded 2 3 0xd1000000820000) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 60 0x8cbf43e65378381) (encoded 2 1 0x9739) (encoded 4 4 0x10515054824569bbef9a9296165699b955541) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 3 60 0xfc5fb7abd5949df) (encoded 2 2 0xef5ddbcd) (encoded 8 4 0x24924924248a65b6e5b2592d96db6daf69759ad76d9249236db6d36ca491240201) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 3 59 0x5242097ce89cc2f) (encodedSized 2 3 57 0x145e8152d1cbe3d) (encoded 2 3 0x4a16df9e86b146) (encoded 4 4 0x40000011148541c1117655d254040440411600000000000000040000) (encoded 8 4 0x100004120800000000000008040000000000000040020000904820004a0810a221045144928a240251200) frob6 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 3 55 0x537bce6992edd0) (encodedSized 2 3 58 0x295031cd3cbb6b1) (encoded 2 3 0x90782a9526f27) (encoded 4 4 0x1000000000000000000000000000000000000004000000011190455) (encoded 8 4 0x804124904148a24a0512898096824d441da6a51a71348409a040450011091242209200200000000000) frob10 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 2 F 12 := by
  refine ⟨coprimeStep 2 12 F R12 (encodedSized 2 3 60 0x97632af05239382) (encodedSized 2 3 60 0xb6b760dc3dc5a0e) (encoded 2 3 0x5d78e3ca6875083) (encoded 4 4 0x1000000000010000100000000004400029048004111014000050014005) (encoded 4 4 0x415556a319414004054804a2951241800600100844180011000500000) frob12 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 2 F 15 := by
  refine ⟨coprimeStep 2 15 F R15 (encodedSized 2 3 60 0xbae34ec67fa402d) (encodedSized 2 3 60 0xf3f1d48373f953c) (encoded 2 3 0x64591d28a023293) (encoded 2 3 0x8000017203) (encoded 8 4 0x120a25b4914e24d871164349a2e3b73b6bb14a5cce4cd2ba42da4d44dc0d020a45b44b489208000000048000) frob15 (by decide) (by decide)⟩
theorem coprime20 : FrobCoprime 2 F 20 := by
  refine ⟨coprimeStep 2 20 F R20 (encodedSized 2 3 60 0xe7ee49795d9b9a5) (encodedSized 2 3 59 0x5f9d9af2f300e59) (encoded 2 3 0x37f3e5601c96514) (Digits.leaf []) (encoded 8 4 0x20124949b6932a22924522db08a6da4d289b919cdd8dc8d944a451283619493219288208240201201040000) frob20 (by decide) (by decide)⟩
theorem coprime30 : FrobCoprime 2 F 30 := by
  refine ⟨coprimeStep 2 30 F R30 (encodedSized 2 3 53 0x131135ea8cc889) (encodedSized 2 3 59 0x4c980136f6772a9) (encoded 2 3 0x4cd4d5e315620) (encoded 4 4 0x10410514683834202400020202020500000000404000000) (encoded 8 4 0x4000800008009008820840920920a21400c248211001041040000200200) frob30 (by decide) (by decide)⟩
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
end Factor124

namespace Factor125
def F : Digits := (encodedSized 4 4 71 0x15542a8289555555555555555556aa940141)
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
def R4 : Digits := (encodedSized 4 4 65 0x100114000000000000080000000180190)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 7 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 1 12 0x600660) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 4 70 0x980a2986a2812a2810a1005a49085486a86)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 4 69 0x1851a8250004008524512002891659a9690)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 59 0x18000900684985800126208496a660) R4 8 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 3 63 0x154819411a5661624488944a0a506209) R4 8 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 4 70 0x5096884482161002a25aa0950654559a150)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 4 70 0x46aa96614250918a61658800a514a204266)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 4 69 0x12484962516944156a8a6458046992286a2) R5 8 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 4 69 0x2849a54140a02991400450a2256619a0615) R5 8 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 4 70 0x46989615104629090a12a4809020528a211)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 4 70 0x45658155969112a99084a6985185151a556)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 4 69 0x169a0908006425592a15590510619019069) R6 8 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 4 69 0x106048209024515662629221459851a0852) R6 8 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 4 70 0xa0858494585425152560950666195265016)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 4 70 0x8081401a49918025210115258918459556a)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 4 69 0x1a95091898012aa4211558452a9a0aa9506) R7 8 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 4 69 0x26a82a2a611989210625889890095228804) R7 8 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 4 70 0x6445161aa654410899a1820245599058162)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 4 65 0x2652081494546419204a215a082105414)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 4 69 0x16a0a59586488526026121a8598a4165451) R8 8 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 3 64 0x60a5625a0a0049a9220059169a852819) R8 8 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 4 68 0x42a95422509820aa8290848a0a64a22012)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 4 70 0x4425a9926a6015954654154a8a59a648419)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 4 69 0x1265961aa2a012a55a822a4280609640554) R9 8 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 4 69 0x140012128546419551280526019891a8584) R9 8 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 4 66 0x6291989028498104205a2225160695894)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 4 70 0x85801818194aa5256a82025069042426261)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 4 65 0x18426491518800656a69299a8610166a0) R10 8 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 4 67 0x25510a65628465a00612a681a899856a5a) R10 8 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 4 69 0x120291466150560196128688119998a6064)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 4 70 0x9a6699960041208a459a284226aa4204aa5)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 61 0x1026959a5892a94299952299a10a66a) R11 8 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 4 65 0x22150a48a91948a1a9028911051956440) R11 8 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 4 70 0x491a49818616a69051400a9aa64064a2815)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 4 69 0x219660102045606059196128966a5061825)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 4 67 0x199aa82aa96264aa61a004856624a226aa) R12 8 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 4 67 0x261a1a26956a9a5a62a255146928168422) R12 8 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 4 70 0x5964214265522a1025558a1499041a94a12)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 4 69 0x16692a549a9061866a44a68625914800989)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 4 69 0x1968815086808642024960445a29064a800) R13 8 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 4 68 0x4000125090a4a44916651a52a4488062a2) R13 8 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 4 68 0x512680548908185960899196810a922400)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 4 70 0x6456801658900216128645059a468612045)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 4 69 0x146a92560a255289480184958149009a998) R14 8 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 4 69 0x1a45a14020890081029990459919105655a) R14 8 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 4 70 0x4504aa260218419a84261666044112a5906)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 4 70 0x816999954681698a18218aa08a4a2821962)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 4 65 0x164909028496a85a62858020562684151) R15 8 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 4 67 0x212a400586440209869422545152151689) R15 8 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 4 69 0x1656a9804460a4621a09640422261a41591)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 4 66 0x4689609002501584242a5a4055462a08a)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 4 69 0x1a26888692865602a00016526018656849a) R16 8 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 4 65 0x1a42414086245a9214a50926085944490) R16 8 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 4 69 0x25868448580994a16160014a20559149850)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 4 70 0x89289656a516a109105424208069a448965)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 4 67 0x14614849988a199615a420491240a26808) R17 8 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 4 68 0x869a66802009220641464091806680a5a5) R17 8 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 4 70 0x902616818964494829551655120a162565a)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 4 70 0x680119a8a6026aa8a956966a0069a996160)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 4 67 0x1191006492402288a25a55082904556490) R18 8 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 4 68 0x8a24101642686251254010a41625919965) R18 8 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 4 70 0x984255681895065599882a9129401949410)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 4 70 0x800a806598256a184184664450062a94868)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 4 69 0x1089989066088a6a1a18a49651940615001) R19 8 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 4 69 0x15049a4a2141a2624241240926686195a94) R19 8 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 4 70 0x69a529904a0a9a92864969a5818a5905552)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 4 70 0x8052595a991a60424185240a46888084466)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 4 69 0x125052988184a8a0092a1654a51a2569959) R20 8 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 4 69 0x1699826928a089a1a96442041996a85a491) R20 8 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 4 70 0xa4822151162042965086699a12424440810)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 4 69 0x195590489921815a84a2014a9418a945a06)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 4 69 0x11a58551288922a846682566092595a069a) R21 8 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 4 68 0x41499a219562455a129254514066401999) R21 8 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 4 68 0x512152a5406246180a081522aa21619246)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 4 70 0x8914049542991006081846544249688a644)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 4 69 0x14a8a12541091208492a81146908a482088) R22 8 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 4 69 0x1224501128594a0909a5a91584945989989) R22 8 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 4 70 0x51225848069545029810185411198022260)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 4 70 0x586a4099a15a18905448628a08999929195)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 4 65 0x164a44411a150028941a4219949046480) R23 8 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 4 67 0x1528a018a80529640a1458192948995012) R23 8 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 4 69 0x16180651a4a5189125890a829a508822016)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 4 70 0x898922914298952599a60a8012069918188)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 4 69 0x164a085880596112681811926594898a244) R24 8 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 4 69 0x20184140990250985919101562104244629) R24 8 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 4 69 0x26a51aa69846252a029460a014611262148)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 4 70 0x510102916a94596a18501910842198a8002)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 4 67 0x14a048896216891026286952196a404126) R25 8 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 4 68 0x54851096916a6052a4666295488540a561) R25 8 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 4 70 0xa0516846a88628a8a608402894988928924)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 4 70 0x690649148518a588651a5102086a1666941)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 4 67 0x1210a89164040582250512999104549512) R26 8 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 4 68 0x824851468666a65909222290159548a554) R26 8 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 4 70 0xa96666624820199188495a00a00a1256a15)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 4 70 0xaa825615a6862a80101515a6964440a1806)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 4 69 0x169468915a5802266415a9a496591664119) R27 8 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 4 69 0x1424658aa55904926040222a8456a249416) R27 8 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 4 69 0x1841850455a2580a2a99888414205854092)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 4 69 0x11aa5984405251520584981426044219568)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 4 69 0x150611a12940946444194204a4645a29011) R28 8 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 4 68 0x885254851a889a1a6a699508a241514989) R28 8 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 4 69 0x194491926846152648925a8122862605516)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 4 69 0x10188109100a652164a0191198296885009)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 4 67 0x10699210196904604a24288922545a4894) R29 8 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 4 67 0x154242a1181920a22554411629945a4840) R29 8 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 4 70 0xa591692281569a2154099282989565921a0)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 4 70 0x9a9a869a21208505696621945065806064a)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 4 67 0x122a4a0849224a446215a81a81142856aa) R30 8 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 4 68 0x842001695a2416a81684009822011a2661) R30 8 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 4 68 0x52208291082925402062959a4850289628)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 4 70 0x66a20a8641486a95a2805496a5955221158)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 4 69 0x1426aaa94492a262480418942241a200aa4) R31 8 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 4 69 0x2591149a21912a1426561558021984a6054) R31 8 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 4 69 0x219828a9126a0a540095690502152160219)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 4 70 0x98240a609012021606a2084949800aa68a5)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 4 65 0x16028a84a1545221642a964192048186a) R32 8 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 4 67 0x242862a1a958800aa4a80654a590084442) R32 8 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 4 70 0x46088528a6566684084a4a1a910859a8a52)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 4 70 0x912488554598a1919921185a85641859a62)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 4 67 0x194564845965595218918641a554481456) R33 8 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 4 68 0x52015149550882849aa91a089000155544) R33 8 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 4 67 0x2a42912246a554452a94a8809165a25584)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 4 70 0x54a94955924601a611a6260140609650064)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 4 69 0x1a8224086242151421684816925492890a9) R34 8 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 4 69 0x116812260614449514660a110562a091954) R34 8 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 4 70 0x6905560940610a589009102614554812000)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 4 70 0x8142195926a00205496908a004a0154a416)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 63 0x152882a8884169451164006a40056989) R35 8 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 4 66 0x40066018491640a256aa8a10502128a98) R35 8 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 4 68 0x608590195981960598a566806294a26966)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 4 70 0x5402828914419468a2908886196a8221aa6)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 4 69 0x1198061a806845a00a994a84a4901129519) R36 8 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 4 69 0x1a15a525846459605506926512608414659) R36 8 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 4 70 0x5a8196695409951142952084689149a92a4)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 4 70 0x8899a494949a96620025240a9a46a848290)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 4 65 0x10955286802610a25158a9486288898a5) R37 8 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 4 67 0x29a99866522911a68560098a4aa05a4908) R37 8 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 4 70 0x5a016111521a5220685226844a900294a44)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 4 69 0x2aa06a04049248991060a4946252608181a)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 4 69 0x14119514042616454069a50a28aa6586005) R38 8 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 4 68 0xa5519a880a581459814a29856062955184) R38 8 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 4 70 0xa16289a8196a2664404166609161266690a)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 4 70 0xaa150694890561188186a108848118a5924)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 4 69 0x1400869288848845200aa905894a96a6628) R39 8 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 4 69 0x295a81048a901102048594458295a2a1555) R39 8 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 4 70 0x4445a10a012aa6a6228a025818665a041a9)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 4 70 0x4891aa09a828a8942226984459481a44a11)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 4 69 0x1615a5a09a0a1668466512824600a929808) R40 8 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 4 69 0x224a2682a6409a80225652411922861a481) R40 8 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 4 70 0x5916241441001a2644962a95892a058aa24)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 4 70 0xa6515181a60481265416459612456565924)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 4 69 0x1a422a15854a515aa86184505aa5a1a2481) R41 8 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 4 69 0x214550951a651289a99288a88595526aa20) R41 8 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 4 70 0x40019289899859216144024241a66a59405)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 4 69 0x144a011458664a2266522a01211249a6a69)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 4 69 0x14401080094a858960a1028020622819a66) R42 8 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 4 68 0x55409a898a54a2694569a5a899005a5a52) R42 8 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 4 70 0x44595492654015154a98aa9290aa85aaa6a)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 4 70 0x45188099004212899942a00140a0106040a)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 4 69 0x180141455292a884864161680a0a1686152) R43 8 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 4 69 0x192661154a0a068506a88a54658015a1a88) R43 8 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 4 69 0x189994a4a2aa6a6a1252484526455050a9a)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 4 70 0x59880986440651861444550151561128688)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 4 69 0x1a4a0a996519655862964888a06a1a15501) R44 8 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 4 69 0x1285298594660a2a2000001220459821689) R44 8 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 4 70 0x85221292a585962012208524a6121596196)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 4 70 0xa0626591846a54252a95165185965214186)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 4 67 0x100565a4922444851168469565190089a6) R45 8 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 4 68 0x94090aa95924991a89a5a8208a992a498a) R45 8 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 4 68 0x8694a686599688a1a20552294125412494)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 4 70 0x5028010a19a4129002518a85258662a5581)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 4 69 0x190141a448261684295484aa28a859489a4) R46 8 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 4 69 0x226a442269859912a946611a28942564482) R46 8 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 4 70 0xa2024022848115904126845620852628852)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 4 68 0x50541691096241aa2062a5588852462668)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 4 65 0x195a161a61550aa541466201a02191264) R47 8 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 4 65 0x228a90950882694225868a42045001491) R47 8 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 4 70 0x558219a94288009886a418a808404959158)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 4 70 0x66829122a0615a95189141650a51502a006)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 4 69 0x164690448a29985286286599892a888a49a) R48 8 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 4 69 0x24906220189620226695169116840840251) R48 8 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 4 70 0x652168940698202640510154915aa88aa0a)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 4 69 0x119088102992a69891210259599aa184055)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 4 69 0x15486219980814608994455668a0520254a) R49 8 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 4 68 0x46992088856169604024a6228602241601) R49 8 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 4 70 0xa25541859802a819a218668061628aa9949)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 4 70 0x40918804109180220950a9822a69902005a)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 4 69 0x122512524682a9851a52809aaa226505402) R50 8 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 4 69 0x161991618549a446a968808054595268200) R50 8 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 4 70 0x68018820146291a64459596585946962a46)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 4 69 0x169668188695569aaa14201919888618255)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 4 69 0x165a5891025401aa91906414a96a6511940) R51 8 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 4 68 0xa992984999925514a4608155010056244a) R51 8 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 4 70 0x40645a894905556409129850a180a912a51)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 4 68 0x559008558a826640060480004146186218)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 4 69 0x1129a46212a12426aa206a291024419a609) R52 8 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 4 67 0x1a1489654008695606968a208591655546) R52 8 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 4 70 0x48646409616884a512a11096604422a451a)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 4 68 0x805025a256802498586118480aa698921a)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 4 69 0x182a18281209a5552214640201a91a11416) R53 8 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 4 67 0x240aa91805616a119a95a15845550a1260) R53 8 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 4 70 0x462166aa11986488455826548569805198a)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 4 69 0x22a994a58612818a26a1a182050a8495015)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 4 69 0x19845a0404018462216554116a6a0220154) R54 8 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 4 68 0x922519949248a50495964a22a961100a68) R54 8 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 4 70 0x85aa910a1666145590a91a0980888246212)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 4 69 0x22a46651190142086119a88849826484680)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 4 69 0x1a845224506655426206261aa0428255999) R55 8 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 4 68 0x965165660a221a9a800a84a114aa81a621) R55 8 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (encodedSized 4 4 70 0x84994650664aa52a4605aa4081041652a08)
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 4 68 0x990aa8a650aa6852456866168aa0405595)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 4 69 0x192588566a698244aaa542589a206aa9048) R56 8 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 4 67 0x15a991094605a8611064826244a2802502) R56 8 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
def R58 : Digits := (encodedSized 4 4 70 0x8929a1a6409814611495999066a21504864)
theorem u58 : PowerClaim 3 F R57 1 R57 := powOneStep 3 _ _
def r58_2 : Digits := (encodedSized 4 4 70 0x9584a81a089025005655589620448a62900)
theorem p58_2 : PowerClaim 3 F R57 2 r58_2 := by
  exact mulStep 3 F R57 R57 r58_2 (encodedSized 4 4 69 0x1984a56a0250a5229045964096198052a10) R57 8 1 1 2 (by decide) u58 u58 (by decide)
theorem p58_3 : PowerClaim 3 F R57 3 R58 := by
  exact mulStep 3 F r58_2 R57 R58 (encodedSized 4 4 69 0x1689269665595918a9486aa624a95611198) R57 8 2 1 3 (by decide) p58_2 u58 (by decide)
theorem frob58 : FrobClaim 3 F 58 R58 :=
  powerStepAt 3 F R57 R58 57 58 (by decide) frob57 p58_3
def R59 : Digits := (encodedSized 4 4 70 0x56a5481a68912606085a4804449146a1622)
theorem u59 : PowerClaim 3 F R58 1 R58 := powOneStep 3 _ _
def r59_2 : Digits := (encodedSized 4 4 70 0x5806a18600994242a644520a56492a25208)
theorem p59_2 : PowerClaim 3 F R58 2 r59_2 := by
  exact mulStep 3 F R58 R58 r59_2 (encodedSized 4 4 69 0x1a89a0a016914220001909aa8221a922854) R58 8 1 1 2 (by decide) u59 u59 (by decide)
theorem p59_3 : PowerClaim 3 F R58 3 R59 := by
  exact mulStep 3 F r59_2 R58 R59 (encodedSized 4 4 69 0x2129a8912501a48284281a2922a01045601) R58 8 2 1 3 (by decide) p59_2 u59 (by decide)
theorem frob59 : FrobClaim 3 F 59 R59 :=
  powerStepAt 3 F R58 R59 58 59 (by decide) frob58 p59_3
def R60 : Digits := (encodedSized 4 4 69 0x182800066a151912a40a585550225a82a55)
theorem u60 : PowerClaim 3 F R59 1 R59 := powOneStep 3 _ _
def r60_2 : Digits := (encodedSized 4 4 70 0xa4a0a289640106199892484062119065110)
theorem p60_2 : PowerClaim 3 F R59 2 r60_2 := by
  exact mulStep 3 F R59 R59 r60_2 (encodedSized 4 4 69 0x1500186a0646496552065484a8842492191) R59 8 1 1 2 (by decide) u60 u60 (by decide)
theorem p60_3 : PowerClaim 3 F R59 3 R60 := by
  exact mulStep 3 F r60_2 R59 R60 (encodedSized 4 4 69 0x299086146a1569a9989565902609951851a) R59 8 2 1 3 (by decide) p60_2 u60 (by decide)
theorem frob60 : FrobClaim 3 F 60 R60 :=
  powerStepAt 3 F R59 R60 59 60 (by decide) frob59 p60_3
def R61 : Digits := (encodedSized 4 4 69 0x20486525068a64a4806aa1a95485186a99a)
theorem u61 : PowerClaim 3 F R60 1 R60 := powOneStep 3 _ _
def r61_2 : Digits := (encodedSized 4 4 70 0xa112a9290564490a915086aa25445aa6224)
theorem p61_2 : PowerClaim 3 F R60 2 r61_2 := by
  exact mulStep 3 F R60 R60 r61_2 (encodedSized 4 4 67 0x1098600851245a5661a285494008569815) R60 8 1 1 2 (by decide) u61 u61 (by decide)
theorem p61_3 : PowerClaim 3 F R60 3 R61 := by
  exact mulStep 3 F r61_2 R60 R61 (encodedSized 4 4 68 0x948a51014658a98044208a421569018129) R60 8 2 1 3 (by decide) p61_2 u61 (by decide)
theorem frob61 : FrobClaim 3 F 61 R61 :=
  powerStepAt 3 F R60 R61 60 61 (by decide) frob60 p61_3
def R62 : Digits := (encodedSized 4 4 70 0x508112409a04aa52a154a40a592465a1140)
theorem u62 : PowerClaim 3 F R61 1 R61 := powOneStep 3 _ _
def r62_2 : Digits := (encodedSized 4 4 70 0x4014024a4a656095268959590584a246408)
theorem p62_2 : PowerClaim 3 F R61 2 r62_2 := by
  exact mulStep 3 F R61 R61 r62_2 (encodedSized 4 4 67 0x1868862a585800a0a1a114a8291a6114a1) R61 8 1 1 2 (by decide) u62 u62 (by decide)
theorem p62_3 : PowerClaim 3 F R61 3 R62 := by
  exact mulStep 3 F r62_2 R61 R62 (encodedSized 4 4 68 0x919052a115a1280964a050114118059a54) R61 8 2 1 3 (by decide) p62_2 u62 (by decide)
theorem frob62 : FrobClaim 3 F 62 R62 :=
  powerStepAt 3 F R61 R62 61 62 (by decide) frob61 p62_3
def R63 : Digits := (encodedSized 4 4 67 0x2951a6216458202669a4a5009166a9a958)
theorem u63 : PowerClaim 3 F R62 1 R62 := powOneStep 3 _ _
def r63_2 : Digits := (encodedSized 4 4 70 0x8154526462a4580891121542504a92a804a)
theorem p63_2 : PowerClaim 3 F R62 2 r63_2 := by
  exact mulStep 3 F R62 R62 r63_2 (encodedSized 4 4 69 0x169018998956896929a92099860a5424945) R62 8 1 1 2 (by decide) u63 u63 (by decide)
theorem p63_3 : PowerClaim 3 F R62 3 R63 := by
  exact mulStep 3 F r63_2 R62 R63 (encodedSized 4 4 69 0x216a15104655862511940906a4591015264) R62 8 2 1 3 (by decide) p63_2 u63 (by decide)
theorem frob63 : FrobClaim 3 F 63 R63 :=
  powerStepAt 3 F R62 R63 62 63 (by decide) frob62 p63_3
def R64 : Digits := (encodedSized 4 4 70 0x4642885966691688810a4186242a48519a2)
theorem u64 : PowerClaim 3 F R63 1 R63 := powOneStep 3 _ _
def r64_2 : Digits := (encodedSized 4 4 69 0x2625555982850501081041625980a688aa6)
theorem p64_2 : PowerClaim 3 F R63 2 r64_2 := by
  exact mulStep 3 F R63 R63 r64_2 (encodedSized 4 3 63 0x14128282a011616906918219141aa069) R63 8 1 1 2 (by decide) u64 u64 (by decide)
theorem p64_3 : PowerClaim 3 F R63 3 R64 := by
  exact mulStep 3 F r64_2 R63 R64 (encodedSized 4 4 65 0x1aa251041629192a156891996a54a0865) R63 8 2 1 3 (by decide) p64_2 u64 (by decide)
theorem frob64 : FrobClaim 3 F 64 R64 :=
  powerStepAt 3 F R63 R64 63 64 (by decide) frob63 p64_3
def R65 : Digits := (encodedSized 4 4 68 0x448a84291a14a681104406094a2a0596a4)
theorem u65 : PowerClaim 3 F R64 1 R64 := powOneStep 3 _ _
def r65_2 : Digits := (encodedSized 4 4 70 0x56189a696589a9a68592a041a918a5a2a80)
theorem p65_2 : PowerClaim 3 F R64 2 r65_2 := by
  exact mulStep 3 F R64 R64 r65_2 (encodedSized 4 4 69 0x1aa441a00680a8504a2980a9296510182a1) R64 8 1 1 2 (by decide) u65 u65 (by decide)
theorem p65_3 : PowerClaim 3 F R64 3 R65 := by
  exact mulStep 3 F r65_2 R64 R65 (encodedSized 4 4 69 0x112a5162204646619255a02a95026912498) R64 8 2 1 3 (by decide) p65_2 u65 (by decide)
theorem frob65 : FrobClaim 3 F 65 R65 :=
  powerStepAt 3 F R64 R65 64 65 (by decide) frob64 p65_3
def R66 : Digits := (encodedSized 4 4 70 0x8a6821a88041641452565910852990a6901)
theorem u66 : PowerClaim 3 F R65 1 R65 := powOneStep 3 _ _
def r66_2 : Digits := (encodedSized 4 4 70 0x59a84685546a6522449a29456a1508a2568)
theorem p66_2 : PowerClaim 3 F R65 2 r66_2 := by
  exact mulStep 3 F R65 R65 r66_2 (encodedSized 4 4 65 0x1a6466941082966498262956806849824) R65 8 1 1 2 (by decide) u66 u66 (by decide)
theorem p66_3 : PowerClaim 3 F R65 3 R66 := by
  exact mulStep 3 F r66_2 R65 R66 (encodedSized 4 4 67 0x12985a01044a9a905626a91a6854084462) R65 8 2 1 3 (by decide) p66_2 u66 (by decide)
theorem frob66 : FrobClaim 3 F 66 R66 :=
  powerStepAt 3 F R65 R66 65 66 (by decide) frob65 p66_3
def R67 : Digits := (encodedSized 4 4 70 0x9181106a41285199040185616a885128611)
theorem u67 : PowerClaim 3 F R66 1 R66 := powOneStep 3 _ _
def r67_2 : Digits := (encodedSized 4 4 70 0x598212829109662990501a2964292595a44)
theorem p67_2 : PowerClaim 3 F R66 2 r67_2 := by
  exact mulStep 3 F R66 R66 r67_2 (encodedSized 4 4 69 0x1a096a8229a9296689028a2809699612049) R66 8 1 1 2 (by decide) u67 u67 (by decide)
theorem p67_3 : PowerClaim 3 F R66 3 R67 := by
  exact mulStep 3 F r67_2 R66 R67 (encodedSized 4 4 69 0x2126225a24216159a481a19681a0a1228a6) R66 8 2 1 3 (by decide) p67_2 u67 (by decide)
theorem frob67 : FrobClaim 3 F 67 R67 :=
  powerStepAt 3 F R66 R67 66 67 (by decide) frob66 p67_3
def R68 : Digits := (encodedSized 4 4 70 0x4a928820a1a10a2a8480424516a62502052)
theorem u68 : PowerClaim 3 F R67 1 R67 := powOneStep 3 _ _
def r68_2 : Digits := (encodedSized 4 4 70 0x882122909224851a5286569252492598465)
theorem p68_2 : PowerClaim 3 F R67 2 r68_2 := by
  exact mulStep 3 F R67 R67 r68_2 (encodedSized 4 4 69 0x10016420259604a155196690906154aa888) R67 8 1 1 2 (by decide) u68 u68 (by decide)
theorem p68_3 : PowerClaim 3 F R67 3 R68 := by
  exact mulStep 3 F r68_2 R67 R68 (encodedSized 4 4 69 0x1609a65201a092692a150466814109029a6) R67 8 2 1 3 (by decide) p68_2 u68 (by decide)
theorem frob68 : FrobClaim 3 F 68 R68 :=
  powerStepAt 3 F R67 R68 67 68 (by decide) frob67 p68_3
def R69 : Digits := (encodedSized 4 4 67 0x2129a2055a224885181698525692002044)
theorem u69 : PowerClaim 3 F R68 1 R68 := powOneStep 3 _ _
def r69_2 : Digits := (encodedSized 4 4 70 0xa115988040441544a0988049a6855a48a41)
theorem p69_2 : PowerClaim 3 F R68 2 r69_2 := by
  exact mulStep 3 F R68 R68 r69_2 (encodedSized 4 4 69 0x19181a1810a486059a818248a621998aa10) R68 8 1 1 2 (by decide) u69 u69 (by decide)
theorem p69_3 : PowerClaim 3 F R68 3 R69 := by
  exact mulStep 3 F r69_2 R68 R69 (encodedSized 4 4 69 0x22a55559256a2a05a85921505942640a81a) R68 8 2 1 3 (by decide) p69_2 u69 (by decide)
theorem frob69 : FrobClaim 3 F 69 R69 :=
  powerStepAt 3 F R68 R69 68 69 (by decide) frob68 p69_3
def R70 : Digits := (Digits.leaf [0, 1])
theorem u70 : PowerClaim 3 F R69 1 R69 := powOneStep 3 _ _
def r70_2 : Digits := (encodedSized 4 4 70 0x820082841416a6a29412510408599288250)
theorem p70_2 : PowerClaim 3 F R69 2 r70_2 := by
  exact mulStep 3 F R69 R69 r70_2 (encodedSized 4 3 63 0x198918846a16aa0242155a9125202080) R69 8 1 1 2 (by decide) u70 u70 (by decide)
theorem p70_3 : PowerClaim 3 F R69 3 R70 := by
  exact mulStep 3 F r70_2 R69 R70 (encodedSized 4 4 66 0x6a22468954a525a91184699a485158648) R69 8 2 1 3 (by decide) p70_2 u70 (by decide)
theorem frob70 : FrobClaim 3 F 70 R70 :=
  powerStepAt 3 F R69 R70 69 70 (by decide) frob69 p70_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 4 70 0x429081a6286186186186186186105a82269) (Digits.leaf [2, 2, 1]) (encoded 4 4 0x5500ae021451451451451451452be9400001) (encoded 4 3 0x100000000000000000000000008450) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 4 69 0x2aa10099482856960141a8285695a851a58) (encoded 4 0 0x8012) (encoded 4 4 0x115407a808850550515554050955640800001) (encoded 2 4 0x20000000000000064) frob2 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 3 F 5 := by
  refine ⟨coprimeStep 3 5 F R5 (encodedSized 4 4 70 0x980a2986a2812a2810a1005a49085486a82) (encodedSized 4 4 68 0x96a00216151026844862a0095128048520) (encoded 4 4 0x10191208a2629164456564585616182852) (encoded 16 5 0x100000000000000130000000130212220013161003102222236734624113626872876564575524634701454642522232223432121223111123001000000001001) (encoded 8 5 0x12924902a445180b4000092800c0002400008008000000000000000000000000000000000000000000000000000008442608040) frob5 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 3 F 7 := by
  refine ⟨coprimeStep 3 7 F R7 (encodedSized 4 4 70 0x46989615104629090a12a4809020528a219) (encodedSized 4 4 69 0x25189a69a20649a61258544449a926aa590) (encoded 4 4 0xaa089a45a9a968a26899006a9956119592) (encoded 16 5 0x111000000121000020232131542552434524624325533876465438896aa592636336253664458476573434233013021001002054334311200000000000000000000000001) (encoded 8 5 0x480030c820000000000000000000000000000000000000000000000000000000100a05000000000000048b4a4723449000) frob7 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 3 F 10 := by
  refine ⟨coprimeStep 3 10 F R10 (encodedSized 4 4 68 0x42a95422509820aa8290848a0a64a2201a) (encodedSized 4 4 70 0x5a5a16a261124050899a464041a5509001a) (encoded 4 4 0x1194598a499a10648a9962448886555a68) (encoded 16 4 0x100000001122002332010130020000132031742044223034915673256744296959570323683125748332301432014342324224442122121000000210000) (encoded 8 5 0x2da6c901c201000000001000000200008000000000000000000000000000000000000000001000000000000000291000291) frob10 (by decide) (by decide)⟩
theorem coprime14 : FrobCoprime 3 F 14 := by
  refine ⟨coprimeStep 3 14 F R14 (encodedSized 4 4 70 0x5964214265522a1025558a1499041a94a1a) (encodedSized 4 4 70 0x84404545441921226a642958a1516064496) (encoded 4 4 0x20656a940459040051a999095aa96006440) (encoded 16 5 0x132333353125445624230424140012002121114220402152774073448576500300000100000000000000000000000000000012000000000000000000000000000000) (encoded 8 5 0x10000000000000000002000080110000000800000000000000504c9600264da461164b2406d460200a4546e229133692465b491) frob14 (by decide) (by decide)⟩
theorem coprime35 : FrobCoprime 3 F 35 := by
  refine ⟨coprimeStep 3 35 F R35 (encodedSized 4 4 67 0x2a42912246a554452a94a8809165a25580) (encodedSized 4 4 70 0x412094a659980985824995a524602118625) (encoded 4 4 0x81922aa100225965a98842a5996465102) (encoded 8 5 0x2002412900080802080030014400442002400a03324e84712180000006092426db4c300100a21905b090000000000000001) (encoded 4 5 0x40000418902c0900048250880000000136b5500000000949000400011ea769800) frob35 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 70 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 70 (by decide) (by decide) (by decide) R70 frob70 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 35 at hle
  change d ∣ 70 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he7 : d = 7
  · subst d; exact coprime7
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he14 : d = 14
  · subst d; exact coprime14
  by_cases he35 : d = 35
  · subst d; exact coprime35
  interval_cases d <;> norm_num at *
end Factor125

namespace Factor126
def F : Digits := (encodedSized 4 1 16 0x4619221a)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 3 F 0 R0 := rootStep 3 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem u1 : PowerClaim 3 F R0 1 R0 := powOneStep 3 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 3 F R0 2 r1_2 := by
  exact mulStep 3 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
theorem p1_3 : PowerClaim 3 F R0 3 R1 := by
  exact mulStep 3 F r1_2 R0 R1 (Digits.leaf []) R0 4 2 1 3 (by decide) p1_2 u1 (by decide)
theorem frob1 : FrobClaim 3 F 1 R1 :=
  powerStepAt 3 F R0 R1 0 1 (by decide) frob0 p1_3
def R2 : Digits := (encodedSized 2 1 10 0x200)
theorem u2 : PowerClaim 3 F R1 1 R1 := powOneStep 3 _ _
def r2_2 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p2_2 : PowerClaim 3 F R1 2 r2_2 := by
  exact mulStep 3 F R1 R1 r2_2 (Digits.leaf []) R1 4 1 1 2 (by decide) u2 u2 (by decide)
theorem p2_3 : PowerClaim 3 F R1 3 R2 := by
  exact mulStep 3 F r2_2 R1 R2 (Digits.leaf []) R1 4 2 1 3 (by decide) p2_2 u2 (by decide)
theorem frob2 : FrobClaim 3 F 2 R2 :=
  powerStepAt 3 F R1 R2 1 2 (by decide) frob1 p2_3
def R3 : Digits := (encodedSized 4 1 15 0x19aa6456)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 4 1 15 0x12121691)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf [1, 2, 0, 1]) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (encodedSized 4 1 9 0x1149a) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 1 14 0xa595662)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 1 11 0x11a518)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 1 14 0x5a0652a) R3 5 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 1 10 0x66442) R3 5 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 1 13 0x2656880)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 1 14 0x9191545)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 1 12 0x659844) R4 5 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 1 12 0x409561) R4 5 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 1 15 0x21005266)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 1 15 0x19051510)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 1 10 0x5a090) R5 5 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 1 12 0xa4296a) R5 5 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 1 14 0x592aa12)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 1 15 0x18266a08)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 1 14 0x415410a) R6 5 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 1 14 0x9826852) R6 5 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 1 15 0x108580a2)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 1 14 0x6952821)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 1 12 0x664290) R7 5 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 1 12 0x480880) R7 5 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 1 15 0x24969652)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 1 15 0x244a1654)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 1 14 0x4a592aa) R8 5 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 1 14 0x948282a) R8 5 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 1 15 0x2a824901)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 1 15 0x2062602a)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 1 14 0x5205195) R9 5 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 1 14 0x6a45418) R9 5 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 1 15 0x29140584)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 1 13 0x1922aa8)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 1 14 0x680a552) R10 5 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 1 12 0x814128) R10 5 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 1 15 0x24915244)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 1 15 0x16818128)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 1 14 0x6428228) R11 5 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 1 14 0x9905104) R11 5 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 1 15 0x28646196)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 1 15 0x2058a841)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 1 14 0x5226a99) R12 5 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 1 14 0x6a98526) R12 5 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 1 15 0x1a188a60)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 1 13 0x1509896)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 1 14 0x60a8599) R13 5 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 1 12 0x999062) R13 5 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (Digits.leaf [0, 1])
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 1 15 0x2290801a)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 1 14 0x560a802) R14 5 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 1 14 0x95a5214) R14 5 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 1 13 0x12a1519) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 4 1 0x4944450) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 1 15 0x19aa6452) (encodedSized 4 1 13 0x21a4892) (encoded 4 1 0x948460) (Digits.leaf [0, 0, 0, 0, 1]) (encoded 8 2 0x829a55451b0d2010001) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 3 F 5 := by
  refine ⟨coprimeStep 3 5 F R5 (encodedSized 4 1 13 0x2656888) (encodedSized 4 1 15 0x22061089) (encoded 4 1 0x644241) (encoded 4 2 0x200100401) (encoded 4 2 0x120628d8486010) frob5 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 15 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 15 (by decide) (by decide) (by decide) R15 frob15 (by rfl)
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
end Factor126
