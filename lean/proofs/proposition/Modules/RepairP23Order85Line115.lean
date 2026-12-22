import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP23Order85Line115
def F : Digits := (encodedSized 32 1 12 0xc0539142d3250b)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 23 F 0 R0 := rootStep 23 _
def R1 : Digits := (encodedSized 32 1 10 0x2435294c221e1)
theorem u1 : PowerClaim 23 F R0 1 R0 := powOneStep 23 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 23 F R0 2 r1_2 := by
  exact mulStep 23 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 23 F R0 4 r1_4 := by
  exact mulStep 23 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 4 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 23 F R0 5 r1_5 := by
  exact mulStep 23 F r1_4 R0 r1_5 (Digits.leaf []) R0 4 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 23 F R0 10 r1_10 := by
  exact mulStep 23 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 4 5 5 10 (by decide) p1_5 p1_5 (by decide)
def r1_11 : Digits := (encodedSized 32 1 11 0x1ea42caca8b9ec)
theorem p1_11 : PowerClaim 23 F R0 11 r1_11 := by
  exact mulStep 23 F r1_10 R0 r1_11 (Digits.leaf [1]) R0 4 10 1 11 (by decide) p1_10 u1 (by decide)
def r1_22 : Digits := (encodedSized 32 1 11 0x9369028c7c068)
theorem p1_22 : PowerClaim 23 F R0 22 r1_22 := by
  exact mulStep 23 F r1_11 r1_11 r1_22 (encodedSized 32 1 10 0x70282448b624) R0 5 11 11 22 (by decide) p1_11 p1_11 (by decide)
theorem p1_23 : PowerClaim 23 F R0 23 R1 := by
  exact mulStep 23 F r1_22 R0 R1 (Digits.leaf [2]) R0 4 22 1 23 (by decide) p1_22 u1 (by decide)
theorem frob1 : FrobClaim 23 F 1 R1 :=
  powerStepAt 23 F R0 R1 0 1 (by decide) frob0 p1_23
def R2 : Digits := (encodedSized 32 1 11 0x32699c8b6014f6)
theorem u2 : PowerClaim 23 F R1 1 R1 := powOneStep 23 _ _
def r2_2 : Digits := (encodedSized 32 1 11 0xa4dab5ab68d66)
theorem p2_2 : PowerClaim 23 F R1 2 r2_2 := by
  exact mulStep 23 F R1 R1 r2_2 (Digits.leaf [10, 7, 0, 6, 0, 0, 7, 2]) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 32 1 11 0x60c3510f01eb2)
theorem p2_4 : PowerClaim 23 F R1 4 r2_4 := by
  exact mulStep 23 F r2_2 r2_2 r2_4 (encodedSized 32 1 10 0x88504829bcea) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 32 1 11 0x9a6ab1f64d435)
theorem p2_5 : PowerClaim 23 F R1 5 r2_5 := by
  exact mulStep 23 F r2_4 R1 r2_5 (encodedSized 32 1 9 0x121990901ec6) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 32 1 11 0x358150a501ca69)
theorem p2_10 : PowerClaim 23 F R1 10 r2_10 := by
  exact mulStep 23 F r2_5 r2_5 r2_10 (encodedSized 32 1 10 0x8b4d654956ca) R1 5 5 5 10 (by decide) p2_5 p2_5 (by decide)
def r2_11 : Digits := (encodedSized 32 1 11 0x3e4f9c2c662547)
theorem p2_11 : PowerClaim 23 F R1 11 r2_11 := by
  exact mulStep 23 F r2_10 R1 r2_11 (encodedSized 32 1 9 0x43c92a21213) R1 5 10 1 11 (by decide) p2_10 u2 (by decide)
def r2_22 : Digits := (encodedSized 32 1 11 0x1969819a489a23)
theorem p2_22 : PowerClaim 23 F R1 22 r2_22 := by
  exact mulStep 23 F r2_11 r2_11 r2_22 (encodedSized 32 1 10 0x256958ca644e0) R1 5 11 11 22 (by decide) p2_11 p2_11 (by decide)
theorem p2_23 : PowerClaim 23 F R1 23 R2 := by
  exact mulStep 23 F r2_22 R1 R2 (encodedSized 32 1 9 0x103300d74def) R1 5 22 1 23 (by decide) p2_22 u2 (by decide)
theorem frob2 : FrobClaim 23 F 2 R2 :=
  powerStepAt 23 F R1 R2 1 2 (by decide) frob1 p2_23
def R3 : Digits := (encodedSized 32 1 11 0x4c27a924d61492)
theorem u3 : PowerClaim 23 F R2 1 R2 := powOneStep 23 _ _
def r3_2 : Digits := (encodedSized 32 1 11 0x5947949cfa0503)
theorem p3_2 : PowerClaim 23 F R2 2 r3_2 := by
  exact mulStep 23 F R2 R2 r3_2 (encodedSized 32 1 10 0xcf1a2426da04) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 32 1 11 0x2ac54b2069be71)
theorem p3_4 : PowerClaim 23 F R2 4 r3_4 := by
  exact mulStep 23 F r3_2 r3_2 r3_4 (encodedSized 32 1 10 0x2a841e792dd0) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 32 1 11 0x59818bdc68ce2a)
theorem p3_5 : PowerClaim 23 F R2 5 r3_5 := by
  exact mulStep 23 F r3_4 R2 r3_5 (encodedSized 32 1 10 0xa613c924cd08) R2 5 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 32 1 11 0x2996098d5b31ec)
theorem p3_10 : PowerClaim 23 F R2 10 r3_10 := by
  exact mulStep 23 F r3_5 r3_5 r3_10 (encodedSized 32 1 10 0x26ab88f980e8) R2 5 5 5 10 (by decide) p3_5 p3_5 (by decide)
def r3_11 : Digits := (encodedSized 32 1 11 0x4521accefab9c9)
theorem p3_11 : PowerClaim 23 F R2 11 r3_11 := by
  exact mulStep 23 F r3_10 R2 r3_11 (encodedSized 32 1 10 0xa123e455c553) R2 5 10 1 11 (by decide) p3_10 u3 (by decide)
def r3_22 : Digits := (encodedSized 32 1 11 0x2c87159b07a969)
theorem p3_22 : PowerClaim 23 F R2 22 r3_22 := by
  exact mulStep 23 F r3_11 r3_11 r3_22 (encodedSized 32 1 10 0x1a682841b0e91) R2 5 11 11 22 (by decide) p3_11 p3_11 (by decide)
theorem p3_23 : PowerClaim 23 F R2 23 R3 := by
  exact mulStep 23 F r3_22 R2 R3 (encodedSized 32 1 10 0x228298c621528) R2 5 22 1 23 (by decide) p3_22 u3 (by decide)
theorem frob3 : FrobClaim 23 F 3 R3 :=
  powerStepAt 23 F R2 R3 2 3 (by decide) frob2 p3_23
def R4 : Digits := (encodedSized 32 1 11 0xa0611150a30cf)
theorem u4 : PowerClaim 23 F R3 1 R3 := powOneStep 23 _ _
def r4_2 : Digits := (encodedSized 32 1 11 0x4e6aa20937b609)
theorem p4_2 : PowerClaim 23 F R3 2 r4_2 := by
  exact mulStep 23 F R3 R3 r4_2 (encodedSized 32 1 10 0x20ca0ce80c9ce) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 32 1 11 0x48f55dad67d82a)
theorem p4_4 : PowerClaim 23 F R3 4 r4_4 := by
  exact mulStep 23 F r4_2 r4_2 r4_4 (encodedSized 32 1 10 0x2067a5b39a0d3) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 32 1 11 0x55031452a6aed1)
theorem p4_5 : PowerClaim 23 F R3 5 r4_5 := by
  exact mulStep 23 F r4_4 R3 r4_5 (encodedSized 32 1 10 0x28fb29e900853) R3 5 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 32 1 11 0xd248096411d70)
theorem p4_10 : PowerClaim 23 F R3 10 r4_10 := by
  exact mulStep 23 F r4_5 r4_5 r4_10 (encodedSized 32 1 10 0x9383c9188846) R3 5 5 5 10 (by decide) p4_5 p4_5 (by decide)
def r4_11 : Digits := (encodedSized 32 1 11 0x1463902968b00f)
theorem p4_11 : PowerClaim 23 F R3 11 r4_11 := by
  exact mulStep 23 F r4_10 R3 r4_11 (encodedSized 32 1 10 0x1750984191926) R3 5 10 1 11 (by decide) p4_10 u4 (by decide)
def r4_22 : Digits := (encodedSized 32 1 11 0x40830315068525)
theorem p4_22 : PowerClaim 23 F R3 22 r4_22 := by
  exact mulStep 23 F r4_11 r4_11 r4_22 (encodedSized 32 1 10 0x55ab00393614) R3 5 11 11 22 (by decide) p4_11 p4_11 (by decide)
theorem p4_23 : PowerClaim 23 F R3 23 R4 := by
  exact mulStep 23 F r4_22 R3 R4 (encodedSized 32 1 10 0xac8d9f45a10b) R3 5 22 1 23 (by decide) p4_22 u4 (by decide)
theorem frob4 : FrobClaim 23 F 4 R4 :=
  powerStepAt 23 F R3 R4 3 4 (by decide) frob3 p4_23
def R5 : Digits := (encodedSized 32 1 11 0x266362c32a31eb)
theorem u5 : PowerClaim 23 F R4 1 R4 := powOneStep 23 _ _
def r5_2 : Digits := (encodedSized 32 1 11 0x1e902229280411)
theorem p5_2 : PowerClaim 23 F R4 2 r5_2 := by
  exact mulStep 23 F R4 R4 r5_2 (encodedSized 32 1 10 0x80991721a6d5) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 32 1 11 0x1d64a0a55aa08e)
theorem p5_4 : PowerClaim 23 F R4 4 r5_4 := by
  exact mulStep 23 F r5_2 r5_2 r5_4 (encodedSized 32 1 10 0x625da07b0e22) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 32 1 11 0x45a36824a8ac56)
theorem p5_5 : PowerClaim 23 F R4 5 r5_5 := by
  exact mulStep 23 F r5_4 R4 r5_5 (encodedSized 32 1 10 0x1c22ca281584f) R4 5 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 32 1 11 0x186d850d4258f1)
theorem p5_10 : PowerClaim 23 F R4 10 r5_10 := by
  exact mulStep 23 F r5_5 r5_5 r5_10 (encodedSized 32 1 10 0x1a4a3865100a9) R4 5 5 5 10 (by decide) p5_5 p5_5 (by decide)
def r5_11 : Digits := (encodedSized 32 1 11 0x4cafa00a692d66)
theorem p5_11 : PowerClaim 23 F R4 11 r5_11 := by
  exact mulStep 23 F r5_10 R4 r5_11 (encodedSized 32 1 10 0x182409562ad88) R4 5 10 1 11 (by decide) p5_10 u5 (by decide)
def r5_22 : Digits := (encodedSized 32 1 11 0x2530249ab41ec7)
theorem p5_22 : PowerClaim 23 F R4 22 r5_22 := by
  exact mulStep 23 F r5_11 r5_11 r5_22 (encodedSized 32 1 10 0x2034cd72ab84b) R4 5 11 11 22 (by decide) p5_11 p5_11 (by decide)
theorem p5_23 : PowerClaim 23 F R4 23 R5 := by
  exact mulStep 23 F r5_22 R4 R5 (encodedSized 32 1 10 0x24c11e7214893) R4 5 22 1 23 (by decide) p5_22 u5 (by decide)
theorem frob5 : FrobClaim 23 F 5 R5 :=
  powerStepAt 23 F R4 R5 4 5 (by decide) frob4 p5_23
def R6 : Digits := (encodedSized 32 1 11 0x558b51e48830d3)
theorem u6 : PowerClaim 23 F R5 1 R5 := powOneStep 23 _ _
def r6_2 : Digits := (encodedSized 32 1 11 0x10225548d99ea6)
theorem p6_2 : PowerClaim 23 F R5 2 r6_2 := by
  exact mulStep 23 F R5 R5 r6_2 (encodedSized 32 1 10 0x18c7daa429060) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 32 1 11 0x312b481a632e56)
theorem p6_4 : PowerClaim 23 F R5 4 r6_4 := by
  exact mulStep 23 F r6_2 r6_2 r6_4 (encodedSized 32 1 10 0x205a09b351092) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 32 1 11 0x481314c52786b6)
theorem p6_5 : PowerClaim 23 F R5 5 r6_5 := by
  exact mulStep 23 F r6_4 R5 r6_5 (encodedSized 32 1 10 0x2070b1b658274) R5 5 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 32 1 11 0x3ecf5ba96931f2)
theorem p6_10 : PowerClaim 23 F R5 10 r6_10 := by
  exact mulStep 23 F r6_5 r6_5 r6_10 (encodedSized 32 1 10 0x4e986d6815cb) R5 5 5 5 10 (by decide) p6_5 p6_5 (by decide)
def r6_11 : Digits := (encodedSized 32 1 11 0xda85427661dae)
theorem p6_11 : PowerClaim 23 F R5 11 r6_11 := by
  exact mulStep 23 F r6_10 R5 r6_11 (encodedSized 32 1 10 0x282a49c21bce0) R5 5 10 1 11 (by decide) p6_10 u6 (by decide)
def r6_22 : Digits := (encodedSized 32 1 11 0x4cc9028356ac51)
theorem p6_22 : PowerClaim 23 F R5 22 r6_22 := by
  exact mulStep 23 F r6_11 r6_11 r6_22 (encodedSized 32 1 10 0x1236d4030c16a) R5 5 11 11 22 (by decide) p6_11 p6_11 (by decide)
theorem p6_23 : PowerClaim 23 F R5 23 R6 := by
  exact mulStep 23 F r6_22 R5 R6 (encodedSized 32 1 10 0x142835308a209) R5 5 22 1 23 (by decide) p6_22 u6 (by decide)
theorem frob6 : FrobClaim 23 F 6 R6 :=
  powerStepAt 23 F R5 R6 5 6 (by decide) frob5 p6_23
def R7 : Digits := (encodedSized 32 1 11 0x162c7bec229495)
theorem u7 : PowerClaim 23 F R6 1 R6 := powOneStep 23 _ _
def r7_2 : Digits := (encodedSized 32 1 11 0x4a4a3d50319d8d)
theorem p7_2 : PowerClaim 23 F R6 2 r7_2 := by
  exact mulStep 23 F R6 R6 r7_2 (encodedSized 32 1 10 0x83ab4018cc31) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 32 1 11 0x2e038c8c718129)
theorem p7_4 : PowerClaim 23 F R6 4 r7_4 := by
  exact mulStep 23 F r7_2 r7_2 r7_4 (encodedSized 32 1 10 0x520c1893d422) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 32 1 11 0x5e2681637c9ec)
theorem p7_5 : PowerClaim 23 F R6 5 r7_5 := by
  exact mulStep 23 F r7_4 R6 r7_5 (encodedSized 32 1 10 0x2f991532d984) R6 5 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 32 1 11 0x1c1593cf68d522)
theorem p7_10 : PowerClaim 23 F R6 10 r7_10 := by
  exact mulStep 23 F r7_5 r7_5 r7_10 (encodedSized 32 1 10 0x2e1ba53206af) R6 5 5 5 10 (by decide) p7_5 p7_5 (by decide)
def r7_11 : Digits := (encodedSized 32 1 11 0x4aabab80e944a8)
theorem p7_11 : PowerClaim 23 F R6 11 r7_11 := by
  exact mulStep 23 F r7_10 R6 r7_11 (encodedSized 32 1 10 0x1295b65023649) R6 5 10 1 11 (by decide) p7_10 u7 (by decide)
def r7_22 : Digits := (encodedSized 32 1 11 0x1554ac53683410)
theorem p7_22 : PowerClaim 23 F R6 22 r7_22 := by
  exact mulStep 23 F r7_11 r7_11 r7_22 (encodedSized 32 1 10 0x4b69e888a0d3) R6 5 11 11 22 (by decide) p7_11 p7_11 (by decide)
theorem p7_23 : PowerClaim 23 F R6 23 R7 := by
  exact mulStep 23 F r7_22 R6 R7 (encodedSized 32 1 10 0x1b07409002cc9) R6 5 22 1 23 (by decide) p7_22 u7 (by decide)
theorem frob7 : FrobClaim 23 F 7 R7 :=
  powerStepAt 23 F R6 R7 6 7 (by decide) frob6 p7_23
def R8 : Digits := (encodedSized 32 1 11 0x318db204272e50)
theorem u8 : PowerClaim 23 F R7 1 R7 := powOneStep 23 _ _
def r8_2 : Digits := (encodedSized 32 1 11 0x20ee44c1418883)
theorem p8_2 : PowerClaim 23 F R7 2 r8_2 := by
  exact mulStep 23 F R7 R7 r8_2 (encodedSized 32 1 10 0x40750cb13115) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 32 1 11 0x1a2610dafa3c06)
theorem p8_4 : PowerClaim 23 F R7 4 r8_4 := by
  exact mulStep 23 F r8_2 r8_2 r8_4 (encodedSized 32 1 10 0x2488c0f3b0231) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 32 1 11 0x420d8521552490)
theorem p8_5 : PowerClaim 23 F R7 5 r8_5 := by
  exact mulStep 23 F r8_4 R7 r8_5 (encodedSized 32 1 10 0xe62d162088aa) R7 5 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 32 1 11 0x2c070d5eb2cc09)
theorem p8_10 : PowerClaim 23 F R7 10 r8_10 := by
  exact mulStep 23 F r8_5 r8_5 r8_10 (encodedSized 32 1 10 0x64245d4a88ac) R7 5 5 5 10 (by decide) p8_5 p8_5 (by decide)
def r8_11 : Digits := (encodedSized 32 1 11 0x314c2c8335b515)
theorem p8_11 : PowerClaim 23 F R7 11 r8_11 := by
  exact mulStep 23 F r8_10 R7 r8_11 (encodedSized 32 1 10 0x1346a28a4ca69) R7 5 10 1 11 (by decide) p8_10 u8 (by decide)
def r8_22 : Digits := (encodedSized 32 1 11 0x9f39352a68041)
theorem p8_22 : PowerClaim 23 F R7 22 r8_22 := by
  exact mulStep 23 F r8_11 r8_11 r8_22 (encodedSized 32 1 10 0xc62247144a51) R7 5 11 11 22 (by decide) p8_11 p8_11 (by decide)
theorem p8_23 : PowerClaim 23 F R7 23 R8 := by
  exact mulStep 23 F r8_22 R7 R8 (encodedSized 32 1 10 0x152a206b8c5cd) R7 5 22 1 23 (by decide) p8_22 u8 (by decide)
theorem frob8 : FrobClaim 23 F 8 R8 :=
  powerStepAt 23 F R7 R8 7 8 (by decide) frob7 p8_23
def R9 : Digits := (encodedSized 32 1 11 0x2a692bc92a0ca4)
theorem u9 : PowerClaim 23 F R8 1 R8 := powOneStep 23 _ _
def r9_2 : Digits := (encodedSized 32 1 11 0x3407249a4ab114)
theorem p9_2 : PowerClaim 23 F R8 2 r9_2 := by
  exact mulStep 23 F R8 R8 r9_2 (encodedSized 32 1 10 0xc888493684cb) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 32 1 11 0x21e019e4c9cc8b)
theorem p9_4 : PowerClaim 23 F R8 4 r9_4 := by
  exact mulStep 23 F r9_2 r9_2 r9_4 (encodedSized 32 1 10 0x10a3518c0a0e4) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 32 1 11 0x5a0c08852b3c85)
theorem p9_5 : PowerClaim 23 F R8 5 r9_5 := by
  exact mulStep 23 F r9_4 R8 r9_5 (encodedSized 32 1 10 0x85638f48d1e3) R8 5 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 32 1 11 0x3c436961103d06)
theorem p9_10 : PowerClaim 23 F R8 10 r9_10 := by
  exact mulStep 23 F r9_5 r9_5 r9_10 (encodedSized 32 1 10 0x354c1451be48) R8 5 5 5 10 (by decide) p9_5 p9_5 (by decide)
def r9_11 : Digits := (encodedSized 32 1 11 0x290f9d4949b673)
theorem p9_11 : PowerClaim 23 F R8 11 r9_11 := by
  exact mulStep 23 F r9_10 R8 r9_11 (encodedSized 32 1 10 0x26f04e3362c07) R8 5 10 1 11 (by decide) p9_10 u9 (by decide)
def r9_22 : Digits := (encodedSized 32 1 11 0x3e6c7b4a5b2466)
theorem p9_22 : PowerClaim 23 F R8 22 r9_22 := by
  exact mulStep 23 F r9_11 r9_11 r9_22 (encodedSized 32 1 10 0x109a3d201cda3) R8 5 11 11 22 (by decide) p9_11 p9_11 (by decide)
theorem p9_23 : PowerClaim 23 F R8 23 R9 := by
  exact mulStep 23 F r9_22 R8 R9 (encodedSized 32 1 10 0x26c7820501680) R8 5 22 1 23 (by decide) p9_22 u9 (by decide)
theorem frob9 : FrobClaim 23 F 9 R9 :=
  powerStepAt 23 F R8 R9 8 9 (by decide) frob8 p9_23
def R10 : Digits := (encodedSized 32 1 11 0x8b3b004424d72)
theorem u10 : PowerClaim 23 F R9 1 R9 := powOneStep 23 _ _
def r10_2 : Digits := (encodedSized 32 1 11 0x55092117439651)
theorem p10_2 : PowerClaim 23 F R9 2 r10_2 := by
  exact mulStep 23 F R9 R9 r10_2 (encodedSized 32 1 10 0x1166224202562) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 32 1 11 0xc6a209164d5f3)
theorem p10_4 : PowerClaim 23 F R9 4 r10_4 := by
  exact mulStep 23 F r10_2 r10_2 r10_4 (encodedSized 32 1 10 0x93792090154c) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 32 1 11 0x564aaa66e33ed2)
theorem p10_5 : PowerClaim 23 F R9 5 r10_5 := by
  exact mulStep 23 F r10_4 R9 r10_5 (encodedSized 32 1 10 0xf5940881b636) R9 5 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 32 1 11 0x35ec150f495516)
theorem p10_10 : PowerClaim 23 F R9 10 r10_10 := by
  exact mulStep 23 F r10_5 r10_5 r10_10 (encodedSized 32 1 10 0x8274869431f1) R9 5 5 5 10 (by decide) p10_5 p10_5 (by decide)
def r10_11 : Digits := (encodedSized 32 1 11 0x3d0a88acd7322c)
theorem p10_11 : PowerClaim 23 F R9 11 r10_11 := by
  exact mulStep 23 F r10_10 R9 r10_11 (encodedSized 32 1 10 0x1f323da554d29) R9 5 10 1 11 (by decide) p10_10 u10 (by decide)
def r10_22 : Digits := (encodedSized 32 1 11 0x3a9362ea665582)
theorem p10_22 : PowerClaim 23 F R9 22 r10_22 := by
  exact mulStep 23 F r10_11 r10_11 r10_22 (encodedSized 32 1 10 0x2557802a5240f) R9 5 11 11 22 (by decide) p10_11 p10_11 (by decide)
theorem p10_23 : PowerClaim 23 F R9 23 R10 := by
  exact mulStep 23 F r10_22 R9 R10 (encodedSized 32 1 10 0x54239564ae74) R9 5 22 1 23 (by decide) p10_22 u10 (by decide)
theorem frob10 : FrobClaim 23 F 10 R10 :=
  powerStepAt 23 F R9 R10 9 10 (by decide) frob9 p10_23
def R11 : Digits := (Digits.leaf [0, 1])
theorem u11 : PowerClaim 23 F R10 1 R10 := powOneStep 23 _ _
def r11_2 : Digits := (encodedSized 32 1 11 0x5c49a0afac634)
theorem p11_2 : PowerClaim 23 F R10 2 r11_2 := by
  exact mulStep 23 F R10 R10 r11_2 (encodedSized 16 1 10 0x42f496012d) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 32 1 11 0x42d459a0b1d036)
theorem p11_4 : PowerClaim 23 F R10 4 r11_4 := by
  exact mulStep 23 F r11_2 r11_2 r11_4 (encodedSized 32 1 10 0x2c542677b023) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 32 1 11 0x54804d510748f4)
theorem p11_5 : PowerClaim 23 F R10 5 r11_5 := by
  exact mulStep 23 F r11_4 R10 r11_5 (encodedSized 32 1 10 0x123a1144b2287) R10 5 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 32 1 11 0x5631229281b801)
theorem p11_10 : PowerClaim 23 F R10 10 r11_10 := by
  exact mulStep 23 F r11_5 r11_5 r11_10 (encodedSized 32 1 10 0x8c0083259187) R10 5 5 5 10 (by decide) p11_5 p11_5 (by decide)
def r11_11 : Digits := (encodedSized 32 1 11 0x46d533a0e14060)
theorem p11_11 : PowerClaim 23 F R10 11 r11_11 := by
  exact mulStep 23 F r11_10 R10 r11_11 (encodedSized 32 1 10 0x2737a6ada4cca) R10 5 10 1 11 (by decide) p11_10 u11 (by decide)
def r11_22 : Digits := (encodedSized 32 1 11 0x41024c02f8d56b)
theorem p11_22 : PowerClaim 23 F R10 22 r11_22 := by
  exact mulStep 23 F r11_11 r11_11 r11_22 (encodedSized 32 1 10 0x1ab3ae60328d6) R10 5 11 11 22 (by decide) p11_11 p11_11 (by decide)
theorem p11_23 : PowerClaim 23 F R10 23 R11 := by
  exact mulStep 23 F r11_22 R10 R11 (encodedSized 32 1 10 0x135884493aa92) R10 5 22 1 23 (by decide) p11_22 u11 (by decide)
theorem frob11 : FrobClaim 23 F 11 R11 :=
  powerStepAt 23 F R10 R11 10 11 (by decide) frob10 p11_23
theorem coprime1 : FrobCoprime 23 F 1 := by
  refine ⟨coprimeStep 23 1 F R1 (encodedSized 32 1 10 0x2435294c221c1) (encodedSized 32 1 11 0x21af20a67149a7) (encoded 32 1 0x60c0238a00b) (encoded 8 2 0x2008000003005) (encoded 32 2 0x31de053c09a02c30b10018c20) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 23 F.flat).Monic ∧ Irreducible (asPoly 23 F.flat) ∧
    (asPoly 23 F.flat).natDegree = 11 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  apply certifyPackedFactor 23 F 11 (by decide) (by decide) (by decide) R11 frob11 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 5 at hle
  change d ∣ 11 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  all_goals interval_cases d <;> norm_num at *
end RepairP23Order85Line115
