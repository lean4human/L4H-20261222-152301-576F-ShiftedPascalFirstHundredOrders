import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP17Order55Line53
def F : Digits := (encodedSized 32 1 12 0xa1273994042d50)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 17 F 0 R0 := rootStep 17 _
def R1 : Digits := (encodedSized 32 1 11 0x3444208ec3c0e6)
theorem u1 : PowerClaim 17 F R0 1 R0 := powOneStep 17 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 17 F R0 2 r1_2 := by
  exact mulStep 17 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 17 F R0 4 r1_4 := by
  exact mulStep 17 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 4 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_8 : Digits := (encodedSized 2 1 9 0x100)
theorem p1_8 : PowerClaim 17 F R0 8 r1_8 := by
  exact mulStep 17 F r1_4 r1_4 r1_8 (Digits.leaf []) R0 4 4 4 8 (by decide) p1_4 p1_4 (by decide)
def r1_16 : Digits := (encodedSized 32 1 11 0x194563090611d0)
theorem p1_16 : PowerClaim 17 F R0 16 r1_16 := by
  exact mulStep 17 F r1_8 r1_8 r1_16 (Digits.leaf [16, 4, 16, 4, 9, 1]) R0 5 8 8 16 (by decide) p1_8 p1_8 (by decide)
theorem p1_17 : PowerClaim 17 F R0 17 R1 := by
  exact mulStep 17 F r1_16 R0 R1 (Digits.leaf [6]) R0 4 16 1 17 (by decide) p1_16 u1 (by decide)
theorem frob1 : FrobClaim 17 F 1 R1 :=
  powerStepAt 17 F R0 R1 0 1 (by decide) frob0 p1_17
def R2 : Digits := (encodedSized 16 1 11 0xfd3da8f333b)
theorem u2 : PowerClaim 17 F R1 1 R1 := powOneStep 17 _ _
def r2_2 : Digits := (encodedSized 16 1 11 0x88b5bedef9f)
theorem p2_2 : PowerClaim 17 F R1 2 r2_2 := by
  exact mulStep 17 F R1 R1 r2_2 (encodedSized 32 1 10 0x2095a54c1208d) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 32 1 11 0x40a4184a763c82)
theorem p2_4 : PowerClaim 17 F R1 4 r2_4 := by
  exact mulStep 17 F r2_2 r2_2 r2_4 (encodedSized 32 1 10 0x1a7821812886f) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_8 : Digits := (encodedSized 32 1 11 0x2a101ad6302db0)
theorem p2_8 : PowerClaim 17 F R1 8 r2_8 := by
  exact mulStep 17 F r2_4 r2_4 r2_8 (encodedSized 32 1 10 0x30828e5135ec) R1 5 4 4 8 (by decide) p2_4 p2_4 (by decide)
def r2_16 : Digits := (encodedSized 16 1 11 0x84db9c44e65)
theorem p2_16 : PowerClaim 17 F R1 16 r2_16 := by
  exact mulStep 17 F r2_8 r2_8 r2_16 (encodedSized 16 1 10 0xfde0c41244) R1 5 8 8 16 (by decide) p2_8 p2_8 (by decide)
theorem p2_17 : PowerClaim 17 F R1 17 R2 := by
  exact mulStep 17 F r2_16 R1 R2 (encodedSized 16 1 10 0x21d5b670ef) R1 5 16 1 17 (by decide) p2_16 u2 (by decide)
theorem frob2 : FrobClaim 17 F 2 R2 :=
  powerStepAt 17 F R1 R2 1 2 (by decide) frob1 p2_17
def R3 : Digits := (encodedSized 32 1 11 0x9e9794e85b208)
theorem u3 : PowerClaim 17 F R2 1 R2 := powOneStep 17 _ _
def r3_2 : Digits := (encodedSized 16 1 11 0x63d397aa3df)
theorem p3_2 : PowerClaim 17 F R2 2 r3_2 := by
  exact mulStep 17 F R2 R2 r3_2 (encodedSized 32 1 10 0x8158db02a12d) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 32 1 11 0x416b09d465a0d0)
theorem p3_4 : PowerClaim 17 F R2 4 r3_4 := by
  exact mulStep 17 F r3_2 r3_2 r3_4 (encodedSized 16 1 10 0x2347f65c8c) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_8 : Digits := (encodedSized 16 1 11 0xabc1ae0e4a7)
theorem p3_8 : PowerClaim 17 F R2 8 r3_8 := by
  exact mulStep 17 F r3_4 r3_4 r3_8 (encodedSized 16 1 10 0x14758f23e6) R2 5 4 4 8 (by decide) p3_4 p3_4 (by decide)
def r3_16 : Digits := (encodedSized 32 1 11 0x38c57394d61850)
theorem p3_16 : PowerClaim 17 F R2 16 r3_16 := by
  exact mulStep 17 F r3_8 r3_8 r3_16 (encodedSized 16 1 10 0xff4c717981) R2 5 8 8 16 (by decide) p3_8 p3_8 (by decide)
theorem p3_17 : PowerClaim 17 F R2 17 R3 := by
  exact mulStep 17 F r3_16 R2 R3 (encodedSized 32 1 10 0xc37b92d04002) R2 5 16 1 17 (by decide) p3_16 u3 (by decide)
theorem frob3 : FrobClaim 17 F 3 R3 :=
  powerStepAt 17 F R2 R3 2 3 (by decide) frob2 p3_17
def R4 : Digits := (encodedSized 32 1 11 0x41853be0e79540)
theorem u4 : PowerClaim 17 F R3 1 R3 := powOneStep 17 _ _
def r4_2 : Digits := (encodedSized 16 1 11 0x6f2543e1b7e)
theorem p4_2 : PowerClaim 17 F R3 2 r4_2 := by
  exact mulStep 17 F R3 R3 r4_2 (encodedSized 32 1 10 0x8b0a20441a01) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 1 9 0x3a5b4816e)
theorem p4_4 : PowerClaim 17 F R3 4 r4_4 := by
  exact mulStep 17 F r4_2 r4_2 r4_4 (encodedSized 32 1 10 0x4b389e2841a5) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_8 : Digits := (encodedSized 32 1 10 0x20480c455a970)
theorem p4_8 : PowerClaim 17 F R3 8 r4_8 := by
  exact mulStep 17 F r4_4 r4_4 r4_8 (Digits.leaf [7, 15, 3, 9, 5, 9]) R3 5 4 4 8 (by decide) p4_4 p4_4 (by decide)
def r4_16 : Digits := (encodedSized 16 1 11 0xa0dc9231f7c)
theorem p4_16 : PowerClaim 17 F R3 16 r4_16 := by
  exact mulStep 17 F r4_8 r4_8 r4_16 (Digits.leaf [11, 3, 14, 13, 13, 1, 1, 1]) R3 5 8 8 16 (by decide) p4_8 p4_8 (by decide)
theorem p4_17 : PowerClaim 17 F R3 17 R4 := by
  exact mulStep 17 F r4_16 R3 R4 (encodedSized 32 1 10 0x678100869926) R3 5 16 1 17 (by decide) p4_16 u4 (by decide)
theorem frob4 : FrobClaim 17 F 4 R4 :=
  powerStepAt 17 F R3 R4 3 4 (by decide) frob3 p4_17
def R5 : Digits := (encodedSized 16 1 11 0x6059a8803a3)
theorem u5 : PowerClaim 17 F R4 1 R4 := powOneStep 17 _ _
def r5_2 : Digits := (encodedSized 32 1 11 0x404713c8c388e5)
theorem p5_2 : PowerClaim 17 F R4 2 r5_2 := by
  exact mulStep 17 F R4 R4 r5_2 (encodedSized 16 1 10 0x1278f1d065) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 32 1 11 0x2130398013a20a)
theorem p5_4 : PowerClaim 17 F R4 4 r5_4 := by
  exact mulStep 17 F r5_2 r5_2 r5_4 (encodedSized 16 1 10 0x159274bc02) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_8 : Digits := (encodedSized 32 1 11 0x41a639e0a7ae0a)
theorem p5_8 : PowerClaim 17 F R4 8 r5_8 := by
  exact mulStep 17 F r5_4 r5_4 r5_8 (encodedSized 16 1 10 0xd621d04c3c) R4 5 4 4 8 (by decide) p5_4 p5_4 (by decide)
def r5_16 : Digits := (encodedSized 32 1 11 0x3947725e8540a9)
theorem p5_16 : PowerClaim 17 F R4 16 r5_16 := by
  exact mulStep 17 F r5_8 r5_8 r5_16 (encodedSized 32 1 10 0x20615ed4220b) R4 5 8 8 16 (by decide) p5_8 p5_8 (by decide)
theorem p5_17 : PowerClaim 17 F R4 17 R5 := by
  exact mulStep 17 F r5_16 R4 R5 (encodedSized 32 1 10 0x6f131b038823) R4 5 16 1 17 (by decide) p5_16 u5 (by decide)
theorem frob5 : FrobClaim 17 F 5 R5 :=
  powerStepAt 17 F R4 R5 4 5 (by decide) frob4 p5_17
def R6 : Digits := (encodedSized 16 1 11 0x1fe3418c120)
theorem u6 : PowerClaim 17 F R5 1 R5 := powOneStep 17 _ _
def r6_2 : Digits := (encodedSized 16 1 11 0x10e7cce3b0f)
theorem p6_2 : PowerClaim 17 F R5 2 r6_2 := by
  exact mulStep 17 F R5 R5 r6_2 (encodedSized 16 1 10 0x2100586a06) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 1 11 0xd0c8e19cbd4)
theorem p6_4 : PowerClaim 17 F R5 4 r6_4 := by
  exact mulStep 17 F r6_2 r6_2 r6_4 (encodedSized 16 1 10 0x19fa30bfd0) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_8 : Digits := (encodedSized 32 1 10 0x1473b5ea81d67)
theorem p6_8 : PowerClaim 17 F R5 8 r6_8 := by
  exact mulStep 17 F r6_4 r6_4 r6_8 (encodedSized 32 1 10 0x208120670b888) R5 5 4 4 8 (by decide) p6_4 p6_4 (by decide)
def r6_16 : Digits := (encodedSized 32 1 11 0x416d0850008c0c)
theorem p6_16 : PowerClaim 17 F R5 16 r6_16 := by
  exact mulStep 17 F r6_8 r6_8 r6_16 (Digits.leaf [14, 3, 2, 9, 3, 13, 3, 15]) R5 5 8 8 16 (by decide) p6_8 p6_8 (by decide)
theorem p6_17 : PowerClaim 17 F R5 17 R6 := by
  exact mulStep 17 F r6_16 R5 R6 (encodedSized 32 1 10 0x16c729c9841ef) R5 5 16 1 17 (by decide) p6_16 u6 (by decide)
theorem frob6 : FrobClaim 17 F 6 R6 :=
  powerStepAt 17 F R5 R6 5 6 (by decide) frob5 p6_17
def R7 : Digits := (encodedSized 16 1 11 0xf41457b450b)
theorem u7 : PowerClaim 17 F R6 1 R6 := powOneStep 17 _ _
def r7_2 : Digits := (encodedSized 16 1 11 0xadc4667836e)
theorem p7_2 : PowerClaim 17 F R6 2 r7_2 := by
  exact mulStep 17 F R6 R6 r7_2 (encodedSized 16 1 10 0x1500e22fae) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 32 1 11 0x286350e0009907)
theorem p7_4 : PowerClaim 17 F R6 4 r7_4 := by
  exact mulStep 17 F r7_2 r7_2 r7_4 (encodedSized 16 1 10 0xf44fb3927f) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_8 : Digits := (encodedSized 32 1 11 0x8a200566828a3)
theorem p7_8 : PowerClaim 17 F R6 8 r7_8 := by
  exact mulStep 17 F r7_4 r7_4 r7_8 (encodedSized 16 1 10 0xf86a43eab5) R6 5 4 4 8 (by decide) p7_4 p7_4 (by decide)
def r7_16 : Digits := (encodedSized 16 1 11 0xb5f11866702)
theorem p7_16 : PowerClaim 17 F R6 16 r7_16 := by
  exact mulStep 17 F r7_8 r7_8 r7_16 (encodedSized 16 1 10 0x4582ab712a) R6 5 8 8 16 (by decide) p7_8 p7_8 (by decide)
theorem p7_17 : PowerClaim 17 F R6 17 R7 := by
  exact mulStep 17 F r7_16 R6 R7 (encodedSized 32 1 10 0x16e83e1022c8b) R6 5 16 1 17 (by decide) p7_16 u7 (by decide)
theorem frob7 : FrobClaim 17 F 7 R7 :=
  powerStepAt 17 F R6 R7 6 7 (by decide) frob6 p7_17
def R8 : Digits := (encodedSized 32 1 11 0x410762d82399d0)
theorem u8 : PowerClaim 17 F R7 1 R7 := powOneStep 17 _ _
def r8_2 : Digits := (encodedSized 16 1 11 0xd142ba97ea4)
theorem p8_2 : PowerClaim 17 F R7 2 r8_2 := by
  exact mulStep 17 F R7 R7 r8_2 (encodedSized 16 1 10 0x433f4895d2) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 1 11 0x5d9d91bbebe)
theorem p8_4 : PowerClaim 17 F R7 4 r8_4 := by
  exact mulStep 17 F r8_2 r8_2 r8_4 (encodedSized 32 1 10 0x2006158b3b1af) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_8 : Digits := (encodedSized 32 1 11 0x96e3b0cd8106e)
theorem p8_8 : PowerClaim 17 F R7 8 r8_8 := by
  exact mulStep 17 F r8_4 r8_4 r8_8 (encodedSized 32 1 10 0x10f82dc201405) R7 5 4 4 8 (by decide) p8_4 p8_4 (by decide)
def r8_16 : Digits := (encodedSized 32 1 11 0x11237b9ab815f0)
theorem p8_16 : PowerClaim 17 F R7 16 r8_16 := by
  exact mulStep 17 F r8_8 r8_8 r8_16 (encodedSized 32 1 10 0x8c5a8b009427) R7 5 8 8 16 (by decide) p8_8 p8_8 (by decide)
theorem p8_17 : PowerClaim 17 F R7 17 R8 := by
  exact mulStep 17 F r8_16 R7 R8 (encodedSized 16 1 10 0x9b17587f0a) R7 5 16 1 17 (by decide) p8_16 u8 (by decide)
theorem frob8 : FrobClaim 17 F 8 R8 :=
  powerStepAt 17 F R7 R8 7 8 (by decide) frob7 p8_17
def R9 : Digits := (encodedSized 16 1 11 0x9a2c77dfae8)
theorem u9 : PowerClaim 17 F R8 1 R8 := powOneStep 17 _ _
def r9_2 : Digits := (encodedSized 16 1 11 0xb268b9785ee)
theorem p9_2 : PowerClaim 17 F R8 2 r9_2 := by
  exact mulStep 17 F R8 R8 r9_2 (encodedSized 16 1 10 0x1ace7c712d) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 1 11 0xbaf22df13e6)
theorem p9_4 : PowerClaim 17 F R8 4 r9_4 := by
  exact mulStep 17 F r9_2 r9_2 r9_4 (encodedSized 32 1 10 0x4b680058200e) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_8 : Digits := (encodedSized 16 1 11 0x44644f3bf21)
theorem p9_8 : PowerClaim 17 F R8 8 r9_8 := by
  exact mulStep 17 F r9_4 r9_4 r9_8 (encodedSized 32 1 10 0x402240a20570) R8 5 4 4 8 (by decide) p9_4 p9_4 (by decide)
def r9_16 : Digits := (encodedSized 32 1 11 0xc836c10048028)
theorem p9_16 : PowerClaim 17 F R8 16 r9_16 := by
  exact mulStep 17 F r9_8 r9_8 r9_16 (encodedSized 32 1 10 0x20640c666c207) R8 5 8 8 16 (by decide) p9_8 p9_8 (by decide)
theorem p9_17 : PowerClaim 17 F R8 17 R9 := by
  exact mulStep 17 F r9_16 R8 R9 (encodedSized 32 1 10 0x1ca735a751990) R8 5 16 1 17 (by decide) p9_16 u9 (by decide)
theorem frob9 : FrobClaim 17 F 9 R9 :=
  powerStepAt 17 F R8 R9 8 9 (by decide) frob8 p9_17
def R10 : Digits := (encodedSized 32 1 11 0x24c13418b59d0e)
theorem u10 : PowerClaim 17 F R9 1 R9 := powOneStep 17 _ _
def r10_2 : Digits := (encodedSized 32 1 11 0x198c109a918a05)
theorem p10_2 : PowerClaim 17 F R9 2 r10_2 := by
  exact mulStep 17 F R9 R9 r10_2 (encodedSized 16 1 10 0xd86bd36a19) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 32 1 11 0x1c0a61a0473045)
theorem p10_4 : PowerClaim 17 F R9 4 r10_4 := by
  exact mulStep 17 F r10_2 r10_2 r10_4 (encodedSized 32 1 10 0x495a9675c20e) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_8 : Digits := (encodedSized 32 1 11 0x4666acb039e0b)
theorem p10_8 : PowerClaim 17 F R9 8 r10_8 := by
  exact mulStep 17 F r10_4 r10_4 r10_8 (encodedSized 32 1 10 0x1f06888211923) R9 5 4 4 8 (by decide) p10_4 p10_4 (by decide)
def r10_16 : Digits := (encodedSized 32 1 11 0x38501a0c57a486)
theorem p10_16 : PowerClaim 17 F R9 16 r10_16 := by
  exact mulStep 17 F r10_8 r10_8 r10_16 (encodedSized 16 1 10 0x1fb2b68ef4) R9 5 8 8 16 (by decide) p10_8 p10_8 (by decide)
theorem p10_17 : PowerClaim 17 F R9 17 R10 := by
  exact mulStep 17 F r10_16 R9 R10 (encodedSized 16 1 10 0x70a9bafeb0) R9 5 16 1 17 (by decide) p10_16 u10 (by decide)
theorem frob10 : FrobClaim 17 F 10 R10 :=
  powerStepAt 17 F R9 R10 9 10 (by decide) frob9 p10_17
def R11 : Digits := (Digits.leaf [0, 1])
theorem u11 : PowerClaim 17 F R10 1 R10 := powOneStep 17 _ _
def r11_2 : Digits := (encodedSized 16 1 11 0x8c4d477713d)
theorem p11_2 : PowerClaim 17 F R10 2 r11_2 := by
  exact mulStep 17 F R10 R10 r11_2 (encodedSized 16 1 10 0xd475395f64) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 32 1 11 0x400213d8a41caf)
theorem p11_4 : PowerClaim 17 F R10 4 r11_4 := by
  exact mulStep 17 F r11_2 r11_2 r11_4 (encodedSized 32 1 10 0x1a381d8a0bc50) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_8 : Digits := (encodedSized 16 1 11 0x6dbad72d6f1)
theorem p11_8 : PowerClaim 17 F R10 8 r11_8 := by
  exact mulStep 17 F r11_4 r11_4 r11_8 (encodedSized 16 1 10 0x190ab9b95e) R10 5 4 4 8 (by decide) p11_4 p11_4 (by decide)
def r11_16 : Digits := (encodedSized 32 1 11 0x8e932602819ce)
theorem p11_16 : PowerClaim 17 F R10 16 r11_16 := by
  exact mulStep 17 F r11_8 r11_8 r11_16 (encodedSized 16 1 10 0x24deb89fcd) R10 5 8 8 16 (by decide) p11_8 p11_8 (by decide)
theorem p11_17 : PowerClaim 17 F R10 17 R11 := by
  exact mulStep 17 F r11_16 R10 R11 (encodedSized 32 1 10 0x302908351968) R10 5 16 1 17 (by decide) p11_16 u11 (by decide)
theorem frob11 : FrobClaim 17 F 11 R11 :=
  powerStepAt 17 F R10 R11 10 11 (by decide) frob10 p11_17
theorem coprime1 : FrobCoprime 17 F 1 := by
  refine ⟨coprimeStep 17 1 F R1 (encodedSized 32 1 11 0x3444208ec3c0c6) (encodedSized 32 1 11 0x4c4809202b8a1) (encoded 32 1 0x1aa39ce64260c) (encoded 32 2 0x1200b33ce15d6574b9268ca8b) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 17 F.flat).Monic ∧ Irreducible (asPoly 17 F.flat) ∧
    (asPoly 17 F.flat).natDegree = 11 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  apply certifyPackedFactor 17 F 11 (by decide) (by decide) (by decide) R11 frob11 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 5 at hle
  change d ∣ 11 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  all_goals interval_cases d <;> norm_num at *
end RepairP17Order55Line53
