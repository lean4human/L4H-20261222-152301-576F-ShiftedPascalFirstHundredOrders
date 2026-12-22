import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor64
def F : Digits := (encodedSized 8 2 23 0x4841481a410901103)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 5 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 5 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 8 2 21 0x18c86a27084c2614)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf [2, 1, 4, 1]) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 2 21 0x16c46048c450951c)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 2 22 0xc6a00c485a8d9614)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 2 19 0x5090a05908365c) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 2 22 0x1380c51285324a69c)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 21 0x140b9026a004288c) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 20 0x51861a4c84830e4) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 2 22 0x1430a8dc5036cc110)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 2 22 0x80906540480620d1)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 2 19 0x40254624240660) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 2 22 0x184998220c2302112)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 2 21 0x184821969b05a4e3) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 2 20 0x64264289301b321) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 2 22 0x1325c6e38020248d0)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 2 22 0xa0e48140808c96d1)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 2 21 0x44d81130a44606cb) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 2 22 0x1050c1116d130b440)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 2 21 0x16598d268468869a) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 2 21 0x48a02216d4221708) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 2 21 0x10a471a20c293844)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 2 21 0x46d932430301a809)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 2 21 0x461142352085351b) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 2 22 0xb40944c1114042d0)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 2 19 0x5810a44909a802) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 2 21 0x24a21143088c3202) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 2 22 0x1b0d3512022864502)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 2 22 0x1871231c00290381c)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 2 19 0x602d40cb65c924) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 2 20 0x29981b29824b8e1)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 2 21 0x42a09226906cc280) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 2 18 0x98d345b054654) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 2 22 0xa69931925c062123)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 2 22 0xb201664053124080)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 2 21 0x480201051465b303) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 2 22 0x2224385c649042909)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 2 21 0x105b09a6da6c46db) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 2 21 0x22cc9016c162108b) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 2 21 0x26d38226a1918221)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 2 21 0x16da28b6c86d244c)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 2 21 0x169010904369b4c8) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 2 22 0xc6d491b0cb912022)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 2 19 0x4050a61869051b) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 2 21 0x111102385a8198d0) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 2 21 0x308c888013108001)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 2 22 0x86888014507236a3)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 2 19 0x11b0840da24b819) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 2 22 0x1220968468b900711)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 2 21 0x18836cc2948d0021) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 2 20 0x85a242720209910) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 2 22 0xa91864320c68b600)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 2 22 0x1360a84211a9184d4)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 2 19 0x10952341011168c) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 2 22 0xa31891220a081010)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 2 21 0x46d00d80e168341a) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 2 20 0x6d450a6a4461420) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 2 22 0x118a1081808208004)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 2 20 0x2199227018538c3)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 2 21 0x171c00a492400484) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 2 22 0x226006e00da4596a4)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 2 17 0x18994d3261290) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 2 21 0x4280204641502902) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 2 22 0x242228d1204484049)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 2 22 0x238538624e0514911)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 2 21 0x408831c41c419888) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 2 21 0x104090c1104d1622)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 2 21 0x16d028c49c4a2403) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 2 20 0x51260802449c844) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 2 22 0x1a601023898819250)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 2 22 0x1811a8c42e34448c8)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 2 21 0x12db4988c4854112) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 2 22 0x2450909841368011c)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 2 21 0x43144421082490e2) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 2 21 0x12a260b113314443) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 2 22 0xc30880450241c11a)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 2 22 0x1888041880a00a2c1)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 2 21 0x47034234c88912c3) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 2 22 0xb003201818118489)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 2 21 0x42cb88a6e024a2d8) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 2 21 0x365200940c801619) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 2 22 0x98ca8838980c0261)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 2 22 0x126c208825801a900)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 2 21 0x145b8d16810206e3) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 2 22 0x1c600609110518824)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 2 21 0x48a400925c909312) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 2 21 0x371b80444460a094) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 2 22 0x184d368a05884a519)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 2 22 0x246dc84b66290424a)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 2 21 0x12e385c50b61c223) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 2 21 0x24948c48932d1924)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 2 21 0x131320228b420880) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 2 20 0x48481a0408db0a1) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 2 22 0x188d4912302689040)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 2 22 0x14642859803308600)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 2 21 0x426010431b4d18d2) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 2 22 0x2464c2611044032d8)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 2 21 0x4464024644122320) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 4 2 21 0x22af736bc64) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 2 20 0x6638d090a90c6dc)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 2 22 0x1160029b8890094c2)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 2 21 0x42d4090113900241) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 4 2 22 0xac2919eb45e)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 2 21 0x40c44628120cb424) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 2 21 0x108281050391b6a2) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 2 22 0x185194820cc2922c0)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 2 22 0xb70b80c8842126c4)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 2 17 0x44c281b4da8dc) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 2 22 0x1b6e30da0d241105c)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 2 21 0x10216c98530db324) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 2 19 0x1198d32088a24da) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 2 22 0x94e310425408c68a)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 2 22 0x8081491801603104)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 2 21 0x42404182a18d0042) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 2 22 0x1111168801b202618)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 2 21 0x184949c86028b4e2) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 2 21 0x149c30880325a6d9) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (Digits.leaf [0, 1])
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 2 22 0x194580d00492226a2)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 2 21 0x13228c8640494284) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 2 22 0xa90345960092149b)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 2 21 0x444c20144328a8ca) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 2 21 0x14518d10db86480a) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 2 22 0xa6c14440da2a0253) (Digits.leaf [3, 4, 2, 1, 1]) (encoded 8 2 0x24032d6cb01480a682) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 21 0x18c86a27084c260c) (encodedSized 8 2 22 0x138d361c040309023) (encoded 8 2 0x51b6980a021c89a) (encoded 8 2 0x10940b46408b2418680) (encoded 8 3 0x171b493b12a90600800012000000011) frob2 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 5 F 11 := by
  refine ⟨coprimeStep 5 11 F R11 (encodedSized 8 2 22 0xa91864320c68b620) (encodedSized 8 2 22 0xa6907083002098a1) (encoded 8 2 0x16c388840980a6db) (encoded 8 2 0x6800420000254e001860044a) (encoded 8 3 0x171b05a01920832824000020104a000) frob11 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 22 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 22 (by decide) (by decide) (by decide) R22 frob22 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 11 at hle
  change d ∣ 22 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he11 : d = 11
  · subst d; exact coprime11
  interval_cases d <;> norm_num at *
end Factor64

namespace Factor65
def F : Digits := (encodedSized 8 3 50 0xe5ad18d12c30aa715b388829da928082c9755)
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
def R2 : Digits := (encodedSized 8 3 49 0x1a520720d3cf558ea4c770d6256d630d368aa)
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
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [1]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 49 0x4aa850cb10a841706512082b16e061a4d1cee)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 49 0x1442b096e19a984c4355750ad7b2a1b6d375e)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 48 0x30941d36611e2266c33a18a07492a8500a99) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 49 0x392c56375cceba069106469ae2492a46456b5)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 48 0x26541e986c141660ead148655305590d0db0) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 49 0x4b1869c4add48d40bb19a67ad59070b88558d)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 48 0x5748a6a180a5166514c42305795424a5a174) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 48 0x869534a446b10a642a4d6c420740e908294d) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 48 0xae4a6cb43759acab0651bd2b6a3099d32129)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 49 0x12c0134c568e03b6acb7acb6d4023b009d2b6)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 48 0x411d23b80cc6888ce271d25b845d540f40c6) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 48 0x7669480f0cf54726f316c693c8d95161dc96)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 48 0x99b231044cf6d204c342b0538a876ac15a96) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 49 0x4123532581a445589441a04f2225c197ad8ec)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 46 0x14018172818750a632d4371a320d5ca03b5) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 48 0x4407765aa349462d405b479e22a963a8da4e) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 49 0x31a160b82e71a35280549db64cf33a675bc0e)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 49 0x338620a76921c22b92a621456b71119682b9c)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 46 0x26b4c2ec9586554dd46894b51bcf31b072d) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 49 0x18e088d4c50f061cb6bb42c1d035558859975)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 47 0x4a085b127700a1076899c84231130b66634) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 49 0x266032e5043600ee70382e89d8f5d8b21cab4)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 48 0x28a6cd48c59c9110116cdd203adada621a48) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 47 0xdd755b317b05236ae8f330e658191b264b1) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 49 0x352909040118a70d9086c53138e9b2068a4a0)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 49 0x3c6a24c32a4d0a2e6d8685c68cc2c5b8434a4)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 48 0x4b032589cc3184e81e26ec69aa41a971260d) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 49 0x2aad84d7894a0508251d43b5cd038b425aaaa)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 48 0x5965341549020984162f2d90011059882d93) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 49 0x314558424a12abaa9736e05b62a0671b92229)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 48 0x8c383288e642c9b02ad7225d69bad4a0e12a) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 48 0x49eb044444a5adab330c6513c72b5689ed8c) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 49 0x612c0c1a5a8d2c5eb9a36c1a1b65353ce4542)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 49 0x3c0010ec75b1cc1c0e41a932a6c2d58a897b2)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 48 0x41a156d521981264c9c11b1b0c458db0a761) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 49 0x52d14d1cc6c6ea90c0e8c8aeb79eae4b4e815)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 48 0x560cac69b24a5b66762dab09b60ab5c63d1e) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 49 0x4ae514cab4a8352b69d0d4a4b8d1228788506)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 48 0x81470d4a0d01640b8031bc134f60a9a60d29) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 48 0xa240e2cb697545275c67149686624119ba99) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 49 0x2691ad2c7278356e8910367012e0c48323ab3)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 49 0x34810b6c562d8c50641c8c21aa24041a18ab5)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 48 0x2694239052eec4e26969471ca2dc45170444) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 49 0x34252b611b8d15159355a9115702515783352)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 48 0x8a64cd006975716cd5658ba024d50a6eb12b) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 49 0x339c471651781461d1ca82c04a9987550989c)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 48 0x405d53a0054a541a9a712100d0506106a108) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 48 0x8c9ba946c60e2242b09013024821a22b22c9) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 49 0x325a0a27ac4dd91a4d0564d54b21981446802)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 49 0x119d89902c39141202d5260a5b2869ec70b51)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 48 0x8a3984a8001458b52d25b30282354dad0203) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 49 0x6b1d5a33b46de334a7124241164c289956180)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 48 0x54d515331c96a14d11c8680bc9201071c21a) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 48 0xc766589b0013a0168c05c82d19e48e119748)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 48 0x373d208362c4a4942a8ca96359552d3208e0) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 47 0x160c5985e0a30245013284d1644a65585699) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 49 0x302e07284b7aa603974323c8ccec21d22550d)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 49 0x28661a172948611469391b48b8b68d0794424)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 48 0x463b686125236732b6b34154045cc161d090) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 49 0x3d1b4724009b0ade465d4929c9227a8951452)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 48 0xd9e29822855569d5486d060e71125226c84c) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 49 0x4709143cd0baeb980e90ad31a61dd61304165)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 48 0x4da6087018b361b6e9161428044944832a14) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 48 0xb3470c021b0db9618523482e980b53d34d09) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 48 0xb610cd66326b486022829a0dd532842aa18c)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 49 0x32cd611b6b974836d9ea6256492514521164d)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 48 0x4ad55007080e61ba945694f305534959921c) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 49 0x10290b4d49663190ce43aa6e38e0102c50601)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 48 0x55eb4a4eb36ab110891b6d9616db64319ce2) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 49 0x67185b0999a412817aa86a245a814de943cab)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 48 0x271291a4a92e4613927a53080b499aae0a01) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 48 0x99e446d18885023419b1c8048e0792575b15) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 49 0x6b2ed514a5b01c1281da162d98ae61305c6a4)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 48 0x41e29bc439058e9c71a244d80e8aecc40ad0)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 46 0x25c44a4d37460e72846cb0860e34c44529e) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 49 0x4874c966dc0cc152b2d4aa3a50e3591791c85)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 46 0x1e56612cc0a94c9233b6b8082c24c9b5116) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 49 0x3151219a116c65358f555da3242607606d4c6)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 48 0x5aace06460ec4f0a65823262d1d75860ca89) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 47 0x5249a266c040ed3700a2c2050e8eadae71c) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 49 0x2d6e0b52c2a88a4872c96514b0494b2b49493)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 49 0x4b36263ba158ec6abaea3627442017690b990)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 48 0x376c880ed776da4624b6e92cb8c15cb9b02e) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 49 0x53aa5638242b3b0b1224e636c0ddd0c206975)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 48 0x700282c6264a66296a7469a075bd6ace62ee) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 49 0x194cd1a2e8c70a4478a701944093ab528e91a)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 48 0x82064b1abb65ab3c2ab8342c0f67142abb16) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 48 0xc02a9640ed21c9391035c2086f261eb59731) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 49 0x500d11d503193ad36c886476d59e9936e1922)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 49 0x5880c8d99c6c0b89a7310417524a7218ea203)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 48 0x836d2e0d91995b232319d056c40ab609842c) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 49 0x66363642568518a580e56eac9c8a919826da2)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 48 0x7a38dac9da045198985428f28a6aa58f65b0) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 49 0x4445b9e41a41d966bb4322aeaa0a21001c153)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 48 0x29188362e8f0da0466194c9e11e97233081b) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 48 0x26db551920453362610608259700f11a4cd8) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 49 0x2d354c568b6d3c544aa281c1e5495b2d51205)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 49 0x33057aa62906b4768d03a212ca40d8da42b02)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 48 0x91a4c17066eb49e213a469ae6a266088bdae) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 49 0x30c8a1590606c8290d1cd8ce504494872825c)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 48 0x39a76259972c6d0a6c79592539441506d908) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 49 0x2808c2ca51bb67691330c5ba2a5463554d374)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 48 0x4966a0641a9238bada35189660146dce95b1) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 48 0x69a83578223339535161468599160b900ad2) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 49 0x5589512a76331c08db061115e6b07204de0c5)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 49 0x38ab01b8e5daeb70bb24d610826539d49e692)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 48 0x811391ace353d914ec2ddada200a85983886) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 48 0x80b0d034a6c83b560851e716b7399bb1a0c3)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 48 0xd22430384374384b5134db0c1a0c5ec81490) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 49 0x4a5b4d42097499902c0ac36244ee94bcd9d0c)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 46 0x12c14da005542140c44121c798282171129) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 48 0x22519ea9620581a95d50058c429c5d06b8e3) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 48 0xc46654364741706b66c6c46134452e0ecb70)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 49 0x36d9cb5405c916a261359cc10488aac54692e)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 48 0x8d8ccba6e0b431a2cac8409a1a0c14284001) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 49 0x4b1e36d1ad9b1b0d61a26625039eba631a368)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 48 0x25ac5391d2703880dc38d373b98744d6435e) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 48 0xc2a8d24c494166a6739a416b545766c239b6)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 48 0x420c7069bc04762a4b24aa1a713490255933) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 47 0x8123322c08d1a4455aa9618adbc1e2e214e) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 49 0x3db33216ea71522d59d50366a2f52dc76c701)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 49 0x1c706e6a55709cc5900b8bb194a1696b90814)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 46 0xeac3c09d30122209c5e5312eabacd0591a) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 49 0x69b606bb5a343993644253919288048d5a716)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 47 0x189d9e831a6cb8a7828e2351b4368dc2b4f3) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 49 0x2068283a0302c52d6d12536831ab3a5075071)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 48 0x214853d0b82132a58ca869b370572c65a328) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 47 0x1434e919956e976b44c614312349154306cc) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 49 0x15860d2482bb305b48b8c9892645150201c95)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 49 0x659218662966611a4288a9009c9bbae8f2103)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 48 0x4c8b2855285bb1385aba101d592c1d5aed49) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 49 0x6bb4b9b0c36e6aa5a36d1bd112aa2f48569ac)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 48 0x9312943a0804cdc2b10c6006801249922a5c) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 49 0x619c03193058bc74293c4dc8ca490f05ab912)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 48 0x356d52054c838f4d349866b68920ad0b5590) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 48 0x9504621045b2c06ca4952402846c90a314ad) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 48 0x542cacb2568cb489811445b20ad631396446)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 49 0x5cca741318290ce2d19cda73566450d880ba2)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 48 0x36e4ed95d2a54486de665d969926706f632e) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 49 0x6802c6596d2112943758c1300bb247064ead1)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 48 0xa06af0b708b18ca399b2c104bb08d4281656) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 48 0x78202e9907608eec9a000a49790b6a4db25a)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 48 0x201cde10844b6b00ae2d0875a292188eb284) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 47 0xcc25d575540a68c3472b4e624d68d286a75) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 49 0x20e37120892a13991885980d6d4484650d936)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 49 0x3a684f684a92c095334cae28549278d11972b)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 46 0x23d70c9d02ea4b0846dc3596ed908531081) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 49 0x29a99686a16056e206902b4e6b61a538e23a6)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 47 0x19c84c4342d6ade08819e4ed89c7ac936851) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 49 0x5605c0ead67850e8726ae54a34898b1b40d1d)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 48 0x9989818f638ca05111915db5a0dacec514a2) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 47 0xf14a9150a6b7546cd031165c0289298c39a) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 49 0x300e72e66658b14c8b2634a2e7656362ebcde)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 49 0x12eb2d02f6a99ce1d814d10496a334cd49781)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 48 0x90e4456d54a1555440d4a41870b96c0a84b0) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 49 0x21ad5b1c6c24dcb6676243c0dcb434907014e)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 48 0x5169a075aa4aa26b1638845bba3ca1b41c48) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 49 0x20d5b2245b99d1518a2628bb6d8eac03a61a4)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 48 0x931342d0276605a4852d24ed3666dba93a0d) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 48 0x90a404272852a5390c11e3591702c8946b05) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 48 0xd584647657a64136e6b410c136099d48ada3)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 49 0x682d89540148e24155a0708ce0500f6633b0b)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 48 0x4aad74143030068a91cc542c45040571d909) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 49 0x52804cdd6328386058479985038c4220ac66c)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 48 0x8892f5c3204b458c257881ae699d49216a90) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 49 0x39004aa58c3ac9a5604424476524623ceb636)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 48 0x83019b1904e8ae1a02d5321e34b4cc050972) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 48 0x40e4ed8dc1aa509d5a31cd4301285b2c5aa1) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 49 0x520344e01230336e2aedab6510291755401a9)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 49 0x4220358d1bb227444aad7208881ddae705951)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 46 0xd26575c38ea72a0445080209a1816ac333) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 49 0x2742ae308318476193183578665a8da4aa388)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 47 0xcda8b4f21b0a6b95a33444497537589b14a) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 48 0xa9eb61da46994623064a4266551c6655b563)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 48 0x8943312e98495b5ab251cd4e612566d65705) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 46 0x142e2329936b09550af493445ab26aa2523) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 48 0xc4488ab5d4c0a010dadac16d4628238d3058)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 49 0x359b58e7643957985320e98db4a055e94a4cc)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 48 0x8041523b62ac4ca791af048e89d5a5b694e5) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 49 0x14f679d574b43c19342c9951418a1648ea4d5)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 48 0x21309d20859650accba71a33c2eac4280b2c) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 48 0xaa3899c440e01482d377362d6168f6cdd884)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 3 48 0x370b4b6f402c6a4a50a9c5a48dab9dd68aa0) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 47 0x12d8f65400c24d42a1b49cb59126f3c28805) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 49 0x42595139a99a3819b43d56d5b8d6b02709ce2)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 49 0x1551d90a75a96ae2584cd609678b33460b893)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 46 0xea2858d62072ba726d940d309d090dea75) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 49 0x257350d0a6512c0c7b1ced6b1999d8692dd70)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 47 0x1ac05b10385c4b398a6f0904a90c95c75810) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 49 0x28c088b4c433409ad45765623a5bc941921b4)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 48 0x943076394d11641948d5287332e5b2c8eaaa) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 47 0x15993606da6580eb1988471e2e4413d4c721) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 49 0x471945576d88db1a0517a540b26b11529d935)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 49 0x1c1dd0e95876994c08bb9a6d9b74086449253)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 48 0x4ca31b2f69725a218c61d86d7a909365b71b) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 49 0x550ec534c878114044ebb2b74d452a15b08c5)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 48 0x84284594c9a90cc72cb59202d5e61134bb53) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 49 0x13663629a64c6b210cb06a109230d434b4033)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 48 0x8e0d2948436484c68605192b78e85b6b4ab3) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 48 0x89618576319b00c706276185a622e46b1c4b) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 48 0x594c1ca0283481e0430c6905c833534067a9)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 49 0x1634c34b85b85964104aa3d4a871966ae9cee)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 48 0x54506285bb242212085b6d00b09c311251a9) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 49 0x488e8455a0a3317509998b3ab735a348e1a1b)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 48 0x9596de1701b468859426964831e0b5ad62dc) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 49 0x1258a8b29329eac29834080ca269a9d763b69)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 48 0x5b6335a8bd6d372270d5931d02a062d75283) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 48 0x904aa8c0c89976dc0daa1d9981402d1533b5) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 49 0x1231142d016c57593413423486a82620a1304)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 49 0x640b545151dab198ada428ab3aa51b035145b)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 46 0x202c918c4c47697823ae816c4275559a6c9) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 49 0x542886c2b30f26044d669413006a650b017b2)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 47 0x15b914060cd209c7989102f4909cdb2ae063) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 49 0x2014a099a30e14c0334ae87930e58aab00691)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 3 48 0x8f57106f55609a44801756b07405654c5aaa) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 47 0x11560688618aa9256b504b225a06e66c962d) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 49 0x1936c9d46117061119094c55922e0a296bd35)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 49 0x54d50303a2b4b8747484d314b6e1654509675)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 48 0x2d2705ab18ac536ab1149a186648a1b9854d) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 49 0x5c8910b364a6d8602d6c34b0e39e852360ab5)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 48 0xb42d58420a9245910a65112bc9c10d60884b) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 48 0x2eb8f66a68c057415c8011a675544aae226d)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 48 0x84130c668d4209a77391e1610cc2db50424c) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 47 0x6c59592c454103664308cc3a436ea15431b) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 49 0x613401950bb64cc5080c5c78acb314ac6ab26)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 49 0x3d1b67488d843d5028b12c06242d2d6c648c2)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 48 0x29ac19436989780964b4620a8f2891723426) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 49 0x30d1cd30e80b19880b6b567541887424a2ab0)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 48 0x63042ea25b4315a12421b1846766b3440732) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 49 0x4d8960b123c1a2aa771cc31294d668b721d58)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 48 0x495223af23410f2c04d9c3a4aec4043a4028) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 48 0x94d12659a64a2b1062a12aa0559c5e5992cb) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 49 0x2386781c8c2590a9b8a8ae86552a8d669dc43)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 49 0x1aaca51046d8b8d62d1296b462eb981d1556b)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 48 0x26e0e9d89c6eb5d271c6b2e6092849a0a761) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 48 0x8a53a54c13181868eb90134dc89c4dd0171e)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 48 0xc6a21478b42d09316acca321c0168e0ded31) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 49 0x23a12108dc45b81e9a28ee95575665b0b298a)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 46 0x1429e72bd6c354a0c4e546984134d4923a4) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 48 0xb1d31d29a2a26013042016e914e4358a1876) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 49 0x2af1b5446d88380438a56a8e9cd8663a4ed82)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 49 0x5aabac83b476c4a3d28263389c1908e67408b)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 48 0x864523231674868a5c6a8af10ce4868b568c) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 49 0x115ead8d5171e0756b68a649ab5e0a448a51a)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 48 0x714153a6aaaa849b71883acebb254334b640) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 48 0x4e30ca30a15528e78445a498cd58de176850)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 48 0x2503444e651b36da4544b5505a6386542305) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 47 0x12e14608b30cdb113034a8286da4a6992aa9) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 49 0x16992065738e58e19848528eaaf1c965852da)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 49 0x4d26b0450e28501521ad36055049a32114041)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 48 0x8e0d8a8c827056c70a02d71e48206a740592) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 49 0x5d5a9018d452b6db058a89b0982655200a909)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 48 0x3622dc4a39008de78a0e60f6a23ad0323483) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 49 0x55968ed109508a09b18099554c5904480e059)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 48 0x853a2474910b215a5111bc2004868825c420) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 48 0x702d0d3a192b60aaa4c068369539431ae0d0) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 49 0x454db2bd62099addd1d095c2a9663ac01bd41)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 49 0x5508ae652c95845246819484b0ea1924aeb24)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 48 0x222c1c8ca10d31d79435d4263b264b65b958) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 49 0x27601688da3422f2269d7058b031cd527218a)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 48 0xa642257a9d16512451d9500c34324cb9baac) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 49 0x1b1180324468277528d32a10d1a354916620b)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 48 0x896b5dc1408979b089c2d58171a4adcdd22b) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 48 0x283734a6dce5c23d4b7020b22a6c1b984771) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (encodedSized 8 3 49 0x6c1b46e5b330e22b5a8b2ec0c79803344c30b)
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 49 0x3ca8a93055836b48b4cba34427a9681cd2082)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 3 48 0x513c0ace9ce6581a85c45409b08c2a2d0ce4) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 49 0x1d60a458f68437a54b169945b0b08d639c369)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 48 0xa239835828025b481b09354b4890b2aed793) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 49 0x2b31c74d2dcc53ac751c736c3409241af2088)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 48 0x38a8a38e94b4a4215642d995cc92402c6213) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 3 48 0x31e3b46ce4832d6cdeb188b5a11cb6590a6d) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
def R37 : Digits := (encodedSized 8 3 49 0x1689675144a220b0cab43012a89284a452093)
theorem u37 : PowerClaim 7 F R36 1 R36 := powOneStep 7 _ _
def r37_2 : Digits := (encodedSized 8 3 49 0x2b40b5d32b371950545464a9ba04430143073)
theorem p37_2 : PowerClaim 7 F R36 2 r37_2 := by
  exact mulStep 7 F R36 R36 r37_2 (encodedSized 8 3 48 0x2d53454104ee9b292e3758f1946d928c18a4) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 8 3 49 0x12046e446ecb6c2131a5a1c06c9ed14d69ab5)
theorem p37_3 : PowerClaim 7 F R36 3 r37_3 := by
  exact mulStep 7 F r37_2 R36 r37_3 (encodedSized 8 3 48 0xb72a1cb928f25b2882ab3733440dac495d0d) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 8 3 49 0x4c55d639b6795a6068b78a01801b258900173)
theorem p37_6 : PowerClaim 7 F R36 6 r37_6 := by
  exact mulStep 7 F r37_3 r37_3 r37_6 (encodedSized 8 3 48 0x2d4c4c2c621e212199174ca63401a051c423) R36 7 3 3 6 (by decide) p37_3 p37_3 (by decide)
theorem p37_7 : PowerClaim 7 F R36 7 R37 := by
  exact mulStep 7 F r37_6 R36 R37 (encodedSized 8 3 48 0x60eb10c4b78d30b75aaa0bb427562a9814ec) R36 7 6 1 7 (by decide) p37_6 u37 (by decide)
theorem frob37 : FrobClaim 7 F 37 R37 :=
  powerStepAt 7 F R36 R37 36 37 (by decide) frob36 p37_7
def R38 : Digits := (encodedSized 8 3 49 0x6c556818acd05b4682cd01349701226555509)
theorem u38 : PowerClaim 7 F R37 1 R37 := powOneStep 7 _ _
def r38_2 : Digits := (encodedSized 8 3 49 0x40c48ae089812a6bc2ea4bcc283349249c8d4)
theorem p38_2 : PowerClaim 7 F R37 2 r38_2 := by
  exact mulStep 7 F R37 R37 r38_2 (encodedSized 8 3 48 0x2258a6983452490835c189a4809695376d99) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 8 3 49 0x2289123d8617322a29261a4f68c0c1432cd8c)
theorem p38_3 : PowerClaim 7 F R37 3 r38_3 := by
  exact mulStep 7 F r38_2 R37 r38_3 (encodedSized 8 3 48 0x8ac8b09ae76075c8db2e3c1ca0c019ac4003) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 8 3 49 0x504c0498e995b1a1d08ae1a304ee054149930)
theorem p38_6 : PowerClaim 7 F R37 6 r38_6 := by
  exact mulStep 7 F r38_3 r38_3 r38_6 (encodedSized 8 3 48 0x855c305b544c672b16a988aa98bc756eba6e) R37 7 3 3 6 (by decide) p38_3 p38_3 (by decide)
theorem p38_7 : PowerClaim 7 F R37 7 R38 := by
  exact mulStep 7 F r38_6 R37 R38 (encodedSized 8 3 48 0xb828e44f0aa99ac132dada68a252aa223bb4) R37 7 6 1 7 (by decide) p38_6 u38 (by decide)
theorem frob38 : FrobClaim 7 F 38 R38 :=
  powerStepAt 7 F R37 R38 37 38 (by decide) frob37 p38_7
def R39 : Digits := (encodedSized 8 3 49 0x58d449d19ada46d14dca892d314179d42bb8e)
theorem u39 : PowerClaim 7 F R38 1 R38 := powOneStep 7 _ _
def r39_2 : Digits := (encodedSized 8 3 49 0x5d82b2ac9d3011706f2a469a920b614018410)
theorem p39_2 : PowerClaim 7 F R38 2 r39_2 := by
  exact mulStep 7 F R38 R38 r39_2 (encodedSized 8 3 48 0x2c358eaacda11a952ab644de86639878dd9b) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 8 3 49 0x3355440c641a2d93ad2a0bd726982920a2b48)
theorem p39_3 : PowerClaim 7 F R38 3 r39_3 := by
  exact mulStep 7 F r39_2 R38 r39_3 (encodedSized 8 3 48 0x54b561706482251519b4929029eb2b89cc58) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 8 3 49 0x3330a50145088c6ac7526b4515036daa5d46e)
theorem p39_6 : PowerClaim 7 F R38 6 r39_6 := by
  exact mulStep 7 F r39_3 r39_3 r39_6 (encodedSized 8 3 48 0x4415b00664518d84036244153ae54950a393) R38 7 3 3 6 (by decide) p39_3 p39_3 (by decide)
theorem p39_7 : PowerClaim 7 F R38 7 R39 := by
  exact mulStep 7 F r39_6 R38 R39 (encodedSized 8 3 48 0x825ce29264db860b959533438e5a18374310) R38 7 6 1 7 (by decide) p39_6 u39 (by decide)
theorem frob39 : FrobClaim 7 F 39 R39 :=
  powerStepAt 7 F R38 R39 38 39 (by decide) frob38 p39_7
def R40 : Digits := (encodedSized 8 3 49 0x48c0ba594a31c356781d958912d8b9685dcd0)
theorem u40 : PowerClaim 7 F R39 1 R39 := powOneStep 7 _ _
def r40_2 : Digits := (encodedSized 8 3 49 0x5260daca4a9acca3da52903612c4113cb6c98)
theorem p40_2 : PowerClaim 7 F R39 2 r40_2 := by
  exact mulStep 7 F R39 R39 r40_2 (encodedSized 8 3 48 0x8a859c8ebb135ad6d5705c368cd762cce693) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 8 3 49 0x4da83068abd6342dd18402832864a81961986)
theorem p40_3 : PowerClaim 7 F R39 3 r40_3 := by
  exact mulStep 7 F r40_2 R39 r40_3 (encodedSized 8 3 48 0x8584cc50a9b020362bc4c041518884886d0b) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 8 3 49 0x44814836da68b15a503cb260ea9ac1871632b)
theorem p40_6 : PowerClaim 7 F R39 6 r40_6 := by
  exact mulStep 7 F r40_3 r40_3 r40_6 (encodedSized 8 3 48 0x464d820d0028732760a9544907115a01bc01) R39 7 3 3 6 (by decide) p40_3 p40_3 (by decide)
theorem p40_7 : PowerClaim 7 F R39 7 R40 := by
  exact mulStep 7 F r40_6 R39 R40 (encodedSized 8 3 48 0xd086aeb00c250f00db588298752c88450a45) R39 7 6 1 7 (by decide) p40_6 u40 (by decide)
theorem frob40 : FrobClaim 7 F 40 R40 :=
  powerStepAt 7 F R39 R40 39 40 (by decide) frob39 p40_7
def R41 : Digits := (encodedSized 8 3 49 0x3880563033d5616980461c32c21148368d629)
theorem u41 : PowerClaim 7 F R40 1 R40 := powOneStep 7 _ _
def r41_2 : Digits := (encodedSized 8 3 49 0x6646955cacae060baec98c22123192281a0e8)
theorem p41_2 : PowerClaim 7 F R40 2 r41_2 := by
  exact mulStep 7 F R40 R40 r41_2 (encodedSized 8 3 48 0x580b66c25b4e66c385c0690ab81ae97b68b0) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 8 3 49 0x6bb62367282698abb102a54a48b6b1cb7588a)
theorem p41_3 : PowerClaim 7 F R40 3 r41_3 := by
  exact mulStep 7 F r41_2 R40 r41_3 (encodedSized 8 3 48 0x725c14536aa8355d2eda36d82a6374128429) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 8 3 49 0x13a05a4440ac1126d72d50d9b8c634e254b56)
theorem p41_6 : PowerClaim 7 F R40 6 r41_6 := by
  exact mulStep 7 F r41_3 r41_3 r41_6 (encodedSized 8 3 48 0x35645039576111d70525210eb0b2c9b05b01) R40 7 3 3 6 (by decide) p41_3 p41_3 (by decide)
theorem p41_7 : PowerClaim 7 F R40 7 R41 := by
  exact mulStep 7 F r41_6 R40 R41 (encodedSized 8 3 48 0x94211d8db89448e2546dc4c95205a68d0ae4) R40 7 6 1 7 (by decide) p41_6 u41 (by decide)
theorem frob41 : FrobClaim 7 F 41 R41 :=
  powerStepAt 7 F R40 R41 40 41 (by decide) frob40 p41_7
def R42 : Digits := (encodedSized 8 3 49 0x1863b61019802cdcade8a201a20d7994e1b43)
theorem u42 : PowerClaim 7 F R41 1 R41 := powOneStep 7 _ _
def r42_2 : Digits := (encodedSized 8 3 49 0x12602d987254d82aa84596d89202149926b74)
theorem p42_2 : PowerClaim 7 F R41 2 r42_2 := by
  exact mulStep 7 F R41 R41 r42_2 (encodedSized 8 3 48 0x54ac40d038990354836d8a1b72860b531c9d) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 8 3 49 0x1b91666b9cc12a12ceda858dec12b5d144d2b)
theorem p42_3 : PowerClaim 7 F R41 3 r42_3 := by
  exact mulStep 7 F r42_2 R41 r42_3 (encodedSized 8 3 48 0x6f032d0158040a6a0091c676395150af669b) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 8 3 49 0x324303366cd4330dd50303b6c8c1533554305)
theorem p42_6 : PowerClaim 7 F R41 6 r42_6 := by
  exact mulStep 7 F r42_3 r42_3 r42_6 (encodedSized 8 3 48 0x325a19971274a19b9db1841b084b50458465) R41 7 3 3 6 (by decide) p42_3 p42_3 (by decide)
theorem p42_7 : PowerClaim 7 F R41 7 R42 := by
  exact mulStep 7 F r42_6 R41 R42 (encodedSized 8 3 48 0x4e838ccb6c25741d10d3300b716629c934a6) R41 7 6 1 7 (by decide) p42_6 u42 (by decide)
theorem frob42 : FrobClaim 7 F 42 R42 :=
  powerStepAt 7 F R41 R42 41 42 (by decide) frob41 p42_7
def R43 : Digits := (encodedSized 8 3 49 0x5b01d42896c9c99a22030350bad88a95aad08)
theorem u43 : PowerClaim 7 F R42 1 R42 := powOneStep 7 _ _
def r43_2 : Digits := (encodedSized 8 3 49 0x340889d3a6671360b03daed532425402e1a30)
theorem p43_2 : PowerClaim 7 F R42 2 r43_2 := by
  exact mulStep 7 F R42 R42 r43_2 (encodedSized 8 3 48 0x2a3626cf67236587615b57884d3302c1b096) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_3 : Digits := (encodedSized 8 3 48 0x4992e08252643b019c56ac3450438458ead3)
theorem p43_3 : PowerClaim 7 F R42 3 r43_3 := by
  exact mulStep 7 F r43_2 R42 r43_3 (encodedSized 8 3 48 0x6ced6a4ed65ed610c6a2c848b9bb28aebb25) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
def r43_6 : Digits := (encodedSized 8 3 49 0x25630f109dcccc4067078404a6002f418c4eb)
theorem p43_6 : PowerClaim 7 F R42 6 r43_6 := by
  exact mulStep 7 F r43_3 r43_3 r43_6 (encodedSized 8 3 46 0x25cb696532b372944a568e5ad222bcad864) R42 7 3 3 6 (by decide) p43_3 p43_3 (by decide)
theorem p43_7 : PowerClaim 7 F R42 7 R43 := by
  exact mulStep 7 F r43_6 R42 R43 (encodedSized 8 3 48 0x5503a968a1b415d6ad50b8ca05999bc68336) R42 7 6 1 7 (by decide) p43_6 u43 (by decide)
theorem frob43 : FrobClaim 7 F 43 R43 :=
  powerStepAt 7 F R42 R43 42 43 (by decide) frob42 p43_7
def R44 : Digits := (encodedSized 8 3 49 0x62cb560193380aa037161ab71c72798ae06a4)
theorem u44 : PowerClaim 7 F R43 1 R43 := powOneStep 7 _ _
def r44_2 : Digits := (encodedSized 8 3 49 0x649a533db0598d94c4a649930a9d4da133b28)
theorem p44_2 : PowerClaim 7 F R43 2 r44_2 := by
  exact mulStep 7 F R43 R43 r44_2 (encodedSized 8 3 48 0x97590a0f0c092e20145ac2620f14f671b130) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_3 : Digits := (encodedSized 8 3 49 0x36196182a4b094a6b008504e9a5192b383655)
theorem p44_3 : PowerClaim 7 F R43 3 r44_3 := by
  exact mulStep 7 F r44_2 R43 r44_3 (encodedSized 8 3 48 0x42d6918b55ac16348a25100d49e4de312386) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
def r44_6 : Digits := (encodedSized 8 3 48 0x9b4c9b4862f6a41674c53533c1e4929405aa)
theorem p44_6 : PowerClaim 7 F R43 6 r44_6 := by
  exact mulStep 7 F r44_3 r44_3 r44_6 (encodedSized 8 3 48 0x5a56b0a0a3020196561abd212286c4d40996) R43 7 3 3 6 (by decide) p44_3 p44_3 (by decide)
theorem p44_7 : PowerClaim 7 F R43 7 R44 := by
  exact mulStep 7 F r44_6 R43 R44 (encodedSized 8 3 47 0x18184c3517ad112459d449821020d6140d9a) R43 7 6 1 7 (by decide) p44_6 u44 (by decide)
theorem frob44 : FrobClaim 7 F 44 R44 :=
  powerStepAt 7 F R43 R44 43 44 (by decide) frob43 p44_7
def R45 : Digits := (encodedSized 8 3 49 0x5698db1a2416a966ab456400e2b3af007291c)
theorem u45 : PowerClaim 7 F R44 1 R44 := powOneStep 7 _ _
def r45_2 : Digits := (encodedSized 8 3 49 0x40244b494ec96a422567b5a9cd8e10ac120e0)
theorem p45_2 : PowerClaim 7 F R44 2 r45_2 := by
  exact mulStep 7 F R44 R44 r45_2 (encodedSized 8 3 48 0x3b609a7654904e12e266d6d3b5940029b0f6) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_3 : Digits := (encodedSized 8 3 49 0x3425723864063162b9b6c2172a596db2d26cd)
theorem p45_3 : PowerClaim 7 F R44 3 r45_3 := by
  exact mulStep 7 F r45_2 R44 r45_3 (encodedSized 8 3 48 0x6322d1a90d284dab4d1b2c95b350c030b656) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
def r45_6 : Digits := (encodedSized 8 3 48 0xc81a1db934c922c510122d91625c29c1c8e9)
theorem p45_6 : PowerClaim 7 F R44 6 r45_6 := by
  exact mulStep 7 F r45_3 r45_3 r45_6 (encodedSized 8 3 48 0x405cf06e366670ec5384e8c587429882ac5a) R44 7 3 3 6 (by decide) p45_3 p45_3 (by decide)
theorem p45_7 : PowerClaim 7 F R44 7 R45 := by
  exact mulStep 7 F r45_6 R44 R45 (encodedSized 8 3 47 0x6a8b4b1c1665568d129a92e61912d06db80) R44 7 6 1 7 (by decide) p45_6 u45 (by decide)
theorem frob45 : FrobClaim 7 F 45 R45 :=
  powerStepAt 7 F R44 R45 44 45 (by decide) frob44 p45_7
def R46 : Digits := (encodedSized 8 3 49 0x1563613c1d79c0848f11185b14e51a82605b5)
theorem u46 : PowerClaim 7 F R45 1 R45 := powOneStep 7 _ _
def r46_2 : Digits := (encodedSized 8 3 49 0x5cf66631ab1360560e8b0b056c96b99703d73)
theorem p46_2 : PowerClaim 7 F R45 2 r46_2 := by
  exact mulStep 7 F R45 R45 r46_2 (encodedSized 8 3 48 0x9b5361d109140297b6804298d2566c733254) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_3 : Digits := (encodedSized 8 3 49 0x5c721682a850646e831725cf3cb44b6d55c4a)
theorem p46_3 : PowerClaim 7 F R45 3 r46_3 := by
  exact mulStep 7 F r46_2 R45 r46_3 (encodedSized 8 3 48 0x80071814c8e48c1122199099874c42742b42) R45 7 2 1 3 (by decide) p46_2 u46 (by decide)
def r46_6 : Digits := (encodedSized 8 3 48 0x326d93348b9a092110a29042430ca8d0a26a)
theorem p46_6 : PowerClaim 7 F R45 6 r46_6 := by
  exact mulStep 7 F r46_3 r46_3 r46_6 (encodedSized 8 3 48 0x8618ec34b633ae62c177341ba859701a3c9e) R45 7 3 3 6 (by decide) p46_3 p46_3 (by decide)
theorem p46_7 : PowerClaim 7 F R45 7 R46 := by
  exact mulStep 7 F r46_6 R45 R46 (encodedSized 8 3 47 0x143a259426983562d016ac85883b5b11e532) R45 7 6 1 7 (by decide) p46_6 u46 (by decide)
theorem frob46 : FrobClaim 7 F 46 R46 :=
  powerStepAt 7 F R45 R46 45 46 (by decide) frob45 p46_7
def R47 : Digits := (encodedSized 8 3 49 0x295e195083896b49b2904a80e132da1524769)
theorem u47 : PowerClaim 7 F R46 1 R46 := powOneStep 7 _ _
def r47_2 : Digits := (encodedSized 8 3 49 0x216072bd41c9dd2b991d4c36bb9249ac29ca4)
theorem p47_2 : PowerClaim 7 F R46 2 r47_2 := by
  exact mulStep 7 F R46 R46 r47_2 (encodedSized 8 3 48 0x35907138a9586ddccd572b0e6de46c229280) R46 7 1 1 2 (by decide) u47 u47 (by decide)
def r47_3 : Digits := (encodedSized 8 3 49 0x158b488ce56eeb99c28790a9daa001e0f5360)
theorem p47_3 : PowerClaim 7 F R46 3 r47_3 := by
  exact mulStep 7 F r47_2 R46 r47_3 (encodedSized 8 3 48 0x59956b253421d8180456d42501e8b468a5ac) R46 7 2 1 3 (by decide) p47_2 u47 (by decide)
def r47_6 : Digits := (encodedSized 8 3 49 0x595b55bb81600cccc22b3475814b0e9714426)
theorem p47_6 : PowerClaim 7 F R46 6 r47_6 := by
  exact mulStep 7 F r47_3 r47_3 r47_6 (encodedSized 8 3 48 0x3694f6cf33adaa8083a692dc50928991bc6b) R46 7 3 3 6 (by decide) p47_3 p47_3 (by decide)
theorem p47_7 : PowerClaim 7 F R46 7 R47 := by
  exact mulStep 7 F r47_6 R46 R47 (encodedSized 8 3 48 0xb6c8109332511abb7152d015306384d1ead3) R46 7 6 1 7 (by decide) p47_6 u47 (by decide)
theorem frob47 : FrobClaim 7 F 47 R47 :=
  powerStepAt 7 F R46 R47 46 47 (by decide) frob46 p47_7
def R48 : Digits := (encodedSized 8 3 49 0x4a1b2b2b4a3a130b28a65b758ce44aa5aa971)
theorem u48 : PowerClaim 7 F R47 1 R47 := powOneStep 7 _ _
def r48_2 : Digits := (encodedSized 8 3 49 0x2ba229c94361cccd35cc4a4232ce324c4328a)
theorem p48_2 : PowerClaim 7 F R47 2 r48_2 := by
  exact mulStep 7 F R47 R47 r48_2 (encodedSized 8 3 48 0x9b1ce2a541122da35694aa148ca41b66101c) R47 7 1 1 2 (by decide) u48 u48 (by decide)
def r48_3 : Digits := (encodedSized 8 3 48 0x822700345636a32c4a79d64e76da93841d82)
theorem p48_3 : PowerClaim 7 F R47 3 r48_3 := by
  exact mulStep 7 F r48_2 R47 r48_3 (encodedSized 8 3 48 0x84290c9a4550681c50920811c061a68dd8e8) R47 7 2 1 3 (by decide) p48_2 u48 (by decide)
def r48_6 : Digits := (encodedSized 8 3 49 0x48aa42c5a662dd44842755d5bb9bd1ac2a632)
theorem p48_6 : PowerClaim 7 F R47 6 r48_6 := by
  exact mulStep 7 F r48_3 r48_3 r48_6 (encodedSized 8 3 46 0x12490d8300571641555b0ed730486a91b56) R47 7 3 3 6 (by decide) p48_3 p48_3 (by decide)
theorem p48_7 : PowerClaim 7 F R47 7 R48 := by
  exact mulStep 7 F r48_6 R47 R48 (encodedSized 8 3 48 0x3011736c372511b0586ada45a314f04c2aab) R47 7 6 1 7 (by decide) p48_6 u48 (by decide)
theorem frob48 : FrobClaim 7 F 48 R48 :=
  powerStepAt 7 F R47 R48 47 48 (by decide) frob47 p48_7
def R49 : Digits := (Digits.leaf [0, 1])
theorem u49 : PowerClaim 7 F R48 1 R48 := powOneStep 7 _ _
def r49_2 : Digits := (encodedSized 8 3 48 0x4aba96acd448025b4d2f410430e295b2970c)
theorem p49_2 : PowerClaim 7 F R48 2 r49_2 := by
  exact mulStep 7 F R48 R48 r49_2 (encodedSized 8 3 48 0x4051114455957a698a79a95623330b0a4b5d) R48 7 1 1 2 (by decide) u49 u49 (by decide)
def r49_3 : Digits := (encodedSized 8 3 49 0x28aa94946dd122f3402ce9af42c6456584722)
theorem p49_3 : PowerClaim 7 F R48 3 r49_3 := by
  exact mulStep 7 F r49_2 R48 r49_3 (encodedSized 8 3 47 0x6d98d544003b4694544e023a0574edacc76) R48 7 2 1 3 (by decide) p49_2 u49 (by decide)
def r49_6 : Digits := (encodedSized 8 3 49 0x6d8cae3932695228342c652018290488808dd)
theorem p49_6 : PowerClaim 7 F R48 6 r49_6 := by
  exact mulStep 7 F r49_3 r49_3 r49_6 (encodedSized 8 3 48 0x9894c94a828b315689a325aa24ccdd376c0c) R48 7 3 3 6 (by decide) p49_3 p49_3 (by decide)
theorem p49_7 : PowerClaim 7 F R48 7 R49 := by
  exact mulStep 7 F r49_6 R48 R49 (encodedSized 8 3 48 0x644aebd2251814a85895669e90a8854eaaf1) R48 7 6 1 7 (by decide) p49_6 u49 (by decide)
theorem frob49 : FrobClaim 7 F 49 R49 :=
  powerStepAt 7 F R48 R49 48 49 (by decide) frob48 p49_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 49 0x58ebdb535bc3269e84d136815a90076c40698) (encoded 8 0 0x152364) (encoded 16 3 0x4367b4b8b56473948839278c866a957312388845266400269655543) (encoded 4 1 0x340000) frob1 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 7 F 7 := by
  refine ⟨coprimeStep 7 7 F R7 (encodedSized 8 3 49 0x612c0c1a5a8d2c5eb9a36c1a1b65353ce4572) (encodedSized 8 3 49 0x36d47100f208842e50e213aceceba74b88c66) (encoded 8 3 0x851d94d8db6a06061b948c962963185535a5) (encoded 32 4 0x8000200c869d526a9d56c92940ca47a9c4a19480110402c030000000000000000000000000000000000000000000000000000000000000040008402) (encoded 32 4 0x20080300000000000000000000000000000000000000000810091067780c22b94a5b14872a4f5e314c635a8d9d2acfba745ef942485c52b4806100040) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 49 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 49 (by decide) (by decide) (by decide) R49 frob49 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 24 at hle
  change d ∣ 49 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he7 : d = 7
  · subst d; exact coprime7
  interval_cases d <;> norm_num at *
end Factor65

namespace Factor66
def F : Digits := (encodedSized 2 3 54 0x3b3800003b383b)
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
def R6 : Digits := (encodedSized 2 3 49 0x1d8010000d917)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 12 0xd45) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 50 0x2680351406a2e)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 44 0xece0ec01901) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 52 0x9a00f0543aa90)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 46 0x35f635c07ddc) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 52 0xa80f044aa299a)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 50 0x35f635c07e806) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 48 0xe0a8a0012022)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 50 0x3670763b36172) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 48 0x9011d08a5054)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 42 0x3b005c583b0) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 50 0x2a001a0ab0114)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 42 0x35c07076d9c) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 53 0x1f3c5a8a0f2d2b)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 46 0x36707600ec01) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 53 0x1d225eda1c5cd3)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 52 0xef87076d45ea2) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 47 0x5e41fe1a5e40)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 52 0xecd6aa3f8ce3b) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 53 0x16e8016e9787e9)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 40 0xdaa55a7fff) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 52 0xda7fffff2580f)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 52 0xda7fffff255aa) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 53 0x1c59999985c018)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 50 0x38b333330b803) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 53 0x12035353415002)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 52 0xec0c0c0ce000e) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 52 0xb0a87b28cb90b)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 52 0xd701c1011600d) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 52 0x808bfcf044008)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 50 0x369104d033803) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 47 0x48f330c0870d)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 50 0x3514150064d03) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 53 0x1a4d542831b3f6)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 40 0xd7027ff255) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 52 0xc8221aee0e6e6)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 52 0xe2189f2b9471e) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 53 0x18c4cb0a194f44)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 50 0x38643f5864eb0) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 52 0xee36f6b31cd3e)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 52 0xe17cfcfc1378a) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 52 0xd2dd50af6782f)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 50 0x3b3b69c96e2c1) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 53 0x11c5cc7b0072af)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 50 0x388611552c726) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 53 0x1986dbd3c3fdaf)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 52 0xd4bc8c8a28a26) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 50 0x35229de7a9d3d)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 52 0xe1a5ea2506118) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 51 0x5b559c499ec9f)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 46 0x38880880bd2a) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 53 0x1fdd3bfe760e82)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 48 0xda7c4266c505) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 50 0x32f4f0a9f8315)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 52 0xefbc07dd29817) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 52 0xec019e069418b)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 46 0x3867819e3006) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 45 0x1d8045c1c580)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 50 0x3b383b00b0bbb) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 53 0x12115142121340)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 36 0xece0ec0c0) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 52 0xa1a83b00b0b8f)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 52 0xd7011600d7d8d) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 52 0xc48ac440808b8)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 50 0x3645800035f63) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 40 0xca80404540)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 50 0x385c580000000) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 53 0x13984400121257)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 2 26 0x3867585) 7 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 3 48 0xca81ca44ca80)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 52 0xd7e06760d7e0b) 7 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 3 51 0x628018a07a391)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 42 0x3867585cb97) 7 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 3 52 0xa9972e5c10e54)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 3 48 0xe172e5cb784b) 7 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 3 53 0x1ddda9f371872f)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 50 0x3670979ed179d) 7 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 3 53 0x19d2016cd2bfaf)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 3 52 0xeced45eac4426) 7 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 3 53 0x19c36ca118d5af)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 52 0xe1a8760035226) 7 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 3 51 0x5f679e79b8f99)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 52 0xe1a8a28ac9de4) 7 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 3 52 0xa612b92b34ab7)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 3 48 0xdaa82a827282) 7 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 3 53 0x10fcfd618c019c)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 3 50 0x364b76bdfd3df) 7 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 3 52 0xecfd9170f0e0f)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 3 52 0xd46b6cdbd4dbd) 7 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 3 48 0xd9c10116d9c0)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 3 50 0x3b3800ecdb00b) 7 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 3 33 0x1d9c1d800)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 3 42 0x38b0808b800) 7 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (Digits.leaf [0, 1])
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 1 12 0xece) 7 52 53 (by decide) frob52 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 52 0xb7400000b740b) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x4c0000004c004) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 53 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 53 (by decide) (by decide) (by decide) R53 frob53 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 26 at hle
  change d ∣ 53 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor66
