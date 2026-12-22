import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor154
def F : Digits := (encodedSized 16 2 17 0x127038a35a8081564)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 11 F 0 R0 := rootStep 11 _
def R1 : Digits := (encodedSized 2 1 12 0x800)
theorem u1 : PowerClaim 11 F R0 1 R0 := powOneStep 11 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 11 F R0 2 r1_2 := by
  exact mulStep 11 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 11 F R0 4 r1_4 := by
  exact mulStep 11 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 5 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 11 F R0 5 r1_5 := by
  exact mulStep 11 F r1_4 R0 r1_5 (Digits.leaf []) R0 5 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 11 F R0 10 r1_10 := by
  exact mulStep 11 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 5 5 5 10 (by decide) p1_5 p1_5 (by decide)
theorem p1_11 : PowerClaim 11 F R0 11 R1 := by
  exact mulStep 11 F r1_10 R0 R1 (Digits.leaf []) R0 5 10 1 11 (by decide) p1_10 u1 (by decide)
theorem frob1 : FrobClaim 11 F 1 R1 :=
  powerStepAt 11 F R0 R1 0 1 (by decide) frob0 p1_11
def R2 : Digits := (encodedSized 16 1 16 0xa6893867409620a2)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 16 1 16 0x3048829169671663)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf [2, 1, 0, 9, 8, 9, 1]) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 1 15 0x3a6323a83894593)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 15 0x9484672976014a7) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 1 16 0x1a78a1837112a871)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 10 0x34aa238a08) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 1 16 0x2775493294244a60)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 1 15 0x175988a3a930033) R1 5 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x239a377a615) R1 5 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 1 16 0x72a154111479a2a7)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 1 16 0x911867847910a11a)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 1 15 0x18867a21a347a14) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 1 16 0x78a94366192a1941)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 1 15 0x4a4244098813840) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 1 16 0xa531020a30143535)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 1 15 0x443111697810092) R2 5 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 8 1 15 0x1200cc556141)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 1 15 0x1a37386708a3046) R2 5 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 1 14 0x76639399a97967) R2 5 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 1 16 0x355633862a51a519)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 1 16 0x1474965501207931)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 1 15 0x577277787370081) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 1 15 0x856623573212a04)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 1 15 0x16008a072025442) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 1 16 0x990631526678a300)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 1 14 0x15513220785857) R3 5 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 1 16 0x14332a8855670454)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 1 15 0x40926374860743a) R3 5 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 1 15 0x7527a27424270a2) R3 5 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 1 16 0x5662615018350028)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 1 16 0x2104213528a69995)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 1 15 0x911035110094a48) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 1 16 0x5a57046431742000)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 1 15 0x4735671201a0799) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 1 16 0x4743038816781227)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 1 15 0x431492941336491) R4 5 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 1 16 0x4900814773869673)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 1 15 0x5294584658a56a6) R4 5 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 1 15 0x111546026051822) R4 5 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 1 16 0xa281216801805631)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 1 16 0xaa79469253664780)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 1 15 0x3a0016942844945) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 1 16 0x28168617a6707725)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 1 15 0x102817414558007) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 1 16 0xa417646787828802)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 1 15 0xaa829286a823a64) R5 5 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 1 16 0x5490729430a60429)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 1 15 0x115a9a9a6312107) R5 5 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 1 15 0x3019520515764a4) R5 5 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 1 16 0x4569573090664a57)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 1 16 0x6021846a094071aa)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 1 15 0x154945292192716) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 1 16 0x917323827a287084)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 1 15 0x354242249933412) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 1 16 0x795597025577924a)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 1 15 0x22548a3a2971494) R6 5 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 1 16 0x38104a31aa424282)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 1 15 0x5659881a8230068) R6 5 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 1 15 0x8483926a234a107) R6 5 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 1 16 0x6913950277149071)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 1 16 0x8956312592759659)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 1 15 0x580aa586aa7724a) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 1 16 0x44a1959457011845)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 1 15 0x950868569232748) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 1 16 0x2a3730a4aa91a739)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 1 15 0x548416177706101) R7 5 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 1 16 0x9484289497466173)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 1 15 0x4a90907571791a3) R7 5 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 1 15 0x308207855880345) R7 5 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 1 14 0x83187750697002)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 1 16 0x2090227a57430600)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 1 15 0x3300083931663a3) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 1 16 0x6754207a60345395)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 1 15 0x432834933174017) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 1 16 0xa374755846380933)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 1 15 0x328912023886946) R8 5 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 1 16 0x13842a1221423340)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 1 15 0x1345706416a4175) R8 5 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 1 15 0x6440607078983a5) R8 5 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 1 16 0x8945564a22538163)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 1 16 0x4a3a636825aa0679)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 1 11 0x981a8a07477) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 1 16 0x25210355a8345569)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 1 15 0x5445668824a6037) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 1 16 0x67169a802634a934)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 1 13 0x5338749905a89) R9 5 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 1 16 0x6113653a52201127)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 1 15 0x315301435978395) R9 5 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 1 13 0x4780777a63150) R9 5 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 1 16 0x17109356382a6308)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 1 16 0x29244059077a5886)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 1 15 0x9566689381657a9) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 1 16 0x4734113741720787)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 1 15 0x4650132a764677a) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 1 16 0x6439845102431876)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 1 15 0xa6a196992466051) R10 5 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 1 16 0x26a0187125661a39)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 1 15 0x392a28673785664) R10 5 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 1 15 0x516689a56a347a2) R10 5 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 1 16 0xa684023016a79450)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 1 16 0x901305a06a902425)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 1 15 0x119086132888a91) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 1 16 0x7671042a548a155a)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 1 15 0x436a4a4a6029151) R11 5 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 1 16 0x1014103313117769)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 1 15 0x782765951883784) R11 5 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 1 16 0x32a715aa53861429)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 1 15 0x19a238779348457) R11 5 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 8 1 15 0xf5a15618df7) R11 5 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 1 16 0x393278951a844537)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 1 16 0x811119734a829253)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 1 15 0x1885a682aa85042) R12 5 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 1 16 0x4364373a03221129)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 1 15 0x9926a9945339470) R12 5 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 1 16 0xa294292143a8183a)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 1 15 0x773651287112563) R12 5 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 1 16 0x66aa2a7059a71820)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 1 15 0x1520a88a67375a3) R12 5 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 1 15 0x59a6a5666053261) R12 5 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 1 16 0x8950a63785154072)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 1 16 0x196091430a72a404)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 1 15 0x93871a28824a663) R13 5 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 1 16 0x4239180296476366)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 1 15 0x15a979930233138) R13 5 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 1 15 0xa90152527184433)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 1 15 0x17758a335045617) R13 5 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 1 16 0x8297a6145054058a)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 1 13 0x1249336335378) R13 5 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 1 15 0x286196986401586) R13 5 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 1 16 0x224a04670568a867)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 1 16 0x4796627918165364)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 1 15 0x950045047172600) R14 5 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 1 16 0x9060311a46885473)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 1 15 0x5257622aa425646) R14 5 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 1 16 0x858261aa796aa476)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 1 15 0x631929034954070) R14 5 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 1 16 0x6a634a7379587457)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 1 15 0x97aa864a678552a) R14 5 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 1 15 0x45991116539431a) R14 5 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (Digits.leaf [0, 1])
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 1 16 0x859296038169a479)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 1 15 0x40360032072127a) R15 5 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 1 16 0x358526979a368a77)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 1 15 0x974a55178010322) R15 5 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 1 16 0x4350135266834443)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 1 15 0x64a6718243942a6) R15 5 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 1 16 0xa729214613177a58)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 1 15 0x538491468282233) R15 5 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 1 15 0x957295522367553) R15 5 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 1 16 0x9813985891669a05) (encoded 16 1 0x91236a40368) (encoded 32 2 0x260914f632927e1f6bc96ca30a102043) (Digits.leaf [0, 0, 0, 4]) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 1 16 0xa689386740962092) (encodedSized 16 1 16 0x814a86075985a022) (encoded 16 1 0x3872094491aa839) (encoded 32 1 0x3ce435d28528a941c83) (encoded 32 2 0x1c866368b435f1538ec30000000000000000000) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 11 F 4 := by
  refine ⟨coprimeStep 11 4 F R4 (encodedSized 16 1 16 0x355633862a51a509) (encodedSized 16 1 16 0x3398821211523746) (encoded 16 1 0x9648a3170147175) (encoded 16 2 0x2001614d809803603962050010020) (encoded 8 2 0x940000002000002160683) frob4 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 11 F 8 := by
  refine ⟨coprimeStep 11 8 F R8 (encodedSized 16 1 16 0x6913950277149061) (encodedSized 16 1 16 0x8995521058575044) (encoded 16 1 0x48006a462628aa9) (encoded 32 2 0x20002100674ae71bcacf5252952cc3) (encoded 16 2 0x4a98fc007600c000000000000000000) frob8 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 16 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 16 (by decide) (by decide) (by decide) R16 frob16 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 8 at hle
  change d ∣ 16 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he8 : d = 8
  · subst d; exact coprime8
  interval_cases d <;> norm_num at *
end Factor154

namespace Factor155
def F : Digits := (encodedSized 16 3 35 0x1108a2a86173152674a782288a36619638a)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 11 F 0 R0 := rootStep 11 _
def R1 : Digits := (encodedSized 2 1 12 0x800)
theorem u1 : PowerClaim 11 F R0 1 R0 := powOneStep 11 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 11 F R0 2 r1_2 := by
  exact mulStep 11 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 11 F R0 4 r1_4 := by
  exact mulStep 11 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 6 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 11 F R0 5 r1_5 := by
  exact mulStep 11 F r1_4 R0 r1_5 (Digits.leaf []) R0 6 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 11 F R0 10 r1_10 := by
  exact mulStep 11 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 6 5 5 10 (by decide) p1_5 p1_5 (by decide)
theorem p1_11 : PowerClaim 11 F R0 11 R1 := by
  exact mulStep 11 F r1_10 R0 R1 (Digits.leaf []) R0 6 10 1 11 (by decide) p1_10 u1 (by decide)
theorem frob1 : FrobClaim 11 F 1 R1 :=
  powerStepAt 11 F R0 R1 0 1 (by decide) frob0 p1_11
def R2 : Digits := (encodedSized 16 3 34 0x2644786685813a2114a06762a354052779)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 3 34 0x2992690381721312021161416355a72860)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 11 0x1a127466160) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 3 34 0x7006894a450018a5606a33666916912502)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x27261628752) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 3 34 0x8659a693696a041463114019824271969a)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 3 33 0x5656881198277602a5172347979465926) R1 7 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x89748160629) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 3 33 0x31a097861467319278467a99857304600)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 3 34 0x11574529720a352952aa23090a60836310)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 3 33 0x49a021035297733126719a42544321187) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 3 34 0x1849044501739155445006370171394594)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 3 33 0x11a6163818105132a0a44929783334384) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 3 34 0x477a8a9009a1a87243050085262842304a)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 3 33 0x297061277186432770039925893711a67) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 3 33 0x6185087134309a0256235a25210898627)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 3 33 0x57a78a717315572943527a92956347a36) R2 7 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 2 32 0x14938158691241257618103183160513) R2 7 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 3 34 0xa8934487a4087258250213338510870879)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 3 34 0x765388112454645412152824aa67572373)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 2 31 0x989565107573748316a783152064793) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 3 34 0x706369a0837aa80a1465994099415a16a8)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 3 33 0x5252685040424398243a312363790514a) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 3 34 0x47587a905510a01a2848357a0552084362)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 2 32 0xa83946741885aa933152707772378502) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 3 34 0x11aa59113620124091878845a741931168)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 3 33 0x575198786573798503a09407aa8904034) R3 7 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 2 32 0x31780a262703292aa732530531795329) R3 7 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 3 33 0x6a068985956a9026649268a1959540a74)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 3 34 0xa200a2329931154208589a4a6745219193)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 3 33 0x15814198459300044033982849a22a47a) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 3 34 0x41960684a60441220a4775665087607a26)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 3 33 0x169557806267679737a91a42157950a18) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 3 34 0x25278727773035633272406920a3366881)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 3 33 0x7209989779259463258a6976803055382) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 3 34 0x36a8132891001632a07521033066807087)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 3 33 0x456a53aa7121160197453812796138576) R4 7 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 3 33 0x8a057953918425aa19722170984a71587) R4 7 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 3 34 0x4a04730a3483714a01a810125735445a99)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 3 34 0xaa05014986578737461203972249848140)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 2 31 0x375aaa7390197331a282a7a9977a176) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 3 34 0x752714183aaa2052575367a36419962544)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 3 33 0x1104178aa645535810846a74272557334) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 3 34 0x63419a182072463497982849a549382a24)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 2 32 0x9346955a5758306132309a004941735a) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 3 34 0x5450518a23aa222552a6584954a2641354)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 3 33 0x302a2401435564a62494822032363763a) R5 7 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 2 32 0x804123aa98171813686586765109a044) R5 7 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 3 34 0x7919520662a7714063922a713206514889)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 3 34 0xa1aa19a062079022598785945419a45245)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 3 33 0x59303472221963794a702960981267741) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 3 34 0xa723133220a3525721a9439255a242631a)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 3 33 0x186837505503a6a00263460699a992367) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 3 34 0xa3136272a3369a147193a785496749a352)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 3 33 0x70143730a51784aa277a96a6935449650) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 3 34 0x7457931083aaaa746912a70312a8799771)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 3 33 0x1430978a65a5203a90322779488541678) R6 7 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 3 33 0x632195a64a841aa27046a217179246920) R6 7 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 3 34 0x2436a92aa40804a3144652aa97152738a8)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 3 34 0x1857745163456a01a2aa43227838171730)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 3 33 0x5079966084750928831094159aa2a1937) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 3 34 0x28a43844365005814540a026229615a397)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 3 33 0x1445516226763900050724409688487a7) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 3 34 0x523a906807739787792540844925a69a7a)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 3 33 0x3573a0531a8246aa6281479969a0a0572) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 3 34 0x8278509a751514a74525914555126508a4)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 3 33 0x366513366697a159a625a892890862943) R7 7 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 3 33 0x181826762a2677281a108a00056819055) R7 7 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 3 34 0x6817047571881805952a3a24aa6490815a)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 3 34 0x3939a35235549a09514980365856688389)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 3 33 0x4150516029a38a8973aa0302425534020) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 3 34 0x24a63233a9995071264204636a52a4441a)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 3 33 0x91a48489208a519a6a914688219438246) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 3 34 0x913815479136a10402a90756792533136a)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 3 33 0x4183963236009905a23713024a9045797) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 3 34 0x390319a48a5725a2007259875034469956)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 3 33 0x43801406674702049a0a424360a733a25) R8 7 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 3 33 0x62a47753681a9598a2737882359a6a186) R8 7 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 3 34 0x5621944081966433787a664282a1988941)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 3 34 0x471340a8aa37168065492379469457497a)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 3 33 0x3555557a5a673a8737134984599494a19) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 3 34 0x952a92245a91457a4aa340a4428a233566)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 3 33 0x5763a1348a3691a5241a3910118378755) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 3 34 0x8a70a999a15765a042a4853655a0043321)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 3 33 0xa427a334a868723656581041531252117) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 3 34 0x704766581160147a0503485a2020504398)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 3 33 0x98674744a772751831752146106253767) R9 7 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 3 33 0x93613433670523517a417a3406047a519) R9 7 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 3 34 0x6a31a8833049380808413a519908342554)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 3 34 0x7452361294123525130914751455a2a228)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 3 33 0x32a05856880a7a43aa12090aa22593467) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 3 34 0xaa8683458106651a75481704325aa33136)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 3 33 0x57246497507a881764327048507686528) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 3 34 0x6907078a088978a31520aa282002822024)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 3 33 0x655048796344763330342357616679639) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 3 34 0x3307375278037536a63671386252488943)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 3 33 0x36978424372026a615321a8663616a659) R10 7 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 3 33 0x4766762a6464815a9616aa0860a4a0981) R10 7 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 3 34 0x2a2368222779143aa3382197a917517641)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 3 34 0x92041a112543a8835a15a2a71370162545)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 3 33 0x378717913548519040652a35a03523480) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 3 34 0x59193524034745320a7290564689652199)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 3 33 0x4a5203005023a136381450a0971774166) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 3 34 0xa33749155789414aa3a299878666619a95)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 3 33 0x884694341a7019089948a179a760122a2) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 3 34 0x5a69a7a10324888881165423a398098786)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 3 33 0x14a84aa4018a2032a3995139253886983) R11 7 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 3 33 0x83530941156860203aa59a5937431240a) R11 7 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 3 34 0x1265a787202721a334746089609091a291)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 3 34 0x8696445503a49685612336773430646078)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 3 33 0x4363a2363686a7599820a561352987407) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 3 34 0xa789268511675a5560786043786300a848)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 3 33 0x9a568a72a084aa396458185016901175a) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 3 34 0x673a40805574697143098769975042a319)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 3 33 0x9613652200a620364058920073874a461) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 3 33 0x53678630a39a38693997a79975300a965)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 3 33 0x3442141370a0706609728aa183476a271) R12 7 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 2 32 0xa269159881991928365210a486a96867) R12 7 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 3 34 0xa704a15648651690912066831449aa3805)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 3 34 0xa41829363743468a9274929420a1292427)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 3 33 0x132274119a918143578a436a5840656a6) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 3 34 0x14238a94448574425639a170358a0a9901)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 3 33 0x1215896020858a5721064585a89a14767) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 3 34 0x2813a96a8476225705165282306185332a)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 3 33 0x15060591a56a8a3025586248659a990a9) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 3 34 0xa65637372a873543a34194425202943a67)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 3 33 0x46701093578539119078a42111a541a36) R13 7 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 3 33 0xa56581416022468933833378a36123339) R13 7 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 3 34 0x74a47923a13430a4292038904396524978)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 3 34 0x62146a88a488a9310a34389a2566490772)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 3 33 0x17986a8531465556871621233067644aa) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 3 34 0x132a5435590834541a808a199517801385)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 3 33 0x3a601826200a77489a11a2494980009a1) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 3 34 0x8833a14727677934474a44282386876916)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 3 33 0xa532095906754708586530a2051943873) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 3 34 0x697a957976495194646478249507584302)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 3 33 0x9949289155371178597a4a231a44a662a) R14 7 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 3 33 0x56669072339063a513327444071168a29) R14 7 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 3 34 0xa415959084930a20768670834a3a359259)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 3 34 0x943a6aa6a9127aa928809a4845119a8718)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 3 33 0x5762115771569369290389018a348732a) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 3 34 0x935a55a4a11271642a133a95aaa19679a9)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 3 33 0x42254982a39142a65313445749a486250) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 3 34 0x45869a7106a213046a147963921a463768)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 3 33 0x8504a33562365660655a4040733844a02) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 3 34 0x40140904924306782460064a59335662a1)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 3 33 0x52a18541a30313290570933a58024a543) R15 7 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 3 33 0x6a47648623307a027a964196728730031) R15 7 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 3 34 0x2543a119a367578675900a13844a512637)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 3 34 0x1100406a47230536485763204a49751728)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 3 33 0x1210817584675081060227065459615a4) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 3 34 0x6a375790112164303a272a2563708a1880)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 3 33 0x1103990054a49103863523897a0403a32) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 3 34 0x167225143a76a922139862281992269804)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 3 33 0x59144a467531914474112a16a04246644) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 3 34 0x8638928822642521a48578066832504307)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 3 33 0x10684873244885183a662732669104752) R16 7 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 3 33 0x31694683a265637a96699a0575743054a) R16 7 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 3 34 0x42626385184760044596875a0943857601)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 3 34 0x34048175384073aa014138a0757aa75418)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 3 33 0x45360264859227713542a500223176453) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 3 34 0x9384301546175a268a552545657911410a)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 3 33 0x94167817257389a235103559437159731) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 3 34 0x2203216179757a4417782689826096a673)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 3 33 0x7018243a063a78929922287574215472a) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 3 34 0x3722074a70994059998583530341899905)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 3 33 0x440217a7864563a6475a009354aa09237) R17 7 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 3 33 0x6168459aa9493816212906871290551aa) R17 7 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 3 34 0x630a11a969aa448a9236129978667a1927)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 3 34 0x76764167638589a3429171756346a9858a)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 3 33 0x50836363255a256190145441786412039) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 3 34 0x57a834611a4a3950343a59779901205927)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 3 33 0x52075107182465a1643915a1431a53606) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 3 33 0x317571121779aa0800394a83407a3a713)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 3 33 0x970a96846a049271932a4156522340a07) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 3 34 0x957318782a25a0a464708a21511739a16a)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 2 31 0x9823aa44896340346a2916a98271381) R18 7 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 3 33 0x322404741435752593a87636996580158) R18 7 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 3 34 0x8514a42789563669463a9847886137827a)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 3 34 0x73129aa76090499558822243a347746796)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 3 33 0x309aa782428182812653067a525423101) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 3 33 0x66068061787644687a6951165a9625a69)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 3 33 0x548852728396142793668315a48532316) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 3 34 0x55a2aa27576300491a2370569240937592)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 2 32 0x37067877a09398323034a21498847005) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 3 34 0x37a4927481586058a52132673548273707)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 3 33 0x33175491885467891738702812a6636a3) R19 7 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 3 33 0x7042136560277967887a54a4305216405) R19 7 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 3 33 0x9110933772646104a51429998a376aa72)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 3 34 0xaa659720107768870aa1a5224734421431)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 3 33 0x953a680a11844a283819555829a3a8760) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 3 34 0x12a5161962728577300a47878284250487)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 3 33 0x11a485a712a8891636373396a63a51966) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 3 34 0x1a0aa619479aa0848764248859841a47a8)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 3 33 0x8219012a347aa236697a3162407954514) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 3 34 0xa14654342a619a9127235609275472218a)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 3 33 0x184864030a2a5571a42899898164994a1) R20 7 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 3 33 0x303500439a9732406787818747531a281) R20 7 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 3 34 0x36955617a965a15417a42660820922001a)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 3 33 0x93a738830a32577a054a4565643264380)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 2 31 0x435923693266576128304a460239337) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 3 34 0x73462483658a7400aa7916176011a5a216)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 2 31 0x46745871179080a4048658783763756) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 3 34 0xa389203056832298234719531033138460)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 2 32 0x849a26111a401265031050660aa8729a) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 3 34 0x915066628946a157501431aa98744a1968)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 3 33 0x1400693a5484055909750995252363748) R21 7 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 2 32 0x438a05736223623867912212875a8065) R21 7 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 3 34 0x920255623a4aa22111559857004881a4a4)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 3 33 0x721845577515118a24844506341757740)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 3 33 0x95835569172266418aaa823097491199a) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 3 34 0x425a6277035a1816380389659479143525)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 2 31 0x516457063639645099381a45a977a95) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 3 34 0x91630604954575200051930661a3a0025a)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 3 33 0x17119313796998655821304243a255314) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 3 34 0x31a46808103a3510836725491070463835)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 3 33 0x43756086169180a1972565174995a0714) R22 7 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 3 33 0x9176440727225569866415548a2549539) R22 7 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 3 34 0x779074556393214431854a878059745420)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 3 34 0x66497831541689617a4349129522975108)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 3 33 0x4a5a153317981050550689834720682a3) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 3 34 0x7498499599a45a60a15a8a270a12321500)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 3 33 0x33474417406a1541051369366a5a78252) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 3 34 0x700379837584a29609aa1167692769a934)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 3 33 0x893455278a5424970747a517202011624) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 3 34 0x7800a527943a1246056274a60351366a41)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 3 33 0x5658329470a62652a8458220290321737) R23 7 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 3 33 0x8141885a6775994209a3a0313aa947aa7) R23 7 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 3 33 0x5706506122882759a0323495652492a49)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 3 34 0x629041115069706a735a28a38622a72508)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 3 33 0x5554829a4153930418902166263101998) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 3 34 0x6679212526155700010492644330691822)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 3 33 0x3a39a94567a633122652092a332969314) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 3 33 0x942a4a63896772162206230a65842a974)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 3 33 0x99427a162050826377720169131258324) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 3 34 0x512656aa3a28a875875745480245259106)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 2 31 0x4264830aa3a91795aa6a55556442571) R24 7 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 3 33 0x27419a9142244a62a067028081a785899) R24 7 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 3 34 0x1056448a6226811a662996aa50a1a44638)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 3 34 0xa6029229a6913066327273aa95a6278291)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 2 31 0x314a92891898623158131523a930318) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 3 34 0x67aa8694240815a2a47710a1306845a61a)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 3 33 0x19557978a279090a1a3a66a2304713309) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 3 34 0xa32a1674227426a5278a25582315339663)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 2 32 0x838750091a8834057215883305438091) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 3 34 0x46595777914095623551466a9035641877)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 3 33 0x141542100212814188857a9547a366aa9) R25 7 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 2 32 0x9573069274722a548693871395068100) R25 7 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 3 34 0x87041050647a2843977874864115255545)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 3 34 0x81270aa2497688247531a0086541473a65)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 3 33 0x1a0455350350655499183138987385537) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 3 34 0x708759a261130018321a77179106616138)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 3 33 0x9747852446947a62851296970485a9855) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 3 34 0x416073443175164206a299072157a6a436)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 3 33 0x746961974a0587237737600477a52a588) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 3 34 0x6288224968935361477735420169383909)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 3 33 0x5323400632614a93002794a7765868016) R26 7 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 3 33 0x67989378a2a49703252a028732205022a) R26 7 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (encodedSized 16 3 34 0x85721a1925271a46399a599705400a8a64)
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 3 33 0x71002a26a2a366425285053075a357632)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 3 33 0x9412305387001512936865837a89306aa) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 3 34 0x32a6160a654716978540614253a57651a0)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 2 31 0x593145362a07939383134a8401643a7) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 3 34 0x9788183571a5397aa3311359a196986363)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 3 33 0x2240350a8a9849536946829621a862523) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 3 34 0xa71082a2270a68238a9031557a921310a3)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 3 33 0x415a44401720223445066610826672735) R27 7 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 3 33 0x3201022966160557165a0644a48a762a0) R27 7 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
def R29 : Digits := (encodedSized 16 3 34 0x300a8a64a5208a49439013996914517085)
theorem u29 : PowerClaim 11 F R28 1 R28 := powOneStep 11 _ _
def r29_2 : Digits := (encodedSized 16 3 34 0x2a7086763657874aa2638571651a825023)
theorem p29_2 : PowerClaim 11 F R28 2 r29_2 := by
  exact mulStep 11 F R28 R28 r29_2 (encodedSized 16 3 33 0x95082777665329a839a6a6aa1a2333949) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 16 3 34 0x5a950a81888883895a88a793890561277a)
theorem p29_4 : PowerClaim 11 F R28 4 r29_4 := by
  exact mulStep 11 F r29_2 r29_2 r29_4 (encodedSized 16 3 33 0x434513a08723833a3a7458824516a7831) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 16 3 34 0x30497a6731638aa27557686430a7633569)
theorem p29_5 : PowerClaim 11 F R28 5 r29_5 := by
  exact mulStep 11 F r29_4 R28 r29_5 (encodedSized 16 3 33 0x7a46123053613348a3849274101aa6602) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 16 3 34 0x3405a4107726372079aa7315175849596a)
theorem p29_10 : PowerClaim 11 F R28 10 r29_10 := by
  exact mulStep 11 F r29_5 r29_5 r29_10 (encodedSized 16 3 33 0x920433045a83990106103087a46875816) R28 7 5 5 10 (by decide) p29_5 p29_5 (by decide)
theorem p29_11 : PowerClaim 11 F R28 11 R29 := by
  exact mulStep 11 F r29_10 R28 R29 (encodedSized 16 3 33 0x2177403a8774455419816a60691863a79) R28 7 10 1 11 (by decide) p29_10 u29 (by decide)
theorem frob29 : FrobClaim 11 F 29 R29 :=
  powerStepAt 11 F R28 R29 28 29 (by decide) frob28 p29_11
def R30 : Digits := (encodedSized 16 3 34 0x43a4500465249308711a3a8a5018722370)
theorem u30 : PowerClaim 11 F R29 1 R29 := powOneStep 11 _ _
def r30_2 : Digits := (encodedSized 16 3 34 0x67668621637035706058331948a6514918)
theorem p30_2 : PowerClaim 11 F R29 2 r30_2 := by
  exact mulStep 11 F R29 R29 r30_2 (encodedSized 16 3 33 0x929179172524060926568a75157761055) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 16 3 34 0x1a439a6734842a85250426a54507078524)
theorem p30_4 : PowerClaim 11 F R29 4 r30_4 := by
  exact mulStep 11 F r30_2 r30_2 r30_4 (encodedSized 16 3 33 0x347474841a168091945a734993588a716) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 16 3 34 0x400687840329739098130a529925873121)
theorem p30_5 : PowerClaim 11 F R29 5 r30_5 := by
  exact mulStep 11 F r30_4 R29 r30_5 (encodedSized 16 3 33 0x357a04342510908857049077056a11663) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 16 3 34 0x320aa15258a6a7226a54724a1481292848)
theorem p30_10 : PowerClaim 11 F R29 10 r30_10 := by
  exact mulStep 11 F r30_5 r30_5 r30_10 (encodedSized 16 3 33 0x565375368372948837a2105365174a917) R29 7 5 5 10 (by decide) p30_5 p30_5 (by decide)
theorem p30_11 : PowerClaim 11 F R29 11 R30 := by
  exact mulStep 11 F r30_10 R29 R30 (encodedSized 16 3 33 0x983713259330049a564654018891401a4) R29 7 10 1 11 (by decide) p30_10 u30 (by decide)
theorem frob30 : FrobClaim 11 F 30 R30 :=
  powerStepAt 11 F R29 R30 29 30 (by decide) frob29 p30_11
def R31 : Digits := (encodedSized 16 3 34 0x40362008a208115914173611504a7375a9)
theorem u31 : PowerClaim 11 F R30 1 R30 := powOneStep 11 _ _
def r31_2 : Digits := (encodedSized 16 3 34 0x71a227630067882755a97a006226362231)
theorem p31_2 : PowerClaim 11 F R30 2 r31_2 := by
  exact mulStep 11 F R30 R30 r31_2 (encodedSized 16 3 33 0x5844283683426a451427025905173a001) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 16 3 34 0x17338842a371202530725375a956400166)
theorem p31_4 : PowerClaim 11 F R30 4 r31_4 := by
  exact mulStep 11 F r31_2 r31_2 r31_4 (encodedSized 16 3 33 0x5908273625a136a585251395433a21475) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_5 : Digits := (encodedSized 16 3 34 0x100a53386684326a331588087865810527)
theorem p31_5 : PowerClaim 11 F R30 5 r31_5 := by
  exact mulStep 11 F r31_4 R30 r31_5 (encodedSized 16 3 33 0x4553a3968927033162299867555722657) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
def r31_10 : Digits := (encodedSized 16 3 34 0x185245059221a010222854691033265503)
theorem p31_10 : PowerClaim 11 F R30 10 r31_10 := by
  exact mulStep 11 F r31_5 r31_5 r31_10 (encodedSized 16 3 33 0x1a1089268220104072893701a9a9a0209) R30 7 5 5 10 (by decide) p31_5 p31_5 (by decide)
theorem p31_11 : PowerClaim 11 F R30 11 R31 := by
  exact mulStep 11 F r31_10 R30 R31 (encodedSized 16 3 33 0x491806512146814a6980459476a7a1569) R30 7 10 1 11 (by decide) p31_10 u31 (by decide)
theorem frob31 : FrobClaim 11 F 31 R31 :=
  powerStepAt 11 F R30 R31 30 31 (by decide) frob30 p31_11
def R32 : Digits := (encodedSized 16 3 34 0x334082a5684112807652751690049960a5)
theorem u32 : PowerClaim 11 F R31 1 R31 := powOneStep 11 _ _
def r32_2 : Digits := (encodedSized 16 3 34 0x62a54756875122258741579a717392a842)
theorem p32_2 : PowerClaim 11 F R31 2 r32_2 := by
  exact mulStep 11 F R31 R31 r32_2 (encodedSized 16 3 33 0x567136155a7860050a892968314951369) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 16 3 34 0x22184a5424454510518908421a95325a18)
theorem p32_4 : PowerClaim 11 F R31 4 r32_4 := by
  exact mulStep 11 F r32_2 r32_2 r32_4 (encodedSized 16 3 33 0x3a468a143546596139259630698459064) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_5 : Digits := (encodedSized 16 3 34 0x856952a2442805014a0494023a75407a26)
theorem p32_5 : PowerClaim 11 F R31 5 r32_5 := by
  exact mulStep 11 F r32_4 R31 r32_5 (encodedSized 16 3 33 0x80a91a7123018203936663023a1745a10) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
def r32_10 : Digits := (encodedSized 16 3 34 0x25017299a23213333178604042a5220647)
theorem p32_10 : PowerClaim 11 F R31 10 r32_10 := by
  exact mulStep 11 F r32_5 r32_5 r32_10 (encodedSized 16 3 33 0x956553832837025a76a2955044a9aa114) R31 7 5 5 10 (by decide) p32_5 p32_5 (by decide)
theorem p32_11 : PowerClaim 11 F R31 11 R32 := by
  exact mulStep 11 F r32_10 R31 R32 (encodedSized 16 3 33 0x8156196a95074003191557a12747aa218) R31 7 10 1 11 (by decide) p32_10 u32 (by decide)
theorem frob32 : FrobClaim 11 F 32 R32 :=
  powerStepAt 11 F R31 R32 31 32 (by decide) frob31 p32_11
def R33 : Digits := (encodedSized 16 3 34 0x16278102814a3820a8a9a1203651551842)
theorem u33 : PowerClaim 11 F R32 1 R32 := powOneStep 11 _ _
def r33_2 : Digits := (encodedSized 16 3 34 0x988157480a502a9945201a8a69a4894a70)
theorem p33_2 : PowerClaim 11 F R32 2 r33_2 := by
  exact mulStep 11 F R32 R32 r33_2 (encodedSized 16 3 33 0x9925766496244997a1441a91a55837a48) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 16 3 34 0x8a521846a094aa9a375905a84276402848)
theorem p33_4 : PowerClaim 11 F R32 4 r33_4 := by
  exact mulStep 11 F r33_2 r33_2 r33_4 (encodedSized 16 3 33 0x48229a9318478132479635aaa03637a28) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_5 : Digits := (encodedSized 16 3 34 0x62130758341563a4379778884146594191)
theorem p33_5 : PowerClaim 11 F R32 5 r33_5 := by
  exact mulStep 11 F r33_4 R32 r33_5 (encodedSized 16 3 33 0x28390186994a460756980523858784145) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
def r33_10 : Digits := (encodedSized 16 3 34 0x90014764720a32028476952031702a36a3)
theorem p33_10 : PowerClaim 11 F R32 10 r33_10 := by
  exact mulStep 11 F r33_5 r33_5 r33_10 (encodedSized 16 3 33 0x3a6a3a762682814654290860488751482) R32 7 5 5 10 (by decide) p33_5 p33_5 (by decide)
theorem p33_11 : PowerClaim 11 F R32 11 R33 := by
  exact mulStep 11 F r33_10 R32 R33 (encodedSized 16 3 33 0x50340a126671609a9480aa8018a561579) R32 7 10 1 11 (by decide) p33_10 u33 (by decide)
theorem frob33 : FrobClaim 11 F 33 R33 :=
  powerStepAt 11 F R32 R33 32 33 (by decide) frob32 p33_11
def R34 : Digits := (Digits.leaf [0, 1])
theorem u34 : PowerClaim 11 F R33 1 R33 := powOneStep 11 _ _
def r34_2 : Digits := (encodedSized 16 3 34 0x49853232313961473a801581aa13241975)
theorem p34_2 : PowerClaim 11 F R33 2 r34_2 := by
  exact mulStep 11 F R33 R33 r34_2 (encodedSized 16 3 33 0x10715887745a36402441748704aa820a1) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 16 3 34 0x72604a560063803521333243a20a914599)
theorem p34_4 : PowerClaim 11 F R33 4 r34_4 := by
  exact mulStep 11 F r34_2 r34_2 r34_4 (encodedSized 16 3 33 0x5110a23890219127320a1867139058096) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_5 : Digits := (encodedSized 16 3 34 0x588226243a506567088833293464754796)
theorem p34_5 : PowerClaim 11 F R33 5 r34_5 := by
  exact mulStep 11 F r34_4 R33 r34_5 (encodedSized 16 3 33 0x74651740914326338a687932607a3212a) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
def r34_10 : Digits := (encodedSized 16 3 33 0x1157730928813291086041839060a0426)
theorem p34_10 : PowerClaim 11 F R33 10 r34_10 := by
  exact mulStep 11 F r34_5 r34_5 r34_10 (encodedSized 16 3 33 0x301274445136209840096979133a49663) R33 7 5 5 10 (by decide) p34_5 p34_5 (by decide)
theorem p34_11 : PowerClaim 11 F R33 11 R34 := by
  exact mulStep 11 F r34_10 R33 R34 (encodedSized 16 2 32 0x167970278a1507999a73a18a4a06159a) R33 7 10 1 11 (by decide) p34_10 u34 (by decide)
theorem frob34 : FrobClaim 11 F 34 R34 :=
  powerStepAt 11 F R33 R34 33 34 (by decide) frob33 p34_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 3 34 0x611a994007560330917052a1178a382aa0) (encoded 16 1 0x66600a57081) (encoded 64 3 0x411092cd31554e5584c74515533d53d455991061165851365a4cd1cb38d000201) (Digits.leaf [0, 0, 3]) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 3 34 0x2644786685813a2114a06762a354052769) (encodedSized 16 3 34 0x3074262a52589095003a671408667aa093) (encoded 16 3 0x6130942610002816a2291138a11762917) (encoded 32 3 0x18000000000000000000000000040e5b60000020681a20080001004) (encoded 32 4 0x22080631054334a4ed4dae0b1a0045864be413ce835c4e8594c230180000002980500c005008110060) frob2 (by decide) (by decide)⟩
theorem coprime17 : FrobCoprime 11 F 17 := by
  refine ⟨coprimeStep 11 17 F R17 (encodedSized 16 3 34 0x2543a119a367578675900a13844a512627) (encodedSized 16 3 34 0x3017434931981838212a109aa868205439) (encoded 16 3 0x695833a869091a6706a07a60261781044) (encoded 32 3 0x1990c5222e235c01b5248224c15f0b2bd478362753c0a480a808ec04980022c2038000180e900060) (encoded 16 2 0x20080000010023000501b105003402) frob17 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 34 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 34 (by decide) (by decide) (by decide) R34 frob34 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 17 at hle
  change d ∣ 34 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he17 : d = 17
  · subst d; exact coprime17
  interval_cases d <;> norm_num at *
end Factor155

namespace Factor156
def F : Digits := (encodedSized 2 2 21 0x13c7ef)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 5 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 5 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 5 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 2 17 0x10000)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf []) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 2 20 0xc2085)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 13 0x139f) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 19 0x4465c)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 19 0x5de47) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 20 0x9ad43)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 17 0x138c5) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 20 0xb1bc8)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 19 0x4f0c7) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 20 0x92e71)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 19 0x4ba03) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 1 11 0x4e1)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 19 0x4f420) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 18 0x393ee)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (Digits.leaf [1]) 5 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 20 0xb9218)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 1 15 0x5914) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 20 0x97ae0)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 19 0x4bee0) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 19 0x52049)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 19 0x4f50b) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 20 0xb8b65)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 17 0x12a2c) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 20 0xf46cc)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 19 0x4bef7) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 18 0x2bb0f)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 19 0x582d1) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 20 0xfadfa)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 1 15 0x4ac1) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 20 0xf7bd7)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 19 0x58745) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (Digits.leaf [0, 1])
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 19 0x58289) 6 19 20 (by decide) frob19 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 19 0x75ead) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0xc3810) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 17 0x11f8f) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x3810) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 2 18 0x28e95) (encoded 2 1 0x2e0d) (encoded 4 2 0x155556eeaaa95551) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 2 20 0xc2087) (encodedSized 2 1 15 0x5e42) (encoded 2 1 0x3d61) (encoded 4 2 0x1646b6ae9555401) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 1 11 0x4e3) (encodedSized 2 2 20 0xa7351) (encoded 2 1 0x296) (encoded 2 2 0x231f9c) (encoded 2 2 0x186000) frob10 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 20 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 20 (by decide) (by decide) (by decide) R20 frob20 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 10 at hle
  change d ∣ 20 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he10 : d = 10
  · subst d; exact coprime10
  interval_cases d <;> norm_num at *
end Factor156
