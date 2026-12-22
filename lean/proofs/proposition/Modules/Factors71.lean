import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor211
def F : Digits := (encodedSized 4 3 35 0x120590a41462665945)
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
def R4 : Digits := (encodedSized 4 3 34 0xa9020098119256940)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 2 32 0x4969889665694a88)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 2 21 0x111898801a4) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 25 0x105a6a8819480) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 3 34 0xa509a24802aaaa0a2)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 32 0x494a8a0561626611)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 33 0x198995261265aa516) R4 7 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 2 31 0x2a156916655246a9) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 34 0x60286954a500a6418)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 2 31 0x26982a2189588aaa)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 3 33 0x186a429921a28551a) R5 7 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 2 30 0x42255126998a285) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 33 0x12555155810a66624)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 2 32 0x5184555896918a4a)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 3 33 0x16646684960904451) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 2 31 0x1052909641412250) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 34 0x68469001059548484)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 34 0x4528a680955a2a291)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 31 0x12a68a88a2226966) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 32 0x465a295022252420) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 34 0xa0a06826a0694a588)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 33 0x16a611919a2126a92)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 33 0x14018609284184899) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 2 32 0x4625469826288500) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 2 32 0x9266064558288084)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 3 34 0x484961a85a5928969)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 33 0x1a98a55065a58080a) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 3 33 0x281a04008a5a28244) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 33 0x22a682665a1905648)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 33 0x202068455580490aa)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 2 29 0x161219a126a2261) R10 6 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 2 30 0x646148584425120) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 34 0x4146a454495494846)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 33 0x1462a80261a651120)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 2 31 0x1085659686694660) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 2 31 0x2988058920610925) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 2 31 0x2496086851aaa610)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 34 0x6585625a0261a9120)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 33 0x118642466a5969a61) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 33 0x1a52906a0224a8580) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 34 0x8aa9a42690211a954)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 33 0x1509264a80899a219)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 2 27 0x16199a0a2a104a) R13 6 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 2 29 0x22226a8a1091018) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 34 0x50084a02520661542)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 34 0x562029014405640aa)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 33 0x1089a452125528621) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 33 0x28448402a0598a945) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 34 0xa4a1022220a8415a1)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 3 34 0x999a55a0148495292)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 3 33 0x1aa4a0a2150256496) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 33 0x22254142295685540) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 34 0xa1091584241219054)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 2 32 0x560491a2589546a8)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 33 0x180041464098455a1) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 2 31 0x25a22062505a1184) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 34 0x908251a188289a486)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 2 32 0x58912a9098068289)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 33 0x1a0884826620119aa) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 2 31 0x26121520a068aa99) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 34 0x80559018155926448)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 2 32 0x5294a2064865aa12)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 3 33 0x16566168985849a9a) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 2 31 0x2068a22a0252a509) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 3 34 0x54a69401509654220)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 33 0x19209aa6661864054)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 33 0x11224080261114958) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 2 32 0x952541aa92681a80) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 3 34 0x65291889095444605)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 34 0x88665449482510069)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 33 0x1949692a418a44a6a) R20 7 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 33 0x28514551641950222) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 34 0x82941542015026a09)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 34 0x6a6041a8226624109)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 33 0x15424a101a4525590) R21 7 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 33 0x1665aa25a61124594) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 34 0x6a9180191854050a1)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 2 32 0x990aa0a898608059)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 33 0x118961a100aa85958) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 2 31 0x1aa0158a545a29a4) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 3 34 0x414650a8026602a95)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 34 0x580014421825a0621)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 33 0x145081586105988a0) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 33 0x1189802656104a098) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 34 0x69a84042208241988)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 34 0x8a6588960506065a4)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 33 0x11865501229845291) R24 7 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 33 0x215024a1a24818298) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 33 0x2a6a1186084244616)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 34 0xa86450818aa858458)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 33 0x148968824a4420924) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 33 0x206522400812954a5) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 33 0x10a89a118a28a8086)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 34 0x60910400064602890)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 2 31 0x19a00950156aa951) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 2 32 0x8a495502a91a5855) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 3 34 0xa05890408a98158a2)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 34 0x42a0014a50696a416)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 2 31 0x11665a4aa4864466) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 2 32 0x459a1519152866aa) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 3 33 0x2928159aa48292098)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 34 0x695886021290a59a0)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 33 0x1a808895468046659) R28 7 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 33 0x210996a619a625624) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 34 0x6108a8a9809608601)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 34 0x5a09056196a126009)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 2 31 0x18000aa04259022a) R29 7 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 2 32 0x91a259a198226822) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 2 32 0x5442116908408806)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 34 0x464a2469040115120)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 33 0x1608a502190552829) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 33 0x1a5150a06a1241955) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 3 33 0x21189404960565220)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 34 0x9a5445611895a4096)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 2 29 0x195854965500426) R31 6 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 2 31 0x21aaa555aa288a11) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 33 0x21401828600195542)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 34 0x94459249860698566)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 2 31 0x121614081129a845) R32 7 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 2 32 0x68544a9a1641a069) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (Digits.leaf [0, 1])
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 3 34 0x650a984949aa02502)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 2 31 0x1248469a09505826) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 2 32 0x988488a5561548a5) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 2 32 0x8028458865906961) (Digits.leaf [2]) (encoded 2 2 0x800401) (encoded 4 2 0x11021144005040) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 3 34 0x4246811842580a655) (encoded 4 1 0x11a62) (encoded 8 3 0x105229449a69a4c96e455c963491201) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime17 : FrobCoprime 3 F 17 := by
  refine ⟨coprimeStep 3 17 F R17 (encodedSized 4 3 34 0xa1091584241219050) (encodedSized 4 3 33 0x1295426581806048a) (encoded 4 2 0xa204102486140556) (encoded 8 3 0x80000000000404000004002c86c9318313051051009) (encoded 4 3 0x18419aaa704800440402000000000000) frob17 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 34 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 34 (by decide) (by decide) (by decide) R34 frob34 (by rfl)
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
end Factor211

namespace Factor212
def F : Digits := (encodedSized 4 3 45 0x168a04489196a2998a65981)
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
def R4 : Digits := (encodedSized 4 3 42 0xaa8241884548162590250)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 3 43 0x2224a888819082681a8450)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 1 11 0x1a44a0) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 26 0x90009005849a0) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 3 39 0x11a564428480822a9989)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 3 44 0x68812a22aa85a982809451)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 39 0x140864816a849a5a1a62) R4 7 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 3 41 0x26814988099a240589956) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 44 0x6a0aa8a652a855a4a59890)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 3 44 0x814a11806448a5a164611a)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 3 33 0x19209aa09698a480a) R5 7 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 3 38 0x924411150581060aa12) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 44 0xa154586a50aa6528591505)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 3 44 0x4a6686158aa8801a212265)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 3 43 0x106905804869524548aa5a) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 3 43 0x152291449162441065149a) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 44 0xa6a645480269009a680059)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 44 0x9811468a25940a94608428)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 3 43 0x15a616522250a61a566161) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 3 43 0x1a488a1121945998058902) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 43 0x25aa4a511652a81164a996)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 43 0x1254924958889a44a91a24)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 43 0x1620a09908022a89546a51) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 3 42 0x84268a54a0884a061a441) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 3 43 0x1294440841a0495125912a)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 3 43 0x26212a48158842251209a6)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 41 0x10aa62295a66a295aa842) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 3 41 0x122592a15994a0216906a) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 44 0x96514a2486580696aa6448)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 42 0x928a0a80452125a41a014)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 3 41 0x185a41a90459919a81225) R10 7 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 3 40 0xa664245921918650a610) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 44 0x6801a04aa82a5998621492)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 44 0x6000009162205104084a28)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 43 0x1090a8215268510a8a9824) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 3 43 0x22488065129154a2829101) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 3 44 0xaa5a5294a2924402a01885)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 43 0x1215880956950900468a29)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 43 0x10124680901655588884a4) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 42 0x56a1255211a9069a41421) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 44 0x5a8969860a102981810289)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 44 0x8250494a180064085aa146)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 3 43 0x142018a9a9566840986296) R13 7 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 3 43 0x124882040a426599046255) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 42 0x6024049424221a2451462)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 44 0x8456850696991889894589)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 43 0x1696804812880415409198) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 43 0x212889a0229a05089591a6) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 44 0x402506109155a220604a41)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 3 44 0x8951aa642096182a626819)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 3 39 0x128185240294080a5254) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 41 0x2a402206262a211516a95) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 44 0xa9429a145959a266185925)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 3 43 0x1914555408114819461069)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 43 0x1a496046848a9568695654) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 3 42 0x559288866551885824984) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 41 0x1495482626a14a1891804)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 3 38 0xa8a8a855846609aa665)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 43 0x14a29a0460a6481a608604) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 37 0x1412a19129042180a25) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 43 0x2a9a194a5a5280469115a8)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 3 44 0x5aaa1224450144a6288852)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 3 37 0x1589a11556002694a01) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 3 40 0x52112a586562918a5490) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 3 44 0x919aa26aa1429119411581)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 42 0xa2491994129065099a699)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 41 0x14241095622560526a086) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 3 40 0x5808900522206185418a) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 3 42 0x59a596a8650015a68a128)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 43 0x1440262290918400a218a5)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 43 0x1209599088295204a2a998) R20 7 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 42 0x992225644590806455489) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 43 0x1189101a819a416a886806)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 44 0x60969521809a1960891212)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 39 0x1619252456489060a901) R21 7 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 41 0x18819652565682449a411) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 43 0x1480444919096822a62528)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 3 42 0x5aa0a59aa669084619009)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 41 0x19115aa8a260692244618) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 3 40 0x46882a0815a1aa060082) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 3 44 0x9a80a8226066952181288a)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 44 0xa1220552518102a2924559)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 41 0x159082485246221195606) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 42 0xa9a0626a6545a49402181) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 44 0x5491868910064284a21282)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 44 0xa48689955966168a699559)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 43 0x1120a5a161095219a82540) R24 7 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 43 0x198189019846a44a6a4840) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 41 0x2425a8a5a009545454940)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 44 0x4496a0481545886146a666)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 43 0x1462a9a605588889a4201a) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 43 0x1086a950a0282999680119) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 44 0x94462a5608851858aa6964)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 44 0x9240446651a85641119424)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 3 37 0x12a8485620450845618) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 3 40 0x4854595468a28510a298) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 3 43 0x20a255284942a25a088568)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 43 0x1506240841651864a466a6)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 43 0x1026a024892409a8458229) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 3 42 0x98a4a291a6a646a00a280) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 3 44 0x50a6a55088959485605044)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 44 0x6a09920052550114812261)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 41 0x1a0040a91296459a44122) R28 7 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 42 0xa42429050a56640890664) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 44 0xa862a1a00286a4aa011865)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 44 0x890a0891a9a24285a281a2)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 3 43 0x1562aa05558861a88180a1) R29 7 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 3 43 0x2161428269085000a10196) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 3 44 0x818892892165a01a915a59)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 44 0x8a965511a4a2966a20a680)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 43 0x146285a612124625444aa9) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 43 0x102410506a9a05a5556926) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 3 42 0x5a6282919a19696a15401)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 44 0x60495a5095646a82455150)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 3 43 0x1a96a0a10a26a940880625) R31 7 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 3 43 0x28895662462a4416800292) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 44 0x901412814a649980506594)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 44 0x8116212894001924140209)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 3 39 0x16a9650a618169640604) R32 7 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 3 41 0x2069412218922926559a5) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 3 43 0x1256492591448896954655)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 3 43 0x269989a1648282624921a9)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 43 0x1280411404189a994660a6) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 42 0x410280188a0a8a8916662) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 3 44 0x92a688220a464a64695952)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 3 44 0x55951a4414855098145a2a)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 3 41 0x1882911422a516aa20012) R34 7 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 3 42 0x450224692a008244a29a4) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 3 43 0x246814a2146422a056a156)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 3 42 0x8614065061916161201a9)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 43 0x12500a2868a2a88412aaa4) R35 7 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 3 41 0x160a8a426456299221010) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 3 44 0x912128899a2066624a985a)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 3 44 0x88958a86469448205a4488)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 3 41 0x120028818515aa54106a9) R36 7 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 3 42 0x568468aa2866855aa6619) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 3 43 0x284192512921a29a280660)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 3 44 0xa49180060551110a142124)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 3 43 0x1214925a5281026a692505) R37 7 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 3 43 0x182a0a49998206a8a54a58) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 3 43 0x209115a2a80a6aa85669a6)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 3 43 0x292a592986481441622a6a)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 3 41 0x1591a1a56241961590215) R38 7 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 3 41 0x14112a92aa846288551a9) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 3 44 0x65851a5949440545a2a880)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 3 42 0x899a4162819586120a865)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 3 41 0x1a248995064aa88a89890) R39 7 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 3 40 0x60a69a656650a2416892) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 3 42 0x591002a45549208968296)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 3 44 0x402408589922608081822a)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 3 43 0x1119542444565244651555) R40 7 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 3 43 0x15a692a42595a246995029) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 3 44 0x95a04421a1218960886414)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 3 44 0x690a5020440450a068082a)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 3 39 0x1602998005282464610a) R41 7 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 3 41 0x1a21815666a6515499a19) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 3 44 0x6065004966a6884865851a)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 3 42 0x5904819a5a405aa960128)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 3 43 0x10501622141418818405a4) R42 7 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 3 41 0x25824492a4a1525189595) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (Digits.leaf [0, 1])
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 3 44 0x9a085264688498456294a9)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 3 43 0x12a991058994a628289680) R43 7 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 3 43 0x209a82269618a1a465650a) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 3 44 0xaa169aa9680096586a44a4) (Digits.leaf [2, 0, 2]) (encoded 4 3 0x50000400aa51488118801) (encoded 4 3 0x6221000000010000100) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 3 44 0x454919a96921a9261048a4) (encoded 4 1 0x18622) (encoded 8 3 0x25251a89144a4214a34ad59c52baa475b818001) (encoded 2 3 0x400000000) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 3 42 0xaa8241884548162590258) (encodedSized 4 3 44 0x94040511a621496989a588) (encoded 4 3 0x195050a14044649480952) (encoded 8 4 0x288240249200001290080101000040210010210002081200000001000201) (encoded 8 4 0x12400000000000da280001212610258012043200085008400050601040201040) frob4 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 3 F 11 := by
  refine ⟨coprimeStep 3 11 F R11 (encodedSized 4 3 44 0x96514a2486580696aa6444) (encodedSized 4 3 43 0x202468a165961128862960) (encoded 4 3 0x59a11812401a6a5596a42) (encoded 8 4 0x24a68020000000000942a0412094010c0601090a9c7359a44c9410292249201) (encoded 8 4 0x8000000090609352a00000000000048408100401000000000000000000000000) frob11 (by decide) (by decide)⟩
theorem coprime22 : FrobCoprime 3 F 22 := by
  refine ⟨coprimeStep 3 22 F R22 (encodedSized 4 3 43 0x1189101a819a416a886802) (encodedSized 4 3 44 0x4568659259188415282466) (encoded 4 3 0x6622998221a5551405a98) (encoded 16 4 0x1122122113123203000213403424342303230555855512115440410515333221312110001121210020000) (encoded 2 4 0x40000000240008005) frob22 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 44 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 44 (by decide) (by decide) (by decide) R44 frob44 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 22 at hle
  change d ∣ 44 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he11 : d = 11
  · subst d; exact coprime11
  by_cases he22 : d = 22
  · subst d; exact coprime22
  interval_cases d <;> norm_num at *
end Factor212

namespace Factor213
def F : Digits := (encodedSized 8 4 91 0x624091184c99034ca20b0e088220b11a30b4e189a30b4845114191185014534e181a)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 7 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 7 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 7 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 2 2 26 0x2000000)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 7 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 7 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf []) R1 7 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 4 90 0x2170289b12340a8893238502228e34132a401389964c8e088b2ca28271092410251a)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 2 3 51 0x4000000000000)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (Digits.leaf []) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 4 90 0xb4d94912db21b10c2932626a290b30a0c88c38086046948e181910969a02005b48c)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 1 11 0x4c00c503) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x19144a341264b6918c4) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 4 90 0xc88b2908884544c148b50141a2e42a110991a70b8e245124b1090c809b5239010c0)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 4 89 0x44038034084914a362000a40b84231285488989b6447188e290c081043251692114)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 4 89 0x188009049b6dc05a52489c7030d96834840e220a00c51c71369b44b4402440d98c0) R3 8 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 4 90 0x238c21238c288180c2217214507124546c842388b61868b6426e04cc66120a81131c)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 4 87 0x5462150a86280051c90048b50c6114e048109a68b90444b84211210248c04c841) R3 8 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 4 89 0x144a61389180249071a8432620d16a150c0492486088886d44c088c8d28627194dc) R3 8 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 4 88 0x52310a6a131025360b1246580088524a210c8d320b80c6804515214c32138c02c1)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 4 90 0x200d36cc24b3226888c470890021820949a91a4e18980838003044000536c085b20c)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 4 89 0x185184824084189a72249351b41166285a64829a82224a4a391284a851694640203) R4 8 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 4 90 0x144482138c42e16442d96a386091b8cb0844cc6e031a0c80922902906e12c14836d4)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 4 89 0x13204116d43130c091305311c84b08a50921364011b44425b8d80e07204c40242e1) R4 8 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 4 89 0x28596822a161326228b3209048ca3220586492a068a69c11c908322898311624112) R4 8 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 4 88 0x9189203002492002c301010b7027222120a105a65c4a04930a14025018c111830c)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 4 88 0x29a8419230c921882448848b51312348c0484c809a6634c326271b41b4482048c4)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 4 85 0x410209304b01330b81c88361b85940431b12245c1187146082e281b4e4442409) R5 8 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 4 89 0x17136094d931c5198d062212002384268b86348a7210138538a445921c8cc121448)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 4 85 0x10d10223232906da0d91090d49224c004411b0634a191251b6a38e42880c4703) R5 8 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 4 86 0x125038cc2e43046c30606e46a181905070a51c25244a68201b2d084a20924811b) R5 8 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 4 88 0x6232838422843114240490102a10528540d920b0426c368a4c10a08944010c0101)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 4 90 0x900822044000b28a25c9108e311972141b04325870a6820112a46048834920998c3)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 4 85 0x165048392304a29025865264c0c80812600418d825200831270324b8d085c2dc) R6 8 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 4 90 0x2260c4ca8014e350471871069c70a8142c38c071340071331985c7128e486220351c)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 4 89 0x16a10d948249a64446348a21c0d14e24d10a02914902c046200b89909c4490c38c8) R6 8 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 4 87 0x4020930088a85230c64080a31410411a2d286031b0584218500224498e009b058) R6 8 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 4 90 0x2191325491805482449b2596c044c06131129051489a4c86430032a24c12190598c3)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 4 90 0xa0527004430c002464a4830c008c11291488868120c09c1193088a182105b6236a4)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 4 85 0x481189870c42160848306448c6a171b29924c6124c06c97192c001230a2a42a1) R7 8 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 4 90 0x1981b64c6127102d08da11c2cc44b8cb69a00c5014d93090990498cc8d23222ca424)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 4 89 0x10918a381464108448188105a6cc6c229166469091b2c1808693240064322710641) R7 8 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 4 87 0x1138038940914234107236a181304891b4038a406040c02270c0210e005a41c103) R7 8 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 4 90 0x951c4910c990c0d30982e30094440603104048984a364b71145b24165b30c4c9680)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 4 90 0x206d20cb6a144b4d348420182380c85a4e08882835210224002d48130d284028c0d4)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 4 89 0x18022d829261860a61365b01a32168901290c45080982050041101405c814221320) R8 8 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 4 87 0xdb4481111094a461c89a60c0a48910134090cb6a00840506d24c32a33248210cb)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 4 89 0x12d83081180c290c80148988089c2527112909144cc65c1027086c861c2d2462524) R8 8 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 4 86 0x120a37132198e468c24090b0db2a26e46420002487197124c100a24888430a30a) R8 8 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 4 89 0x430a6c83144a042121211c6246ca8c24d16d14212c28d96e220811b2c92c37106dc)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 4 90 0x924a64330c0d422111972041b1028a10ca6982c34c80414122019114d924944a092)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 4 89 0x16404d84044032999006d969940848048820000a89a50088b0813016184c252289c) R9 8 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 4 90 0x238d40606d48206806a34d281801c0e02006494548a070444b41304170805a31464a)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 4 89 0x170109344340b8230948892404004124e428b22286345b42488280b6a0484310611) R9 8 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 4 89 0x42d104c2838034e42d930b65105951026220b29b49292021a91c29a8221088d82a3) R9 8 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 4 90 0x1881c62385265282084100405008331010c31286430a84a81c91402080851248a800)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 4 90 0x1845120381240c2948a20cc2642886032195208d830b2604a13096a404c0442dc48c)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 4 87 0x602811240590a265070944c41b04440045291a4480e045131a30240b4940922c1) R10 8 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 4 90 0x88033237122d265a2804c445250c08048069b6c170802422191b12271a44204988b)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 4 89 0x48d881b1243118610a260428921301880b3196838518d40a06a08c08620d4420004) R10 8 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 4 88 0x81464b2dc06351820070a86228068b8db21a2cc0093186230a18d041b4a2714601) R10 8 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 4 90 0x1b8d26c904b2a15218da10a24311a0126d470b8018c180968a0e069c08104b2202e1)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 4 90 0x240248e065010c44990125360289a6cc6e400c4e461264c10c49389870944c700292)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 4 89 0x48204d48d369131802301b21b8a30cb48b46330a60308041a12330928a5106d329c) R11 8 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 4 90 0x140122d900191b44381c31a70b30a04890b8a002451286310181a4616c46506d8694)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 4 89 0x16a14914d46584190619088a12206a18dc41a0c10da5124630d26da0a32208cb0d8) R11 8 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 4 89 0x17106e490b6e07082db7131130926492d97218110c08020d82c42dc6e488c2a4442) R11 8 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 4 90 0x2241369c85149b89940c30b6d20529228818122240936cc6544d2901648519024001)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 4 88 0x8ca45200364b6a16034812836cc70828800c29b5116111005121229130a06a1864)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 4 89 0x44902648412010526c32e349231371c7124004c160a51446101981300188344c059) R12 8 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 4 89 0x390124c44941c80b61448801364191c8db2e10988118196039038cb6092934228e3)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 4 85 0x10044e49109132232990d98d091285a65085889080b90b69282041a68311825c) R12 8 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 4 88 0x81a6534c091a0184928106884204c952310a6c021a2a421245009a02001a2648e1) R12 8 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 4 89 0x48e28008584234db02241b51826390480a2a04cb8218102980e04442d4821320209)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 4 90 0xc92470872101b4634990a32530224da25a6d080288a8da4630e05033242d38096d3)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 4 89 0x141305b6cc0da0c04832c312465b0a408c86051881b8e085124b0a28c88c82c851c) R13 8 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 4 89 0x36415236514c40e36416026d16d28db91011c4642044c26e489b0916092d185a49c)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 4 89 0x184a91a45086090368231021a65a7192c99020d229102421411289c2db28c312290) R13 8 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 4 88 0x4118486518906a17147190430922c240a0532d34d06890d121c30a81c0ca323244) R13 8 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 4 90 0x1c88a9014505040e10d349321880c1242a028350c0e341889c45011c10a4032a0644)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 4 90 0x236540d221a31a84c2c20a17206cb7005038e04182c25208232e28e2523858608224)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 4 87 0x598e161b4194da8633236996e200b8426c384880408a60468488b8484846028c1) R14 8 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 4 90 0x2140485370405a2c34c942108a6db2db41204b6046835210630c36228004a4260003)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 4 89 0x10443016522e10d24c485c6212e220c28a6d184b8c38436490818c328c8d40218c4) R14 8 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 4 88 0x25931c4880596508a25116e090b0ca28a8db8208406898d32ca8104d44806a18ca) R14 8 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 4 90 0x188244595104034881226d931b89831891c8622c228368b50292068a4238e00400d3)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 4 90 0x1b30c51b64b8c450101268251b0db4d900c1118d02010942d80147108d808c491243)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 4 89 0x460280805969320968348950106184c05b4082084196193242e18a18a38908a1224) R15 8 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 4 90 0x2228a04452381404a2e24598d28520121084082920ca02101465b21269b6095242c1)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 4 89 0x451161c68050b0c449b91a51b9108a39102144e490968005332105980405b4dc0e4) R15 8 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 4 89 0x288a9109135235084dc9128812db85a20044c81a68828908c4da60411b0a4841493) R15 8 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 4 90 0xa4e188011b61105388365b3116530ca0488cb8db41371305901044365c45824228b)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 4 90 0x1b48911b29c29311a90a4642582a38084c431b2216d48886622942802408dc31349b)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 4 89 0x482170125245b2616140410e111b60c3186204936e100b0da20860470a84808b803) R16 8 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 4 90 0xb6d150824051408201a8122dc7238412128c12c16e04d331a8240a350c09a081081)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 4 89 0x441045028806085949c8e168902390a6d989431c40c11410891831431245189081c) R16 8 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 4 89 0x350000b25b2002112c281822049484306421345480b01b20445b65408b483813718) R16 8 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 4 90 0x224cb6922dc22366364b8a44d31142e068b04945251152048800828b65040c003481)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 4 89 0x26c329a6236903195192222c990b5040606c32a391a09384b41a31350810a2d4402)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 4 89 0x10582480cb40091021405864890c4cb8602a38010002630d20408804140905210e1) R17 8 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 4 90 0x1409405390a8c930c29a86064322164a90032080a0d045b8d211480049c851218804)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 4 87 0x10c4e149a0da4030506840d04542d94618c329900924a30469a0990a461c100400) R17 8 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 4 89 0x20c040850a0938da6884648132c93228e408091260805832351b9186d921a60a8c3) R17 8 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 4 89 0x46cc4248db68a4612e241228c2cb31a50485b2d26480e16842884a12a06dc6118d8)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 4 90 0xa90b28845b0e44d241165201a6c191b0809228196c425929a44c2800046e34a44d0)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 4 89 0x14096082246496896534220c248865a28b11408c2648144a0293890508123040013) R18 8 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 4 90 0x80244118c20180da3044026980588a428308105b10c2a471b0c84ca10908b880813)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 4 89 0x101170c48920b2646244d865a08804470390231829b8238998d170451b4408c2881) R18 8 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 4 89 0x421b02048204b4a32c36541228930939211198982022dc85b22161021924b8a440c) R18 8 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 4 90 0x206e12e464931c50c2198582846a40d908140422181c4c82402588992242e02d30d9)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 4 90 0x2211348332381268451325a6800480d821b64250869809080381240805a000463612)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 4 87 0x4101c8582116d93131087018d16634d96c024932081840a80111b21a4524c441c) R19 8 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 4 90 0xc2dc6424a184b29b72245b4da4227140580122004db4dc41c2da0915192c808c640)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 4 89 0x150071108111120329c2a329a5118a30e444191b01888b4a25013216108dc92060a) R19 8 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 4 88 0x8e32640484816a469c69b65170c8930898130c98db0cc12348b4a04624ca6d491a) R19 8 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 4 90 0x232e231390a65951980c6db8e24cc8980128e144a4185094c10912094028d4514650)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 4 90 0x1081c8812cb29b40422386200304948125c29170a6013244c109c4dc4c060b0836da)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 4 89 0x12d980205151a2e32842633042d30e39194d06a220311b4886d384a2920cb24968a) R20 8 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 4 90 0x2424420450269b51c8a352044c4d46934208420148dc8090c824c00a2da021120221)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 4 89 0x488a71905a0cb09391b0214d24d90920d26510da4103123012e202490190a70c05c) R20 8 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 4 89 0x145b2124526992092da0608e08132c829c05c8cb8630d36a34042492dc68041081b) R20 8 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 4 90 0x2026390981828b48a11228428a2a26204146124e470160380441420c90868220b8e3)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 4 90 0x1a92262161c0db01428c69c45c08c51352190c80a26052181a51c08044c81840c60a)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 4 89 0x101c61428090330a31b8e028c3248d16e30e464c25c6a36d48087016032501116cc) R21 8 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 4 90 0x130c34610598910848241108020d42418cc0540832a008c41244c4e182401965b482)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 4 89 0x424b05b48031c0dc60281348c2946232a48234904cc3112a4454008004504851619) R21 8 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 4 89 0x326191a05805b4582632208010a08c809110c4a40a12624005138c82180d84928c9) R21 8 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 4 90 0x2029090161c8612c94e42da51292250131b22324b5101120436530509107094e4119)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 4 90 0x925090b8d18598014d86634938d051b91b6da49a0609116d44d332281a0db261623)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 4 89 0x128b4ca2a101a02051c4146804d22c024c09429388402360930051a4d888141b81b) R22 8 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 4 90 0x951221110960a82380188820b6a40826122c34846939182106d10822116125080e2)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 4 89 0x17030c371c8521194992c00da2a045350c3088dc0492db2516194598598d0702409) R22 8 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 4 89 0x471c4493186540449018640cb91191424900392349a91c8128a1220524262502688) R22 8 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 4 90 0x1b91a9036d221c2945186c10c29210e48a205940251351c6cb9149180d365811c84b)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 4 89 0x49106d444025871964041108c8cc2e064a04c02045c45a64b0da0d14d42da49190a)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 4 89 0x12a024c2110a348c0e22433004a18a24c96c84206d24900a26c99226132e3221452) R23 8 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 4 90 0x187143020038a08d24c270829361429a8a091b2036e37206994d14846ca6d16902e0)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 4 87 0x5c8819240815202e208b84b6636ca11380060992289b6d06e340148b60a603912) R23 8 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 4 89 0x24d47228108108598480a40236d385c0806828c141a85b04a90a901048042251281) R23 8 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 4 90 0x248db6e16142237095242234838d425b8a46e00a46816948408208e244a51445049b)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 4 90 0x2145020325968c70c00c5088a46d970149842470c8d168b8ca5148094da51b49028b)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 4 89 0x449b3000d00c304008c4980c08c31090484cb7106cc2d32a131908404069b8494db) R24 8 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 4 89 0x16184cc86041b26169866246002481088445a88908a85c0c90c4261240101603054)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 4 89 0x190a80a88289c4e22d94a260a0004026d952242069168c0080144522e34120636d0) R24 8 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 4 88 0x61124888a0144a310050091180b70421a90840325c44160901c4d83042a184131a) R24 8 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 4 90 0x1451c48992102425c6406c94248d045c01945b31448810a90a6c92ca89b702883719)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 4 89 0x10536cc4606e425b85c64168100a01924b12361c8814e32209046808da2dc0d8849)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 4 89 0x17122128a488864c7118c122328309a6c22521222402044238904e22624210cb404) R25 8 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 4 89 0x30d891961c2208a044b28311842390c66449a2533120817194920910da854703014)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 4 87 0x4932301c8918642a488345905328a48992010c7220100112420dc91b2018d9609) R25 8 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 4 88 0x5204d04a00900d47148d112380b0a29232d39100988598a486340c1023088648db) R25 8 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 4 90 0x2481a92291b31c02248b5194406c912268c50488b60c7132d464429390b6e330b021)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 4 90 0xb50328410a88912040c8988c10514916a06e48628480836203036240d3408221654)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 4 89 0x40412d16db32232485925361200c29906351289a8e320125428c8c43186934a3059) R26 8 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 4 90 0x1b69c5110d971900470952304049090a4218d32998880c489925b4004c82620c2288)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 4 89 0x14d02040a308a80c7180534c38cc08485441221410241470c2da2500448d31006db) R26 8 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 4 89 0x184111a86422205370331804141b51311801312404b6a14c43246e18d08516244da) R26 8 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 4 90 0x1b30a3094c86196da0540042e069884a7234c22d40da6014d481a2d28d34a481c8a3)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 4 90 0xb04961a6dc44a4cc45345a31a0520d925131011385a41b2c00c950305c4419200ca)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 4 89 0x171c8c091c8540184ca29c84b44c8e34e321208480b8016218d445b6192e16dc69a) R27 8 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 4 90 0xa22041320861a61a4912c209a81300208001b85a6dc9180c43216e0203703464889)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 4 89 0x15010c05218a04c22026e33021026c06ca10429104a6c19040a36d269084411985c) R27 8 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 4 89 0x430c90208b6db4d26a245b6582d14492a44600998e009c4db8d86d02e1224111114) R27 8 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 4 90 0x185184104490820442a36180c889a2226620846816924489134d004b499908001243)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 4 90 0x132202596932808592136a168048028c4420010d94929128808207206504c06c36d4)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 4 89 0x45112124d824b64b90a48448020808820c90b12008a6032a180c24885390b121448) R28 8 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 4 90 0xc0220d92192c08197128988ca9007006004920005049098d02622cc4cc45a4cb6d2)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 4 89 0x42508920c181c8634198824516a411b2c921b6c865b6630443115136c94c26a1922) R28 8 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 4 89 0x360c66080a20c6e12cc0a029926409150229a8da4ca8a350165b10c6996442a184c) R28 8 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 4 90 0x2290425010984971225a4d90c28c10822c24c11244216928090e089a2d83238a0258)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 4 90 0x1905104a6e261c89c62468c0a22580526146417130d22946e25144184096d22e0041)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 4 89 0x48cc61964970c01980210a2111216c30da31c8480810a289005b2228da609088924) R29 8 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 4 90 0x108d26002a26d07042d351b8cc48842080929291a42065028a51828344b0c24d84c8)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 4 89 0x40cc44c2e305b90044024889c8c14d248a6a22032080d28038db65404204b824083) R29 8 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 4 89 0x12194d21224a32644a069091b51301241a8c04810a345241368248220b450724500) R29 8 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 4 89 0x18131229038642889181098005028096820134d26d90d12539081104d90da0530da)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 4 90 0xc4c880a0590da3009101026d929a8d472029105b4444cc90260b2d2494603709453)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 4 89 0x145c89211a84a0a02924e24e168429189c2d06198802cb01211a4d080384b654901) R30 8 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 4 90 0x2045b49265131b40868b2a44034c48608d27248938596d192170a8944918d12dc091)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 4 89 0x18a28db4914892e225280a7196890c84821116996a080824148c0c36097194996e4) R30 8 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 4 89 0x184202080224a2e42812db89b1205136848a341b31c88304848228920b0c12e3064) R30 8 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 4 90 0x129230c220c6103216cc04444051b6c30106e42084488e01116500533194238dc699)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 4 90 0x1465b45a8da1144d98528c080a0d141c8410244986c051a4d064468a2d84ca051444)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 4 87 0x634190c24148a31190924d925c45832260891006320a4a450c20b89370b422848) R31 8 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 4 90 0x2371904330a8188514542990602d361c3094d410b1098605100c801c4a311326104b)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 4 89 0x400445b9238d10204a33080a209482268451b85a20332208b4136d930b24204248c) R31 8 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 4 88 0x8c021801080a6a20dc5187220804940534588ca7082504da08481a820250601820) R31 8 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 4 89 0x305885231a8c151165440c6032580500498d081172045c3114533104130988a26c4)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 4 89 0x38c40a151a2540424c82096584880d189960a8ca40110c1048846522549096c248a)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 4 89 0x452005c6849114096212cc4020042419020501232988da8935246e14e29112a3812) R32 8 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 4 90 0x2482002269841a4848038cb6a204a8a245a2d14d30c32d901a45a4024933246db712)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 4 87 0x11c8c051886349a29a8014e271a3026214c28d42403123236543000182c4324491) R32 8 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 4 89 0x380c2e49120d14936a18585200c431a04a29a0626d902392085b28988310071a85c) R32 8 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (encodedSized 8 4 89 0x24dc4ca2d805025028a30924261b84008109330b44200922380a8001248d9624522)
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 4 90 0x223220e40494806e401449869211c4246c160220385b46211b2492224531214806d8)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 4 87 0x1228d086060b6538503140544d11241236e18236886da25a29a8086992540428a3) R33 8 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 4 90 0x86c242431c8414a20d926226244b81149930926382025b7012002ca0c928186005b)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 4 89 0x14938c44132c34d13034002e06884422cc50405b2920e30086c464a84a680262651) R33 8 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 4 88 0x6d205122449b60984c25949a6a324209471021c89a00890b0594a485b90125b860) R33 8 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
def R35 : Digits := (encodedSized 8 4 90 0x218846021131080843136c929b4c32580d48213146538840592a411448c50b6d22c8)
theorem u35 : PowerClaim 5 F R34 1 R34 := powOneStep 5 _ _
def r35_2 : Digits := (encodedSized 8 4 90 0xb2e030469150261b31b10c2222488222db40c6586a12024a049b01b11b91320a658)
theorem p35_2 : PowerClaim 5 F R34 2 r35_2 := by
  exact mulStep 5 F R34 R34 r35_2 (encodedSized 8 4 87 0x1104228802d04da3112180da41c09a6cb68212391831108c66460051060460130a) R34 8 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 8 4 90 0x2322090006405a20190c4ca24009b0d82e44e366351a61a4499140cc81491c324842)
theorem p35_4 : PowerClaim 5 F R34 4 r35_4 := by
  exact mulStep 5 F r35_2 r35_2 r35_4 (encodedSized 8 4 89 0x14532a34526230a38ca4802e40424cb71124404a28a8184a38c82c84503200912e4) R34 8 2 2 4 (by decide) p35_2 p35_2 (by decide)
theorem p35_5 : PowerClaim 5 F R34 5 R35 := by
  exact mulStep 5 F r35_4 R34 R35 (encodedSized 8 4 88 0x68c8999016993244640c40e36402622624e141b6d94532230a291381121051811a) R34 8 4 1 5 (by decide) p35_4 u35 (by decide)
theorem frob35 : FrobClaim 5 F 35 R35 :=
  powerStepAt 5 F R34 R35 34 35 (by decide) frob34 p35_5
def R36 : Digits := (encodedSized 8 4 89 0x12180820248db0224846e041b68109b09b42009901321c2141102e04a42232906a2)
theorem u36 : PowerClaim 5 F R35 1 R35 := powOneStep 5 _ _
def r36_2 : Digits := (encodedSized 8 4 89 0x252461b04a8d869a6431138513118d34d24a00e07204024814208a412280144148a)
theorem p36_2 : PowerClaim 5 F R35 2 r36_2 := by
  exact mulStep 5 F R35 R35 r36_2 (encodedSized 8 4 89 0x182105b91a24a8928d44902614246e45208d24608a37130cc0432186148c94cb4cc) R35 8 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 8 4 90 0x2068985804425c0a445391a8182a48226e425c0627046a40da44c402691491304241)
theorem p36_4 : PowerClaim 5 F R35 4 r36_4 := by
  exact mulStep 5 F r36_2 r36_2 r36_4 (encodedSized 8 4 87 0x11480166086381368184b1004db81b8591230244d82a13216da41b4c845a22000c) R35 8 2 2 4 (by decide) p36_2 p36_2 (by decide)
theorem p36_5 : PowerClaim 5 F R35 5 R36 := by
  exact mulStep 5 F r36_4 R35 R36 (encodedSized 8 4 89 0x105c0a024a01026106420841a21b71b8080d18816245130126a000451840b49b4c4) R35 8 4 1 5 (by decide) p36_4 u36 (by decide)
theorem frob36 : FrobClaim 5 F 36 R36 :=
  powerStepAt 5 F R35 R36 35 36 (by decide) frob35 p36_5
def R37 : Digits := (encodedSized 8 4 90 0x949c8600410d92440dc0639048c02206926012ca4247240e491109b6e0909403318)
theorem u37 : PowerClaim 5 F R36 1 R36 := powOneStep 5 _ _
def r37_2 : Digits := (encodedSized 8 4 90 0x1905c2cb8016c17220db64a88268145010332471b00980908202120b6d2853802912)
theorem p37_2 : PowerClaim 5 F R36 2 r37_2 := by
  exact mulStep 5 F R36 R36 r37_2 (encodedSized 8 4 87 0x5a04b6c811a2a424c11068030b2406648636c349b01241b0c881425044c9026d9) R36 8 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 8 4 90 0x2388811340089300931c10488b6d36db20c6c145b8a10127197102cb04b51490c4a3)
theorem p37_4 : PowerClaim 5 F R36 4 r37_4 := by
  exact mulStep 5 F r37_2 r37_2 r37_4 (encodedSized 8 4 89 0x40c86a38e190b0894e44228988a465884445401c4937184a38e21185086d3902703) R36 8 2 2 4 (by decide) p37_2 p37_2 (by decide)
theorem p37_5 : PowerClaim 5 F R36 5 R37 := by
  exact mulStep 5 F r37_4 R36 R37 (encodedSized 8 4 88 0x84365a4124d98530d330a4086d469409a6da28b6988601006c10d1708708053623) R36 8 4 1 5 (by decide) p37_4 u37 (by decide)
theorem frob37 : FrobClaim 5 F 37 R37 :=
  powerStepAt 5 F R36 R37 36 37 (by decide) frob36 p37_5
def R38 : Digits := (encodedSized 8 4 90 0x112e14230592e345b0508536d385a65432364260248c4e26009214ca10a900624088)
theorem u38 : PowerClaim 5 F R37 1 R37 := powOneStep 5 _ _
def r38_2 : Digits := (encodedSized 8 4 90 0x2005461b66485966166090332066084b69921301909b2128013098206226d4908501)
theorem p38_2 : PowerClaim 5 F R37 2 r38_2 := by
  exact mulStep 5 F R37 R37 r38_2 (encodedSized 8 4 89 0x164a85b8cb22082468028c00262404b0a00531202546d844c69286140a8a16c8892) R37 8 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 8 4 90 0x144e24cb6d24c149910109005468c4442e10c348844205b44806392410272330c121)
theorem p38_4 : PowerClaim 5 F R37 4 r38_4 := by
  exact mulStep 5 F r38_2 r38_2 r38_4 (encodedSized 8 4 89 0x131c22229171c08b8942521226cb81940c22011851948b8dc52471805c0432e2418) R37 8 2 2 4 (by decide) p38_2 p38_2 (by decide)
theorem p38_5 : PowerClaim 5 F R37 5 R38 := by
  exact mulStep 5 F r38_4 R37 R38 (encodedSized 8 4 89 0x270a2d244c45c0006640e16894114238d010c2896c485c2228d16094c82614180c8) R37 8 4 1 5 (by decide) p38_4 u38 (by decide)
theorem frob38 : FrobClaim 5 F 38 R38 :=
  powerStepAt 5 F R37 R38 37 38 (by decide) frob37 p38_5
def R39 : Digits := (encodedSized 8 4 89 0x149c6d001285864172105a48b5146442db20c6618938535192db8e36224c88e441a)
theorem u39 : PowerClaim 5 F R38 1 R38 := powOneStep 5 _ _
def r39_2 : Digits := (encodedSized 8 4 90 0x1060a48408a4d865b65091805069c00a48b05b0994e160a4d16db02330422450028a)
theorem p39_2 : PowerClaim 5 F R38 2 r39_2 := by
  exact mulStep 5 F R38 R38 r39_2 (encodedSized 8 4 89 0x460229b50931284b09330185981308a48a4e28912044d14244448d204049c3228cc) R38 8 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 8 4 90 0x1189a9110d304a2c032490860c0945247026d108c0548d48814d070466020c080083)
theorem p39_4 : PowerClaim 5 F R38 4 r39_4 := by
  exact mulStep 5 F r39_2 r39_2 r39_4 (encodedSized 8 4 89 0x48d100b48b9010890920e284830a68848a4c264431050250c66241825b043913843) R38 8 2 2 4 (by decide) p39_2 p39_2 (by decide)
theorem p39_5 : PowerClaim 5 F R38 5 R39 := by
  exact mulStep 5 F r39_4 R38 R39 (encodedSized 8 4 89 0x46529034128a489485a85b4c145846468a72490a8004198a101c88c0c09122808a4) R38 8 4 1 5 (by decide) p39_4 u39 (by decide)
theorem frob39 : FrobClaim 5 F 39 R39 :=
  powerStepAt 5 F R38 R39 38 39 (by decide) frob38 p39_5
def R40 : Digits := (encodedSized 8 4 90 0x1a29491910b4e40492d87213218c464c4817022a3624623819303319013852119621)
theorem u40 : PowerClaim 5 F R39 1 R39 := powOneStep 5 _ _
def r40_2 : Digits := (encodedSized 8 4 90 0x1971130424165c4895204098594a280225951c42251241140304b80c6036e2319323)
theorem p40_2 : PowerClaim 5 F R39 2 r40_2 := by
  exact mulStep 5 F R39 R39 r40_2 (encodedSized 8 4 87 0x416014648434c44809148104906598e26e32996230402a32d181a81264c680493) R39 8 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 8 4 90 0x220a28d381804c2012c13196000127098939008a030b2a24d150260a48b8c9498242)
theorem p40_4 : PowerClaim 5 F R39 4 r40_4 := by
  exact mulStep 5 F r40_2 r40_2 r40_4 (encodedSized 8 4 89 0x40584ca8db62462329c0e160b69944861c05c49085184961340b68a449600110819) R39 8 2 2 4 (by decide) p40_2 p40_2 (by decide)
theorem p40_5 : PowerClaim 5 F R39 5 R40 := by
  exact mulStep 5 F r40_4 R39 R40 (encodedSized 8 4 88 0x91820086391261824825321c8946818412628092124118446944494a444b21c244) R39 8 4 1 5 (by decide) p40_4 u40 (by decide)
theorem frob40 : FrobClaim 5 F 40 R40 :=
  powerStepAt 5 F R39 R40 39 40 (by decide) frob39 p40_5
def R41 : Digits := (encodedSized 8 4 90 0x113239104894248c969b8dc4112436620806802d124b1004d10920191004918c8462)
theorem u41 : PowerClaim 5 F R40 1 R40 := powOneStep 5 _ _
def r41_2 : Digits := (encodedSized 8 4 90 0x221034104c10996598830208928899232c406348a88392482362288c2090444402c4)
theorem p41_2 : PowerClaim 5 F R40 2 r41_2 := by
  exact mulStep 5 F R40 R40 r41_2 (encodedSized 8 4 89 0x42e20614e17008d08928d16096848414c95114a38a22d331a88161b609282722501) R40 8 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 8 4 90 0x102022540da5124d210b85b48c80c30a4c06d9224453493101820219022244482118)
theorem p41_4 : PowerClaim 5 F R40 4 r41_4 := by
  exact mulStep 5 F r41_2 r41_2 r41_4 (encodedSized 8 4 89 0x150489b40432272430840244a4516580e308c0c489809b52468840850244a0d9523) R40 8 2 2 4 (by decide) p41_2 p41_2 (by decide)
theorem p41_5 : PowerClaim 5 F R40 5 R41 := by
  exact mulStep 5 F r41_4 R40 R41 (encodedSized 8 4 89 0x10d125b6a20cb11c69391230c8400cc05962385a91b44951122281966284a49404c) R40 8 4 1 5 (by decide) p41_4 u41 (by decide)
theorem frob41 : FrobClaim 5 F 41 R41 :=
  powerStepAt 5 F R40 R41 40 41 (by decide) frob40 p41_5
def R42 : Digits := (encodedSized 8 4 89 0x405945b8da20240b8884120d031048b30c64480c20806164868470420a001043491)
theorem u42 : PowerClaim 5 F R41 1 R41 := powOneStep 5 _ _
def r42_2 : Digits := (encodedSized 8 4 90 0x201146a246228472284205b2986980908944a422332222341b0a21138c831c64b464)
theorem p42_2 : PowerClaim 5 F R41 2 r42_2 := by
  exact mulStep 5 F R41 R41 r42_2 (encodedSized 8 4 89 0x46239226142936204a18dc8212234108533102834406182488916c84644d14100c8) R41 8 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 8 4 90 0x2330c60204b04b6586d34922148101016418d805184225811824184489a098644809)
theorem p42_4 : PowerClaim 5 F R41 4 r42_4 := by
  exact mulStep 5 F r42_2 r42_2 r42_4 (encodedSized 8 4 89 0x13134112400911225214c34c00cc0898847224c91036d80ca1204444996a20e0018) R41 8 2 2 4 (by decide) p42_2 p42_2 (by decide)
theorem p42_5 : PowerClaim 5 F R41 5 R42 := by
  exact mulStep 5 F r42_4 R41 R42 (encodedSized 8 4 89 0x365431a4007248802647094214c36926e18d368b8cc2a486000a3002c428a060103) R41 8 4 1 5 (by decide) p42_4 u42 (by decide)
theorem frob42 : FrobClaim 5 F 42 R42 :=
  powerStepAt 5 F R41 R42 41 42 (by decide) frob41 p42_5
def R43 : Digits := (encodedSized 8 4 89 0x164100c8da80a2248603224c461120c31a2544da4204da4da28a7042d151a29909b)
theorem u43 : PowerClaim 5 F R42 1 R42 := powOneStep 5 _ _
def r43_2 : Digits := (encodedSized 8 4 90 0x1c6406246134932dc70c8d90da32390131b6832d144b89a8c920805444925121a6c0)
theorem p43_2 : PowerClaim 5 F R42 2 r43_2 := by
  exact mulStep 5 F R42 R42 r43_2 (encodedSized 8 4 87 0x4a4193247182c462341b4118402580546588e18622c44d884a32146369a800203) R42 8 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 8 4 90 0x1c84c0236c32d31020a18909212d46d389b06372366389945a81c00270102290c080)
theorem p43_4 : PowerClaim 5 F R42 4 r43_4 := by
  exact mulStep 5 F r43_2 r43_2 r43_4 (encodedSized 8 4 89 0x47034c224941c09381460870345c00b6d312105a10000c6e080c4da6612c36d4900) R42 8 2 2 4 (by decide) p43_2 p43_2 (by decide)
theorem p43_5 : PowerClaim 5 F R42 5 R43 := by
  exact mulStep 5 F r43_4 R42 R43 (encodedSized 8 4 88 0x4d82a180b04085929c45c05088c20a84225925b0e10d48046a164104311c421491) R42 8 4 1 5 (by decide) p43_4 u43 (by decide)
theorem frob43 : FrobClaim 5 F 43 R43 :=
  powerStepAt 5 F R42 R43 42 43 (by decide) frob42 p43_5
def R44 : Digits := (encodedSized 8 4 90 0xb69b92044206041405005100b2138da2cb45a6085038025106143234d08498214d9)
theorem u44 : PowerClaim 5 F R43 1 R43 := powOneStep 5 _ _
def r44_2 : Digits := (encodedSized 8 4 90 0xa0586210e22d08c40d991b91b50128209b30b8940d28a308c40430248385c6dc119)
theorem p44_2 : PowerClaim 5 F R43 2 r44_2 := by
  exact mulStep 5 F R43 R43 r44_2 (encodedSized 8 4 87 0x512e00447244a00d421326088111b00b8c288481b8a148c4d16a18d82044a1624) R43 8 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 8 4 90 0x128480a141b2a425a0582907008442132880da6180606d06106c42426e30e04d8318)
theorem p44_4 : PowerClaim 5 F R43 4 r44_4 := by
  exact mulStep 5 F r44_2 r44_2 r44_4 (encodedSized 8 4 89 0x109328311a6d22cb5016e02d93014c946210846120b6e105021092308968a883853) R43 8 2 2 4 (by decide) p44_2 p44_2 (by decide)
theorem p44_5 : PowerClaim 5 F R43 5 R44 := by
  exact mulStep 5 F r44_4 R43 R44 (encodedSized 8 4 88 0x41c6d26a20d040270490091140905268c8da24b0e28094c12a34010007046e1502) R43 8 4 1 5 (by decide) p44_4 u44 (by decide)
theorem frob44 : FrobClaim 5 F 44 R44 :=
  powerStepAt 5 F R43 R44 43 44 (by decide) frob43 p44_5
def R45 : Digits := (encodedSized 8 4 90 0xb6d925a6d20a388a41b2486422a10906648da20409c00931a4002902948da451100)
theorem u45 : PowerClaim 5 F R44 1 R44 := powOneStep 5 _ _
def r45_2 : Digits := (encodedSized 8 4 90 0x2241a84249810c25c2e24cb21a2d06442d16d12932886e291440c8234126020996d4)
theorem p45_2 : PowerClaim 5 F R44 2 r45_2 := by
  exact mulStep 5 F R44 R44 r45_2 (encodedSized 8 4 89 0x140c4842ca4d34922838dc2535040184c03108833030582cb84371a301802089919) R44 8 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 8 4 90 0x1c10072368b2e201c1134d321350a0ca04b2cb6d321848a0806584d260380128161b)
theorem p45_4 : PowerClaim 5 F R44 4 r45_4 := by
  exact mulStep 5 F r45_2 r45_2 r45_4 (encodedSized 8 4 89 0x14118937002512da4da4549114c941988110a4d12d44d986280989a1186e220c69c) R44 8 2 2 4 (by decide) p45_2 p45_2 (by decide)
theorem p45_5 : PowerClaim 5 F R44 5 R45 := by
  exact mulStep 5 F r45_4 R44 R45 (encodedSized 8 4 89 0x32407227234944415225042cb2994c20a190a31189071a1220c46da4d02e2058684) R44 8 4 1 5 (by decide) p45_4 u45 (by decide)
theorem frob45 : FrobClaim 5 F 45 R45 :=
  powerStepAt 5 F R44 R45 44 45 (by decide) frob44 p45_5
def R46 : Digits := (encodedSized 8 4 90 0x2470490a2d48a160848384c6a10248c10dc4c904b5136c360951069491949260b80a)
theorem u46 : PowerClaim 5 F R45 1 R45 := powOneStep 5 _ _
def r46_2 : Digits := (encodedSized 8 4 88 0x3246d88da61c2c325b7092134ca52149c65364364290c6822840992c9119311723)
theorem p46_2 : PowerClaim 5 F R45 2 r46_2 := by
  exact mulStep 5 F R45 R45 r46_2 (encodedSized 8 4 89 0x141a6008a121a05b68248b0542e280c2183202922112e22e32106186d80538c82a1) R45 8 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 8 4 90 0x1c51024968440982164c8592e22da4518dc6ca1242994a18511240d20116e04e3294)
theorem p46_4 : PowerClaim 5 F R45 4 r46_4 := by
  exact mulStep 5 F r46_2 r46_2 r46_4 (encodedSized 8 4 85 0x184841b45261311c9224208d40487220090604124d851890868c0530d968c408) R45 8 2 2 4 (by decide) p46_2 p46_2 (by decide)
theorem p46_5 : PowerClaim 5 F R45 5 R46 := by
  exact mulStep 5 F r46_4 R45 R46 (encodedSized 8 4 89 0x32cc4021226c151880304245009150322229b06090806461426482490c48964970c) R45 8 4 1 5 (by decide) p46_4 u46 (by decide)
theorem frob46 : FrobClaim 5 F 46 R46 :=
  powerStepAt 5 F R45 R46 45 46 (by decide) frob45 p46_5
def R47 : Digits := (encodedSized 8 4 88 0x6840a42e445840a8a020a50448a6030538922605226db68041c81b05c89345a411)
theorem u47 : PowerClaim 5 F R46 1 R46 := powOneStep 5 _ _
def r47_2 : Digits := (encodedSized 8 4 89 0x36c87118a08e07012c130471408c6e00a324a91c0630c08ca722818248880064412)
theorem p47_2 : PowerClaim 5 F R46 2 r47_2 := by
  exact mulStep 5 F R46 R46 r47_2 (encodedSized 8 4 89 0x16624532a14e224288360b0012c26c40101002136cb29209945109c4c9403309011) R46 8 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 8 4 90 0x2084980001a6012998986ca2a449149888a6102543004892a466080191422170b100)
theorem p47_4 : PowerClaim 5 F R46 4 r47_4 := by
  exact mulStep 5 F r47_2 r47_2 r47_4 (encodedSized 8 4 87 0x1116a10cc89a2491036134583009192c068970c0080018dc82189a24440b60124a) R46 8 2 2 4 (by decide) p47_2 p47_2 (by decide)
theorem p47_5 : PowerClaim 5 F R46 5 R47 := by
  exact mulStep 5 F r47_4 R46 R47 (encodedSized 8 4 89 0x14db6614c44c96012046226e04108a025912352411866389831144848a20051940a) R46 8 4 1 5 (by decide) p47_4 u47 (by decide)
theorem frob47 : FrobClaim 5 F 47 R47 :=
  powerStepAt 5 F R46 R47 46 47 (by decide) frob46 p47_5
def R48 : Digits := (encodedSized 8 4 90 0x244a472300c4e22d320a49261b48841310c8892822c810029468b8a131c2938e210c)
theorem u48 : PowerClaim 5 F R47 1 R47 := powOneStep 5 _ _
def r48_2 : Digits := (encodedSized 8 4 90 0x1b8cc2cb0a171c06085161a09c4482c884421129b24248820101928370b2644a1510)
theorem p48_2 : PowerClaim 5 F R47 2 r48_2 := by
  exact mulStep 5 F R47 R47 r48_2 (encodedSized 8 4 85 0x42896880098116588416928898c951944485288425111270c68a0942e00a0923) R47 8 1 1 2 (by decide) u48 u48 (by decide)
def r48_4 : Digits := (encodedSized 8 4 90 0x829446130c45272020b89c8522a429428c0d944a91c04144b9102e04cc51c20269b)
theorem p48_4 : PowerClaim 5 F R47 4 r48_4 := by
  exact mulStep 5 F r48_2 r48_2 r48_4 (encodedSized 8 4 89 0x449421b70171a50a3111120426828a10998e46e21030800984148c90512446840d1) R47 8 2 2 4 (by decide) p48_2 p48_2 (by decide)
theorem p48_5 : PowerClaim 5 F R47 5 R48 := by
  exact mulStep 5 F r48_4 R47 R48 (encodedSized 8 4 87 0xc271a51c6498da04124c2a04d930a5088502c38e131b05205861a2d252141c6ca) R47 8 4 1 5 (by decide) p48_4 u48 (by decide)
theorem frob48 : FrobClaim 5 F 48 R48 :=
  powerStepAt 5 F R47 R48 47 48 (by decide) frob47 p48_5
def R49 : Digits := (encodedSized 8 4 90 0xa08a70c69421a6616a46c284045912340130311a12311349106369085b4030d9884)
theorem u49 : PowerClaim 5 F R48 1 R48 := powOneStep 5 _ _
def r49_2 : Digits := (encodedSized 8 4 90 0x238e12532544182800cb6e326245962421c6904212a08e181484c121240408611114)
theorem p49_2 : PowerClaim 5 F R48 2 r49_2 := by
  exact mulStep 5 F R48 R48 r49_2 (encodedSized 8 4 89 0x16d26a371288c8516c920170124971c5000c94a12c97194e35085122d849a508661) R48 8 1 1 2 (by decide) u49 u49 (by decide)
def r49_4 : Digits := (encodedSized 8 4 89 0x22181016c80d30e42c22118c20232c24822c07098008648a311b6e16a451b24c461)
theorem p49_4 : PowerClaim 5 F R48 4 r49_4 := by
  exact mulStep 5 F r49_2 r49_2 r49_4 (encodedSized 8 4 89 0x11030e20430db86204c6a48cc05b40b24385b69089052369a0839232ca8e2499648) R48 8 2 2 4 (by decide) p49_2 p49_2 (by decide)
theorem p49_5 : PowerClaim 5 F R48 5 R49 := by
  exact mulStep 5 F r49_4 R48 R49 (encodedSized 8 4 88 0x6144108d042185485388c6812d220331970228805250230869a060264462809848) R48 8 4 1 5 (by decide) p49_4 u49 (by decide)
theorem frob49 : FrobClaim 5 F 49 R49 :=
  powerStepAt 5 F R48 R49 48 49 (by decide) frob48 p49_5
def R50 : Digits := (encodedSized 8 4 89 0x170331a4c965361300a11a4628608cb01a6d20816892d145031c6d869b88361245a)
theorem u50 : PowerClaim 5 F R49 1 R49 := powOneStep 5 _ _
def r50_2 : Digits := (encodedSized 8 4 90 0x80c151a88112426408468b65a2046c468b8dc0c325929989069c10c643003319311)
theorem p50_2 : PowerClaim 5 F R49 2 r50_2 := by
  exact mulStep 5 F R49 R49 r50_2 (encodedSized 8 4 89 0x10a01083242e08cc25406480361c52420b9087208644c244b0dc4a48502208d3620) R49 8 1 1 2 (by decide) u50 u50 (by decide)
def r50_4 : Digits := (encodedSized 8 4 90 0x196dc51841b4532906932996040216446048114804d469081431b6038c44e13186d8)
theorem p50_4 : PowerClaim 5 F R49 4 r50_4 := by
  exact mulStep 5 F r50_2 r50_2 r50_4 (encodedSized 8 4 89 0x130950a9202cb6ca84464190330c2614126432c212345a6598d270c4196192124cb) R49 8 2 2 4 (by decide) p50_2 p50_2 (by decide)
theorem p50_5 : PowerClaim 5 F R49 5 R50 := by
  exact mulStep 5 F r50_4 R49 R50 (encodedSized 8 4 89 0x311c0e34199036582c38c12a33034d48489190614a032289429b41224372291390c) R49 8 4 1 5 (by decide) p50_4 u50 (by decide)
theorem frob50 : FrobClaim 5 F 50 R50 :=
  powerStepAt 5 F R49 R50 49 50 (by decide) frob49 p50_5
def R51 : Digits := (encodedSized 8 4 90 0x2301a6145224c27130122db9003120242d845b6c19196540012d44c385910391a621)
theorem u51 : PowerClaim 5 F R50 1 R50 := powOneStep 5 _ _
def r51_2 : Digits := (encodedSized 8 4 86 0x1800945270985b85b8c10a362085144170190848b2536132912828dc4002da009)
theorem p51_2 : PowerClaim 5 F R50 2 r51_2 := by
  exact mulStep 5 F R50 R50 r51_2 (encodedSized 8 4 87 0x521218544d44c20e164a89b10a90041b4c20c02893228234d260340b824859054) R50 8 1 1 2 (by decide) u51 u51 (by decide)
def r51_4 : Digits := (encodedSized 8 4 89 0x20816996410c36110c90c46a15043243036008dc04a46345042161b84c6908cb209)
theorem p51_4 : PowerClaim 5 F R50 4 r51_4 := by
  exact mulStep 5 F r51_2 r51_2 r51_4 (encodedSized 8 4 81 0x48412c344c08b41231005008a49c50a2993210c25098e460b6208c84c8658) R50 8 2 2 4 (by decide) p51_2 p51_2 (by decide)
theorem p51_5 : PowerClaim 5 F R50 5 R51 := by
  exact mulStep 5 F r51_4 R50 R51 (encodedSized 8 4 87 0x9c0617032d01096809080614818024623005090984529088410c180881c8606cb) R50 8 4 1 5 (by decide) p51_4 u51 (by decide)
theorem frob51 : FrobClaim 5 F 51 R51 :=
  powerStepAt 5 F R50 R51 50 51 (by decide) frob50 p51_5
def R52 : Digits := (encodedSized 8 4 90 0x1950241432380328a8831124d380205310391988085c51a5096d824c6a1294899694)
theorem u52 : PowerClaim 5 F R51 1 R51 := powOneStep 5 _ _
def r52_2 : Digits := (encodedSized 8 4 90 0x133038420a10087248d00186a35246da4522a02c94916996126a18508980620d8621)
theorem p52_2 : PowerClaim 5 F R51 2 r52_2 := by
  exact mulStep 5 F R51 R51 r52_2 (encodedSized 8 4 89 0x108091028240362391a24169a81a41a2e00da3128e330b6a32c821b4c3122084810) R51 8 1 1 2 (by decide) u52 u52 (by decide)
def r52_4 : Digits := (encodedSized 8 4 90 0x185108e231b05a0a47048c86d485c64b70172321b0dc2614dc6816e21096496d3009)
theorem p52_4 : PowerClaim 5 F R51 4 r52_4 := by
  exact mulStep 5 F r52_2 r52_2 r52_4 (encodedSized 8 4 89 0x425c4d964c51308a50190c4030e14e05226424846426086d30182496a22e3723508) R51 8 2 2 4 (by decide) p52_2 p52_2 (by decide)
theorem p52_5 : PowerClaim 5 F R51 5 R52 := by
  exact mulStep 5 F r52_4 R51 R52 (encodedSized 8 4 89 0x220b2506198524648cc0c26cb68450a2630d165110888420371a84281c30490a841) R51 8 4 1 5 (by decide) p52_4 u52 (by decide)
theorem frob52 : FrobClaim 5 F 52 R52 :=
  powerStepAt 5 F R51 R52 51 52 (by decide) frob51 p52_5
def R53 : Digits := (encodedSized 8 4 90 0x96e30810416816028e051461249b00204020b92021345b4448084c944125410904a)
theorem u53 : PowerClaim 5 F R52 1 R52 := powOneStep 5 _ _
def r53_2 : Digits := (encodedSized 8 4 90 0x1c91a48204412281a2884a28e40830946da4e12146090636c931448985286442431b)
theorem p53_2 : PowerClaim 5 F R52 2 r53_2 := by
  exact mulStep 5 F R52 R52 r53_2 (encodedSized 8 4 89 0x400220c40224b05b88040945008c89148181330441b4a365b45910904464c8d325c) R52 8 1 1 2 (by decide) u53 u53 (by decide)
def r53_4 : Digits := (encodedSized 8 4 90 0x102c388b6a25232c472246345104890469842051989900c60068422064a5090c004b)
theorem p53_4 : PowerClaim 5 F R52 4 r53_4 := by
  exact mulStep 5 F r53_2 r53_2 r53_4 (encodedSized 8 4 89 0x46124122c86c989990b8811244a46992880643085232a29016db8932da662900823) R52 8 2 2 4 (by decide) p53_2 p53_2 (by decide)
theorem p53_5 : PowerClaim 5 F R52 5 R53 := by
  exact mulStep 5 F r53_4 R52 R53 (encodedSized 8 4 89 0x16d921b50c2026c024842250305990351320990208229a80430410260011a0c9810) R52 8 4 1 5 (by decide) p53_4 u53 (by decide)
theorem frob53 : FrobClaim 5 F 53 R53 :=
  powerStepAt 5 F R52 R53 52 53 (by decide) frob52 p53_5
def R54 : Digits := (encodedSized 8 4 90 0x88e33148db7096120c800b20a9049230e330072290491c2c42048ca603618891893)
theorem u54 : PowerClaim 5 F R53 1 R53 := powOneStep 5 _ _
def r54_2 : Digits := (encodedSized 8 4 89 0x46244584c340831a2212809242102d38630446248590e38149004e47013022220a4)
theorem p54_2 : PowerClaim 5 F R53 2 r54_2 := by
  exact mulStep 5 F R53 R53 r54_2 (encodedSized 8 4 89 0x16d39036910806d08e44446e064461922260200081465352168289288c123214100) R53 8 1 1 2 (by decide) u54 u54 (by decide)
def r54_4 : Digits := (encodedSized 8 4 90 0x198408d48e049846100a8a184384c69461b3032902016d94198806101112184d9063)
theorem p54_4 : PowerClaim 5 F R53 4 r54_4 := by
  exact mulStep 5 F r54_2 r54_2 r54_4 (encodedSized 8 4 87 0x4250304c4927120898916625236c34424a44931142992242590894d22d200825c) R53 8 2 2 4 (by decide) p54_2 p54_2 (by decide)
theorem p54_5 : PowerClaim 5 F R53 5 R54 := by
  exact mulStep 5 F r54_4 R53 R54 (encodedSized 8 4 89 0x341149b2932944d36e36594db4a064c26004228369928a1138cc2c445368926348c) R53 8 4 1 5 (by decide) p54_4 u54 (by decide)
theorem frob54 : FrobClaim 5 F 54 R54 :=
  powerStepAt 5 F R53 R54 53 54 (by decide) frob53 p54_5
def R55 : Digits := (encodedSized 8 4 89 0x384045b6da6c149202381946031822208a21b2da8914d12423011103084d248c723)
theorem u55 : PowerClaim 5 F R54 1 R54 := powOneStep 5 _ _
def r55_2 : Digits := (encodedSized 8 4 89 0x14080c89036084d109b6888c28027088997224444d04c32c10a425982371224191b)
theorem p55_2 : PowerClaim 5 F R54 2 r55_2 := by
  exact mulStep 5 F R54 R54 r55_2 (encodedSized 8 4 89 0x12a28e18a34828942db0e120181329006229a52368341351350846332170b298843) R54 8 1 1 2 (by decide) u55 u55 (by decide)
def r55_4 : Digits := (encodedSized 8 4 90 0x1905830260081b8e382025c88b8624590e220808c29c4c98089010886e230131408b)
theorem p55_4 : PowerClaim 5 F R54 4 r55_4 := by
  exact mulStep 5 F r55_2 r55_2 r55_4 (encodedSized 8 4 87 0x424996408598506cb84b5104030a40088012e260c24a4c989b8d11216906840a3) R54 8 2 2 4 (by decide) p55_2 p55_2 (by decide)
theorem p55_5 : PowerClaim 5 F R54 5 R55 := by
  exact mulStep 5 F r55_4 R54 R55 (encodedSized 8 4 89 0x38009132a36888224228c941a50205b65c41948328b42211b1134140439046944db) R54 8 4 1 5 (by decide) p55_4 u55 (by decide)
theorem frob55 : FrobClaim 5 F 55 R55 :=
  powerStepAt 5 F R54 R55 54 55 (by decide) frob54 p55_5
def R56 : Digits := (encodedSized 8 4 90 0x1281985c4d905410b04244b28b20b6802a40030210da8238e30822884010142124a3)
theorem u56 : PowerClaim 5 F R55 1 R55 := powOneStep 5 _ _
def r56_2 : Digits := (encodedSized 8 4 90 0x1a21844830280a0d090880249344811309c0994933198c440360401411c8c820c640)
theorem p56_2 : PowerClaim 5 F R55 2 r56_2 := by
  exact mulStep 5 F R55 R55 r56_2 (encodedSized 8 4 87 0x11a2a32832819249118d44410616916512d209826161961a11901b2e13134a4662) R55 8 1 1 2 (by decide) u56 u56 (by decide)
def r56_4 : Digits := (encodedSized 8 4 90 0x212d200961404305a8c93186604528932138dc61189251404362024b70920c822711)
theorem p56_4 : PowerClaim 5 F R55 4 r56_4 := by
  exact mulStep 5 F r56_2 r56_2 r56_4 (encodedSized 8 4 89 0x42d330b6595142a18894932d969960a2d909404c64964a69041084b2914ca4c830a) R55 8 2 2 4 (by decide) p56_2 p56_2 (by decide)
theorem p56_5 : PowerClaim 5 F R55 5 R56 := by
  exact mulStep 5 F r56_4 R55 R56 (encodedSized 8 4 88 0x4594a40da4c36082448a229452184b71c0c469050c40001b71051a893721251318) R55 8 4 1 5 (by decide) p56_4 u56 (by decide)
theorem frob56 : FrobClaim 5 F 56 R56 :=
  powerStepAt 5 F R55 R56 55 56 (by decide) frob55 p56_5
def R57 : Digits := (encodedSized 8 4 90 0x1481b82104b05180c51810964040c8d485b4936c011909181c0198c425a28c2e34e3)
theorem u57 : PowerClaim 5 F R56 1 R56 := powOneStep 5 _ _
def r57_2 : Digits := (encodedSized 8 4 90 0xb88081a0830d42223212dc44224b2846502cb0d171b31061c62289110424b261224)
theorem p57_2 : PowerClaim 5 F R56 2 r57_2 := by
  exact mulStep 5 F R56 R56 r57_2 (encodedSized 8 4 89 0x451c44c01908a44461a8930880e34032402db48b51b2e27246d925a71a85080b100) R56 8 1 1 2 (by decide) u57 u57 (by decide)
def r57_4 : Digits := (encodedSized 8 4 90 0xc8d091490b49802041364224871050860a30c2c349422468a09071c65470321248b)
theorem p57_4 : PowerClaim 5 F R56 4 r57_4 := by
  exact mulStep 5 F r57_2 r57_2 r57_4 (encodedSized 8 4 89 0x14a441a05c4cc11851b0924da8a12e14406da80925186149b023601489602810914) R56 8 2 2 4 (by decide) p57_2 p57_2 (by decide)
theorem p57_5 : PowerClaim 5 F R56 5 R57 := by
  exact mulStep 5 F r57_4 R56 R57 (encodedSized 8 4 89 0x24c411301c84c8140640516836d04d80d44904402111195096da6cc8a330c24a80b) R56 8 4 1 5 (by decide) p57_4 u57 (by decide)
theorem frob57 : FrobClaim 5 F 57 R57 :=
  powerStepAt 5 F R56 R57 56 57 (by decide) frob56 p57_5
def R58 : Digits := (encodedSized 8 4 90 0x1b2986137126db51491b4c841180310188020924271981950a5228942a469385105a)
theorem u58 : PowerClaim 5 F R57 1 R57 := powOneStep 5 _ _
def r58_2 : Digits := (encodedSized 8 4 90 0x1949a84408442030c4638c06cc1238032522122d921300a30c6c245a2d30136a2208)
theorem p58_2 : PowerClaim 5 F R57 2 r58_2 := by
  exact mulStep 5 F R57 R57 r58_2 (encodedSized 8 4 89 0x411b31a8a408c72270a6dc6a049871a5188c02210a18a30088e14d46a22498a48ca) R57 8 1 1 2 (by decide) u58 u58 (by decide)
def r58_4 : Digits := (encodedSized 8 4 90 0xb25c6cb8a32a381b8a130b2e44a150c80b0e30c205c41460c80c0c141b51211904c)
theorem p58_4 : PowerClaim 5 F R57 4 r58_4 := by
  exact mulStep 5 F r58_2 r58_2 r58_4 (encodedSized 8 4 89 0x401c05148269c61291171988a6d36016c08926db91071b7198806910a28e2603803) R57 8 2 2 4 (by decide) p58_2 p58_2 (by decide)
theorem p58_5 : PowerClaim 5 F R57 5 R58 := by
  exact mulStep 5 F r58_4 R57 R58 (encodedSized 8 4 89 0x244a4998588886848c94122c991006130841450a9188e23240c365350308080b498) R57 8 4 1 5 (by decide) p58_4 u58 (by decide)
theorem frob58 : FrobClaim 5 F 58 R58 :=
  powerStepAt 5 F R57 R58 57 58 (by decide) frob57 p58_5
def R59 : Digits := (encodedSized 8 4 90 0x1c61a2815226925218a30934e249c4584db8239134232ca0cb41288931a0cc499200)
theorem u59 : PowerClaim 5 F R58 1 R58 := powOneStep 5 _ _
def r59_2 : Digits := (encodedSized 8 4 90 0x138c37024a084210a4925136906218a30232a42012198892ca9090646117122018c8)
theorem p59_2 : PowerClaim 5 F R58 2 r59_2 := by
  exact mulStep 5 F R58 R58 r59_2 (encodedSized 8 4 89 0x45048cc88282180069b21c6cb31910931c24225271c5214248827218584028cb402) R58 8 1 1 2 (by decide) u59 u59 (by decide)
def r59_4 : Digits := (encodedSized 8 4 90 0x1465b85a2d840a24481281c50b6139022528db6804032522940612e3054040023060)
theorem p59_4 : PowerClaim 5 F R58 4 r59_4 := by
  exact mulStep 5 F r59_2 r59_2 r59_4 (encodedSized 8 4 89 0x42e07114606d98414a424462189c81431a70070871850221a72089c70224129a2d8) R58 8 2 2 4 (by decide) p59_2 p59_2 (by decide)
theorem p59_5 : PowerClaim 5 F R58 5 R59 := by
  exact mulStep 5 F r59_4 R58 R59 (encodedSized 8 4 89 0x18014444e06424104630e26a42220d14e0714401222451911312649818324464860) R58 8 4 1 5 (by decide) p59_4 u59 (by decide)
theorem frob59 : FrobClaim 5 F 59 R59 :=
  powerStepAt 5 F R58 R59 58 59 (by decide) frob58 p59_5
def R60 : Digits := (encodedSized 8 4 90 0x1365809870c46389c68961b85021105c49468c28191022430001b32050b44a6d8261)
theorem u60 : PowerClaim 5 F R59 1 R59 := powOneStep 5 _ _
def r60_2 : Digits := (encodedSized 8 4 89 0x12002040d13025128a004a68210a9138a12848c18406532810a412450062471b2cc)
theorem p60_2 : PowerClaim 5 F R59 2 r60_2 := by
  exact mulStep 5 F R59 R59 r60_2 (encodedSized 8 4 89 0x472272231389989050a0c36a22d10620882418e14d389841120289970a920514443) R59 8 1 1 2 (by decide) u60 u60 (by decide)
def r60_4 : Digits := (encodedSized 8 4 90 0x885101240880c81b9036e09046d22146cc8613226e460312411c4d844b0e462408b)
theorem p60_4 : PowerClaim 5 F R59 4 r60_4 := by
  exact mulStep 5 F r60_2 r60_2 r60_4 (encodedSized 8 4 87 0x5a9182c920b11321c11a2a01182c021225a50a5227136138938a12e2902264704) R59 8 2 2 4 (by decide) p60_2 p60_2 (by decide)
theorem p60_5 : PowerClaim 5 F R59 5 R60 := by
  exact mulStep 5 F r60_4 R59 R60 (encodedSized 8 4 89 0x344400011030349009a4cb70221824381010851b51a05b50272308c104493660882) R59 8 4 1 5 (by decide) p60_4 u60 (by decide)
theorem frob60 : FrobClaim 5 F 60 R60 :=
  powerStepAt 5 F R59 R60 59 60 (by decide) frob59 p60_5
def R61 : Digits := (encodedSized 8 4 89 0x32e06138cc82160b6892926e37010c390b51b28b0503240e3241709008298051299)
theorem u61 : PowerClaim 5 F R60 1 R60 := powOneStep 5 _ _
def r61_2 : Digits := (encodedSized 8 4 90 0x130a36a26189124881119092a489a2c36a06c39116a121125148148051a65405b41c)
theorem p61_2 : PowerClaim 5 F R60 2 r61_2 := by
  exact mulStep 5 F R60 R60 r61_2 (encodedSized 8 4 89 0x430b70c8dc60a2c032330849125489c291489402880218103913613849051400409) R60 8 1 1 2 (by decide) u61 u61 (by decide)
def r61_4 : Digits := (encodedSized 8 4 90 0x128c968c85124120c61488424844341b0a46536230dc2e291c1000c48c880228a8db)
theorem p61_4 : PowerClaim 5 F R60 4 r61_4 := by
  exact mulStep 5 F r61_2 r61_2 r61_4 (encodedSized 8 4 89 0x428200370b01091b2c28926c444a2890606c905012089b2cc24904c4a031465c614) R60 8 2 2 4 (by decide) p61_2 p61_2 (by decide)
theorem p61_5 : PowerClaim 5 F R60 5 R61 := by
  exact mulStep 5 F r61_4 R60 R61 (encodedSized 8 4 89 0x484a64965428a50a71a3216e47218a049c71200811084471b60009a25b0a0063211) R60 8 4 1 5 (by decide) p61_4 u61 (by decide)
theorem frob61 : FrobClaim 5 F 61 R61 :=
  powerStepAt 5 F R60 R61 60 61 (by decide) frob60 p61_5
def R62 : Digits := (encodedSized 8 4 89 0x20d966009120b2582805230c924268a4024634cb48289226248981a0180c23204d9)
theorem u62 : PowerClaim 5 F R61 1 R61 := powOneStep 5 _ _
def r62_2 : Digits := (encodedSized 8 4 90 0x120448021120928990016992a031a41301881c4c34546dc29084a8c42d231830c4da)
theorem p62_2 : PowerClaim 5 F R61 2 r62_2 := by
  exact mulStep 5 F R61 R61 r62_2 (encodedSized 8 4 87 0x1016dc2d36c39200a40e344341a6a33010546028088106e226471c6c960b02464a) R61 8 1 1 2 (by decide) u62 u62 (by decide)
def r62_4 : Digits := (encodedSized 8 4 90 0x1984a44806048a2e30544a424c8843242e24e200a09080305006426404409c4e0493)
theorem p62_4 : PowerClaim 5 F R61 4 r62_4 := by
  exact mulStep 5 F r62_2 r62_2 r62_4 (encodedSized 8 4 89 0x44c41136006d900300c8a422022226090364049461260a6422a381a60068364221b) R61 8 2 2 4 (by decide) p62_2 p62_2 (by decide)
theorem p62_5 : PowerClaim 5 F R61 5 R62 := by
  exact mulStep 5 F r62_4 R61 R62 (encodedSized 8 4 88 0x8230800c009b04a4890ca0532494d825409b81329b6618e130b62372380c30a0c1) R61 8 4 1 5 (by decide) p62_4 u62 (by decide)
theorem frob62 : FrobClaim 5 F 62 R62 :=
  powerStepAt 5 F R61 R62 61 62 (by decide) frob61 p62_5
def R63 : Digits := (encodedSized 8 4 89 0x18ca42450345c32360245c6800034986012c16d82a40506111122e00d464a85b652)
theorem u63 : PowerClaim 5 F R62 1 R62 := powOneStep 5 _ _
def r63_2 : Digits := (encodedSized 8 4 90 0x1228186268c0a20102012926884a410189209c85c2da4638442c209900a85a71a513)
theorem p63_2 : PowerClaim 5 F R62 2 r63_2 := by
  exact mulStep 5 F R62 R62 r63_2 (encodedSized 8 4 87 0x1238c28882122100608e16210a244321462069a11a6540c485401861180480c30c) R62 8 1 1 2 (by decide) u63 u63 (by decide)
def r63_4 : Digits := (encodedSized 8 4 90 0x1c2040e491240c20100991984a8a269308a4183242806494c26232414cc12201c660)
theorem p63_4 : PowerClaim 5 F R62 4 r63_4 := by
  exact mulStep 5 F r63_2 r63_2 r63_4 (encodedSized 8 4 89 0x44938894220a28c362031928448b2634dc2c250b1194618cb8110904217180d168a) R62 8 2 2 4 (by decide) p63_2 p63_2 (by decide)
theorem p63_5 : PowerClaim 5 F R62 5 R63 := by
  exact mulStep 5 F r63_4 R62 R63 (encodedSized 8 4 88 0x31c6a464246069b5212cc2540c28c331430121446261025422200286450411c644) R62 8 4 1 5 (by decide) p63_4 u63 (by decide)
theorem frob63 : FrobClaim 5 F 63 R63 :=
  powerStepAt 5 F R62 R63 62 63 (by decide) frob62 p63_5
def R64 : Digits := (encodedSized 8 4 90 0x1b4d285242149341b25c5108d40140d16e411b20b8a36c94a02a062031888a8098d9)
theorem u64 : PowerClaim 5 F R63 1 R63 := powOneStep 5 _ _
def r64_2 : Digits := (encodedSized 8 4 89 0x444a6912e125960a2cb6d041011868092121230a5124231204504200d9291023880)
theorem p64_2 : PowerClaim 5 F R63 2 r64_2 := by
  exact mulStep 5 F R63 R63 r64_2 (encodedSized 8 4 87 0x6401169b8c02036ca2e00222da24282189a08121c32485488286151905165430a) R63 8 1 1 2 (by decide) u64 u64 (by decide)
def r64_4 : Digits := (encodedSized 8 4 90 0x230cb8238e45212e040b09b84a61a8814518504d19000006e480825b41a90a41b513)
theorem p64_4 : PowerClaim 5 F R63 4 r64_4 := by
  exact mulStep 5 F r64_2 r64_2 r64_4 (encodedSized 8 4 87 0x526612810d164b6c34916931016896d10c34804981216a48490033238cb8880c1) R63 8 2 2 4 (by decide) p64_2 p64_2 (by decide)
theorem p64_5 : PowerClaim 5 F R63 5 R64 := by
  exact mulStep 5 F r64_4 R63 R64 (encodedSized 8 4 88 0x8e12a421c6dc2590a321170941a28430c4d012370b0908d96d38a0411262261888) R63 8 4 1 5 (by decide) p64_4 u64 (by decide)
theorem frob64 : FrobClaim 5 F 64 R64 :=
  powerStepAt 5 F R63 R64 63 64 (by decide) frob63 p64_5
def R65 : Digits := (encodedSized 8 4 90 0x1b8044db28a08b09428b1148622c30494d16130044d48d0311091108299443484293)
theorem u65 : PowerClaim 5 F R64 1 R64 := powOneStep 5 _ _
def r65_2 : Digits := (encodedSized 8 4 89 0x211c8c23144d13223238c984b2c961180a6640a261b4e38090612e46c900c84a89a)
theorem p65_2 : PowerClaim 5 F R64 2 r65_2 := by
  exact mulStep 5 F R64 R64 r65_2 (encodedSized 8 4 89 0x441b91b65b1134e42023004924232436e324346429925b4c901284185a2e146340a) R64 8 1 1 2 (by decide) u65 u65 (by decide)
def r65_4 : Digits := (encodedSized 8 4 90 0xb0c345b8d84e33122090c011184961c49060a8ca0515114997137022038a1823909)
theorem p65_4 : PowerClaim 5 F R64 4 r65_4 := by
  exact mulStep 5 F r65_2 r65_2 r65_4 (encodedSized 8 4 87 0x1226e269292285a28386171c4c06044d980b30048861290a05490c00884180b054) R64 8 2 2 4 (by decide) p65_2 p65_2 (by decide)
theorem p65_5 : PowerClaim 5 F R64 5 R65 := by
  exact mulStep 5 F r65_4 R64 R65 (encodedSized 8 4 89 0x301264431200a2008836e472184410828c24465c8e36518218c068860445b614504) R64 8 4 1 5 (by decide) p65_4 u65 (by decide)
theorem frob65 : FrobClaim 5 F 65 R65 :=
  powerStepAt 5 F R64 R65 64 65 (by decide) frob64 p65_5
def R66 : Digits := (encodedSized 8 4 89 0x420102341261428a31b45110c0a18418106a330b0c38192c249980350a5218d8309)
theorem u66 : PowerClaim 5 F R65 1 R65 := powOneStep 5 _ _
def r66_2 : Digits := (encodedSized 8 4 89 0x188b25c0c44c301224320c6040018e00d00d004c2240a36822d96999138c444c811)
theorem p66_2 : PowerClaim 5 F R65 2 r66_2 := by
  exact mulStep 5 F R65 R65 r66_2 (encodedSized 8 4 89 0x44a20d10844418034ca08a6c20cb06464945c8a02cb81149370b4d22d024468b8a4) R65 8 1 1 2 (by decide) u66 u66 (by decide)
def r66_4 : Digits := (encodedSized 8 4 90 0x88638530a24c321c61290981320910882445b64389026204365c04c4c34c86514a1)
theorem p66_4 : PowerClaim 5 F R65 4 r66_4 := by
  exact mulStep 5 F r66_2 r66_2 r66_4 (encodedSized 8 4 87 0x6204a2512e40606dc6d402070089c4036d03098402448a46e005c29a4e3463840) R65 8 2 2 4 (by decide) p66_2 p66_2 (by decide)
theorem p66_5 : PowerClaim 5 F R65 5 R66 := by
  exact mulStep 5 F r66_4 R65 R66 (encodedSized 8 4 89 0x325868426270445c7216a07012838c18802448586c464101a2c32938da310822641) R65 8 4 1 5 (by decide) p66_4 u66 (by decide)
theorem frob66 : FrobClaim 5 F 66 R66 :=
  powerStepAt 5 F R65 R66 65 66 (by decide) frob65 p66_5
def R67 : Digits := (encodedSized 8 4 89 0x244240b2416018a05210534838e26e26c264c2624594c300965428c6840506c90a0)
theorem u67 : PowerClaim 5 F R66 1 R66 := powOneStep 5 _ _
def r67_2 : Digits := (encodedSized 8 4 90 0xc0db49b4990888dc42020b5196c27032d30a26202980084d38a33112582c06804a3)
theorem p67_2 : PowerClaim 5 F R66 2 r67_2 := by
  exact mulStep 5 F R66 R66 r67_2 (encodedSized 8 4 87 0x636891041036cc31808188450c6626d188a65a0a410a81888869110084a29911c) R66 8 1 1 2 (by decide) u67 u67 (by decide)
def r67_4 : Digits := (encodedSized 8 4 90 0x1122024c88b6506926e26d330884b9212618838130d00d98a249208b4d2299649609)
theorem p67_4 : PowerClaim 5 F R66 4 r67_4 := by
  exact mulStep 5 F r67_2 r67_2 r67_4 (encodedSized 8 4 89 0x18e01008618d860111b44371840a2930610e12407226c000b2e249911169849b89c) R66 8 2 2 4 (by decide) p67_2 p67_2 (by decide)
theorem p67_5 : PowerClaim 5 F R66 5 R67 := by
  exact mulStep 5 F r67_4 R66 R67 (encodedSized 8 4 88 0x71880341c5046cb44b8c808b4c888025a10009a6c28db10b6844416618dc853853) R66 8 4 1 5 (by decide) p67_4 u67 (by decide)
theorem frob67 : FrobClaim 5 F 67 R67 :=
  powerStepAt 5 F R66 R67 66 67 (by decide) frob66 p67_5
def R68 : Digits := (encodedSized 8 4 90 0x118614e40438834da8db0648888e16db4016822480948618496923013200c32a420b)
theorem u68 : PowerClaim 5 F R67 1 R67 := powOneStep 5 _ _
def r68_2 : Digits := (encodedSized 8 4 90 0x2211a11960060a00b6182c46524a304870471060c26330b6809246198242d370c052)
theorem p68_2 : PowerClaim 5 F R67 2 r68_2 := by
  exact mulStep 5 F R67 R67 r68_2 (encodedSized 8 4 87 0x11280350b0516642c931225390852028050230200140105022004324b6238186dc) R67 8 1 1 2 (by decide) u68 u68 (by decide)
def r68_4 : Digits := (encodedSized 8 4 90 0x1a6c848828270a45b8408827126999093122e30d18015096d144082250160a692124)
theorem p68_4 : PowerClaim 5 F R67 4 r68_4 := by
  exact mulStep 5 F r68_2 r68_2 r68_4 (encodedSized 8 4 89 0x150349128325b4516e225c45072448c44a10b0194e144c31b8120dc4ca093092310) R67 8 2 2 4 (by decide) p68_2 p68_2 (by decide)
theorem p68_5 : PowerClaim 5 F R67 5 R68 := by
  exact mulStep 5 F r68_4 R67 R68 (encodedSized 8 4 88 0x25271304949c2928a020109410171132071950105a0a084404c0489096025240c9) R67 8 4 1 5 (by decide) p68_4 u68 (by decide)
theorem frob68 : FrobClaim 5 F 68 R68 :=
  powerStepAt 5 F R67 R68 67 68 (by decide) frob67 p68_5
def R69 : Digits := (encodedSized 8 4 90 0x1a09271369961290928001169c0640036a06402d424168a10c91c05121352485269b)
theorem u69 : PowerClaim 5 F R68 1 R68 := powOneStep 5 _ _
def r69_2 : Digits := (encodedSized 8 4 90 0x2081b10329a8a04136cc40c2d31147092e025011a3044138422222c931184b4940c4)
theorem p69_2 : PowerClaim 5 F R68 2 r69_2 := by
  exact mulStep 5 F R68 R68 r69_2 (encodedSized 8 4 89 0x468430c2824c428a2c06d88892a304a69328025a80249c09a49381308a40a890098) R68 8 1 1 2 (by decide) u69 u69 (by decide)
def r69_4 : Digits := (encodedSized 8 4 90 0x945310a2d40996a370105065a20a0d00180d468860a68381266251b6548037216a2)
theorem p69_4 : PowerClaim 5 F R68 4 r69_4 := by
  exact mulStep 5 F r69_2 r69_2 r69_4 (encodedSized 8 4 89 0x125308329b0c04c921b6430a32810a33124434e466312184a4848837229102d2642) R68 8 2 2 4 (by decide) p69_2 p69_2 (by decide)
theorem p69_5 : PowerClaim 5 F R68 5 R69 := by
  exact mulStep 5 F r69_4 R68 R69 (encodedSized 8 4 89 0x200301329408831c68831388170c0a17234d811089006322310c4830cc104300654) R68 8 4 1 5 (by decide) p69_4 u69 (by decide)
theorem frob69 : FrobClaim 5 F 69 R69 :=
  powerStepAt 5 F R68 R69 68 69 (by decide) frob68 p69_5
def R70 : Digits := (encodedSized 8 4 90 0x93144228e32531134d36a144a51a4916942c80c94614c809430291421461965951a)
theorem u70 : PowerClaim 5 F R69 1 R69 := powOneStep 5 _ _
def r70_2 : Digits := (encodedSized 8 4 90 0x2261b6124402e08888835200c845920149141c6d96100937183116080a31224a011a)
theorem p70_2 : PowerClaim 5 F R69 2 r70_2 := by
  exact mulStep 5 F R69 R69 r70_2 (encodedSized 8 4 89 0x42a34e22230d06e065a20b68a8d224c05310061370341b01081960c00a243462089) R69 8 1 1 2 (by decide) u70 u70 (by decide)
def r70_4 : Digits := (encodedSized 8 4 90 0x232e188b4114549129104e480a4896d84497082c46622148e325c0988e34ca09b10a)
theorem p70_4 : PowerClaim 5 F R69 4 r70_4 := by
  exact mulStep 5 F r70_2 r70_2 r70_4 (encodedSized 8 4 89 0x14e269431c64849431a46469422045a8db9144644c48538480c804011a9237084a1) R69 8 2 2 4 (by decide) p70_2 p70_2 (by decide)
theorem p70_5 : PowerClaim 5 F R69 5 R70 := by
  exact mulStep 5 F r70_4 R69 R70 (encodedSized 8 4 89 0x290a42309181b26204b0d072232191100185c0948198908c97231098a321065b002) R69 8 4 1 5 (by decide) p70_4 u70 (by decide)
theorem frob70 : FrobClaim 5 F 70 R70 :=
  powerStepAt 5 F R69 R70 69 70 (by decide) frob69 p70_5
def R71 : Digits := (encodedSized 8 4 88 0x82344c09c68b6834482632134c411051372102180382386084c4934012030a3211)
theorem u71 : PowerClaim 5 F R70 1 R70 := powOneStep 5 _ _
def r71_2 : Digits := (encodedSized 8 4 90 0x1c8d045a70481a0810522426144a028388464a28b24144b851892722621460314901)
theorem p71_2 : PowerClaim 5 F R70 2 r71_2 := by
  exact mulStep 5 F R70 R70 r71_2 (encodedSized 8 4 89 0x170881c28b6c98c472200869a2832a229a0622e14a40206942c92193241002198c4) R70 8 1 1 2 (by decide) u71 u71 (by decide)
def r71_4 : Digits := (encodedSized 8 4 90 0x1c81b88985b68825886326471b88c68a21441a8a16a150908462050880b41c50b103)
theorem p71_4 : PowerClaim 5 F R70 4 r71_4 := by
  exact mulStep 5 F r71_2 r71_2 r71_4 (encodedSized 8 4 89 0x460a2022a34d98a34918902921190144dc80c0d88540424230802026992a08d8464) R70 8 2 2 4 (by decide) p71_2 p71_2 (by decide)
theorem p71_5 : PowerClaim 5 F R70 5 R71 := by
  exact mulStep 5 F r71_4 R70 R71 (encodedSized 8 4 89 0x30238988820c901401468130c8d26240990644e08830a24c36524c20d44a40d9448) R70 8 4 1 5 (by decide) p71_4 u71 (by decide)
theorem frob71 : FrobClaim 5 F 71 R71 :=
  powerStepAt 5 F R70 R71 70 71 (by decide) frob70 p71_5
def R72 : Digits := (encodedSized 8 4 89 0x31238d420c32232085a91121a72244c0112da8488e27086108198e07129227218c2)
theorem u72 : PowerClaim 5 F R71 1 R71 := powOneStep 5 _ _
def r72_2 : Digits := (encodedSized 8 4 90 0x1011449b2216e320a6d48dc2187112d96548e252171949491005c4894c94c02026ca)
theorem p72_2 : PowerClaim 5 F R71 2 r72_2 := by
  exact mulStep 5 F R71 R71 r72_2 (encodedSized 8 4 85 0x124c29329b6847230db2184124132e44c04536849222d98a06e18d804361b50a) R71 8 1 1 2 (by decide) u72 u72 (by decide)
def r72_4 : Digits := (encodedSized 8 4 90 0x121180532a06cc4e071205986105309c72302309a6186186c90c360a0486916802a1)
theorem p72_4 : PowerClaim 5 F R71 4 r72_4 := by
  exact mulStep 5 F r72_2 r72_2 r72_4 (encodedSized 8 4 89 0x484c4c00810e16c124c4485119194540848912e341b21b6610982132490cb0cc0a4) R71 8 2 2 4 (by decide) p72_2 p72_2 (by decide)
theorem p72_5 : PowerClaim 5 F R71 5 R72 := by
  exact mulStep 5 F r72_4 R71 R72 (encodedSized 8 4 87 0xcb11371160c2896888192594500142a481024424221089088a00130b419711642) R71 8 4 1 5 (by decide) p72_4 u72 (by decide)
theorem frob72 : FrobClaim 5 F 72 R72 :=
  powerStepAt 5 F R71 R72 71 72 (by decide) frob71 p72_5
def R73 : Digits := (encodedSized 8 4 90 0x1868310c4602c12825226506840944d80242486c05014611184c380870a0e06836a1)
theorem u73 : PowerClaim 5 F R72 1 R72 := powOneStep 5 _ _
def r73_2 : Digits := (encodedSized 8 4 90 0x2371b52466031020289905988208211211284942222129a91a6942d171468a1148c3)
theorem p73_2 : PowerClaim 5 F R72 2 r73_2 := by
  exact mulStep 5 F R72 R72 r73_2 (encodedSized 8 4 87 0x12070142188a0080082a46c30828a125b08425811280b8c025900930c60c60a01b) R72 8 1 1 2 (by decide) u73 u73 (by decide)
def r73_4 : Digits := (encodedSized 8 4 89 0x184b7148dc0140ca05001b2e34430982c14e392404c85b8534db8a00a149a09425c)
theorem p73_4 : PowerClaim 5 F R72 4 r73_4 := by
  exact mulStep 5 F r73_2 r73_2 r73_4 (encodedSized 8 4 89 0x106482369b6210104914586202e16e46515042522d92d20c1263640081493289288) R72 8 2 2 4 (by decide) p73_2 p73_2 (by decide)
theorem p73_5 : PowerClaim 5 F R72 5 R73 := by
  exact mulStep 5 F r73_4 R72 R73 (encodedSized 8 4 87 0xc16c08516a08082934246894248110512410424820518148530423120492a36d1) R72 8 4 1 5 (by decide) p73_4 u73 (by decide)
theorem frob73 : FrobClaim 5 F 73 R73 :=
  powerStepAt 5 F R72 R73 72 73 (by decide) frob72 p73_5
def R74 : Digits := (encodedSized 8 4 90 0x220129189218d348925229b61361311a2d961a48a22260b85490905c1180948936c4)
theorem u74 : PowerClaim 5 F R73 1 R73 := powOneStep 5 _ _
def r74_2 : Digits := (encodedSized 8 4 90 0x1a0938c06128908585190c429b0446c96cb0a23227098d96e16204424e371b460099)
theorem p74_2 : PowerClaim 5 F R73 2 r74_2 := by
  exact mulStep 5 F R73 R73 r74_2 (encodedSized 8 4 89 0x49032514992944428806a01046896820918248a388311189c05321231349c402100) R73 8 1 1 2 (by decide) u74 u74 (by decide)
def r74_4 : Digits := (encodedSized 8 4 90 0xb2e42939040e105a3188c94da2027042a068128b6d230332388b41990889b69a644)
theorem p74_4 : PowerClaim 5 F R73 4 r74_4 := by
  exact mulStep 5 F r74_2 r74_2 r74_4 (encodedSized 8 4 89 0x42a370b6d366002280c0db09124b2c885a0524638cc8a18e38c93034896c0648021) R73 8 2 2 4 (by decide) p74_2 p74_2 (by decide)
theorem p74_5 : PowerClaim 5 F R73 5 R74 := by
  exact mulStep 5 F r74_4 R73 R74 (encodedSized 8 4 89 0x349004100041a11270031b89280b71246322291a4412402a329c80111b4c008b858) R73 8 4 1 5 (by decide) p74_4 u74 (by decide)
theorem frob74 : FrobClaim 5 F 74 R74 :=
  powerStepAt 5 F R73 R74 73 74 (by decide) frob73 p74_5
def R75 : Digits := (encodedSized 8 4 89 0x222442320232049902071b60a4c16540016c42446d188430a3194a22517028d1291)
theorem u75 : PowerClaim 5 F R74 1 R74 := powOneStep 5 _ _
def r75_2 : Digits := (encodedSized 8 4 89 0x45080610200e28018a06210da6412944626a42d12e41109100944202909118818d9)
theorem p75_2 : PowerClaim 5 F R74 2 r75_2 := by
  exact mulStep 5 F R74 R74 r75_2 (encodedSized 8 4 89 0x151a2e48228112920208e189c0c27042c446491841164990b52291c48a49c823908) R74 8 1 1 2 (by decide) u75 u75 (by decide)
def r75_4 : Digits := (encodedSized 8 4 90 0x206142194124a03002c22c845b4806cc2c20880ca6da4e389a0446e009a4cc308922)
theorem p75_4 : PowerClaim 5 F R74 4 r75_4 := by
  exact mulStep 5 F r75_2 r75_2 r75_4 (encodedSized 8 4 87 0x518c28c864161892188088b06470424162389064b2000540e020110c01005965a) R74 8 2 2 4 (by decide) p75_2 p75_2 (by decide)
theorem p75_5 : PowerClaim 5 F R74 5 R75 := by
  exact mulStep 5 F r75_4 R74 R75 (encodedSized 8 4 89 0x19008cc2942822196a06d364b85a2c27043038118c911b4d26104d32636924130d9) R74 8 4 1 5 (by decide) p75_4 u75 (by decide)
theorem frob75 : FrobClaim 5 F 75 R75 :=
  powerStepAt 5 F R74 R75 74 75 (by decide) frob74 p75_5
def R76 : Digits := (encodedSized 8 4 90 0xb6c469381306080a3206cc69c00c2528496e120470969a0da71c51a2ca5094db722)
theorem u76 : PowerClaim 5 F R75 1 R75 := powOneStep 5 _ _
def r76_2 : Digits := (encodedSized 8 4 90 0x2241c91129b0218816d90a00e125004128129228481925a40c4d06892d24db8dc489)
theorem p76_2 : PowerClaim 5 F R75 2 r76_2 := by
  exact mulStep 5 F R75 R75 r76_2 (encodedSized 8 4 87 0x11971a50a0d121940041b11a8606a08540892c404046389b64161c08b91b5112a0) R75 8 1 1 2 (by decide) u76 u76 (by decide)
def r76_4 : Digits := (encodedSized 8 4 90 0x92e309471a85800b80b0188d42dc8d30093098902042a281228305b24c2dc701600)
theorem p76_4 : PowerClaim 5 F R75 4 r76_4 := by
  exact mulStep 5 F r76_2 r76_2 r76_4 (encodedSized 8 4 89 0x14110487100818612c146425c2a02619040494889010db7230447126a0253289723) R75 8 2 2 4 (by decide) p76_2 p76_2 (by decide)
theorem p76_5 : PowerClaim 5 F R75 5 R76 := by
  exact mulStep 5 F r76_4 R75 R76 (encodedSized 8 4 88 0x42141b2d46600885104e38424c844244c81864484001141a4e33148997016e3414) R75 8 4 1 5 (by decide) p76_4 u76 (by decide)
theorem frob76 : FrobClaim 5 F 76 R76 :=
  powerStepAt 5 F R75 R76 75 76 (by decide) frob75 p76_5
def R77 : Digits := (encodedSized 8 4 90 0x1a41a6d145861b91992164189c70045245821c48040370a8a40d005c2220424e26c3)
theorem u77 : PowerClaim 5 F R76 1 R76 := powOneStep 5 _ _
def r77_2 : Digits := (encodedSized 8 4 90 0x1241a08b8184a351a2c11232e47201034902e369440944110481c6887104402e220b)
theorem p77_2 : PowerClaim 5 F R76 2 r77_2 := by
  exact mulStep 5 F R76 R76 r77_2 (encodedSized 8 4 89 0x14190c04584c08643022c482108969b8c48d82013026d260340471340871845251b) R76 8 1 1 2 (by decide) u77 u77 (by decide)
def r77_4 : Digits := (encodedSized 8 4 90 0x1925a31a70a89c6528db1096c230c05025805041264a11b6ca6dc41808c208464519)
theorem p77_4 : PowerClaim 5 F R76 4 r77_4 := by
  exact mulStep 5 F r77_2 r77_2 r77_4 (encodedSized 8 4 89 0x44524d80510cc09c9017215190218c91124e164b2da20b8e224b9218890c981071c) R76 8 2 2 4 (by decide) p77_2 p77_2 (by decide)
theorem p77_5 : PowerClaim 5 F R76 5 R77 := by
  exact mulStep 5 F r77_4 R76 R77 (encodedSized 8 4 89 0x36206520628cc4202090044c969b0ca04822310324149349146128b70920c663412) R76 8 4 1 5 (by decide) p77_4 u77 (by decide)
theorem frob77 : FrobClaim 5 F 77 R77 :=
  powerStepAt 5 F R76 R77 76 77 (by decide) frob76 p77_5
def R78 : Digits := (encodedSized 8 4 90 0x126848124e14a245228308305289a68c1239147106dc4010cc3140416846110d3258)
theorem u78 : PowerClaim 5 F R77 1 R77 := powOneStep 5 _ _
def r78_2 : Digits := (encodedSized 8 4 90 0x1c4db71345a49280440171808a60a2d84c39218c084b0024c304a6d94844a4650801)
theorem p78_2 : PowerClaim 5 F R77 2 r78_2 := by
  exact mulStep 5 F R77 R77 r78_2 (encodedSized 8 4 89 0x43144e28ca2982e37220c29191118a46da4e46647133098584da00244b49a8604e4) R77 8 1 1 2 (by decide) u78 u78 (by decide)
def r78_4 : Digits := (encodedSized 8 4 90 0x1c8db22100a09c0198a14da41b21905b85891a2100da0d250c6e431030a9004d021b)
theorem p78_4 : PowerClaim 5 F R77 4 r78_4 := by
  exact mulStep 5 F r78_2 r78_2 r78_4 (encodedSized 8 4 89 0x46da0630c188c80c69c30181029061a1038c144328281131b9218c25246138a1604) R77 8 2 2 4 (by decide) p78_2 p78_2 (by decide)
theorem p78_5 : PowerClaim 5 F R77 5 R78 := by
  exact mulStep 5 F r78_4 R77 R78 (encodedSized 8 4 89 0x44190124906d44918e26c90088890d05042098d88629116246db5224410500d8102) R77 8 4 1 5 (by decide) p78_4 u78 (by decide)
theorem frob78 : FrobClaim 5 F 78 R78 :=
  powerStepAt 5 F R77 R78 77 78 (by decide) frob77 p78_5
def R79 : Digits := (encodedSized 8 4 90 0xb82281984a5038818e16ca4a36cb0832dc2e000b80088c88b05949986465121a849)
theorem u79 : PowerClaim 5 F R78 1 R78 := powOneStep 5 _ _
def r79_2 : Digits := (encodedSized 8 4 89 0x14218e38114ca88c4e109966168a28c01005c2c150980a4a44d2118089658089842)
theorem p79_2 : PowerClaim 5 F R78 2 r79_2 := by
  exact mulStep 5 F R78 R78 r79_2 (encodedSized 8 4 89 0x441986322205c81844161468b0cc81825244009a10a8804c088b3240640446442e4) R78 8 1 1 2 (by decide) u79 u79 (by decide)
def r79_4 : Digits := (encodedSized 8 4 90 0x103223036d34c43084a261381b2211036d12e180409b8c18c98c421390465131a409)
theorem p79_4 : PowerClaim 5 F R78 4 r79_4 := by
  exact mulStep 5 F r79_2 r79_2 r79_4 (encodedSized 8 4 87 0x4269825901205c61c41c81c8c04117042512a162422251b08024c4d34e30924cc) R78 8 2 2 4 (by decide) p79_2 p79_2 (by decide)
theorem p79_5 : PowerClaim 5 F R78 5 R79 := by
  exact mulStep 5 F r79_4 R78 R79 (encodedSized 8 4 89 0x46d870391a11c00b7100204c95218d84546616117190640c18018144c449909449a) R78 8 4 1 5 (by decide) p79_4 u79 (by decide)
theorem frob79 : FrobClaim 5 F 79 R79 :=
  powerStepAt 5 F R78 R79 78 79 (by decide) frob78 p79_5
def R80 : Digits := (encodedSized 8 4 90 0xc4124018c289b0802da85b3220803106cb01245a88044b6814c34cc85c8ca449022)
theorem u80 : PowerClaim 5 F R79 1 R79 := powOneStep 5 _ _
def r80_2 : Digits := (encodedSized 8 4 89 0x36e152121c0da84232321b61946229b52128841c24010869c2190db48b8d18a461b)
theorem p80_2 : PowerClaim 5 F R79 2 r80_2 := by
  exact mulStep 5 F R79 R79 r80_2 (encodedSized 8 4 89 0x148185070209a8838a309931164861961b0e146170b44086485490431a20421160c) R79 8 1 1 2 (by decide) u80 u80 (by decide)
def r80_4 : Digits := (encodedSized 8 4 90 0x242006c411830301409b8da40c60c86425b7100da65c8515180d012044406341b11b)
theorem p80_4 : PowerClaim 5 F R79 4 r80_4 := by
  exact mulStep 5 F r80_2 r80_2 r80_4 (encodedSized 8 4 87 0x1113182dc10901204965311180b60c65b44068345300c0484e00838920414d32db) R79 8 2 2 4 (by decide) p80_2 p80_2 (by decide)
theorem p80_5 : PowerClaim 5 F R79 5 R80 := by
  exact mulStep 5 F r80_4 R79 R80 (encodedSized 8 4 89 0x405089c4a37210d270b60b6184512084607012c349364011871886208068c850123) R79 8 4 1 5 (by decide) p80_4 u80 (by decide)
theorem frob80 : FrobClaim 5 F 80 R80 :=
  powerStepAt 5 F R79 R80 79 80 (by decide) frob79 p80_5
def R81 : Digits := (encodedSized 8 4 88 0x68a2dc8db40429b49930304a11972422061986131b4902122e05145090e040c6e3)
theorem u81 : PowerClaim 5 F R80 1 R80 := powOneStep 5 _ _
def r81_2 : Digits := (encodedSized 8 4 90 0x1c69901200005441b0e18506c185130848b2994932dc0216d851148b65c082212292)
theorem p81_2 : PowerClaim 5 F R80 2 r81_2 := by
  exact mulStep 5 F R80 R80 r81_2 (encodedSized 8 4 89 0x189c68c4c94820c04628c96d80a021385431c24c65045c0da10031a90448c08a019) R80 8 1 1 2 (by decide) u81 u81 (by decide)
def r81_4 : Digits := (encodedSized 8 4 90 0x110d30136e321831c45440390c8d86880604184438c18846c40dc3043142dc2228e3)
theorem p81_4 : PowerClaim 5 F R80 4 r81_4 := by
  exact mulStep 5 F r81_2 r81_2 r81_4 (encodedSized 8 4 89 0x47087244a202090488100924130c8840540a080a0232824044498db8e211330b083) R80 8 2 2 4 (by decide) p81_2 p81_2 (by decide)
theorem p81_5 : PowerClaim 5 F R80 5 R81 := by
  exact mulStep 5 F r81_4 R80 R81 (encodedSized 8 4 89 0x222070a4c28924e35244024dc24429b0d945390b08364a7212e105b49225a713514) R80 8 4 1 5 (by decide) p81_4 u81 (by decide)
theorem frob81 : FrobClaim 5 F 81 R81 :=
  powerStepAt 5 F R80 R81 80 81 (by decide) frob80 p81_5
def R82 : Digits := (encodedSized 8 4 90 0x101242cb8c08042184085200e170110b2e20124434140e05195228d400b90b8d9024)
theorem u82 : PowerClaim 5 F R81 1 R81 := powOneStep 5 _ _
def r82_2 : Digits := (encodedSized 8 4 89 0x26d240220220b8092988894c442291988c64088350b9120926636c005b0e3421680)
theorem p82_2 : PowerClaim 5 F R81 2 r82_2 := by
  exact mulStep 5 F R81 R81 r82_2 (encodedSized 8 4 85 0x42e181000a2626a025b51b28a4c36129126a16626a464b6920cb64121c4d2622) R81 8 1 1 2 (by decide) u82 u82 (by decide)
def r82_4 : Digits := (encodedSized 8 4 88 0x6d06088638112924103098c22438438492c840c49489091030b81b1192cc0d32cb)
theorem p82_4 : PowerClaim 5 F R81 4 r82_4 := by
  exact mulStep 5 F r82_2 r82_2 r82_4 (encodedSized 8 4 87 0x10c12469200c71948260380b21390b6d32c245348b29a8089016522404d1323919) R81 8 2 2 4 (by decide) p82_2 p82_2 (by decide)
theorem p82_5 : PowerClaim 5 F R81 5 R82 := by
  exact mulStep 5 F r82_4 R81 R82 (encodedSized 8 4 85 0x485b71491c41464982328b21a1137098db41a5046482d30106240a071b052118) R81 8 4 1 5 (by decide) p82_4 u82 (by decide)
theorem frob82 : FrobClaim 5 F 82 R82 :=
  powerStepAt 5 F R81 R82 81 82 (by decide) frob81 p82_5
def R83 : Digits := (encodedSized 8 4 90 0x1b61a4e30da6603008a101209348b69891b1186531186a451170c25a112849842322)
theorem u83 : PowerClaim 5 F R82 1 R82 := powOneStep 5 _ _
def r83_2 : Digits := (encodedSized 8 4 89 0x466241921b0922846404229202632e02240e425b4937086532238015134496032c3)
theorem p83_2 : PowerClaim 5 F R82 2 r83_2 := by
  exact mulStep 5 F R82 R82 r83_2 (encodedSized 8 4 89 0x484a04b0d920c6d02c070006120940c2da44c4602c98048092c929c4e430a449704) R82 8 1 1 2 (by decide) u83 u83 (by decide)
def r83_4 : Digits := (encodedSized 8 4 90 0x1449c30385068431450c6db2e12614a051a0d420a5122404c281151a05064a6ca6a0)
theorem p83_4 : PowerClaim 5 F R82 4 r83_4 := by
  exact mulStep 5 F r83_2 r83_2 r83_4 (encodedSized 8 4 87 0x402800584d891144b7044130e04998080d805328c5014244a111c24b5028926c2) R82 8 2 2 4 (by decide) p83_2 p83_2 (by decide)
theorem p83_5 : PowerClaim 5 F R82 5 R83 := by
  exact mulStep 5 F r83_4 R82 R83 (encodedSized 8 4 89 0x44db40a04841c6a210810a4234006010000218c180c6490938a081c20c821909804) R82 8 4 1 5 (by decide) p83_4 u83 (by decide)
theorem frob83 : FrobClaim 5 F 83 R83 :=
  powerStepAt 5 F R82 R83 82 83 (by decide) frob82 p83_5
def R84 : Digits := (encodedSized 8 4 90 0x2401b84a8c385c4644e08a40532537201230d12930e465488c6508ca7108230c891a)
theorem u84 : PowerClaim 5 F R83 1 R83 := powOneStep 5 _ _
def r84_2 : Digits := (encodedSized 8 4 90 0x2464320140185c61110904372068b1188582402244e110089b71b68b52271b122280)
theorem p84_2 : PowerClaim 5 F R83 2 r84_2 := by
  exact mulStep 5 F R83 R83 r84_2 (encodedSized 8 4 89 0x44537096634428cc9048cc52220371a3108195080410d441a4d221b502684288202) R83 8 1 1 2 (by decide) u84 u84 (by decide)
def r84_4 : Digits := (encodedSized 8 4 90 0x232136c921b51261432272350c01312405389005c1187230992da6d1912859044613)
theorem p84_4 : PowerClaim 5 F R83 4 r84_4 := by
  exact mulStep 5 F r84_2 r84_2 r84_4 (encodedSized 8 4 89 0x16442a085a8dc8227080d40c321391a8488e105c11a2805120c888a11c0d26c9801) R83 8 2 2 4 (by decide) p84_2 p84_2 (by decide)
theorem p84_5 : PowerClaim 5 F R83 5 R84 := by
  exact mulStep 5 F r84_4 R83 R84 (encodedSized 8 4 89 0x26c465b71a44300c62149909324c32264a6196a40a45248640a28405014e185890a) R83 8 4 1 5 (by decide) p84_4 u84 (by decide)
theorem frob84 : FrobClaim 5 F 84 R84 :=
  powerStepAt 5 F R83 R84 83 84 (by decide) frob83 p84_5
def R85 : Digits := (encodedSized 8 4 90 0x98dc9038a230a4906480db1030542c82e16a100c41031364c61128325c724483522)
theorem u85 : PowerClaim 5 F R84 1 R84 := powOneStep 5 _ _
def r85_2 : Digits := (encodedSized 8 4 90 0x220146820d38d14530436014404832847248c14636e185a8c29216808432da2d280c)
theorem p85_2 : PowerClaim 5 F R84 2 r85_2 := by
  exact mulStep 5 F R84 R84 r85_2 (encodedSized 8 4 89 0x16a366131a64451361c91222484882460a70269924b4224cb71082200486368c2d8) R84 8 1 1 2 (by decide) u85 u85 (by decide)
def r85_4 : Digits := (encodedSized 8 4 90 0x202db9248e250880a2613039113230830c008b8d382151385211368b11330a26201b)
theorem p85_4 : PowerClaim 5 F R84 4 r85_4 := by
  exact mulStep 5 F r85_2 r85_2 r85_4 (encodedSized 8 4 89 0x151a51a90a12329a0a14824844db8630436c424364908830b2a22d08532921010a4) R84 8 2 2 4 (by decide) p85_2 p85_2 (by decide)
theorem p85_5 : PowerClaim 5 F R84 5 R85 := by
  exact mulStep 5 F r85_4 R84 R85 (encodedSized 8 4 89 0x15234a272240388c6e390940402151030b8c86490a005829240868a8d8509609642) R84 8 4 1 5 (by decide) p85_4 u85 (by decide)
theorem frob85 : FrobClaim 5 F 85 R85 :=
  powerStepAt 5 F R84 R85 84 85 (by decide) frob84 p85_5
def R86 : Digits := (encodedSized 8 4 90 0x1b8c409c0a400241c0d410c8c88e488c4c27244928cb4cc2e108231a60009c3210d1)
theorem u86 : PowerClaim 5 F R85 1 R85 := powOneStep 5 _ _
def r86_2 : Digits := (encodedSized 8 4 90 0x1264b69125b4590c90a006345b6ca29208205210a7200200902c950869891b0c20c3)
theorem p86_2 : PowerClaim 5 F R85 2 r86_2 := by
  exact mulStep 5 F R85 R85 r86_2 (encodedSized 8 4 89 0x160b60b6e20646db1014234104d98db5038124d905b28866165b69432081a9124cb) R85 8 1 1 2 (by decide) u86 u86 (by decide)
def r86_4 : Digits := (encodedSized 8 4 90 0x1c2146810c28c22e304085c1004116c345388b5098442586927044d4112902304252)
theorem p86_4 : PowerClaim 5 F R85 4 r86_4 := by
  exact mulStep 5 F r86_2 r86_2 r86_4 (encodedSized 8 4 89 0x442240249b0d09008d961004009b8e231180062350b25360461025c45864c504241) R85 8 2 2 4 (by decide) p86_2 p86_2 (by decide)
theorem p86_5 : PowerClaim 5 F R85 5 R86 := by
  exact mulStep 5 F r86_4 R85 R86 (encodedSized 8 4 89 0x30494584d32d491192011224c8dc8c85014440e425c65b24050c0e26044e4020124) R85 8 4 1 5 (by decide) p86_4 u86 (by decide)
theorem frob86 : FrobClaim 5 F 86 R86 :=
  powerStepAt 5 F R85 R86 85 86 (by decide) frob85 p86_5
def R87 : Digits := (encodedSized 8 4 90 0x224da9218d42a310144801230009a8cb02446080c86265186285410c3192c1710888)
theorem u87 : PowerClaim 5 F R86 1 R86 := powOneStep 5 _ _
def r87_2 : Digits := (encodedSized 8 4 90 0x2084341240905c8600c96434d410c0d312365440a49c2128d80d42dc8632c34012a2)
theorem p87_2 : PowerClaim 5 F R86 2 r87_2 := by
  exact mulStep 5 F R86 R86 r87_2 (encodedSized 8 4 89 0x44938516a344c28c0616820e408864c04c8243083132a371080a90a314062520052) R86 8 1 1 2 (by decide) u87 u87 (by decide)
def r87_4 : Digits := (encodedSized 8 4 90 0x1a2048dc4a06587246897184cb2630c98c840224488928984c82400c8240dc89c481)
theorem p87_4 : PowerClaim 5 F R86 4 r87_4 := by
  exact mulStep 5 F r87_2 r87_2 r87_4 (encodedSized 8 4 89 0x124229825b1096990c050048989b84a2c90c330272252289b90c2943144816cc8d4) R86 8 2 2 4 (by decide) p87_2 p87_2 (by decide)
theorem p87_5 : PowerClaim 5 F R86 5 R87 := by
  exact mulStep 5 F r87_4 R86 R87 (encodedSized 8 4 89 0x488c20c81c51c9100ca2896ca1038d04e00e10cc71c0132db6644a329172391400b) R86 8 4 1 5 (by decide) p87_4 u87 (by decide)
theorem frob87 : FrobClaim 5 F 87 R87 :=
  powerStepAt 5 F R86 R87 86 87 (by decide) frob86 p87_5
def R88 : Digits := (encodedSized 8 4 88 0x8122224a349911185448941380c02105b3035024dc31400162448a699922490219)
theorem u88 : PowerClaim 5 F R87 1 R87 := powOneStep 5 _ _
def r88_2 : Digits := (encodedSized 8 4 90 0x206c970a8a144365309241c00b6c2692423621262449849692504218612120849283)
theorem p88_2 : PowerClaim 5 F R87 2 r88_2 := by
  exact mulStep 5 F R87 R87 r88_2 (encodedSized 8 4 89 0x140a8498a304a41b81c2c928b4c04a169284004b25b31a6234c48cb6981027130c9) R87 8 1 1 2 (by decide) u88 u88 (by decide)
def r88_4 : Digits := (encodedSized 8 4 90 0x104516848992a192448a61c60851281060b45441865480b4db00a90300c91985b250)
theorem p88_4 : PowerClaim 5 F R87 4 r88_4 := by
  exact mulStep 5 F r88_2 r88_2 r88_4 (encodedSized 8 4 89 0x12da09a08a8a34406582400638015026e311104230a40c6131004219196510a310a) R87 8 2 2 4 (by decide) p88_2 p88_2 (by decide)
theorem p88_5 : PowerClaim 5 F R87 5 R88 := by
  exact mulStep 5 F r88_4 R87 R88 (encodedSized 8 4 89 0x34d284928228121b24a8588800428198422e370221430b06310b30c49a25b0db51a) R87 8 4 1 5 (by decide) p88_4 u88 (by decide)
theorem frob88 : FrobClaim 5 F 88 R88 :=
  powerStepAt 5 F R87 R88 87 88 (by decide) frob87 p88_5
def R89 : Digits := (encodedSized 8 4 89 0x20624c230191370a5096520dc1148516d40592c02c844b80b29c04a2232d40584db)
theorem u89 : PowerClaim 5 F R88 1 R88 := powOneStep 5 _ _
def r89_2 : Digits := (encodedSized 8 4 90 0x2385924c86170b6d368250224a06206069c69a50c81a6c30911008144494534c3508)
theorem p89_2 : PowerClaim 5 F R88 2 r89_2 := by
  exact mulStep 5 F R88 R88 r89_2 (encodedSized 8 4 85 0x12120022cc65408205969905051249c7222db12168006072470831c8842d14db) R88 8 1 1 2 (by decide) u89 u89 (by decide)
def r89_4 : Digits := (encodedSized 8 4 90 0xc49c0032d84e028b0d02219035198e36c12816c805068c45a20109b0e12d06096d0)
theorem p89_4 : PowerClaim 5 F R88 4 r89_4 := by
  exact mulStep 5 F r89_2 r89_2 r89_4 (encodedSized 8 4 89 0x11228102c80d14d40238828c12624da2a18924db2202534085210d32010ca6d26e0) R88 8 2 2 4 (by decide) p89_2 p89_2 (by decide)
theorem p89_5 : PowerClaim 5 F R88 5 R89 := by
  exact mulStep 5 F r89_4 R88 R89 (encodedSized 8 4 87 0x1024e18e14826032231116082504a069b89810a00985202141b4c20e34db841859) R88 8 4 1 5 (by decide) p89_4 u89 (by decide)
theorem frob89 : FrobClaim 5 F 89 R89 :=
  powerStepAt 5 F R88 R89 88 89 (by decide) frob88 p89_5
def R90 : Digits := (Digits.leaf [0, 1])
theorem u90 : PowerClaim 5 F R89 1 R89 := powOneStep 5 _ _
def r90_2 : Digits := (encodedSized 8 4 90 0x988a05b8c96006444130898c27138ca60288465c494080699690299314910304609)
theorem p90_2 : PowerClaim 5 F R89 2 r90_2 := by
  exact mulStep 5 F R89 R89 r90_2 (encodedSized 8 4 87 0x12005860841040b09941b7218dc6a02da8da4e14d28d06e460c0838212996db844) R89 8 1 1 2 (by decide) u90 u90 (by decide)
def r90_4 : Digits := (encodedSized 8 4 90 0x1c6ca05b08a04449368480160381b4846212e46e06233204040646ca0594c34988a4)
theorem p90_4 : PowerClaim 5 F R89 4 r90_4 := by
  exact mulStep 5 F r90_2 r90_2 r90_4 (encodedSized 8 4 89 0x16206840548d04c14006920422a269961a0148e30010933249224e44625230a0281) R89 8 2 2 4 (by decide) p90_2 p90_2 (by decide)
theorem p90_5 : PowerClaim 5 F R89 5 R90 := by
  exact mulStep 5 F r90_4 R89 R90 (encodedSized 8 4 88 0x30b1232c85008c831161b30b2c286251b41400c11a61c51948810180361240a401) R89 8 4 1 5 (by decide) p90_4 u90 (by decide)
theorem frob90 : FrobClaim 5 F 90 R90 :=
  powerStepAt 5 F R89 R90 89 90 (by decide) frob89 p90_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 4 90 0x139230d148c90146348250a68848251846349b11a3002120e105180330c68b220884) (Digits.leaf [2, 0, 0, 0, 2]) (encoded 4 4 0x40000102020001010001004000101224204043010008801) (encoded 4 4 0x26e4820e442881820080c014108080046003098d002208) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 26 0x8000000000000000020) (encodedSized 8 4 90 0x148902d04a440286451a0906036218146987008db84b6532ca9006048526646440d1) (encoded 8 2 0x225045b70b31b6910e2) (encoded 32 4 0x2110843118e749d086b9d07bdf0a4a7184a73a523393df49ca2e9ba1074a73a5296ae676bd314e62f6bdaf6a6ed49d231b4a7294a359ce5285a51acdee9b1aa5a4e741c6408841) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 5 F 3 := by
  refine ⟨coprimeStep 5 3 F R3 (encodedSized 8 4 90 0x2170289b12340a8893238502228e34132a401389964c8e088b2ca282710924102512) (encodedSized 8 4 90 0x2289845320484c5212546e12c82002918100e22d924a09b22331191a4581212d9892) (encoded 8 4 0x16538204088a00cc6c92084cc8da71a9222432a48192528084908d44530c421005c) (encoded 8 5 0x2100101000180000180000000100000000000000002000000000f58800a0000000000000000000000040000000000000011) (encoded 32 5 0xc2320c43210e3414c7284c63ac6601e137cca86384b126294a42630ca100c0729007000a21980618965118040a0a77c4895140d6a5834a8c0221c120d271a0650154c220c231860000000002000000180cc28ca338ca9421025a1106298750d29380c8310a621869394a01842208400) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 5 F 5 := by
  refine ⟨coprimeStep 5 5 F R5 (encodedSized 8 4 88 0x52310a6a131025360b1246580088524a210c8d320b80c6804515214c32138c02e1) (encodedSized 8 4 90 0xc01c49440471300c00c90a61384b6c332030971871c5114c36c92e12cc883400061) (encoded 8 4 0xa04800db85866220b1092e164164a8c31098d30598d26c005085a91024a80b120) (encoded 16 5 0x1000000000000100000000000000000000000000000000000000000000000000000000000007000003000020700060000404000010002010030016072270000241232000040000b5210163003461264630000) (encoded 32 5 0x2011ce6198a01294231c02198830194c108e32c20719908299683b4a4405955acec6044e6a190594e57a4ab0d8eb9a5ac8b9c88a8007a02d02942000e01a8c05a94700c04024a0290400802600cc0018000000520c0000000004a000c02080000000000000000000000008000) frob5 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 5 F 6 := by
  refine ⟨coprimeStep 5 6 F R6 (encodedSized 8 4 88 0x9189203002492002c301010b7027222120a105a65c4a04930a14025018c1118304) (encodedSized 8 4 90 0x226c17121028806825184c94588190646514d868041c61a1196d02d94100c92800cc) (encoded 8 4 0x406006930c40527112211047124cb61a8444505048ca8d00a16d804a251450050) (encoded 32 5 0x18c0018c0008000108000000010020000240848003002014e12100000d0503c650314800c0359de64a0630b04c320e68a5459050a6b2081ad25229c839508208c4380ab029241000918c05480600140010c20010011840000420000400000000000) (encoded 16 5 0x3465569c8847877663023006700510004002213020703550000014020100000012000500080000010000000000000000000000000000000000000000000000300400000000010010040310001104000020001100102111403) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 5 F 9 := by
  refine ⟨coprimeStep 5 9 F R9 (encodedSized 8 4 90 0x951c4910c990c0d30982e30094440603104048984a364b71145b24165b30c4c96a0) (encodedSized 8 4 90 0x209002d845491c3148ca0120cb2e310a84391830124c40965111b4c81129184140e0) (encoded 8 4 0x46918dc64164a6890e469011070b05a12008181a8046622d010c111484719490212) (encoded 16 5 0x320000025201000100000000000000011000000000001000101007700400500600a300200100340400000080400100000000000007124545029036003141060050090070040424000100000200100005001000000001000021) (encoded 16 5 0x14120001001106273485504956a200309703b0551022109031007103501901a000601401900802192810003c023592464a66910000000100000000000205102402602602000044006031015080220220323210120312200) frob9 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 5 F 10 := by
  refine ⟨coprimeStep 5 10 F R10 (encodedSized 8 4 89 0x430a6c83144a042121211c6246ca8c24d16d14212c28d96e220811b2c92c37106d4) (encodedSized 8 4 90 0x196834934200592c280a2640a30828480236946247244620db5008d03136d8640853) (encoded 8 4 0x50192052402385b50271c2646cc81b0634086144d900069c8e441c648293909843) (encoded 16 5 0x1000010010002005525733758a814b09325840746747989066a9877202000802107b3345bd04229346906005000473a8407c03005101003200200000030050001000000100000011012022304745100000001301311000000) (encoded 16 5 0x20111201201010210000000000000002000000200000000010000000000431010040000000040000000020200431000000300405100608100230360230000040001732c3096259600600100010000081311020000000002311) frob10 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 5 F 15 := by
  refine ⟨coprimeStep 5 15 F R15 (encodedSized 8 4 90 0x1c88a9014505040e10d349321880c1242a028350c0e341889c45011c10a4032a0664) (encodedSized 8 4 90 0x2084b0e26d26980ca8924e452089031b30305169481961a0e06d405c30a91910a860) (encoded 8 4 0x26a10e38e30644c311441132464245810a25371269a7210124c171044065c08b602) (encoded 16 5 0x1082020430100000100000502000000000301000000304200000000100300000000000000000000000040000000000000000000003000000000004000000000000000000000000000000000000000000001) (encoded 32 5 0x822080642884208447180600040400040120e41804a0a8e05816a218ca098c0300864884001400380440a10401120889684ad437b48a50d8b2c0ce208c902085a15c088ceb1ada24d08e238073ad84615a3308042110449d232a1032a85059cc51a0a54096530842188201140411040) frob15 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 5 F 18 := by
  refine ⟨coprimeStep 5 18 F R18 (encodedSized 8 4 90 0x224cb6922dc22366364b8a44d31142e068b04945251152048800828b65040c0034a1) (encodedSized 8 4 89 0x42a26586a44985217020542902022d86e34a02120180e42d380b4498da4496db698) (encoded 8 4 0x2e06800c308989a4093140e19029226610812428130845224185208020d164a0ca) (encoded 32 4 0x1000000000000000000000000000000000400080000005000000000000005004022816632523490c72189021d2961ce319c0148c632180758124008a4220a510421010000004108c000000000021) (encoded 32 5 0x6100844298e71a5284b1456254d845cf631f1741ca53d8e5c22963a246c54d791a062cc9254a94b12b48524109a51ad4101806280c421c4048c471946b0a080480a000c000000000000000000000000000000200000000080004000800000000000001006200c000002000c2300400) frob18 (by decide) (by decide)⟩
theorem coprime30 : FrobCoprime 5 F 30 := by
  refine ⟨coprimeStep 5 30 F R30 (encodedSized 8 4 90 0x2290425010984971225a4d90c28c10822c24c11244216928090e089a2d83238a0250) (encodedSized 8 4 90 0x102c48d04d980065c2082503236c088450b41365142464490a6140a02920114e288b) (encoded 8 4 0x34c03220d34cc50c2d27216988d16c160a60a80360101964285269388851c8e2002) (encoded 16 5 0x210000001000005105121410157b6733034727235c4734758a718848050b02060031849034820c95f75130307215d05a9ec2700052808125000100004001020200120420000000000400220324402303233100200000000001) (encoded 16 5 0x10000653403422400000000010000000010000000000000000000000010900040100000000000300000000606000000000000000200050000078033400000001022007008277748267031002000010000000000010010010100) frob30 (by decide) (by decide)⟩
theorem coprime45 : FrobCoprime 5 F 45 := by
  refine ⟨coprimeStep 5 45 F R45 (encodedSized 8 4 90 0xb6d925a6d20a388a41b2486422a10906648da20409c00931a4002902948da451120) (encodedSized 8 4 90 0x1a71c4847132a460961350c51008368c28b49c21004a71c90a88268c6d061b660313) (encoded 8 4 0x384445860369466131c8da91420a04081b4c32536990503146844003218886432da) (encoded 16 5 0x1100000000000000000000000000000300000400100720000000030200000042001038040007000000000000200000044084336004270704828560004000000706432130030210000000100000010000000000000120400001) (encoded 16 5 0x25455424b789536ab7a853395762002404306603400968d674002022501a0036020000145000414a56406804d5400007000000700030000000023705c3150080000006101002349331010614200411521042222000001100) frob45 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 90 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 90 (by decide) (by decide) (by decide) R90 frob90 (by rfl)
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
end Factor213
