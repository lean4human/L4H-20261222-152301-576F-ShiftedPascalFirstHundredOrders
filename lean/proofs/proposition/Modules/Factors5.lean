import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor13
def F : Digits := (encodedSized 4 2 30 0x5892492494066aa)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 3 F 0 R0 := rootStep 3 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem u1 : PowerClaim 3 F R0 1 R0 := powOneStep 3 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 3 F R0 2 r1_2 := by
  exact mulStep 3 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
theorem p1_3 : PowerClaim 3 F R0 3 R1 := by
  exact mulStep 3 F r1_2 R0 R1 (Digits.leaf []) R0 5 2 1 3 (by decide) p1_2 u1 (by decide)
theorem frob1 : FrobClaim 3 F 1 R1 :=
  powerStepAt 3 F R0 R1 0 1 (by decide) frob0 p1_3
def R2 : Digits := (encodedSized 2 1 10 0x200)
theorem u2 : PowerClaim 3 F R1 1 R1 := powOneStep 3 _ _
def r2_2 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p2_2 : PowerClaim 3 F R1 2 r2_2 := by
  exact mulStep 3 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
theorem p2_3 : PowerClaim 3 F R1 3 R2 := by
  exact mulStep 3 F r2_2 R1 R2 (Digits.leaf []) R1 5 2 1 3 (by decide) p2_2 u2 (by decide)
theorem frob2 : FrobClaim 3 F 2 R2 :=
  powerStepAt 3 F R1 R2 1 2 (by decide) frob1 p2_3
def R3 : Digits := (encodedSized 2 2 28 0x8000000)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf []) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 2 29 0x1289416a196a819)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 2 29 0x26280059221989a)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 2 26 0x6819892011162) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 27 0x2a0942a55544a5) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 2 29 0x152194804a98995)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 28 0x6aa65490640626)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 2 28 0x60a461aa826629) R4 6 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 2 27 0x159618289520a2) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 2 29 0x190652462699508)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 2 29 0x189a1a40a9a0860)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 2 28 0x5015020258119a) R5 6 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 2 28 0x695146995a29a8) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 2 29 0x2a4924455298408)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 2 29 0x1a9628029842456)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 2 28 0x441a15a059966a) R6 6 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 2 28 0x48599509885904) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 2 29 0x240246461482a25)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 2 29 0x1a8886982a00482)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 28 0x51a15440806926) R7 6 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 28 0x98889151a56569) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 2 27 0x28519252400566)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 2 28 0x82a8a19911108a)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 2 28 0x49990a248a1819) R8 6 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 2 27 0x14a296296660a0) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 2 28 0x816424296050a6)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 2 29 0x184162804098aa8)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 2 24 0x55224a09955a) R9 6 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 2 26 0x9a64428805aa6) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 2 29 0x2152659a62a4855)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 2 29 0x126005a40111a92)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 2 26 0x6916564a0a965) R10 6 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 2 27 0x26969946884428) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 2 28 0xa5850a15402498)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 2 29 0x19840141a928481)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 2 28 0x60016846022664) R11 6 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 2 28 0xa0181952054aaa) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 2 29 0x18a998941929a16)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 2 28 0x999145aa46589a)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 2 26 0x5928aa1914a52) R12 6 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 2 26 0x65a416a465516) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 2 29 0x1489589a580548a)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 2 29 0x250919666a14608)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 2 28 0x4a48696285a10a) R13 6 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 2 28 0x8904a40222968a) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 2 29 0x14822451962aa94)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 2 28 0x45204622640116)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 2 28 0x5582a585011955) R14 6 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 2 27 0x12a99882544aaa) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 2 29 0x261915518884a49)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 2 28 0x518108aa851886)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 2 28 0x55aaa1a51a115a) R15 6 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 2 27 0x15155a20916989) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 2 29 0x19442a290a5a590)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 2 27 0x1624a95686a261)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 2 28 0x446008a2160168) R16 6 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 2 26 0x9864181462a1a) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 2 29 0x28666aa2a52212a)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 2 29 0x12422222594a146)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 2 28 0x468aa22451426a) R17 6 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 2 28 0x51598188150252) R17 6 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 2 29 0x20648a61989901a)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 2 29 0x1895150610a0408)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 2 28 0x55488852911046) R18 6 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 2 28 0x996616a94441aa) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 2 29 0x110521952049245)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 2 29 0x264688981654618)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 2 28 0x6962914488a626) R19 6 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 2 28 0x55044150586809) R19 6 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 2 28 0xa6921412210552)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 2 28 0x51616464904848)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 2 28 0x65a59914100926) R20 6 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 2 27 0x12195501a5255a) R20 6 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 2 27 0x21668446012a96)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 2 29 0x18a599aa5460946)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 2 26 0x5a04109892a51) R21 6 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 2 27 0x24198a69112845) R21 6 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 2 29 0x2115584521126a1)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 2 29 0x190612411145252)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 2 24 0x604016194145) R22 6 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 2 26 0xa2a85594a0004) R22 6 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 2 29 0x11a2056660a6405)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 2 29 0x214620562101518)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 2 28 0x6249a444242892) R23 6 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 2 28 0x61154401901005) R23 6 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 2 29 0x22096609a195a69)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 2 29 0x126509a498580a2)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 2 28 0x66a944a8a44141) R24 6 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 2 28 0x68144984461406) R24 6 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 2 28 0x44859629285865)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 2 29 0x241869580992908)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 2 28 0x65a0a64202864a) R25 6 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 2 28 0x56a1a5920498a5) R25 6 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 2 29 0x22542a169a21859)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 2 29 0x182021205a6882a)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 2 26 0x6522a26125809) R26 6 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 2 27 0x159a8aa920651a) R26 6 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 2 28 0x62818166618aa6)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 2 29 0x2225160aa105641)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 2 28 0x66826295996658) R27 6 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 2 28 0x64118a9a4565a5) R27 6 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (Digits.leaf [0, 1])
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 2 27 0x1191622645544a)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 2 26 0x4a6a405516961) R28 6 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 2 25 0x150486a5585aa) R28 6 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 2 29 0x15a12a12a245049) (Digits.leaf [1, 0, 1]) (encoded 2 2 0x1040069) (encoded 2 2 0x16baec00) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 29 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 29 (by decide) (by decide) (by decide) R29 frob29 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 14 at hle
  change d ∣ 29 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor13

namespace Factor14
def F : Digits := (encodedSized 8 2 21 0x101065c4d204169c)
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
def R2 : Digits := (encodedSized 8 2 20 0x69850b8c0692122)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 8 2 18 0x1851169b1044d1)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf [1]) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf [2, 0, 3]) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 2 20 0x25470929c214802)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 2 20 0x2d312030c4cb0e2)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 2 19 0x1128894e16840d3) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 2 20 0x2435080e0418049)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 19 0x4b20849471180a) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 19 0xc03124949240a0) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 2 20 0x8c130a00c72050c)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 2 20 0x2631192c080a242)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 2 19 0x50111218801923) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 2 20 0x32211991a0e28d3)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 2 19 0x544ca412913524) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 2 19 0x403116e406388b) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 2 20 0x220611700659019)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 2 19 0x9c2c8493822919)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 2 19 0x64253702523640) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 2 20 0x68905a0da064809)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 2 17 0x440065b9042c0) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 2 19 0x9031b8d9500062) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 2 20 0x29a12409a48c6d1)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 2 20 0x32105b0e3054209)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 2 19 0x436892e04e1840) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 2 20 0x69489369c4616a4)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 2 19 0x5c4e191048b40b) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 2 19 0xd429471144c312) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 2 20 0x50b10904b8520cc)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 2 20 0x2522a111948b043)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 2 19 0x6091270a4d4052) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 2 19 0xa42444639244e4)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 2 19 0x50249089849520) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 2 18 0x1365401184c4a0) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 2 19 0x630d8858682099)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 2 20 0x52130881991b492)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 2 19 0x1084c430c49c611) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 2 20 0x2db2492c0713480)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 2 19 0x10a64a26001c081) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 2 19 0x8405a214480509) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 2 20 0x25b0212c868b2e2)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 2 20 0x20c0e049b64a008)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 2 17 0x16946c9262454) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 2 20 0x2842a149a4d3060)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 2 19 0x422510d33218a0) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 2 18 0x92da24c66488a) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 2 20 0x2c88e1309812919)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 2 20 0x4a12c48e308c262)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 2 19 0x520485224d2213) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 2 20 0x8c150171090b4d0)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 2 19 0x1184d43124014a1) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 2 19 0x1108d101b2d46d1) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 2 20 0x68124164c65c71b)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 2 19 0xe4204519698443)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 2 19 0x4988229490c0c2) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 2 20 0x4e14e331a441291)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 2 17 0x480130a81b71a) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 2 19 0xa051005b01b4e2) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 2 20 0x29211345b3022db)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 2 20 0x9008a180b4c0708)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 2 19 0x114644019408849) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 2 20 0x809319893618210)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 4 2 19 0x19fc4ca088) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 2 19 0x9b0d34d44c384b) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 2 20 0x8426dc90c4e48d2)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 2 20 0x8c928a86092320b)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 2 19 0x631112a1013444) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 2 20 0x2184e361485b809)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 2 19 0x624912d980a84a) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 2 19 0x5032260a81871c) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 2 20 0x660001720410252)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 2 20 0x4089204a34544c4)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 2 19 0x5988140b8614d0) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 2 20 0x4cb4492d2651222)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 2 19 0x104489104292911) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 2 19 0xe2202864440223) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 2 20 0x6a410b6c47236a0)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 2 19 0x9a0e341a8e1649)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 2 19 0x10811b01c001322) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 2 19 0xda25b86489a091)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 2 17 0x44a261948b900) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 2 18 0x2231868c519813) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 2 20 0x48a6dc9226e031a)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 2 20 0x31b8c0680909453)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 2 19 0x1134dc0d849c90b) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 2 20 0x8c93049248988c4)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 2 19 0x5a6210d0093098) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 2 19 0x9089188901331a) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 2 20 0x81c2d90808c411b)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 2 19 0xe488161a60089a)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 2 19 0x11b80350a9048c3) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 2 20 0x7248c98d0101662)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 2 17 0x481a2520600cb) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 2 19 0x6490a2a28492cc) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 2 20 0x4da6c211129a202)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 2 20 0x72189228331a4d0)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 2 19 0x440900514628d1) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 2 20 0x2c800029c1248e4)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 2 19 0x12000021105a20c) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 2 19 0x1120a38d0002848) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 2 20 0x8122d2493051458)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 2 20 0x6c14548dc011290)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 2 19 0x11171c6214c3501) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 2 20 0x29301b4498e081a)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 2 19 0x11c6988219132a2) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 2 19 0x932c481151b8c1) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (Digits.leaf [0, 1])
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 2 20 0x88849c324650219)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 2 19 0x4189045c29a649) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 2 20 0x61b8c26508e385c)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 4 2 19 0x168bc85357) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 2 19 0x8380b0d8710320) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 2 20 0x6e201b71b6e0463) (Digits.leaf [1, 1, 4, 3, 3]) (encoded 8 2 0x821dd1b00002da41) (encoded 2 2 0x140302) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 20 0x69850b8c069211a) (encodedSized 8 2 20 0x61250a0647104da) (encoded 8 2 0x10841371149a6e2) (encoded 4 1 0x4e801f99) (encoded 8 3 0x4b122a237e4627e1b000014600000) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 5 F 4 := by
  refine ⟨coprimeStep 5 4 F R4 (encodedSized 8 2 20 0x8c130a00c720504) (encodedSized 8 2 20 0x5142c8520642649) (encoded 8 2 0xd06c245b892692) (encoded 4 2 0x800318ed539ba9) (encoded 8 3 0x646e428c06cd60003000010000000) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 5 F 5 := by
  refine ⟨coprimeStep 5 5 F R5 (encodedSized 8 2 20 0x220611700659011) (encodedSized 8 2 20 0x24271c04a6206d0) (encoded 8 2 0x4c92010b4cc0c9) (encoded 16 2 0x20644303050438b5620452232441211) (encoded 4 3 0x14400130001000000) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 5 F 10 := by
  refine ⟨coprimeStep 5 10 F R10 (encodedSized 8 2 20 0x2c88e1309812911) (encodedSized 8 2 20 0x8d450020120049a) (encoded 8 2 0x10008b2d4691484) (encoded 16 2 0x120301104468555522000013) (encoded 16 3 0x33165853841400003000010000000000120000) frob10 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 20 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 20 (by decide) (by decide) (by decide) R20 frob20 (by rfl)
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
end Factor14

namespace Factor15
def F : Digits := (encodedSized 4 1 16 0x522a290a)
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
def R3 : Digits := (encodedSized 4 1 15 0x24a12190)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 4 1 15 0x2848a904)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf [0, 1, 2, 1]) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (encodedSized 4 1 9 0x20050) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 1 15 0x28658589)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 1 14 0x6aa6564)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 1 14 0x4661414) R3 5 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 1 13 0x206aaa5) R3 5 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 1 15 0x29199a48)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 1 14 0x8666619)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 1 14 0x52a8524) R4 5 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 1 13 0x1242a6a) R4 5 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 1 15 0x20990aa9)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 1 15 0x10902554)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 1 14 0x55899a4) R5 5 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 1 14 0x8699665) R5 5 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 1 14 0x99149a5)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 1 14 0x455954a)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 1 14 0x6646111) R6 5 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 1 13 0x25a445a) R6 5 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 1 15 0x26452a82)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 1 15 0x19420904)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 1 12 0x400a12) R7 5 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 1 13 0x2058862) R7 5 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 1 15 0x29aa2a10)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 1 13 0x26946a1)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 1 14 0x400a260) R8 5 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 1 12 0x426199) R8 5 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 1 15 0x2441a915)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 1 15 0x11496514)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 1 14 0x5415804) R9 5 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 1 14 0x8229851) R9 5 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 1 10 0x46694)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 1 15 0x29588625)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 1 14 0x4551948) R10 5 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 1 14 0x6901882) R10 5 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 1 15 0x29104881)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 1 12 0x59158a)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (Digits.leaf [2, 0, 2, 1]) R11 5 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (Digits.leaf [1, 0, 2, 0, 0, 1]) R11 5 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 1 15 0x14102211)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 1 11 0x108911)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 1 14 0x5596450) R12 5 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 1 10 0x86040) R12 5 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 1 15 0x14582a88)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 1 15 0x1609aa29)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 1 14 0x519a198) R13 5 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 1 14 0x5962466) R13 5 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (Digits.leaf [0, 1])
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 1 15 0x14194aa5)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 1 14 0x50a9851) R14 5 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 1 14 0x52a4868) R14 5 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 1 15 0x26026524) (Digits.leaf [1, 2, 2]) (encoded 4 2 0x112b16029) (encoded 2 1 0x8000) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 1 15 0x24a12198) (encodedSized 4 1 15 0x2860825a) (encoded 4 1 0x61a26a5) (encoded 8 2 0x8150a09c2ea240001) (encoded 4 2 0x146000000000000) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 3 F 5 := by
  refine ⟨coprimeStep 3 5 F R5 (encodedSized 4 1 15 0x29199a44) (encodedSized 4 1 15 0x29a28265) (encoded 4 1 0x5654195) (encoded 2 1 0x41f) (encoded 8 2 0x148a45b2a36c0200248000) frob5 (by decide) (by decide)⟩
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
end Factor15
