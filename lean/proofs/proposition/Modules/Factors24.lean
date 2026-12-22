import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor70
def F : Digits := (encodedSized 4 3 55 0x1000000002002240001002241251)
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
def R4 : Digits := (encodedSized 4 2 29 0x180000000180199)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 3 37 0x10011800020011821a2)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf [1]) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 1 10 0x40046) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 2 32 0x4200000004204564)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 30 0x900000000900910)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (Digits.leaf [1, 1, 1]) R4 6 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (Digits.leaf [0, 2, 2, 2]) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 41 0x100008000100114048900)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 3 35 0x20400000020426a640)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 2 1 9 0x124) R5 6 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 1 12 0x820800) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 50 0x80088000080445085a0000000)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 3 50 0x8000100008048a02118040000)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 2 2 27 0x4020100) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 3 36 0x800020000804000000) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 51 0x24024600024199525464180199)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 53 0x114216102222044a0981612612a)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 3 45 0x10022012100100110040245) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 3 48 0x8a001202685045a8a8040046) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 54 0x999561006994586606a9198a05a)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 53 0x18019980018452a1a8984684921)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 47 0x1502a5555551528580a29a54) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 3 49 0x2a01421924920188096164802) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 3 52 0x5a465a45a26848844545595684)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 3 54 0x412191a902884441a8251108684)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 53 0x14a09894660411645a8a4490255) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 3 53 0x2605040262188900644142455a4) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 53 0x221680055215156562888061492)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 53 0x1408086880491114961a285a2a2)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 3 49 0x1a9566800120a406692422211) R10 7 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 3 50 0x61014aa94694a522254869559) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 54 0xa1024229a1444211a5800940aa2)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 54 0x9268896a0882862894414564228)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 51 0x122406a2a2a956906201941915) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 3 52 0x64685160248904a5980580a555) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 3 54 0x6921a688080424a418915a84918)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 54 0x6a26824904096a101021626664a)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 53 0x195185686989668120522a96246) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 53 0x22028a606446116112084210269) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 53 0x15280614415666618a810156612)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 54 0x6a0629a25681114480801058166)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 3 53 0x1668448986021aa001a82a20919) R13 7 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 3 53 0x169921a0a6a89966661941a2225) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 54 0x545049011155021804440a11489)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 54 0x984610aa4052815991141406569)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 51 0x18aa550906a645561181aa8664) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 52 0x88599a16025a10212620628199) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 54 0x41a120692668859aaa488120696)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 3 54 0x965565681498912841611150880)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 3 53 0x18858525a558950162924521605) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 53 0x21462605008658962819548a819) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 54 0xa1a126a6529221190049502a1a4)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 3 54 0x96869251219444286804aa2144a)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 53 0x1095205149219648804a084598a) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 3 53 0x25552a990a25a22414a0990a419) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 54 0xa556598409a244508290a699981)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 3 53 0x22948048558261989954409aa66)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 53 0x1944844a46aa0a4806842112119) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 52 0x55589899112602160299a4168a) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 53 0x28299996291a480a85aa2491519)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 3 54 0x826042201014652411190904644)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 3 53 0x1a866455a00296a6195405a9029) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 3 53 0x1624005805899519a169190900a) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 3 53 0x245429aa629581150a5a8915591)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 54 0x8a814844440a15a582101498240)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 51 0x19241a1052646046845a104665) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 3 52 0x56225a62011021a15154228602) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 3 54 0x9862a6a29841a6029690910a584)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 54 0xa8981029a259624120568554624)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 51 0x1540a8a520aaaa928418865569) R20 7 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 52 0x41904822562a849949195a84a0) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 54 0x65a284aa8899591199419185659)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 54 0x50026059049695a96a944294aa9)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 53 0x1466525a8512a128a6451064046) R21 7 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 53 0x2092252aa6224514121695040aa) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 54 0xa488115422a012690240aa04144)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 3 54 0x9212a528a9915101026a6869610)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 53 0x14092a54a069605a2815a860455) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 3 53 0x2980a256a564099084595521a98) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 3 54 0x654694286a20220999010222044)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 54 0xa55a506502924850a858128aa65)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 53 0x1a48a4098404848a5a22a18644a) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 53 0x1a0102512110650666685894a90) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 54 0x59244559452294454268589a646)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 53 0x1a119501411255189a045259aa2)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 53 0x1412458160590a4898888658011) R24 7 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 52 0x5508008540862545422a19a565) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 53 0x22804228065669150aaa101a816)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 54 0xa29011505462256629401110485)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 53 0x1a09554a4698208440a88699490) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 53 0x248911491020268652595219808) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 54 0x862860a46588909a10068592592)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 54 0xa62956924205a980956556894a9)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 3 51 0x12994414682151244424112a48) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 3 52 0x501a005054006859a49a62a148) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 3 53 0x266684808a261944a46491a8560)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 54 0x9aa88aa124085200aa06a2868aa)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 53 0x1190546280000825048a00a1406) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 3 53 0x1829286869aa6a99809a9529545) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 3 54 0x91948265145655150852a548a88)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 54 0x52849910480946a686a61201218)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 51 0x14a188298212216182250066a4) R28 7 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 52 0x810a88610a8a6089581614a544) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 54 0x84a8514988912848114a5161629)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 54 0x55825614100149a06112065aa48)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 3 53 0x155926a949088048864949a0954) R29 7 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 3 53 0x206248a4868a88991506162aa06) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 3 53 0x24485986088554a190589a06215)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 54 0xa599446945902651695a9a82a91)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 53 0x110842840291060a14201469194) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 53 0x1549a508029a08501aa48a9a624) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 3 52 0x8459a92650081a266664252a4a)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 54 0x686145084665500829446a40662)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 3 51 0x156a560641621462520266112a) R31 7 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 3 52 0xa042890118294a5580aaaaa890) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 54 0x896a602889a06a469a421165664)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 53 0x1815a89528a008a202069214a01)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 3 49 0x112512a40668159496a450598) R32 7 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 3 50 0x96256255968140a6262282826) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 3 54 0x584460a6a910594988a65a44068)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 3 53 0x19524a259640162969199922a6a)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 53 0x12612140a024845564102a6a855) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 52 0x95588654a94a811a98a069a550) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 3 54 0x82256618889650606461a946082)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 3 54 0x681154282a214501141288691a9)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 3 53 0x1a4891912012a900845aa28aa06) R34 7 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 3 53 0x1021a12a552a095099869921569) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 3 53 0x2a9242944866554150420850854)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 3 54 0x951204a6aa622156592946925a6)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 53 0x108a405842aa46a280a5a4160aa) R35 7 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 3 53 0x1a282629582aa268142065146a5) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 3 54 0x9859022859a9988468260155422)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 3 54 0x90124541401a949814584855510)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 3 51 0x18515104486229914492604a80) R36 7 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 3 52 0x40411115591249aa89556a5601) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 3 53 0x26a64559622aa1246a254820a41)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 3 53 0x15a56619628a215690616816066)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 3 53 0x14622299506445024208026845a) R37 7 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 3 52 0x891aa884400006565151515568) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 3 54 0xa0a184841294191542865180461)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 3 54 0x8120a928981a1611895158aa462)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 3 51 0x1415892a545512aa94511669a2) R38 7 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 3 52 0x64aa2008021416266418141061) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 3 54 0xa55521456150299a5a5988a1a48)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 3 54 0x69a962a4a0a0185a2a9a1068aa0)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 3 53 0x192656a40921498122416504691) R39 7 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 3 53 0x222968550202066002045650924) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 3 54 0x96082510582829295a48549a940)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 3 52 0x829a88894220a0a688a1481950)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 3 53 0x1a8609014a0a4592565a5810480) R40 7 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 3 51 0x1614081454a02a0a6182818140) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 3 54 0xa02869a5a19a50a60190a050095)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 3 54 0x4a9a65095105561980154510442)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 3 53 0x16645654464626456a14954aa61) R41 7 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 3 53 0x26a58a96a48a00a000a9268a68a) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 3 53 0x1a6061984621220291a19980452)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 3 54 0x4500095094001a619a9082151a8)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 3 53 0x190992981846a8a2052540a8601) R42 7 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 3 53 0x2a6aa5500859988a804866124a9) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 3 54 0x6a0958999069884a198684a4498)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 3 54 0x54211a949a2820215a4a05a599a)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 3 51 0x16400050151a9616914aa40896) R43 7 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 3 52 0x4aa0599a288aa25992644a8a29) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 3 52 0x80a4a498680602456068462825)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 3 53 0x264612a885a142aa99a96521548)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 3 53 0x160a61645465229069802458494) R44 7 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 3 52 0xaa95902a129994002a2628a84a) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 3 53 0x2a98466164014551154846aa009)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 3 54 0x662444682689665a1a699498402)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 3 49 0x1029046884a1861a98662a90a) R45 7 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 3 51 0x26648009208144191910a92181) R45 7 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 3 54 0xa659656616151a8210849924824)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 3 54 0x4a44a888a6256a41a66085a5a65)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 3 51 0x18595215a94296a462086892a0) R46 7 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 3 52 0xa1868858a92050621002024299) R46 7 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 3 54 0x4105495565a692a195295268969)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 3 54 0x519946a199aa00524548a452621)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 3 53 0x1a10226656a6402958455a20182) R47 7 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 3 53 0x248111181464a9944a44228221a) R47 7 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 3 54 0x51064a60188804018551a601490)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 3 53 0x2a9a6a125aa1189068a2a05a490)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 3 53 0x1080a849014044a528891664105) R48 7 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 3 52 0xa910516a559881052458459080) R48 7 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 3 50 0x9189a981959064a44488285a0)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 3 53 0x2559022266604866226200256a2)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 3 53 0x19a0065a0806492415126526001) R49 7 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 3 52 0x891165a6aa18151a5a25866980) R49 7 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 3 51 0x2a569094581a16a299a6485120)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 3 52 0xa26aa40a5aa4165aa216168168)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 3 45 0x15542569115555555555554) R50 7 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 3 47 0x1210914441a1195166459050) R50 7 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 3 54 0xaaa515542aaaa95049028980a10)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 3 54 0xaa9568a54a2146a468168148998)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 3 47 0x1802611a2680000000000024) R51 7 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 3 50 0x62521a22982954a086a224560) R51 7 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 3 54 0xaaaa80029569680000aaa015018)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 3 54 0x55556a0a00005aa084014180092)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 3 53 0x18602a856009680000000024911) R52 7 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 3 53 0x2491aa905aa166a856006558494) R52 7 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (Digits.leaf [0, 1])
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 3 54 0x555540016a96900001554228206)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 3 53 0x18618924692a664924861918549) R53 7 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 3 53 0x2492461896159a1861249812a50) R53 7 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 3 54 0x844444444800425555199182a98) (Digits.leaf [2, 0, 2]) (encoded 4 3 0x12100000002000001) (encoded 4 3 0x1111111100000055544644008400) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 3 54 0x405200520859990668468691995) (encoded 4 1 0x1014a) (encoded 4 3 0x4004000000009114541) (encoded 4 3 0x14801440010001950050000000) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 2 28 0x40000000000008) (encodedSized 4 3 54 0x9a85600004a959a5a5456665800) (encoded 4 2 0x26a15800005552) (encoded 8 3 0x4924229904820124908c8d35648ca44925124208924a241) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 3 F 6 := by
  refine ⟨coprimeStep 3 6 F R6 (encodedSized 4 3 41 0x100008000100114048908) (encodedSized 4 3 54 0x602a64a5068116050a0428a1424) (encoded 4 3 0x602a58aa66958a624a82) (encoded 8 4 0x920028900100000000385a5a79249ac4d951a2584c224220a001) (encoded 4 4 0x1405441400000040c09000000000000000000000000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 3 F 9 := by
  refine ⟨coprimeStep 3 9 F R9 (encodedSized 4 3 54 0x999561006994586606a9198a056) (encodedSized 4 3 54 0x4420a81056a584962010480225a) (encoded 4 3 0x2592254582582a0550681aaa240) (encoded 2 1 0x4000) (encoded 16 4 0x10121224444442453555775876978948897aaab97786cb8d7cbbadbcbb88857677657857464764343550202301011201022122221) frob9 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 3 F 18 := by
  refine ⟨coprimeStep 3 18 F R18 (encodedSized 4 3 54 0xa556598409a244508290a699989) (encodedSized 4 3 54 0x881990aa66422a8a984569a226a) (encoded 4 3 0x141156a448a210106092954a4a1) (Digits.leaf []) (encoded 32 4 0x42210443210a4198c83a0e942d275a54d5a9695b58d6adcd5b9ef7c1ef84e93ade759be108c9cf829cd6b58c72daa6a98b5a928329073a0a5298e5310a32046210440) frob18 (by decide) (by decide)⟩
theorem coprime27 : FrobCoprime 3 F 27 := by
  refine ⟨coprimeStep 3 27 F R27 (encodedSized 4 3 54 0x862860a46588909a1006859259a) (encodedSized 4 3 53 0x15a8081926155a1092a4991619a) (encoded 4 3 0xa15589a444468515055aa4a068) (Digits.leaf []) (encoded 32 4 0x884318c6518c84294c7394c949ca9418e93a8ec5a8ea4a58b639cc635cc43dd07b5ed52d0d3a96d49cec620e83a0e6428c6294c4190a4190431088318c2318841) frob27 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 54 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 54 (by decide) (by decide) (by decide) R54 frob54 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 27 at hle
  change d ∣ 54 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he9 : d = 9
  · subst d; exact coprime9
  by_cases he18 : d = 18
  · subst d; exact coprime18
  by_cases he27 : d = 27
  · subst d; exact coprime27
  interval_cases d <;> norm_num at *
end Factor70

namespace Factor71
def F : Digits := (encodedSized 2 2 19 0x70767)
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
def R5 : Digits := (encodedSized 2 2 18 0x2d994)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x6ddc) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 18 0x2a77d)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 17 0x1aaaf) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 18 0x382dd)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 17 0x1adb4) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 18 0x3563e)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 17 0x1c1d9) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 17 0x1dc1c)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 17 0x1dc18) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 17 0x14202)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 15 0x7006) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 18 0x3b104)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 15 0x6b00) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 18 0x24ede)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 17 0x1c002) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 1 9 0x18a)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 17 0x1b1b2) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 17 0x14044)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (Digits.leaf []) 5 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 1 16 0xa677)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 15 0x6b01) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 1 16 0xed60)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 1 13 0x1ac7) 5 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 17 0x1c000)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 1 13 0x1c00) 5 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 1 15 0x7076) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x17e91) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0xf800) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 18 0x27da9) (Digits.leaf [1, 0, 1, 1]) (encoded 2 2 0x18052d) (encoded 2 1 0xc000) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 18 0x370aa) (encoded 2 0 0xa7) (encoded 4 2 0x405501659455) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 18 0x2a77f) (encodedSized 2 2 18 0x25700) (encoded 2 2 0x1f73b) (encoded 4 3 0x55111195554696955) (encoded 2 2 0x8000000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 2 17 0x1dc1e) (encodedSized 2 2 18 0x36691) (encoded 2 1 0xd4e9) (encoded 2 2 0xc1b3e1) (encoded 2 2 0x3e0c0000) frob9 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 18 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 18 (by decide) (by decide) (by decide) R18 frob18 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 9 at hle
  change d ∣ 18 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he9 : d = 9
  · subst d; exact coprime9
  interval_cases d <;> norm_num at *
end Factor71

namespace Factor72
def F : Digits := (encodedSized 2 3 37 0x13000cf3f3)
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
def R6 : Digits := (encodedSized 2 3 35 0x4b329a390)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 29 0x135e2a70) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 36 0xf2089fc5c)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 33 0x1316b5574) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 35 0x4b6481092)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 35 0x5bc03c4de) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 36 0xf2bac8fd4)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 33 0x1316a72b0) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 31 0x7acfc0f2)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 35 0x5bc074d3e) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 35 0x5e5f49aa7)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 25 0x16f5b31) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 33 0x18d6086ec)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 33 0x12312bee7) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 36 0xcf4fdc456)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 29 0x178c50a2) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 34 0x2a8a1822e)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 35 0x5e7d545f6) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 36 0xaa280a8b8)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 31 0x49e688e4) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 31 0x6c74f3fe)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 35 0x49e688e4a) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 32 0xbeb7fe00)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 25 0x17d790c) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 36 0xe1004fb59)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 27 0x48c0787) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 36 0xdf5500510)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 35 0x5af03ccff) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 35 0x4a7242e19)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 35 0x5f48b7847) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 36 0xd6d1a37fa)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 33 0x131793eb9) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 36 0xd72df3ffa)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 35 0x5f04b7a4a) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 35 0x49e7ae4a3)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 35 0x5f05d9dcd) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 36 0xc4ae135e2)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 33 0x13123ddcd) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 36 0xb8dc48165)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 35 0x5e35946ef) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 36 0xfc7e2505a)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 35 0x48d7e61e9) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 36 0xbef6ff898)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 35 0x5b9adbef4) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 36 0xe983984b3)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 35 0x48c06b201) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 36 0x8aa645933)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 35 0x5abd091b2) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 36 0xba863e9a4)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 35 0x4d314f5af) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 34 0x3f4b9c069)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 35 0x48d323b67) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 34 0x322a1facb)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 2 31 0x5b9bfc66) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 36 0xc2b5c5a2b)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 31 0x5e6bb2fa) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 33 0x16c1d9c00)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 35 0x5e221cb33) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 33 0x117011600)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 2 29 0x12235200) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (Digits.leaf [0, 1])
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 2 29 0x134c1f9e) 7 35 36 (by decide) frob35 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 35 0x77ffdd757) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0xcfff30c0c) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 36 0xdc921bd8b) (Digits.leaf [1, 0, 1, 1]) (encoded 2 2 0x2487c9) (encoded 2 2 0x92000000) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 35 0x71528567d) (encoded 2 0 0x79) (encoded 4 3 0x5500000144a556595501) (encoded 2 3 0x428000000) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 35 0x710b3206f) (encoded 2 1 0x79a5) (encoded 8 3 0x2492090400012414d14546926db452248001) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 3 35 0x4b329a392) (encodedSized 2 3 36 0xe2a83eb91) (encoded 2 3 0x3a61591c1) (encoded 2 4 0x2000000820e3870c1) (encoded 8 3 0x20124928804904030804220100a001200008000000000000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 3 36 0xf2bac8fd6) (encodedSized 2 3 34 0x20b8c0e3b) (encoded 2 3 0x1c7188f09) (encoded 2 4 0x18000008000838001) (encoded 4 3 0x1552652106005b41a54014005905410) frob9 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 2 F 12 := by
  refine ⟨coprimeStep 2 12 F R12 (encodedSized 2 3 33 0x18d6086ee) (encodedSized 2 3 36 0xf170dbf4f) (encoded 2 2 0x96e77af9) (encoded 4 3 0x1015425a5a415000001) (encoded 4 4 0x1401464151406554780000000000000050) frob12 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 2 F 18 := by
  refine ⟨coprimeStep 2 18 F R18 (encodedSized 2 3 36 0xe1004fb5b) (encodedSized 2 3 35 0x59156b0e7) (encoded 2 3 0x347c17e60) (encoded 4 3 0x100000061464005445500400000000) (encoded 4 4 0x4000000510100201d40000040144065554) frob18 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 36 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 36 (by decide) (by decide) (by decide) R36 frob36 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 18 at hle
  change d ∣ 36 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he9 : d = 9
  · subst d; exact coprime9
  by_cases he12 : d = 12
  · subst d; exact coprime12
  by_cases he18 : d = 18
  · subst d; exact coprime18
  interval_cases d <;> norm_num at *
end Factor72
