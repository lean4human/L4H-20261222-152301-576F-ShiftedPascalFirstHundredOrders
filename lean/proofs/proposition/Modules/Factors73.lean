import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor217
def F : Digits := (encodedSized 4 4 92 0x621125a821a821a821a821a821a2128a486a6a4254125a)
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
def R4 : Digits := (encodedSized 2 4 82 0x200000000000000000000)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 7 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (Digits.leaf []) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 4 91 0x1091415885a129255221468598689852006649522a1285)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 4 91 0x1a6422604a22444859091a61aa548969248aa424890aa9)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 4 72 0x5606809250a54025a10046860289a02042a5) R4 8 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 4 81 0x1248089824a242622955a4904580a114904a64091) R4 8 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 4 91 0x289165281290656101a0aaa98999596116626560529828)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 4 90 0x9545a4a96549a559a15994555566a6102641165848400)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 4 90 0x54080899659699089055181664559016a9600a2429a6a) R5 8 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 4 89 0x219252a5091654a02918040986a09026956412a581488) R5 8 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 4 90 0x9190422862184826599aa54568129290a2a1156282055)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 4 90 0x669140054948aa0668a40800a864a15a6488145a4a481)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 4 90 0x45692491122a805190400a56986099591a80901241299) R6 8 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 4 89 0x2a05aa90218a142509a229a54156295526a1419420865) R6 8 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 4 89 0x2a5961a9896211286412985a981849a889510a6104999)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 4 91 0x20488525449a469116aa15226aa6998169582a90852059)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 4 88 0x628291205226846924565a4552140096666096061a90) R7 8 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 4 89 0x109290459956469911a05116181020a25216aa0902658) R7 8 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 4 90 0x9a49a91a65824a222411659456611a8a1894422919620)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 4 91 0x16912600125a999a6952991a119196a55699110a614224)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 4 86 0x415569891158119609264092a1a9a90998962410946) R8 8 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 4 88 0x882688290880a6011424910915521a0906486a102268) R8 8 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 4 91 0x1a6821189252115280a041982aaaaaa269560695014051)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 4 91 0x104554218a9962656a1821492048a8a5866664261a2a19)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 4 88 0x6892a8561426a1554500054a8252085a8a6102648955) R9 8 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 4 89 0x229a058228a5a62a848162520a4a86050a99824689299) R9 8 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 4 91 0x16621960a9a66a6a5659a450492a0a5686025222a92064)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 4 91 0x1a12959a491598411294a5452819118204598696004665)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 4 90 0x648042a4525601aaa26855464a942408404a99a910464) R10 8 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 4 90 0x666884a2594008589914aaa0286aa122a286a9aa19246) R10 8 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 4 91 0x1652462a06458a69462952989454652958209a06a64094)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 4 90 0xa596112006a91a410a60a54924a8006a29a2452212929)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 4 90 0x485a82960562449229981a4816a890a81468105691a15) R11 8 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 4 89 0x21950980504649064aa26496a99a0269a4a4592845a40) R11 8 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 4 91 0x258aa9420a66515529895156998a0a66a80806a9658a61)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 4 91 0x2508225829486824668149a045614616a0902858180660)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 4 90 0x48811528400528aa8a10054426a1425a9886a04284850) R12 8 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 4 90 0xa8646a61428854aaa9686820592a992a24655a0155459) R12 8 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 4 91 0x1a528a9814816119a45919961109029a606469909a6a90)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 4 91 0x20490962808a9a8119201824224416a06419462a01114a)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 4 90 0x645096061482a1406805651810625a686590415892aa5) R13 8 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 4 90 0x486210aa058a194692020008005009664a5a862525051) R13 8 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 4 91 0x110aaa8028295804465110582a2665246254a058696a66)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 4 90 0x6a5a069912102866511456545596460540a11018a0822)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 4 90 0x642085a16a5428548846a49112a44614440218886a906) R14 8 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 4 89 0x1949412a4120629660a25a651492400a028924462854a) R14 8 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 4 91 0x1a20118a5926885046295a9618295a94014a40490a1901)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 4 91 0x26102951a4159684214a1a61054618290199448964a16a)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 4 90 0x51068566691660015945a562aa1219542441941248501) R15 8 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 4 90 0x85529a06560448908589641411485050a6a86468a2620) R15 8 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 4 91 0x181a24a1159a226696811298a62055a265205898a02648)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 4 91 0x140868508916004185685981552621059a5861a4589066)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 4 90 0x659a19a292a9242159a5aa2a5260544a0a266a91a4181) R16 8 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 4 90 0x5a9160225206290410a1a0015550488459a62689486a1) R16 8 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 4 90 0x68556a486492502646a228925a9491a282690a9689418)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 4 91 0x2419422a689844a10819a044940950aa5616199a888948)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 4 90 0x618a5065a59626a486505610aa629025098080a505a08) R17 8 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 4 90 0x92152256526a02112164411692845946200428a129158) R17 8 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 4 91 0x12a964244958a858a44254992962592824055a2896a025)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 4 91 0x205406698128129551a221409a9a528a2a555a94288446)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 4 88 0x6502424424a214105601804902aa41245409455626aa) R18 8 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 4 89 0x21410422298866221946555651026210a559001928089) R18 8 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 4 90 0x54498685685296a99159aa599542252aa220008288524)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 4 91 0x160401651882661a64a48998069a82108292480aa90499)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 4 90 0x5966460224454a2812a266a49846660155110646912a0) R19 8 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 4 90 0x6221286905aa4089a18125a68a488141496a4511a200a) R19 8 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 4 90 0x91a80898814a9488aa86965200a224569010105010052)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 4 90 0x99550591a60a2808a16a4a2502269814412426519895a)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 4 88 0x40142514826998a215920240040085a1469496aa9822) R20 8 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 4 88 0xa5094a282a8158449a60465984000218590a199a209a) R20 8 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 4 90 0x45245291251190449019996806226248211166a162108)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 4 91 0x1026104a809159a5424a1a45611441a1a288a800a0aa65)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 4 88 0x629a656a219150a50564a48260042269121916945944) R21 8 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 4 89 0x200646692a4124a4545954022812a905621089a950289) R21 8 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 4 89 0x26689589a54658486152a068866962494990515681251)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 4 89 0x2819200418a854920999681609581a855240418465221)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 4 88 0x50925a50280680101052848a99a8142151219621a009) R22 8 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 4 87 0x241848149689942aa4226168292425889615498550a1) R22 8 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 4 91 0x26a80808a888525a8855609201618601222129525229a0)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 4 91 0x11408a05816151224a6641525aa12a2240920416149906)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 4 86 0x6a22500820198aa8215602202858546549615290821) R23 8 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 4 88 0x851891004498620865469a5950560485428aa185a445) R23 8 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 4 91 0x2aa25a581421951aa50811106295a55019914150199258)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 4 90 0x8941052865a908010a041a14259815989a22592060080)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 4 90 0x68084092962468822a99626526066a1568a0a628a4080) R24 8 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 4 89 0x1296668406184198895021aa959002960002659884668) R24 8 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 4 90 0x4644aa615698aa60a08055a589606229286a620122204)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 4 91 0x1618812a9859840156691908400a206029152192122522)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 4 90 0x4259922244812a28a60255285654612a4194490296426) R25 8 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 4 90 0x8856626100248599a4806a89260616518016855658590) R25 8 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 4 91 0x209814a426500a2602212155455a415a65960811012a98)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 4 91 0x1a120100918a4254a20695054000545498028252a4262a)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 4 88 0x52005065055691620518010218555242264619088582) R26 8 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 4 89 0x1092291519aa5144a1895169051410288a8025a984260) R26 8 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 4 90 0x804504055222a46925966a0a5692105119285a59454a5)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 4 91 0x2a10008a5a65499015521415096204a16a629a2891a011)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 4 90 0x5522295a2210860164662299a6918991566904a048029) R27 8 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 4 90 0x62026464aaa1aaa0465880525505192064609855a5295) R27 8 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 4 91 0x2a649a5a16250aa8a169491846908a6242a559886a9041)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 4 91 0x269025a61868158a009568068208a58892529018665a44)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 4 88 0x56509484991195a26094655a4560a460462a15040842) R28 8 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 4 89 0x1118645a5611089482a50852926925a229a4500422265) R28 8 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 4 91 0x1161a86121886a8a21a880492594658425516815482029)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 4 91 0x2814a498a182846961a05890006419444606895029a9a4)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 4 90 0x41a45512a9566669269989280466960689500105821aa) R29 8 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 4 90 0x489692518656884181105a081656211188509a6555451) R29 8 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 4 91 0x1a86482222a41446a08121a9491142801441550a244409)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 4 91 0x252150198595204981a806861940924461586145aa69a5)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 4 90 0x50160514968516808699a68891125a19966501216a800) R30 8 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 4 90 0x826861128246550021559298202829a51466840212998) R30 8 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 4 90 0x8aa9259181251a12aa492484aa059a19601015a811965)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 4 91 0x121441855046a424952464689666258169259a8a116890)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 4 90 0x66689a41926105896a9829a0569262a985a58555611a2) R31 8 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 4 90 0x464829128a668056496906269554a2684559280202aa1) R31 8 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 4 91 0x11a4aa6881955a9a8a8599885612a05a64602544aa6021)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 4 91 0x24120a1068a9881804a94664a509188051aa99191625a4)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 4 88 0x505908a5684829610615a994682aa9112828651454a2) R32 8 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 4 89 0x1194a059a69554906400162984590a68850901a269425) R32 8 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 4 91 0x20189094160a5845a8a4492985522202102a14650a98aa)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 4 91 0x1515202a0a899992aa68119410201121164564a45a0a84)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 4 90 0x5295a809920202506186664a98a6aa9190226a484566a) R33 8 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 4 90 0x6652666548119aa5866861a8145a45896a61029a6982a) R33 8 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 4 90 0x824140a652a08288500054248808150912484aa640264)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 4 90 0x5025622618255a814140aa240650589a6242916096a41)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 4 90 0x5646615a86259152291801a69296526665850124184a4) R34 8 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 4 89 0x252aa660684548091aa946816a09219865250855a2485) R34 8 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 4 91 0x15a5846888128922019a41aa518689899111a52026609a)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 4 89 0x244818a50182166250261095162226a04048592042460)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 4 88 0x550562561285859528646666982a4005952980a82290) R35 8 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 4 87 0x10604064242a9825822600621860a064a89051a66482) R35 8 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 4 91 0x208a1418aa5929015449aa9a5662902864945554611150)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 4 91 0x19086400a426212546a5a1968060aa4aa646a4419a11a0)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 4 90 0x415880564416511242561624646549a5a1468a559290a) R36 8 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 4 90 0x5a65159540a422a9a45522a8a246125a22512950a6080) R36 8 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 4 87 0x210842a056899299a1628824a251082269a899142946)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 4 89 0x11a5aaa24a255a826948082a0a0882218a28556514958)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 4 90 0x55952958144121a9506680a5a80946155595402021468) R37 8 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 4 88 0xa42859120482a044288a45a691180a601a690150150a) R37 8 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 4 89 0x251a689a02985964196899561484422159a1604a88148)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 4 91 0x1944211a080555186a41961120192609552a6450416a15)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 4 82 0x58a6022a8449506a6616461a24948aa4519248080) R38 8 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 4 86 0x805a8a4921a518569262a004854a158961819619845) R38 8 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 4 91 0x288540a1a965840940648a62a50901a2846a9821998198)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 4 90 0x64a2858a154455054101085941a256424615540066966)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 4 86 0x65854aa91195968941496546201292a62859221a45a) R39 8 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 4 87 0x248a69669a5651885115628686908a06915112829694) R39 8 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 4 91 0x222468549180116410828a8a99091605511985499a6a96)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 4 90 0x8a94a54a859025511912260090164081a0a166a000819)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 4 90 0x451a5a91aa69a9829210049a5889600a9695a92a48645) R40 8 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 4 89 0x18652161521010042141a402295284918018040505512) R40 8 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 4 91 0x2285a26a46698510552a8aaa6155842216448620622641)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 4 91 0x1924809822446052002654684041446821195690281089)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 4 90 0x51a560a2195262005912a851295949515911124a20984) R41 8 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 4 90 0x85021582116a80188945a805541a106969194aa88100a) R41 8 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 4 91 0x22422845268916254208241618861a662844218489a109)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 4 91 0x14aa0846aa18a1a28969951680a1a8a11014949690a9a0)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 4 90 0x50986a1212aa056212a22118125121115188aa8211206) R42 8 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 4 90 0x91896a404a8086090a680820862012526424511602a95) R42 8 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 4 89 0x2261944a522624419064628498a468446999906140659)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 4 91 0x25a1a041646210686a4a4499240500a08214aaa5454148)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 4 90 0x525a4585a0a0a20a814108419a222901a20424658252a) R43 8 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 4 90 0x4069290a0a88910aa08a5929140186a645255699a5169) R43 8 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 4 91 0x291a94421a859429988061185a8809a424801591081504)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 4 90 0x694181684696286912881600629120565198580182455)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 4 86 0x52094a66118060664169aa066aa9022164284495510) R44 8 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 4 87 0x20149205192a451a998068149666266210980580142a) R44 8 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 4 91 0x15920669a91452661465225486112a44906952a12656a2)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 4 91 0x29842aa81a5a805601a819a6161a984910261a00522145)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 4 90 0x49192940010a04a599954809442020116460880912981) R45 8 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 4 90 0x4a21a9569215609480a222554aa4046199a9004694842) R45 8 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 4 90 0x409a961a4a5865aa92608a502184aaa14a9101aa96421)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 4 91 0x2a5848849066666146099008928925505519a00a80825a)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 4 90 0x4190a1451086881a46a091409095a9869aa8aa96196a5) R46 8 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 4 90 0x822225a0a91549445999a2999412858a984882922a248) R46 8 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 4 91 0x1a102125a4642a5aa50556416582924621899898869410)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 4 91 0x240a1aa29655158489516929966906124a645149494a25)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 4 88 0x564a66652a6626a6428864816a84610561aa1119a944) R47 8 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 4 89 0x2085a2a68a21181294648864164422844682459211a62) R47 8 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 4 89 0x28a124a68a00a25886241069490902002816661100208)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 4 91 0x25181299658956669128a84a218808aa90296a8a441589)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 4 90 0x6516a5a59621155066998a8186015821a8441a1428a45) R48 8 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 4 90 0x9a92160581092424094145640aa259494a86954454108) R48 8 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 4 91 0x105604a14696a9a6064666aa681a66a2206a8504455082)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 4 90 0x90290829965661524a4616a0a289821116219819261a8)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 4 86 0x4595548654a104a66a919201216aa6205446000a0a8) R49 8 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 4 87 0x1489521068550029aa24825a495a86a51854a0158046) R49 8 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 4 90 0x82290080a5a148a11098411a89959250a82016606a25a)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 4 89 0x241640861400802aa088582505160a682642266a462a1)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 4 90 0x5548592aa648a096a22045504a881109a428250482060) R50 8 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 4 88 0x819106892020a098468a86a624a055406a5621641698) R50 8 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 4 91 0x248298691109101a52a4929516250420585a1218961948)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 4 91 0x256a2aa020581921650400956414851189006691a8a442)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 4 88 0x5596112a966a15859426058448a968816616a6102661) R51 8 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 4 89 0x120a06668526a101a15625985925420a5484616850a1a) R51 8 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 4 90 0x99668169024008250989a04006a2066a9800216404960)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 4 91 0x191848a184910aa08815846159188801a061a215a44948)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 4 90 0x602260682a66a1954098142a54296aa254880a9512208) R52 8 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 4 90 0x99845660a2a6a4580642a9148222222966995205a2510) R52 8 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 4 91 0x1a185155812aa802aa662224680a1a5420028a01912462)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 4 90 0xa6521611120626a60268641258842268091621450a142)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 4 88 0x6aa1a08a964191a64a288695a858450182128955a816) R53 8 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 4 88 0x508a05662422a090988101a08a6a6469188180285226) R53 8 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 4 91 0x229552aa6085a4059a0695a8a0a08206818a2458806582)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 4 90 0x5248228056624544a4609a85000185226129a02a05944)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 4 90 0x652412456419aa65a22802948a2604a90a59a225aa51a) R54 8 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 4 89 0x1660098141a6081094a0992a8a405202a41a6a9468a8a) R54 8 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 4 91 0x2211464154991154291a2602542292988299866a842428)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 4 90 0xa440909450808155115a2916a9a950516998548699028)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 4 90 0x5024a5615a864809486505a9185182181222a84450292) R55 8 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 4 89 0x1aa158116201965591a011546aa10a6a1081a0a510a44) R55 8 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (encodedSized 4 4 91 0x2559a2a1a081a1410a988216899a85a96490800905a488)
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 4 91 0x2195a01901245a84a290aa6889450065688a16a0aa2910)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 4 90 0x514814a56242619960299259620824440488496048640) R56 8 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 4 90 0x54551656252609295a1599062a0991596194006668858) R56 8 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
def R58 : Digits := (encodedSized 4 4 89 0x1aa06a104400685529908a8051265a4a9159450246454)
theorem u58 : PowerClaim 3 F R57 1 R57 := powOneStep 3 _ _
def r58_2 : Digits := (encodedSized 4 4 91 0x162415941a9205126111888aa9484a191296245611945a)
theorem p58_2 : PowerClaim 3 F R57 2 r58_2 := by
  exact mulStep 3 F R57 R57 r58_2 (encodedSized 4 4 90 0x66a669488a550022886415404aa0186289a655a426462) R57 8 1 1 2 (by decide) u58 u58 (by decide)
theorem p58_3 : PowerClaim 3 F R57 3 R58 := by
  exact mulStep 3 F r58_2 R57 R58 (encodedSized 4 4 90 0xaa0a10a819925a9001155585650a51519266418422a40) R57 8 2 1 3 (by decide) p58_2 u58 (by decide)
theorem frob58 : FrobClaim 3 F 58 R58 :=
  powerStepAt 3 F R57 R58 57 58 (by decide) frob57 p58_3
def R59 : Digits := (encodedSized 4 4 91 0x2420829002069924654120924509926a9249164446aa5a)
theorem u59 : PowerClaim 3 F R58 1 R58 := powOneStep 3 _ _
def r59_2 : Digits := (encodedSized 4 4 91 0x16a00186aa8815994524a58a10864a2a898a9184089254)
theorem p59_2 : PowerClaim 3 F R58 2 r59_2 := by
  exact mulStep 3 F R58 R58 r59_2 (encodedSized 4 4 86 0x66812aa894804485184a8a98001546615a889102964) R58 8 1 1 2 (by decide) u59 u59 (by decide)
theorem p59_3 : PowerClaim 3 F R58 3 R59 := by
  exact mulStep 3 F r59_2 R58 R59 (encodedSized 4 4 88 0x542665815a806004a5a9242995a64426886626a658a2) R58 8 2 1 3 (by decide) p59_2 u59 (by decide)
theorem frob59 : FrobClaim 3 F 59 R59 :=
  powerStepAt 3 F R58 R59 58 59 (by decide) frob58 p59_3
def R60 : Digits := (encodedSized 4 4 91 0x225995a8a8196450a49696440040888066901a52698926)
theorem u60 : PowerClaim 3 F R59 1 R59 := powOneStep 3 _ _
def r60_2 : Digits := (encodedSized 4 4 91 0x122a914a464554252460600291a090055885a065a26210)
theorem p60_2 : PowerClaim 3 F R59 2 r60_2 := by
  exact mulStep 3 F R59 R59 r60_2 (encodedSized 4 4 90 0x61a5a1a9926a11542448002286589166aa9091601602a) R59 8 1 1 2 (by decide) u60 u60 (by decide)
theorem p60_3 : PowerClaim 3 F R59 3 R60 := by
  exact mulStep 3 F r60_2 R59 R60 (encodedSized 4 4 90 0x86960a941054a698a6a95686a600215409a90aa66a08a) R59 8 2 1 3 (by decide) p60_2 u60 (by decide)
theorem frob60 : FrobClaim 3 F 60 R60 :=
  powerStepAt 3 F R59 R60 59 60 (by decide) frob59 p60_3
def R61 : Digits := (encodedSized 4 4 91 0x266002554a52001904461445a2456546811199a0029909)
theorem u61 : PowerClaim 3 F R60 1 R60 := powOneStep 3 _ _
def r61_2 : Digits := (encodedSized 4 4 89 0x2056895802282299651949a06a6926886129214549569)
theorem p61_2 : PowerClaim 3 F R60 2 r61_2 := by
  exact mulStep 3 F R60 R60 r61_2 (encodedSized 4 4 90 0x52988090096292192926616508a6849090844a4408914) R60 8 1 1 2 (by decide) u61 u61 (by decide)
theorem p61_3 : PowerClaim 3 F R60 3 R61 := by
  exact mulStep 3 F r61_2 R60 R61 (encodedSized 4 4 88 0x5900a80441690a1a858a4a69640092989944405215a6) R60 8 2 1 3 (by decide) p61_2 u61 (by decide)
theorem frob61 : FrobClaim 3 F 61 R61 :=
  powerStepAt 3 F R60 R61 60 61 (by decide) frob60 p61_3
def R62 : Digits := (encodedSized 4 4 90 0x52085216888aa8416a1a608a188090215a81448194196)
theorem u62 : PowerClaim 3 F R61 1 R61 := powOneStep 3 _ _
def r62_2 : Digits := (encodedSized 4 4 91 0x2190916920885699405920405a5a250081986188824664)
theorem p62_2 : PowerClaim 3 F R61 2 r62_2 := by
  exact mulStep 3 F R61 R61 r62_2 (encodedSized 4 4 90 0x6a014949969868855041050900245a05580a4910102a6) R61 8 1 1 2 (by decide) u62 u62 (by decide)
theorem p62_3 : PowerClaim 3 F R61 3 R62 := by
  exact mulStep 3 F r62_2 R61 R62 (encodedSized 4 4 90 0x4224129054240a2a514400a829198504902028a254596) R61 8 2 1 3 (by decide) p62_2 u62 (by decide)
theorem frob62 : FrobClaim 3 F 62 R62 :=
  powerStepAt 3 F R61 R62 61 62 (by decide) frob61 p62_3
def R63 : Digits := (encodedSized 4 4 91 0x258269056421665904840150224501640665092881a4a2)
theorem u63 : PowerClaim 3 F R62 1 R62 := powOneStep 3 _ _
def r63_2 : Digits := (encodedSized 4 4 91 0x169a246028459895994121a414984950208499854a4448)
theorem p63_2 : PowerClaim 3 F R62 2 r63_2 := by
  exact mulStep 3 F R62 R62 r63_2 (encodedSized 4 4 88 0x445028441191614088666949691055951a4491a6491a) R62 8 1 1 2 (by decide) u63 u63 (by decide)
theorem p63_3 : PowerClaim 3 F R62 3 R63 := by
  exact mulStep 3 F r63_2 R62 R63 (encodedSized 4 4 89 0x104262515654a5a25a025424666aa6608988941625862) R62 8 2 1 3 (by decide) p63_2 u63 (by decide)
theorem frob63 : FrobClaim 3 F 63 R63 :=
  powerStepAt 3 F R62 R63 62 63 (by decide) frob62 p63_3
def R64 : Digits := (encodedSized 4 4 90 0x5511066418212801846a09561aa608a14691a01a19940)
theorem u64 : PowerClaim 3 F R63 1 R63 := powOneStep 3 _ _
def r64_2 : Digits := (encodedSized 4 4 91 0x102804488089192468a0a112a8a248955aa44418824a46)
theorem p64_2 : PowerClaim 3 F R63 2 r64_2 := by
  exact mulStep 3 F R63 R63 r64_2 (encodedSized 4 4 90 0x6461041814141486a8609201489a09688692881858561) R63 8 1 1 2 (by decide) u64 u64 (by decide)
theorem p64_3 : PowerClaim 3 F R63 3 R64 := by
  exact mulStep 3 F r64_2 R63 R64 (encodedSized 4 4 90 0x8626a5902216046569a1a828a05941460861099160a6a) R63 8 2 1 3 (by decide) p64_2 u64 (by decide)
theorem frob64 : FrobClaim 3 F 64 R64 :=
  powerStepAt 3 F R63 R64 63 64 (by decide) frob63 p64_3
def R65 : Digits := (encodedSized 4 4 90 0xa069a2014a6616a545842955042962a9698a8649aa140)
theorem u65 : PowerClaim 3 F R64 1 R64 := powOneStep 3 _ _
def r65_2 : Digits := (encodedSized 4 4 91 0x12969186a8199241a95090a8148160012aa11a551a8a10)
theorem p65_2 : PowerClaim 3 F R64 2 r65_2 := by
  exact mulStep 3 F R64 R64 r65_2 (encodedSized 4 4 88 0x42a440969885a9a951989a818298668691519a490590) R64 8 1 1 2 (by decide) u65 u65 (by decide)
theorem p65_3 : PowerClaim 3 F R64 3 R65 := by
  exact mulStep 3 F r65_2 R64 R65 (encodedSized 4 4 89 0x1a8aa8a05a1696512a91414466a81a42924aa46116040) R64 8 2 1 3 (by decide) p65_2 u65 (by decide)
theorem frob65 : FrobClaim 3 F 65 R65 :=
  powerStepAt 3 F R64 R65 64 65 (by decide) frob64 p65_3
def R66 : Digits := (encodedSized 4 4 91 0x215599612605500050a89226245a89884068216188912a)
theorem u66 : PowerClaim 3 F R65 1 R65 := powOneStep 3 _ _
def r66_2 : Digits := (encodedSized 4 4 91 0x14952812889a29650800aa46a90a6a96665a8149545206)
theorem p66_2 : PowerClaim 3 F R65 2 r66_2 := by
  exact mulStep 3 F R65 R65 r66_2 (encodedSized 4 4 88 0x46012501a6421142900a5a4a410595808a850164854a) R65 8 1 1 2 (by decide) u66 u66 (by decide)
theorem p66_3 : PowerClaim 3 F R65 3 R66 := by
  exact mulStep 3 F r66_2 R65 R66 (encodedSized 4 4 89 0x228696040828a156891061a1268a8aa626642886a0592) R65 8 2 1 3 (by decide) p66_2 u66 (by decide)
theorem frob66 : FrobClaim 3 F 66 R66 :=
  powerStepAt 3 F R65 R66 65 66 (by decide) frob65 p66_3
def R67 : Digits := (encodedSized 4 4 91 0x22042a1941258855881162a8554a148594a1a804482684)
theorem u67 : PowerClaim 3 F R66 1 R66 := powOneStep 3 _ _
def r67_2 : Digits := (encodedSized 4 4 91 0x1105a22a4a06aa485a626819429408082a6a60988145a2)
theorem p67_2 : PowerClaim 3 F R66 2 r67_2 := by
  exact mulStep 3 F R66 R66 r67_2 (encodedSized 4 4 90 0x596148a1085812860aa40a60aa98168aaa8814111a441) R66 8 1 1 2 (by decide) u67 u67 (by decide)
theorem p67_3 : PowerClaim 3 F R66 3 R67 := by
  exact mulStep 3 F r67_2 R66 R67 (encodedSized 4 4 90 0xaa18816408240a2a252a9961a12451896668249209a66) R66 8 2 1 3 (by decide) p67_2 u67 (by decide)
theorem frob67 : FrobClaim 3 F 67 R67 :=
  powerStepAt 3 F R66 R67 66 67 (by decide) frob66 p67_3
def R68 : Digits := (encodedSized 4 4 91 0x1401a46280282801101954895591056190115904845954)
theorem u68 : PowerClaim 3 F R67 1 R67 := powOneStep 3 _ _
def r68_2 : Digits := (encodedSized 4 4 91 0x15404a9912aa990869a6645a62652996668502a8100602)
theorem p68_2 : PowerClaim 3 F R67 2 r68_2 := by
  exact mulStep 3 F R67 R67 r68_2 (encodedSized 4 4 90 0x5100059165094488065166186981a4068964126400806) R67 8 1 1 2 (by decide) u68 u68 (by decide)
theorem p68_3 : PowerClaim 3 F R67 3 R68 := by
  exact mulStep 3 F r68_2 R67 R68 (encodedSized 4 4 90 0x9aa659922145a55a968968a492aa00942aa6624489128) R67 8 2 1 3 (by decide) p68_2 u68 (by decide)
theorem frob68 : FrobClaim 3 F 68 R68 :=
  powerStepAt 3 F R67 R68 67 68 (by decide) frob67 p68_3
def R69 : Digits := (encodedSized 4 4 87 0x180a150a96a2684a002011a05155066506a2aa898412)
theorem u69 : PowerClaim 3 F R68 1 R68 := powOneStep 3 _ _
def r69_2 : Digits := (encodedSized 4 4 91 0x1aa14419a6185010184a06828628996164a4526aa94192)
theorem p69_2 : PowerClaim 3 F R68 2 r69_2 := by
  exact mulStep 3 F R68 R68 r69_2 (encodedSized 4 4 90 0x46a0820a26148a51985591a2a8aa58585a99558a12a96) R68 8 1 1 2 (by decide) u69 u69 (by decide)
theorem p69_3 : PowerClaim 3 F R68 3 R69 := by
  exact mulStep 3 F r69_2 R68 R69 (encodedSized 4 4 90 0x590a10429229044450a6010405662969a0a29852281aa) R68 8 2 1 3 (by decide) p69_2 u69 (by decide)
theorem frob69 : FrobClaim 3 F 69 R69 :=
  powerStepAt 3 F R68 R69 68 69 (by decide) frob68 p69_3
def R70 : Digits := (encodedSized 4 4 91 0x1955a12182a25404648911aaa046616118155562a2a966)
theorem u70 : PowerClaim 3 F R69 1 R69 := powOneStep 3 _ _
def r70_2 : Digits := (encodedSized 4 4 90 0x8400465a802a2521511054a6284061489424099545959)
theorem p70_2 : PowerClaim 3 F R69 2 r70_2 := by
  exact mulStep 3 F R69 R69 r70_2 (encodedSized 4 4 82 0x6108a00954401166a2590889686445961406a2598) R69 8 1 1 2 (by decide) u70 u70 (by decide)
theorem p70_3 : PowerClaim 3 F R69 3 R70 := by
  exact mulStep 3 F r70_2 R69 R70 (encodedSized 4 4 85 0x21aa26490699854815aa0526a89841266aa0a655260) R69 8 2 1 3 (by decide) p70_2 u70 (by decide)
theorem frob70 : FrobClaim 3 F 70 R70 :=
  powerStepAt 3 F R69 R70 69 70 (by decide) frob69 p70_3
def R71 : Digits := (encodedSized 4 4 91 0x1561086020485482129055a42921a551a908a24a656192)
theorem u71 : PowerClaim 3 F R70 1 R70 := powOneStep 3 _ _
def r71_2 : Digits := (encodedSized 4 4 91 0x165406a68a6a846aa8462a968a928212a8211a0a464529)
theorem p71_2 : PowerClaim 3 F R70 2 r71_2 := by
  exact mulStep 3 F R70 R70 r71_2 (encodedSized 4 4 90 0x68056868626212580981a0469920286a1a11059840954) R70 8 1 1 2 (by decide) u71 u71 (by decide)
theorem p71_3 : PowerClaim 3 F R70 3 R71 := by
  exact mulStep 3 F r71_2 R70 R71 (encodedSized 4 4 90 0x526904518664a50aa590440149642a459001698a98a54) R70 8 2 1 3 (by decide) p71_2 u71 (by decide)
theorem frob71 : FrobClaim 3 F 71 R71 :=
  powerStepAt 3 F R70 R71 70 71 (by decide) frob70 p71_3
def R72 : Digits := (encodedSized 4 4 89 0x1404840662a0a6164658a8a665614488a64a16aa2a418)
theorem u72 : PowerClaim 3 F R71 1 R71 := powOneStep 3 _ _
def r72_2 : Digits := (encodedSized 4 4 91 0x255a504089a8494884492651911945a890619889186011)
theorem p72_2 : PowerClaim 3 F R71 2 r72_2 := by
  exact mulStep 3 F R71 R71 r72_2 (encodedSized 4 4 90 0x42295809a1a44805a61689a015292222a469954851040) R71 8 1 1 2 (by decide) u72 u72 (by decide)
theorem p72_3 : PowerClaim 3 F R71 3 R72 := by
  exact mulStep 3 F r72_2 R71 R72 (encodedSized 4 4 90 0xa19592a5981a54a685698aa116261589a486096652495) R71 8 2 1 3 (by decide) p72_2 u72 (by decide)
theorem frob72 : FrobClaim 3 F 72 R72 :=
  powerStepAt 3 F R71 R72 71 72 (by decide) frob71 p72_3
def R73 : Digits := (encodedSized 4 4 87 0x1699164506aa0a688a5a166845454880a81628906016)
theorem u73 : PowerClaim 3 F R72 1 R72 := powOneStep 3 _ _
def r73_2 : Digits := (encodedSized 4 4 90 0x540558216a400504192a50a4280688a81069011a4a251)
theorem p73_2 : PowerClaim 3 F R72 2 r73_2 := by
  exact mulStep 3 F R72 R72 r73_2 (encodedSized 4 4 86 0x4698246945a68199a605055a085250a100800180469) R72 8 1 1 2 (by decide) u73 u73 (by decide)
theorem p73_3 : PowerClaim 3 F R72 3 R73 := by
  exact mulStep 3 F r73_2 R72 R73 (encodedSized 4 4 87 0x1250021a6220a402a65a08a416965690111925a88662) R72 8 2 1 3 (by decide) p73_2 u73 (by decide)
theorem frob73 : FrobClaim 3 F 73 R73 :=
  powerStepAt 3 F R72 R73 72 73 (by decide) frob72 p73_3
def R74 : Digits := (encodedSized 4 4 91 0x1a202a9a58a1082a262850685482618560858014950910)
theorem u74 : PowerClaim 3 F R73 1 R73 := powOneStep 3 _ _
def r74_2 : Digits := (encodedSized 4 4 91 0x155a184420800886522058241556a5440125aa52586015)
theorem p74_2 : PowerClaim 3 F R73 2 r74_2 := by
  exact mulStep 3 F R73 R73 r74_2 (encodedSized 4 4 82 0x4a045840544654a9aa959002000a592045a114aa0) R73 8 1 1 2 (by decide) u74 u74 (by decide)
theorem p74_3 : PowerClaim 3 F R73 3 R74 := by
  exact mulStep 3 F r74_2 R73 R74 (encodedSized 4 4 86 0x4611949a84998055520942819a989999a21415461a9) R73 8 2 1 3 (by decide) p74_2 u74 (by decide)
theorem frob74 : FrobClaim 3 F 74 R74 :=
  powerStepAt 3 F R73 R74 73 74 (by decide) frob73 p74_3
def R75 : Digits := (encodedSized 4 4 89 0x259005955965aa265006659501908686488069a228a99)
theorem u75 : PowerClaim 3 F R74 1 R74 := powOneStep 3 _ _
def r75_2 : Digits := (encodedSized 4 4 90 0x62244481854101a22a8a5490a9a980a654101aa446656)
theorem p75_2 : PowerClaim 3 F R74 2 r75_2 := by
  exact mulStep 3 F R74 R74 r75_2 (encodedSized 4 4 90 0x659aa81815a8929415444151188085016681896a8815a) R74 8 1 1 2 (by decide) u75 u75 (by decide)
theorem p75_3 : PowerClaim 3 F R74 3 R75 := by
  exact mulStep 3 F r75_2 R74 R75 (encodedSized 4 4 89 0x1a256062169a20915440081a1621a0951055412898465) R74 8 2 1 3 (by decide) p75_2 u75 (by decide)
theorem frob75 : FrobClaim 3 F 75 R75 :=
  powerStepAt 3 F R74 R75 74 75 (by decide) frob74 p75_3
def R76 : Digits := (encodedSized 4 4 91 0x24a009042a66299498258951464a24a06aa8928011a956)
theorem u76 : PowerClaim 3 F R75 1 R75 := powOneStep 3 _ _
def r76_2 : Digits := (encodedSized 4 4 91 0x19aa99a0569a484894a950569590516aa9a80059154925)
theorem p76_2 : PowerClaim 3 F R75 2 r76_2 := by
  exact mulStep 3 F R75 R75 r76_2 (encodedSized 4 4 86 0x64a1961a65aa22a51526964a54162845592429208a0) R75 8 1 1 2 (by decide) u76 u76 (by decide)
theorem p76_3 : PowerClaim 3 F R75 3 R76 := by
  exact mulStep 3 F r76_2 R75 R76 (encodedSized 4 4 88 0x9210629604a02102aa1a818012664a29a61864415941) R75 8 2 1 3 (by decide) p76_2 u76 (by decide)
theorem frob76 : FrobClaim 3 F 76 R76 :=
  powerStepAt 3 F R75 R76 75 76 (by decide) frob75 p76_3
def R77 : Digits := (encodedSized 4 4 91 0x2228a49204a1004060a986a480466405229089214a0065)
theorem u77 : PowerClaim 3 F R76 1 R76 := powOneStep 3 _ _
def r77_2 : Digits := (encodedSized 4 4 91 0x20040a69481814955646128a6688a924054895a49a8142)
theorem p77_2 : PowerClaim 3 F R76 2 r77_2 := by
  exact mulStep 3 F R76 R76 r77_2 (encodedSized 4 4 90 0x60a5910a20091625a09444286456a0684496618299295) R76 8 1 1 2 (by decide) u77 u77 (by decide)
theorem p77_3 : PowerClaim 3 F R76 3 R77 := by
  exact mulStep 3 F r77_2 R76 R77 (encodedSized 4 4 90 0x42145aa2940240a8a2082a12054a05562162a82290058) R76 8 2 1 3 (by decide) p77_2 u77 (by decide)
theorem frob77 : FrobClaim 3 F 77 R77 :=
  powerStepAt 3 F R76 R77 76 77 (by decide) frob76 p77_3
def R78 : Digits := (encodedSized 4 4 91 0x1a4aa2a11898106625a861a949020414586a2984906505)
theorem u78 : PowerClaim 3 F R77 1 R77 := powOneStep 3 _ _
def r78_2 : Digits := (encodedSized 4 4 91 0x2604a95a42a1aa09965049046a29490614966120904565)
theorem p78_2 : PowerClaim 3 F R77 2 r78_2 := by
  exact mulStep 3 F R77 R77 r78_2 (encodedSized 4 4 90 0x5189a85a4560a2612258264aa1918a546a98849098a98) R77 8 1 1 2 (by decide) u78 u78 (by decide)
theorem p78_3 : PowerClaim 3 F R77 3 R78 := by
  exact mulStep 3 F r78_2 R77 R78 (encodedSized 4 4 90 0x4a501620211218021a4421285a655598944925a200128) R77 8 2 1 3 (by decide) p78_2 u78 (by decide)
theorem frob78 : FrobClaim 3 F 78 R78 :=
  powerStepAt 3 F R77 R78 77 78 (by decide) frob77 p78_3
def R79 : Digits := (encodedSized 4 4 90 0x44554aa651260a04511a4a105265161888a0a11548192)
theorem u79 : PowerClaim 3 F R78 1 R78 := powOneStep 3 _ _
def r79_2 : Digits := (encodedSized 4 4 91 0x15595a5014955a85928a462256012810051a52419a2168)
theorem p79_2 : PowerClaim 3 F R78 2 r79_2 := by
  exact mulStep 3 F R78 R78 r79_2 (encodedSized 4 4 90 0x6448546001892544098511949592908566864a50a15a6) R78 8 1 1 2 (by decide) u79 u79 (by decide)
theorem p79_3 : PowerClaim 3 F R78 3 R79 := by
  exact mulStep 3 F r79_2 R78 R79 (encodedSized 4 4 90 0x519508228a2a06a601a522198008596a869a950292a0a) R78 8 2 1 3 (by decide) p79_2 u79 (by decide)
theorem frob79 : FrobClaim 3 F 79 R79 :=
  powerStepAt 3 F R78 R79 78 79 (by decide) frob78 p79_3
def R80 : Digits := (encodedSized 4 4 91 0x14a99a46869169486a885188698a660111056165224a8a)
theorem u80 : PowerClaim 3 F R79 1 R79 := powOneStep 3 _ _
def r80_2 : Digits := (encodedSized 4 4 91 0x1465812a9a91166419a00622586989062111216a290a64)
theorem p80_2 : PowerClaim 3 F R79 2 r80_2 := by
  exact mulStep 3 F R79 R79 r80_2 (encodedSized 4 4 88 0x51841026452aa980091a00461126560aa9aaa5a9229a) R79 8 1 1 2 (by decide) u80 u80 (by decide)
theorem p80_3 : PowerClaim 3 F R79 3 R80 := by
  exact mulStep 3 F r80_2 R79 R80 (encodedSized 4 4 89 0x182a085606651625662664856a445802609642198a886) R79 8 2 1 3 (by decide) p80_2 u80 (by decide)
theorem frob80 : FrobClaim 3 F 80 R80 :=
  powerStepAt 3 F R79 R80 79 80 (by decide) frob79 p80_3
def R81 : Digits := (encodedSized 4 4 91 0x11266a1169169826a844085429929a64a446842064601a)
theorem u81 : PowerClaim 3 F R80 1 R80 := powOneStep 3 _ _
def r81_2 : Digits := (encodedSized 4 4 89 0x1a514459002a868994559102a4650a6a008110150668a)
theorem p81_2 : PowerClaim 3 F R80 2 r81_2 := by
  exact mulStep 3 F R80 R80 r81_2 (encodedSized 4 4 90 0x4499a4801490a98606009006065208aa4864284aa2199) R80 8 1 1 2 (by decide) u81 u81 (by decide)
theorem p81_3 : PowerClaim 3 F R80 3 R81 := by
  exact mulStep 3 F r81_2 R80 R81 (encodedSized 4 4 88 0x5aa120066186828016698128092681100a9086a590a9) R80 8 2 1 3 (by decide) p81_2 u81 (by decide)
theorem frob81 : FrobClaim 3 F 81 R81 :=
  powerStepAt 3 F R80 R81 80 81 (by decide) frob80 p81_3
def R82 : Digits := (encodedSized 4 4 91 0x10a462a119246450224811a10a1988108050a869882a4a)
theorem u82 : PowerClaim 3 F R81 1 R81 := powOneStep 3 _ _
def r82_2 : Digits := (encodedSized 4 4 87 0x21812485066519959066a46698552a21056421a42660)
theorem p82_2 : PowerClaim 3 F R81 2 r82_2 := by
  exact mulStep 3 F R81 R81 r82_2 (encodedSized 4 4 90 0x51669829a986858548a109a9a144a148556949028404a) R81 8 1 1 2 (by decide) u82 u82 (by decide)
theorem p82_3 : PowerClaim 3 F R81 3 R82 := by
  exact mulStep 3 F r82_2 R81 R82 (encodedSized 4 4 86 0xa866685040990024a04949200912295a042a2486492) R81 8 2 1 3 (by decide) p82_2 u82 (by decide)
theorem frob82 : FrobClaim 3 F 82 R82 :=
  powerStepAt 3 F R81 R82 81 82 (by decide) frob81 p82_3
def R83 : Digits := (encodedSized 4 4 90 0xa01aa0922a950a8514682a4008a096aaa0a1028611448)
theorem u83 : PowerClaim 3 F R82 1 R82 := powOneStep 3 _ _
def r83_2 : Digits := (encodedSized 4 4 91 0x298a590854595a4814242921155645995000492201482a)
theorem p83_2 : PowerClaim 3 F R82 2 r83_2 := by
  exact mulStep 3 F R82 R82 r83_2 (encodedSized 4 4 90 0x5496a2a049a141662621569a49401212250a2504a5a89) R82 8 1 1 2 (by decide) u83 u83 (by decide)
theorem p83_3 : PowerClaim 3 F R82 3 R83 := by
  exact mulStep 3 F r83_2 R82 R83 (encodedSized 4 4 90 0x99622881889814049a115464114a695a204a6204692a6) R82 8 2 1 3 (by decide) p83_2 u83 (by decide)
theorem frob83 : FrobClaim 3 F 83 R83 :=
  powerStepAt 3 F R82 R83 82 83 (by decide) frob82 p83_3
def R84 : Digits := (encodedSized 4 4 90 0x96121189a1561a92292221aa944891089188480954412)
theorem u84 : PowerClaim 3 F R83 1 R83 := powOneStep 3 _ _
def r84_2 : Digits := (encodedSized 4 4 90 0x5a64299026586514592505566aa0405665a6a58121661)
theorem p84_2 : PowerClaim 3 F R83 2 r84_2 := by
  exact mulStep 3 F R83 R83 r84_2 (encodedSized 4 4 88 0x468882904a1a1541a559a05558669455202692890949) R83 8 1 1 2 (by decide) u84 u84 (by decide)
theorem p84_3 : PowerClaim 3 F R83 3 R84 := by
  exact mulStep 3 F r84_2 R83 R84 (encodedSized 4 4 88 0x81468166024a628066a096609894958115580942895a) R83 8 2 1 3 (by decide) p84_2 u84 (by decide)
theorem frob84 : FrobClaim 3 F 84 R84 :=
  powerStepAt 3 F R83 R84 83 84 (by decide) frob83 p84_3
def R85 : Digits := (encodedSized 4 4 90 0x4462685aaa5461a85056561969529428a128aa65a6290)
theorem u85 : PowerClaim 3 F R84 1 R84 := powOneStep 3 _ _
def r85_2 : Digits := (encodedSized 4 4 91 0x11a554604616055940229a2220a824026195981409a696)
theorem p85_2 : PowerClaim 3 F R84 2 r85_2 := by
  exact mulStep 3 F R84 R84 r85_2 (encodedSized 4 4 88 0x6445454544555118824a4648206185906a2a49216691) R84 8 1 1 2 (by decide) u85 u85 (by decide)
theorem p85_3 : PowerClaim 3 F R84 3 R85 := by
  exact mulStep 3 F r85_2 R84 R85 (encodedSized 4 4 89 0x201a124aa55024a4429225252a511190061515021824a) R84 8 2 1 3 (by decide) p85_2 u85 (by decide)
theorem frob85 : FrobClaim 3 F 85 R85 :=
  powerStepAt 3 F R84 R85 84 85 (by decide) frob84 p85_3
def R86 : Digits := (encodedSized 4 4 90 0x5652a6180694088960658626a500a2465600459814261)
theorem u86 : PowerClaim 3 F R85 1 R85 := powOneStep 3 _ _
def r86_2 : Digits := (encodedSized 4 4 91 0x28964926882044029a4a111225a1691824024001a14689)
theorem p86_2 : PowerClaim 3 F R85 2 r86_2 := by
  exact mulStep 3 F R85 R85 r86_2 (encodedSized 4 4 88 0x51a55144181059402290a24046625a28845289a08045) R85 8 1 1 2 (by decide) u86 u86 (by decide)
theorem p86_3 : PowerClaim 3 F R85 3 R86 := by
  exact mulStep 3 F r86_2 R85 R86 (encodedSized 4 4 89 0x241a290608681656a0266a592952669652a2561615409) R85 8 2 1 3 (by decide) p86_2 u86 (by decide)
theorem frob86 : FrobClaim 3 F 86 R86 :=
  powerStepAt 3 F R85 R86 85 86 (by decide) frob85 p86_3
def R87 : Digits := (encodedSized 4 4 91 0x1645a80265846924a49240456985969a86849218846052)
theorem u87 : PowerClaim 3 F R86 1 R86 := powOneStep 3 _ _
def r87_2 : Digits := (encodedSized 4 4 91 0x18a18a6801009596a1695954a694802698680852816549)
theorem p87_2 : PowerClaim 3 F R86 2 r87_2 := by
  exact mulStep 3 F R86 R86 r87_2 (encodedSized 4 4 88 0x4182858040a156251a899490a411a0a2548925151848) R86 8 1 1 2 (by decide) u87 u87 (by decide)
theorem p87_3 : PowerClaim 3 F R86 3 R87 := by
  exact mulStep 3 F r87_2 R86 R87 (encodedSized 4 4 89 0x158699488546529898a2569641494a6929959a6645181) R86 8 2 1 3 (by decide) p87_2 u87 (by decide)
theorem frob87 : FrobClaim 3 F 87 R87 :=
  powerStepAt 3 F R86 R87 86 87 (by decide) frob86 p87_3
def R88 : Digits := (encodedSized 4 4 90 0x58044405a1a225a4051421961880494a5641a80288186)
theorem u88 : PowerClaim 3 F R87 1 R87 := powOneStep 3 _ _
def r88_2 : Digits := (encodedSized 4 4 90 0x52812a6a9986410544a6496660164a86a6512a8406605)
theorem p88_2 : PowerClaim 3 F R87 2 r88_2 := by
  exact mulStep 3 F R87 R87 r88_2 (encodedSized 4 4 90 0x48114681060289186841a991a85064588a91481a19194) R87 8 1 1 2 (by decide) u88 u88 (by decide)
theorem p88_3 : PowerClaim 3 F R87 3 R88 := by
  exact mulStep 3 F r88_2 R87 R88 (encodedSized 4 4 89 0x1029aa4515081aa11596414202680a50840659a954a88) R87 8 2 1 3 (by decide) p88_2 u88 (by decide)
theorem frob88 : FrobClaim 3 F 88 R88 :=
  powerStepAt 3 F R87 R88 87 88 (by decide) frob87 p88_3
def R89 : Digits := (encodedSized 4 4 91 0x14a588a1496298108440491420aa05128881582429a118)
theorem u89 : PowerClaim 3 F R88 1 R88 := powOneStep 3 _ _
def r89_2 : Digits := (encodedSized 4 4 90 0x569229a48a58595689619068a86646681585a68619424)
theorem p89_2 : PowerClaim 3 F R88 2 r89_2 := by
  exact mulStep 3 F R88 R88 r89_2 (encodedSized 4 4 88 0x49812680009a1046084580594919aa5a5a52650008a6) R88 8 1 1 2 (by decide) u89 u89 (by decide)
theorem p89_3 : PowerClaim 3 F R88 3 R89 := by
  exact mulStep 3 F r89_2 R88 R89 (encodedSized 4 4 88 0x456126088a506a5842298685655616599884a29516a0) R88 8 2 1 3 (by decide) p89_2 u89 (by decide)
theorem frob89 : FrobClaim 3 F 89 R89 :=
  powerStepAt 3 F R88 R89 88 89 (by decide) frob88 p89_3
def R90 : Digits := (encodedSized 4 4 91 0x165a682a61822104901251a55161841281266099042484)
theorem u90 : PowerClaim 3 F R89 1 R89 := powOneStep 3 _ _
def r90_2 : Digits := (encodedSized 4 4 91 0x1846665962660192068229a4a642298442504601458a92)
theorem p90_2 : PowerClaim 3 F R89 2 r90_2 := by
  exact mulStep 3 F R89 R89 r90_2 (encodedSized 4 4 90 0x44a49109065a268a00a04480490455610a49686898116) R89 8 1 1 2 (by decide) u90 u90 (by decide)
theorem p90_3 : PowerClaim 3 F R89 3 R90 := by
  exact mulStep 3 F r90_2 R89 R90 (encodedSized 4 4 90 0x51244525881549099264222046229040801a428886190) R89 8 2 1 3 (by decide) p90_2 u90 (by decide)
theorem frob90 : FrobClaim 3 F 90 R90 :=
  powerStepAt 3 F R89 R90 89 90 (by decide) frob89 p90_3
def R91 : Digits := (Digits.leaf [0, 1])
theorem u91 : PowerClaim 3 F R90 1 R90 := powOneStep 3 _ _
def r91_2 : Digits := (encodedSized 4 4 91 0x115951246498418960a0885184654624265049484a8010)
theorem p91_2 : PowerClaim 3 F R90 2 r91_2 := by
  exact mulStep 3 F R90 R90 r91_2 (encodedSized 4 4 90 0x489a62826142a6851954460a96820662466426a491600) R90 8 1 1 2 (by decide) u91 u91 (by decide)
theorem p91_3 : PowerClaim 3 F R90 3 R91 := by
  exact mulStep 3 F r91_2 R90 R91 (encodedSized 4 4 90 0x685a851064051094956612a9054992991606094998664) R90 8 2 1 3 (by decide) p91_2 u91 (by decide)
theorem frob91 : FrobClaim 3 F 91 R91 :=
  powerStepAt 3 F R90 R91 90 91 (by decide) frob90 p91_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 4 91 0x2125401216a8a045491216a8a0445866149908248a8620) (Digits.leaf [1, 2, 2]) (encoded 4 4 0x22101aba101801ad047a101801a94092544aae908401279) (encoded 2 4 0x8020000020000000008700) frob1 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 3 F 7 := by
  refine ⟨coprimeStep 3 7 F R7 (encodedSized 4 4 90 0x9190422862184826599aa54568129290a2a1156282051) (encodedSized 4 4 91 0x25656a8885285888880816a4505455a4199599a50a2981) (encoded 4 4 0x1aa1a08991618a01552116a589800a90006a06a85a860) (encoded 16 5 0x110001000010214010300302023110230240010002040010006320201021130020002530000314002101044202045b600100541610002315010023021000010420310000430000020254000002441220110231211232111100) (encoded 8 5 0x2000002000000010000000000100082b0618081000082000181240108200080800018400058b40004e80000c00400d10000002000450208001288000000000000000000) frob7 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 3 F 13 := by
  refine ⟨coprimeStep 3 13 F R13 (encodedSized 4 4 91 0x258aa9420a66515529895156998a0a66a80806a9658a69) (encodedSized 4 4 90 0x6002a66a2a2859640a94956829894050622280a285091) (encoded 4 4 0x254599528a15a2820086444105980aa982a9819445924) (encoded 8 5 0x10400002000000000000000000000000000000000000000000000000018400000080008000000000008000006000004006000630a2093b20000450000000000088040) (encoded 16 5 0x11101012333432231232123124434210137462674676434b57c861942574355208455264000465764170837830468a5673026185200653183000436300520013100001000000000001011000121232322230010010000) frob13 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 91 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 91 (by decide) (by decide) (by decide) R91 frob91 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 45 at hle
  change d ∣ 91 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he7 : d = 7
  · subst d; exact coprime7
  by_cases he13 : d = 13
  · subst d; exact coprime13
  interval_cases d <;> norm_num at *
end Factor217

namespace Factor218
def F : Digits := (encodedSized 8 1 16 0x31c90b8d44a1)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 4 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 4 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 8 1 15 0x8088264008c)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 4 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 8 1 15 0xc96992e3654)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf [1, 4, 1, 3, 1, 1]) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf [1, 0, 1, 4, 3]) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 1 15 0xd9248319723)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 4 1 15 0x1f52179c)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 1 14 0x24400203609) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 1 15 0x6189391c622)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 1 14 0xa9146112a3) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 1 14 0x102084e14e0) R2 5 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 1 15 0x10c11c6ca8a3)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 1 15 0xc46816884c0)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 1 14 0x220248a129c) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 1 14 0x207134cb698)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 1 14 0x242640d0610) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 1 13 0x284c802312) R3 5 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 1 15 0x10b50a2586c1)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 1 15 0xe009c85c242)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 1 14 0xc8504db50a) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 1 12 0x6a32d9724)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 1 14 0x23482692048) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 1 11 0x9a8c1221) R4 5 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 1 15 0xca2cc6d129a)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 1 14 0x242e388491a)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 1 14 0xc2a241440c) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 1 15 0xa42c38e4000)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 1 12 0x2e34e16cc) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 1 14 0x19699422083) R5 5 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 1 15 0xc306460024a)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 1 15 0xa40a44a42a1)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 1 14 0x2020151b40b) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 1 15 0x8885a89c103)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 1 14 0x2006221924b) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 1 14 0x96a16e4894) R6 5 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 1 15 0xd8918501289)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 1 14 0x14883011922)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 1 14 0x240816e0712) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 1 15 0x11a09c0cb4e1)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 1 12 0x80401c6c3) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 1 14 0x1164a0da461) R7 5 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 1 15 0xe3504613844)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 1 15 0x1206034a469b)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 1 14 0x2285a09a513) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 1 15 0x51508003899)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 1 14 0xb29171b05b) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 4 1 14 0xea6c276) R8 5 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 1 15 0x4c80c20068b)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 4 1 14 0x8122637)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 1 14 0x23050223653) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 1 14 0xc25b4e40e1)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 1 12 0x913100003) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 1 13 0x38a3493209) R9 5 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 1 15 0x100018603700)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 1 15 0xa470405101c)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 1 14 0xb89c8c3458) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 1 15 0x8c44b4e4620)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 1 14 0x200dc3132c9) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 1 14 0x1048a2a3490) R10 5 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 1 15 0x984248816d2)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 1 15 0x8b8d84cb313)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 1 14 0x9660423482) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 1 15 0x938d3440889)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 1 14 0x2384091b723) R11 5 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 1 14 0x1982189c44b) R11 5 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 1 15 0xe200c8db811)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 1 15 0x41061259452)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 1 14 0x2168388b31a) R12 5 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 1 14 0xa104913260)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 1 14 0x90dc4a389c) R12 5 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 1 13 0x29248a1284) R12 5 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 1 14 0x2309b900100)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 1 15 0x122304000412)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 1 14 0x2382192368c) R13 5 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 1 15 0x884a34e2684)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 1 14 0xb4c3904818) R13 5 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 1 14 0xa40a00c694) R13 5 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (Digits.leaf [0, 1])
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 1 15 0xd91144db719)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 1 12 0x20b49b30c) R14 5 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 1 15 0x43310411254)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 1 14 0x221002642ca) R14 5 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 1 13 0x4482921020) R14 5 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 1 14 0x80e2602461) (Digits.leaf [4, 3, 1, 1]) (encoded 8 2 0xa976893d1c659) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 5 F 3 := by
  refine ⟨coprimeStep 5 3 F R3 (encodedSized 8 1 15 0xd924831971b) (encodedSized 8 1 14 0x244a02d44a3) (encoded 8 1 0x22894492e3) (encoded 4 2 0x1e0005420000) (encoded 8 2 0x4d02002c8640048752449) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 5 F 5 := by
  refine ⟨coprimeStep 5 5 F R5 (encodedSized 8 1 15 0x10b50a2586e1) (encodedSized 8 1 15 0x64858880003) (encoded 8 1 0x2149c40a322) (encoded 16 2 0x103154558b797958657664300) (encoded 2 2 0x6000000) frob5 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 15 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 15 (by decide) (by decide) (by decide) R15 frob15 (by rfl)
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
end Factor218

namespace Factor219
def F : Digits := (encodedSized 8 3 33 0x18d891422109204b85210208a)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 6 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 6 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 2 2 26 0x2000000)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf []) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 2 32 0x4808a00c981224089b31929c)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 2 32 0x2430112a226031c062114689)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 2 19 0x4b40a25950b70a) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 2 32 0x5008ca11b32001121c05a4cc)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 31 0x5911240101b0d931a120801) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x220a90225369a094013) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 2 32 0x42451c2646c165849871a85a)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 2 32 0x8d13000d188c7092d2264103)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 2 31 0x1143126836830080c3710704) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 2 32 0x69a6930482448a460101a894)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 2 31 0x428496d96630da4c4244520) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 2 31 0x4b4930c04024c03026e1042) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 2 32 0x28928b7208230a2721058643)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 2 32 0x30b91924428428901229128b)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 2 31 0x1230cc0e268a00b2db1080e3) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 2 31 0x8028a4c00420e225132021c)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 2 31 0x6469b41109c7196010134a0) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 2 30 0x240526dc1032980910d1720) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 2 32 0x8946632616208dc2d22e2318)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 2 32 0x49a2246009232d408c8c42cc)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 2 31 0x4331a6d86d864b52008b0d0) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 2 32 0x68a4129048c944a62125120b)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 2 31 0x1116196d24628d0503294724) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 2 31 0xc845a6d005a40b0126036e2) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 2 31 0xc48c98d15119047102542dc)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 2 32 0x49a8997204808a2898013852)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 2 31 0x540482842008ca11c259314) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 2 30 0x1a84c2416c00208424d3653)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 2 31 0x11168449272300b859422863) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 2 29 0x22408640199230da4c3023) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 2 32 0x9122d95086590cb32180a843)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 2 32 0x51080c6d230140182420128a)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 2 29 0x484829485330c05420929a) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 2 32 0x7030032138cb4612c19080ca)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 2 31 0x10221305308c4d029a912309) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 2 30 0x212d111c0c969c11a2db000) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 2 32 0x8a182388041c45366065c8d1)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 2 32 0x8a04636e16446da51184185c)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 2 31 0x5a4235226008d861a658688) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 2 31 0x11211c4946a22104cc4e34db)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 2 31 0x504e42da41c09970921040c) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 2 30 0x82db493004091721101864) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 2 32 0x2544047031114dc40362410b)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 2 32 0x26380168c06360391c08a441)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 2 31 0x500496414402632d08e0850) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 2 32 0x9082022020d3102322720204)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 2 31 0x5c2184a008a30b21c060111) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 2 31 0x408823130199192c96da813) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 2 32 0x6c95238432e46a4211488804)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 2 32 0x60141169c6a164a8a3122042)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 2 31 0x5809811820171b6e48cc241) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 2 32 0x8238610d82588d990c811091)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 2 31 0x1228e42446132c88cc2dc054) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 2 31 0x11b0128486c44cb263641302) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 2 32 0x64a62111324a6d986165910c)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 2 32 0x84089988a7112d40508c1304)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 2 31 0x11089381a81a020910609651) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 2 30 0x1a0e00d420090b423452312)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 2 31 0x624632928e20909226e48da) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 2 29 0x48488537184e38902a2902) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 2 32 0x2a029461112140c65828910b)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 2 32 0x6900a38ca899802720883050)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 2 31 0x10041881b84a2a469445b463) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 2 32 0x2200c12912c02c0004041282)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 2 31 0x10870a41b0541031010824dc) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 2 31 0xe370981106305c8d92e3898) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 2 32 0x2210a324a0242612828236d8)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 2 32 0x8e45142621098cc1104cb6e3)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 2 31 0x444e06902524c988b061493) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 2 32 0x81940c0148120640d28130e1)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 2 31 0x432dc89c4542991002e161c) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 2 31 0x11462129a8084e42db22071c) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 2 32 0x6240c99142dc51b31b920809)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 2 31 0x10231a29425365109448b08a)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 2 31 0x494886120a031829208a684) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 2 32 0x6d11088cb50349b6a4804683)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 2 29 0x130a2a010b10c09932071b) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 2 31 0xc900888872242125b6cb45a) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 2 31 0xe1458022402512204090414)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 2 31 0x602c34994e421b08811a6ca)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 2 31 0x1212814c38200d2859218052) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 2 32 0x4508424825006186844da123)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 2 29 0x18a04a06500022e190404b) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 2 31 0x6050c28b8920821008d3622) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 2 32 0x3204212e222229a2918ca061)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 2 32 0x61169b6c26648a46816914d2)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 2 29 0x46d22408482509081204ca) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 2 32 0x25909c21160a6e12a35000e4)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 2 31 0x1243233130a410a30c1138d0) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 2 30 0x181222c34a449b8d8623280) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 2 32 0x88009331184888a4c10a46cc)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 2 30 0x12909484290101910302044)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 2 31 0x6040c4d17040e0880808489) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 2 32 0x4494d170b81a88c0da0094e3)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 2 27 0x11090c0898a44818c48cc) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 2 31 0x8b60a64451050c4db3194e2) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 2 31 0xd992121a50245449460b912)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 2 30 0x148e12824e36896a109191b)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 2 31 0x5390325889851980811c01c) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 2 32 0x8a31003106e421b9081242d3)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 2 27 0x1004cb25a2dc42484a423) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 2 31 0x540c82a44e400a2d3450850) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 2 32 0x2d011a04412265384b88b404)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 2 32 0x91a31c69908c2e124070b31b)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 2 29 0x44108d484a6e464822028b) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 2 32 0x9113244d024391a3196da00a)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 2 31 0x5868941111c49270c214119) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 2 30 0x1149c90a72465a80b840858) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 2 32 0x70268890430a29444c61b490)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 2 32 0x85b44911a61885a91c0506c9)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 2 31 0x520822d80434a145a2c9410) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 2 30 0x1c8c045185c8198e1681520)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 2 31 0x612946e344222011205a443) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 2 29 0x3302252912219719442650) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 2 32 0x4214a11206a46db0a38e4853)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 2 32 0x25321960c24040b00c848459)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 2 31 0x11a6900c06490c02d14d1482) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 2 32 0x2c20844040d18e45046ca883)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 2 31 0x586538c810205848829b40c) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 2 31 0xcc0823236508c35224646a1) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 2 32 0x6542136514cc45c45028900c)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 2 32 0x46428a61a6a270884c460203)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 2 31 0x12365a61c899501463209253) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 2 32 0x31828461984422140328b45b)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 2 31 0x11b2434439214186243022d3) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 2 31 0x840c02d280941c4a1440410) R22 6 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 2 32 0x90c1142808842614d94c0301)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 2 32 0x4048238498c14e4483693522)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 2 31 0x10148431024321c00861204a) R23 6 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 2 32 0x4845222a3089084849083604)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 2 31 0x1228984a28a10e4610660498) R23 6 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 2 31 0x622e20404806d280c620090) R23 6 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 2 32 0x4198d12a121c4c28c4819424)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 2 32 0x4ca69b8c00840992c962480c)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 2 31 0x5c5120116046432d3913461) R24 6 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 2 32 0x4e02a28d40944823090ca814)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 2 31 0x10a29226121945c65c6da681) R24 6 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 2 31 0xdc6824c86596ca219223060) R24 6 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 2 32 0x26070248180b0200d9911844)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 2 32 0x4926926e04530118c08636d9)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 2 31 0x12481a61b2db52345a3096d0) R25 6 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 2 32 0x7008c805181c9014a08d1700)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 2 31 0x1120984100444a36222100e3) R25 6 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 2 31 0x600a06c830465064c90990b) R25 6 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 2 32 0x4e089b92029931165c680801)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 2 31 0x646038a48da45a90269c854)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 2 31 0x5c0626641036d08d86d1489) R26 6 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 2 32 0x51b8a231b2588947140cc041)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 2 29 0x18194003244a1518122718) R26 6 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 2 31 0x9a90c84231245461a10829c) R26 6 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 2 32 0x20a0a109c488280298649923)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 2 30 0xb21a6946018934032024d0)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 2 31 0x10c60209c20c20c5040598c3) R27 6 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 2 32 0x70b89308a2018dc0a190c84b)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 2 27 0x504c28d46c911c0d9461) R27 6 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 2 31 0x5980888a81150a44b0802c8) R27 6 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 2 32 0x66081229b25821b880499043)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 2 31 0x1244234e240a7028cc6d9088)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 2 31 0x4864b4e33140500490512da) R28 6 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 2 32 0x61260a1096420934034010c0)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 2 29 0x16e33183118d91036c8100) R28 6 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 2 31 0xdc8e48d870029b484120691) R28 6 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 2 32 0x5204596002016d191b013623)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 2 32 0x803923641681402911319510)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 2 31 0x10380a11264c05121a29321a) R29 6 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 2 32 0x44284c09b4da0418a3201513)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 2 31 0x4b25411429808b0c1413649) R29 6 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 2 31 0x4a3012dc2cc0e0803282053) R29 6 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 2 32 0x4094c46a24992c88a0644313)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 2 31 0x9804b68c44c0e429b50a2e1)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 2 31 0x1001196d36d91202012d005c) R30 6 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 2 32 0x4dc8926622cb4236928188a0)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 2 29 0x42d82186013036190088db) R30 6 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 2 31 0x11a6cb0e23230442e08e2891) R30 6 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (Digits.leaf [0, 1])
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 2 31 0x5b91141b70c2c04cb8dc2d3)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 2 31 0x12121288c51988c4dc05b10b) R31 6 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 2 32 0x8da2118444930d481488101b)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 2 29 0x150c52385b24811248c91b) R31 6 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 2 31 0xe010205245b40402101a50a) R31 6 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 2 32 0x4528886402942d86134d12d1) (Digits.leaf [2, 1, 4, 3, 2]) (encoded 8 3 0x533b33b6269b2424ea88b08b041) (encoded 2 2 0x20080) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 26 0x8000000000000000020) (encodedSized 8 2 30 0x1805a2591230d300a2a3422) (encoded 8 2 0xdc50841c6c208a29a) (encoded 32 3 0x65399295296d63dab839f073e33a3e51839716b9cb4a1092a0cb318441040110001) (Digits.leaf [0, 0, 1]) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 5 F 4 := by
  refine ⟨coprimeStep 5 4 F R4 (encodedSized 8 2 32 0x42451c2646c165849871a852) (encodedSized 8 2 32 0x4a480c4816d140a6e10a14a4) (encoded 8 2 0x11a05b0433213146da844681) (encoded 16 3 0x32100000000000000000900101000000000000000000000000000000000000) (encoded 16 3 0x43221772448521220000060046889c59686366241144315655477634231) frob4 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 5 F 8 := by
  refine ⟨coprimeStep 5 8 F R8 (encodedSized 8 2 32 0x9122d95086590cb32180a863) (encodedSized 8 2 32 0x2c386321c28831262040820c) (encoded 8 2 0x10212260a01c2d46d384829b) (encoded 16 3 0x2002000000210010800616031700102110000304120040400102000100) (encoded 8 3 0x1400100e101a001200200944000228000281100001411) frob8 (by decide) (by decide)⟩
theorem coprime16 : FrobCoprime 5 F 16 := by
  refine ⟨coprimeStep 5 16 F R16 (encodedSized 8 2 31 0xe145802240251220409040c) (encodedSized 8 2 32 0x29c7002122e04cc49a0da250) (encoded 8 2 0x1b4802d46e16d328225a29a) (encoded 16 3 0x1100002564564388860445654312655584335335030040121110120001101) (encoded 4 3 0xb4000001000000000030c40080000) frob16 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 32 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 32 (by decide) (by decide) (by decide) R32 frob32 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 16 at hle
  change d ∣ 32 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he8 : d = 8
  · subst d; exact coprime8
  by_cases he16 : d = 16
  · subst d; exact coprime16
  interval_cases d <;> norm_num at *
end Factor219
