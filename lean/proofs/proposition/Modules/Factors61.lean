import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor181
def F : Digits := (encodedSized 4 3 63 0x1589a452a602a5848a62a69222946482)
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
def R4 : Digits := (encodedSized 4 3 62 0x686a15828aa1529460a9a85a495a688)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 20 0x6226412488) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 3 62 0x5a41151615218081080001495aa1525)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 3 61 0x105259448800289a96a986142865809)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 61 0x1188925644989565464a95101099aa9) R4 7 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 3 60 0x516491550459051659a109099a8a19) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 62 0x5861860104681a2aa8192129a495912)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 3 62 0x441a94266411011508a562249085918)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 3 61 0x14819a1185182140645818146004522) R5 7 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 3 61 0x12a905265414446281a099640082496) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 62 0x64046806800608620a1066649124195)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 3 62 0x6402609652a62524429582419420988)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 3 61 0x144046a28440648502000260429002a) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 3 61 0x1a9421500298559485109089a0a6651) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 62 0x81681896aa2022848942aaa0a1a2595)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 62 0x89618202882069452269622151a58a6)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 3 61 0x1225628a8548554904aa40501819469) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 3 61 0x28a145482695aa4229a92a4008a1526) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 62 0x8848a465846915aa85810554a21a050)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 61 0x2642524618188068108059588a85994)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 61 0x1801148a516a08565948124248a151a) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 3 60 0x5a2628295008240a242a252a848928) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 3 60 0x99960269a66911126a05914a00a161)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 3 62 0x888684904a005688556951828029602)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 61 0x1a256862219940882488024a9410542) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 3 61 0x1a1906168991868010029821a564541) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 62 0x6aa84a41656a85a150554aa4a90494a)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 62 0x841155195686a245940964559414215)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 3 57 0x126145a1461509594865a60a18944) R10 7 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 3 59 0x1596a681915a944a24818a64062405) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 62 0x5562a51828259a28115119999019299)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 62 0x5225410680a1819996690a649a92280)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 61 0x11051986491a4046a069481120262a6) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 3 61 0x1961a195a29605868a65946a4a5a919) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 3 62 0xa4085969840985a4008546015015559)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 62 0x6580641248485921a62a15410849824)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 61 0x1528a06452695255481159a99602aa2) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 61 0x192aa994588482105a1619192224245) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 62 0xa90a52229a555a50a0948546aa0a650)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 62 0x45900069a941569108a590901012081)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 3 61 0x1458440441825244681804099562488) R13 7 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 3 61 0x21950a5aa22482859446441a8480286) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 62 0x950510619208522a0098a12a8060050)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 62 0xa985194660412606452a89a595091a1)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 61 0x158521016569a9a4a06a41908498061) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 61 0x159645681089156a4998a8040114600) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 60 0x91100916905a9a0696591689610106)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 3 62 0xa886061a6065992508524a1490292aa)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 3 61 0x112896542a80a44194860225881862a) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 61 0x1a281a19910995522a1248281165216) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 60 0x455a9a6986826216428a9121515195)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 3 60 0x612014919a25509125552142541182)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 57 0x108111694a6029090199595a61169) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 3 57 0x20948251501a4a465158089824658) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 62 0x462aa09a1a155002286514848922821)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 3 62 0x62285a541a85400654a601621150456)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 57 0x1a96428829925440a6511a0886419) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 59 0x162989098011196149542484624412) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 62 0x9902a058900905585a11642a4a02189)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 3 62 0x59098522056146992529904a8609014)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 3 61 0x1a44a9658518084a146aa10a9151546) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 3 61 0x12280028a9828a54a681208566949a5) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 3 61 0x265a6596019458581a89a2a550aa256)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 62 0x5298218424a245812041699a5a05961)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 61 0x124154a68080a194580229a06689118) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 3 61 0x248908a8119249aa2808044166262a9) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 3 62 0x960409a2a96446121aa89919a428426)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 62 0x91458211002a2052215000014120146)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 59 0x12511154a1584424164a5981269211) R20 7 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 60 0x44a21859601a692a65492615456921) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 62 0x408081aa1210a668a49842565945486)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 62 0x45918486869908a00525a980909a566)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 61 0x1148852aa5666405992289a208288a1) R21 7 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 61 0x2a092a06194aa2282689aa668a84641) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 62 0xaa9428a4a406899a482a491a58918aa)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 3 60 0xa2588459264051a480a545020a5a88)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 61 0x1895412526196055264846191295466) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 3 59 0x211506588818a66519a86491220586) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 3 62 0x456215681552481859564605a591554)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 62 0x862522a9044595691a4202924804515)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 61 0x15295004524615899a9a48409646a98) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 61 0x1225414690a6940891488a968496911) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 62 0xaa154a4654521185246a09562602858)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 62 0x488a8184508a840aa5aa86160a8245a)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 61 0x1a926a945a2a0a9559406a192a9890a) R24 7 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 61 0x18165245a1042216148002aa416a880) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 60 0x8285126668954518a6882890056240)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 61 0x28821a908502605846215a6a02a9889)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 61 0x1509690101118002a88609256056a29) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 60 0x501a84a09654281580a84805666554) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 62 0xa180548261059459869a54494620698)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 62 0xa58425259a81a946a524095a9504680)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 3 57 0x184148a854525252262a862884680) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 3 59 0x112220598a5a49660969186a049098) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 3 62 0x515a2198a56222a86592a51a8998694)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 62 0x6141441491a428621481508a545a611)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 61 0x16801486182159086aa482052410a41) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 3 61 0x2524a20a4165a086801a82121929048) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 3 62 0xa556512825494851450668616859866)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 62 0xa80525a006846052455aaaa89068206)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 61 0x160485495a149128244921240aaa6a6) R28 7 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 61 0x28681a15a882564255a5620aa21592a) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 61 0x282a2960058a614862602a690a50665)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 61 0x104824144a44402aa4828a284494646)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 3 61 0x14a5694050865516540a201648a1a41) R29 7 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 3 60 0x884142948a22028a016048a8a59240) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 3 60 0x9112564a500a68a04550228a6aa804)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 61 0x1224588a846246590a2469a28586602)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 59 0x1642841a5228014951245251481095) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 59 0x224a0285aa8288406951912a146929) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 3 61 0x225a9aa62911648816a2824a6405a80)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 62 0x4249506a82456225642216a11522481)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 3 57 0x10819564466480a19885a8668a061) R31 7 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 3 59 0x2a18a2485a81aa5109296895591188) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 62 0xa9a426996150964154aa620a4500559)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 62 0x4a469664496590891188a4154aa42a9)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 3 59 0x1a5510194968290561980a62a92869) R32 7 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 3 60 0x90a848292a466682988895a0aa6259) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 3 62 0x659aa890998119250504aa01a564565)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 3 62 0x59a689a6508a4025448296960a88021)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 61 0x15a06419401a5a02014592425655828) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 61 0x298806a0951526122a569995a155aa8) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 3 62 0x9a89056856115a1026a8526669a1a69)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 3 62 0x408469549164a81488922a491a54100)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 3 61 0x12a99a66298554162492040a1940956) R34 7 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 3 61 0x1699221961554128681010816aa0229) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 3 62 0xa595160a05099621695850946145246)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 3 61 0x14a4169669849290408a69899220242)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 61 0x12865992a2504498664a24a91a69899) R35 7 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 3 60 0x90966928856989228a619086aaa060) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 3 58 0x515061565966146200861a198921a)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 3 62 0x96001196a508405266a45428a600029)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 3 61 0x14869096061806918196625a5914594) R36 7 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 3 61 0x1899a5506682919804162582a2aa910) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 3 61 0x244901215196129498500528a556aa0)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 3 62 0xa61620a888008a112a4aa16589a5559)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 3 53 0x1606481969a629196881201a120) R37 7 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 3 57 0x2a044a0656410a966841265141951) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 3 62 0x5aa00852a66a8121151028520955652)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 3 62 0xa14552128916aa61644266810215190)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 3 59 0x10848186656a8905a486555a546090) R38 7 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 3 60 0x6945a929a4125599246064840a9892) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 3 62 0xa594468196a19610920aa599415a469)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 3 61 0x20a0a4025911a86196628a041860491)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 3 61 0x14a481a8161a116491026124866a440) R39 7 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 3 60 0x8826a250069602a64044a24564852a) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 3 62 0x9410884040a862880591666a8a12665)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 3 62 0xa4251564896660a9961122690925a80)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 3 61 0x148666900052845951688101140219a) R40 7 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 3 61 0x142454505aa92162a52201040916965) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 3 62 0x452554098896a002184a21860228612)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 3 62 0xa1a100089422218698540691426a058)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 3 61 0x11922191246146864018a525a025aa2) R41 7 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 3 61 0x19980818016680541a9859054800656) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 3 61 0x12068a0a01a8a4a2a005a5486402460)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 3 62 0x561a165120105641229489606164229)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 3 61 0x1aaa826050a05a548a05699109a9418) R42 7 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 3 61 0x1144920290000a6868089885a550249) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 3 62 0x42145045a658456806296a144a22196)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 3 62 0x99a645051296555890591285886a108)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 3 59 0x195844269a6210641955960a554908) R43 7 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 3 60 0xa9980aa596882a8965005266429596) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 3 62 0x5116210a56118880992199969a94512)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 3 61 0x269888a920040456954405890242290)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 3 61 0x1825952421888888a256566961910aa) R44 7 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 3 60 0xa69064920504592a608401620004a2) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 3 61 0x16911685852291a6596464559249148)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 3 62 0x51916a9821800452609009250408592)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 3 61 0x1614aaa8a16851045245a4514116641) R45 7 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 3 61 0x1604406a945a16a09044a915622106a) R45 7 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 3 62 0x910094109a86a5094080a89a9210486)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 3 62 0x9920808a80811549594848122054298)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 3 59 0x1480259584456a586004112a402a88) R46 7 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 3 60 0x940554909502290185688620555266) R46 7 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 3 61 0x2506484956a1094a240aaaa594a9849)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 3 61 0x10848a625111600405808a689591268)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 3 61 0x1088a41556a565965001a4508228016) R47 7 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 3 60 0xa89155a012a511652a9044a54aa285) R47 7 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 3 62 0xa26a82a515196925499152854692298)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 3 60 0xa602845a056966142a02a15165a415)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 3 59 0x119110201584006469865266256240) R48 7 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 3 58 0x6089299258a86542906240214121a) R48 7 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 3 62 0x80216118218999616a4692209805a01)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 3 62 0x6910916918046082408280686641228)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 3 61 0x16260a1610a64652281101068566898) R49 7 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 3 61 0x266a24015655981aa80611588a656a1) R49 7 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 3 60 0xa80094aa1aa0492a94080991a8aa5a)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 3 62 0x4261a46619a4669102a220490566591)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 3 61 0x188626952a5a2845652a98a58401890) R50 7 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 3 61 0x249995165121a815a255020a8408049) R50 7 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 3 62 0x55866146185855a68986514584501a0)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 3 60 0x4165510698558888aa249052105500)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 3 57 0x154424502a41844440085a8095a96) R51 7 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 3 57 0x20411596a4460285186414a8522a0) R51 7 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 3 62 0x50552046a88899a0262aa2812a94850)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 3 62 0x94a1850962aa295092484804822a016)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 3 61 0x1516058105522284444560190589956) R52 7 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 3 61 0x255a29aa105256a4256001850545840) R52 7 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 3 62 0x56994a9a2a852a2626640922aa89694)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 3 61 0x2899065244082a5642058098a661a08)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 3 61 0x164256904a682180840105664686208) R53 7 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 3 60 0xa59940852640620a6590422999a214) R53 7 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 3 61 0x141411aa05166a8a21089651522685a)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 3 62 0x41a6a29a40a4806a205968289440982)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 3 61 0x1590110a8049288801211292984a262) R54 7 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 3 61 0x105818a48116942566a0806a00aa062) R54 7 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 3 62 0xa92aa4961689608881564a966a619a8)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 3 62 0x60868a86a2a18046aa168a644848956)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 3 59 0x1640a5681649a85962521860a29069) R55 7 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 3 60 0x68288418015254509144448196aaaa) R55 7 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (encodedSized 4 3 61 0x2486942665a6958a484442595664814)
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 3 62 0xa2aa21a606a862929980598a92aa910)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 3 61 0x158106412401a28292056049a940940) R56 7 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 3 61 0x1451612168500a920490a94a9456054) R56 7 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
def R58 : Digits := (encodedSized 4 3 62 0x904628801869119a241415685448040)
theorem u58 : PowerClaim 3 F R57 1 R57 := powOneStep 3 _ _
def r58_2 : Digits := (encodedSized 4 3 62 0x5946810a2514804aa90120184564966)
theorem p58_2 : PowerClaim 3 F R57 2 r58_2 := by
  exact mulStep 3 F R57 R57 r58_2 (encodedSized 4 3 59 0x10169656120596a108298444581216) R57 7 1 1 2 (by decide) u58 u58 (by decide)
theorem p58_3 : PowerClaim 3 F R57 3 R58 := by
  exact mulStep 3 F r58_2 R57 R58 (encodedSized 4 3 60 0x9a8085660215485464422694181244) R57 7 2 1 3 (by decide) p58_2 u58 (by decide)
theorem frob58 : FrobClaim 3 F 58 R58 :=
  powerStepAt 3 F R57 R58 57 58 (by decide) frob57 p58_3
def R59 : Digits := (encodedSized 4 3 61 0x15a210088aa9a994646916811a00568)
theorem u59 : PowerClaim 3 F R58 1 R58 := powOneStep 3 _ _
def r59_2 : Digits := (encodedSized 4 3 62 0x4a692a19a11a0a45810980a80214008)
theorem p59_2 : PowerClaim 3 F R58 2 r59_2 := by
  exact mulStep 3 F R58 R58 r59_2 (encodedSized 4 3 61 0x104a46a4a4280542198210616505108) R58 7 1 1 2 (by decide) u59 u59 (by decide)
theorem p59_3 : PowerClaim 3 F R58 3 R59 := by
  exact mulStep 3 F r59_2 R58 R59 (encodedSized 4 3 61 0x2812684a2965a91a8a0a01491111868) R58 7 2 1 3 (by decide) p59_2 u59 (by decide)
theorem frob59 : FrobClaim 3 F 59 R59 :=
  powerStepAt 3 F R58 R59 58 59 (by decide) frob58 p59_3
def R60 : Digits := (encodedSized 4 3 62 0x5546921609416188460858444506892)
theorem u60 : PowerClaim 3 F R59 1 R59 := powOneStep 3 _ _
def r60_2 : Digits := (encodedSized 4 3 62 0x958590698564aaa549251a20464a1a1)
theorem p60_2 : PowerClaim 3 F R59 2 r60_2 := by
  exact mulStep 3 F R59 R59 r60_2 (encodedSized 4 3 59 0x15945986a6488211986a219898a691) R59 7 1 1 2 (by decide) u60 u60 (by decide)
theorem p60_3 : PowerClaim 3 F R59 3 R60 := by
  exact mulStep 3 F r60_2 R59 R60 (encodedSized 4 3 60 0x95090860961521619a281509168a66) R59 7 2 1 3 (by decide) p60_2 u60 (by decide)
theorem frob60 : FrobClaim 3 F 60 R60 :=
  powerStepAt 3 F R59 R60 59 60 (by decide) frob59 p60_3
def R61 : Digits := (encodedSized 4 3 62 0x85966120995914580a4a59650691914)
theorem u61 : PowerClaim 3 F R60 1 R60 := powOneStep 3 _ _
def r61_2 : Digits := (encodedSized 4 3 61 0x1662829411196a041028a1686a59264)
theorem p61_2 : PowerClaim 3 F R60 2 r61_2 := by
  exact mulStep 3 F R60 R60 r61_2 (encodedSized 4 3 61 0x15268189a514995aa58a61002508416) R60 7 1 1 2 (by decide) u61 u61 (by decide)
theorem p61_3 : PowerClaim 3 F R60 3 R61 := by
  exact mulStep 3 F r61_2 R60 R61 (encodedSized 4 3 60 0x5809099256519894a8a1a5098a9008) R60 7 2 1 3 (by decide) p61_2 u61 (by decide)
theorem frob61 : FrobClaim 3 F 61 R61 :=
  powerStepAt 3 F R60 R61 60 61 (by decide) frob60 p61_3
def R62 : Digits := (Digits.leaf [0, 1])
theorem u62 : PowerClaim 3 F R61 1 R61 := powOneStep 3 _ _
def r62_2 : Digits := (encodedSized 4 3 62 0x948159a554412811555a04168982a09)
theorem p62_2 : PowerClaim 3 F R61 2 r62_2 := by
  exact mulStep 3 F R61 R61 r62_2 (encodedSized 4 3 61 0x19a42089848565610112a626a658a29) R61 7 1 1 2 (by decide) u62 u62 (by decide)
theorem p62_3 : PowerClaim 3 F R61 3 R62 := by
  exact mulStep 3 F r62_2 R61 R62 (encodedSized 4 3 61 0x1669a18869a9514241aa9849a066240) R61 7 2 1 3 (by decide) p62_2 u62 (by decide)
theorem frob62 : FrobClaim 3 F 62 R62 :=
  powerStepAt 3 F R61 R62 61 62 (by decide) frob61 p62_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 3 62 0x800599840404089088008118aa95029) (Digits.leaf [1, 1, 2]) (encoded 4 3 0x4999400aa41a9844896a9a1000015401) (encoded 2 3 0x50001400000408) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 3 62 0xa5080a42551858988029289a1685114) (encoded 4 1 0x22411) (encoded 8 4 0x14596914524da08a2d245061968969c6ca1024510ca412088001) (encoded 2 1 0x400) frob2 (by decide) (by decide)⟩
theorem coprime31 : FrobCoprime 3 F 31 := by
  refine ⟨coprimeStep 3 31 F R31 (encodedSized 4 3 60 0x9112564a500a68a04550228a6aa800) (encodedSized 4 3 61 0x142a88666521096828a2148044a2904) (encoded 4 3 0x956544589805a192a1880a9029481) (encoded 16 4 0x1201113121010001120010320000232130304644133767263532107123504034284326566641301204433252444553020030000000001212102001) (encoded 4 4 0x444040002001000000000100330000000200000000001754400000) frob31 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 62 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 62 (by decide) (by decide) (by decide) R62 frob62 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 31 at hle
  change d ∣ 62 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he31 : d = 31
  · subst d; exact coprime31
  interval_cases d <;> norm_num at *
end Factor181

namespace Factor182
def F : Digits := (encodedSized 8 4 74 0xb3208d045020b8420e041b89930a68b89831a4606012c21242da084)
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
def R3 : Digits := (encodedSized 8 4 73 0x340170c6e05124140da7034848cb0911038610990196630cb408901)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 2 3 51 0x4000000000000)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (Digits.leaf []) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 4 72 0x6044209048240012c88488cb80309891371329089c6628808e088a)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 28 0x29802210849270c46124a) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 24 0x6640542200416d4841) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 4 73 0x421b0203208826e00239006a181c8605046c862468324b6d8241218)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 4 73 0x361248c0410082498c96826d46544a370101b65b24462409c66120a)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 4 72 0x8047212c430b4037024c16a18047006020146441122d2288500109) R3 8 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 4 72 0x4a48a13024d16d40535016199188c200b2513008200c96e008b810)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 4 72 0x8540e412191800b0524412cb50930864b6894238cb061524421259) R3 8 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 4 71 0x5440b6984820a46912d42914038189043038dc2da31c60b890208) R3 8 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 4 73 0x191941b8596a181988a6c964a3087038842818db6c108444a2138c8)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 4 73 0x300991260069429209021825080244404c10968a0924928d141a2d2)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 4 72 0x2002c090868985801c8cb8a404c3081114d84430d884908b1110d2) R4 8 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 4 73 0x492205a2e15192c400c91005a41c0d832131c4006a281b80b0d88c9)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 4 72 0x8d17148e13099180e10d801951b8000c949300c2a16e252221085a) R4 8 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 4 72 0x29a1132d32894e02c83244d310a8e448c4c20c32c430a6e1624018) R4 8 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 4 73 0x26d82434038db9180c880286151181b91c81489429c8538118a1863)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 4 73 0x30099107098934c20d42ca0e188c44b05948008210044b3226d050a)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 4 72 0x21810110a6d29008138192001040888444492c22892c911120968a) R5 8 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 4 73 0x351a51064850c12201c6632049034ca02431820a45110401c81450a)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 4 72 0x8d17145118a249062330b71161a10065349b2a22c06c38440c90d3) R5 8 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 4 72 0x6096c44188122c85134d34493112c832272140a112449821283613) R5 8 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 4 73 0x10636d090192268261b41041930870b2537229222d349c123224418)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 4 73 0x38da6434109222a489986392165941844809261c1208530d82820e0)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 4 72 0x81304271329a4c28927180596846e172132351a00b1020498616c1) R6 8 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 4 73 0x350089a4082cb11482402106405b4532d210c31a1011208e345250b)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 4 72 0x8a22c88922022501136e245c86121a9080008934642149246d210b) R6 8 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 4 72 0x2122000cc11c44092081060a85846190a11190c05891a3184a26d9) R6 8 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 4 73 0x291b0c10a32cb09840a6594cb28132300469409c69166132265249b)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 4 73 0x371129141489809c6dc9248cc8d30d250c4136a05148e32d16db4d8)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 4 72 0x28288c9086496d98982c152485c90c8249139142e152341820c718) R7 8 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 4 72 0x22049990a66250c89228404c40a12005b4926116e16a441b052480)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 4 72 0x8491208538433208c28830d209969c2d32612908036528db8428c0) R7 8 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 4 71 0x5388b0d06a44646a288830a05402029c64190c11264b51c4cb4db) R7 8 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 4 73 0x306340c45141030864c65401b8012106d930324b2946a0824200308)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 4 73 0x325b4c22c24a37196db6246d18506e050c6c200206381c0d4919858)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 4 72 0x90931b28c0442832216c24e388030a00a5232db50189430c924081) R8 8 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 4 73 0x100b2c90643210e100c6c36430da52464489c6c9260020643244084)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 4 72 0x90a30928c61365b4082090996195190e271110a6614a02dc08c844) R8 8 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 4 72 0x4d81088593114426902218999242cb8db6910cb28442365b09c063) R8 8 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 4 73 0x28c24d22c428404c3182c069284b49109104b4e47030d001a81351c)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 4 73 0x10014da02391491290b6d470945b81040a0934c925c681844852498)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 4 72 0x8d900141924b8192e38d320b6e18e32cc2109207084dc2512c1058) R9 8 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 4 73 0x39226110d48c141052345b10b44886051990c6620949032882536da)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 4 72 0x2984e20534108d38a00cc06332052449c6085218d46044dc89a4da) R9 8 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 4 72 0x80c25b70020085c25389a6c490b6622992813021105042d061044c) R9 8 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 4 73 0x105b6030984412e241c2236a04d349b45081309288011305880b503)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 4 72 0x7006122d02086d485b5122c109c24820a51170301c8db6c4919500)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 4 72 0x91380368464245200464b6d369349b09a1206db6d224c8a050484c) R10 8 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 4 73 0x40e224844980291c8c00800212632a42623114024e44188d3092302)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 4 70 0x223080c008c9124616d820c52448932128161c2436542e37212c2) R10 8 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 4 72 0x6a43194e391a8832e36226496d824b4836a07142a005a318460020) R10 8 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 4 73 0x22a10410642419243246992c040291165960a2a2844503201514482)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 4 72 0x8a108948288161370c0e06120122496832c292460808108091a821)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 4 72 0x2801228c18e16401232486c492030909266430960b7022d48c2022) R11 8 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 4 73 0x124b5009083102048211142db0c091a86191a8198c940b8c0911121)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 4 70 0xb3098044e030869248125c2049188918c08090946942236818c8) R11 8 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 4 72 0x2d22a14c36d90233002a16648186e30902dc31291051446065811c) R11 8 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 4 73 0x184b6d19116a40ca8c02d39115092519102cb0d48638ca4c42208c3)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 4 73 0x30ca7022185116239194d371264a4d489c29c4e25034d0864089311)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 4 72 0x8a062108850948c5211130da6a30047214642e211c6d84c26e0412) R12 8 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 4 72 0x66031b80964c8414106493222122d30d901b49c2db70361945145c)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 4 72 0x8c25216145084139148c14886c431a263052518682708911220423) R12 8 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 4 71 0x536e10888494ca4d40cb40a4982c32d80a08d94e004010a1008e0) R12 8 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 4 73 0x30948986406104924e325261061c9040188e02903100608db69240c)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 4 73 0x14d041c0506ca21821945c84a00b48344a0c16a14e461400884c64a)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 4 72 0x21088468a82290a8c13212036c909c5036a184a48391b2212cc30b) R13 8 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 4 73 0x426240021111b26105089b30b6a241a7210812512e17144a24c44cb)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 4 72 0x24b8e368a29a88a31a70245348409341c4538020d9000063891454) R13 8 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 4 72 0x8020e00ca00180c84448380840468c8414944c20ca6a10c2911498) R13 8 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 4 72 0x70c64b30c12140a41a45465950a06464080050070a5108438916e0)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 4 73 0x20a389a8d425300084405b2a00428a17120622106847010cc69a85c)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 4 72 0x8e170b8c46d169c6a06492198d202391c2d00c811a4546dc118643) R14 8 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 4 69 0x45090444a385c8542122148216934223016c02987126204c0710)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 4 72 0x8c24a33244e18d411364804900806040132252005044406230a21c) R14 8 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 4 68 0x41b25929484b66041490050182290941989b2814e16a32c4808) R14 8 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 4 73 0x270c6a14112038c84484d400270924b3018d88002a22148a290b452)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 4 73 0x44527094d445b29329b26332011b50b2c329c6540a221a69a102418)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 4 70 0x224c92940894186610e10604232108116235142c20d440c31a918) R15 8 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 4 73 0x36e32e004170a2844130400c04e090a10c25489031c4d2002709453)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 4 72 0x2d225970b29148a0804e361c65c1088c452201a4e44a17128e12d3) R15 8 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 4 71 0x1231198e22520204846a492424b28166460185a2028246946d36c2) R15 8 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 4 73 0x46e36a44a391885168825a09a70911c0404532cc2916e324268c81a)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 4 73 0x121470864920244808991291969c8498909202604838d844c0832e0)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 4 72 0x80c9115228484246642a32639229030a102048c24101c0180d3289) R16 8 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 4 73 0x34835033144e37222529144192a36d212208160880144384c8110da)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 4 72 0x31a60c8416842e250210900a40c2815248c12828cc68a2442d845a) R16 8 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 4 72 0x20871a6445214902515012ca81471850045864405300321b8d249b) R16 8 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 4 73 0x14410c964b2d46e121445291386488a6cc51b6c364030c809289609)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 4 72 0x20c9132228d109b0112418e149a9024481084542a365008910b4ca)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 4 72 0x2632034e20d810912182466040b6612e21089016113188a36dc823) R17 8 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 4 73 0x10430522e32d36114584896a23206146000444a465280231c519011)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 4 70 0xa08b2988630040e38c32480414104121210937148db61a61245a) R17 8 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 4 72 0x8406c40926a250b1180c490270a01c0d00c95006cb6948628944a4) R17 8 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 4 72 0x2a26c28a36a10440d372351244461881a0d90200000c32940c1841)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 4 73 0x308931491b04192345a4144440122220030e0901488262064489701)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 4 72 0x2538a049430c8220644537122c02e40c009925a3042e28e24246d8) R18 8 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 4 73 0x320084a49c4d97016914430dc4d865b21840149189231448330c10c)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 4 72 0x8e06c48544c012064a68345188a2c300c40221a0e466285b65928b) R18 8 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 4 72 0x6da12372202331b6e08936112db31b4d2291651319650063304602) R18 8 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 4 73 0x18580ca00b0da9238a16cc2d801a22261a4e061b0438d869144968b)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 4 73 0x400330905181948b91c8e46c98c10903038029035189246d029a488)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 4 70 0x964c41925b28b4096cc8609132106526622408124e221060b2cc) R19 8 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 4 71 0xa226020c05b11425080a0512988ca31841c08c0494c90942ca490)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 4 72 0x2988638dc4123130c204428b8015216422c23130438e1299811450) R19 8 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 4 69 0x24045187235048983040484a15018938834e04ca8944e28e2463) R19 8 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 4 73 0x17010510932d96892c249c4627198db85930a2600c931325252164b)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 4 72 0x6218530846d32a128860920024b05c05a6e30dc4a02022dc312614)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 4 72 0x2144cb65184b91961941a2436882c381966405b8c4008254400688) R20 8 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 4 73 0x248b0a306472285091489c8e280002431404069c3012892942544c2)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 4 70 0x233229194090c188905248071a6e38dc61a10c11932170c108261) R20 8 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 4 72 0x51900331148408a4a26400602418010d16936d20504d41220422a2) R20 8 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 4 73 0x208a86324c8dc25b70b3126c98218a110b0842088c48e01140e0052)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 4 72 0x2db46069480b4812930cb0e168248081a8618800647114894d1021)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 4 72 0x2d15046933232802c08584d14414c240c6102404984d840106129a) R21 8 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 4 73 0x14430c391a1147029247204c98986d221b2d489908000c294208311)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 4 70 0xb0a130964160c0420a304006400b41b29a6882c98949015048e0) R21 8 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 4 72 0x2a361211a89a2582222608d186245020168041820b093084244704) R21 8 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 4 73 0x40a129b31226211362206020a8e321a65b2d149025a5188e2819202)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 4 72 0x8a45124c10045192a408a51848941b4214cc28a2a1282691219253)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 4 72 0x8c084022184b6d47188cc41b1106c43188588d32446226db8d0064) R22 8 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 4 73 0x20090c82c485881981a4a08c828c09c25871110101b88270384c860)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 4 70 0xb2d22998a20db3229207022816805042082932429148d34c16d1) R22 8 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 4 72 0x8ca3037183032886d848988c4c424b8ca2e42a14a111c4412c9312) R22 8 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 4 72 0x44c6cc40968429a21c8da8806e090464c6c94ca4434e06e308a043)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 4 73 0x10520c30225195240a460a64451a9048820120122ca8d2704222618)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 4 72 0x2a49220832019032224c461284320b2c00a060969b0d14912cc099) R23 8 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 4 73 0x30024dc04104449890c0822e17207202d94e189c2d909c0cb0d24db)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 4 72 0x2838484a16d16894122c28e028352021442104344961a8146c861b) R23 8 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 4 72 0x51470451b2cb91144b4547030445195082406100a170051985c322) R23 8 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 4 71 0x9b8e151271981081b80c69300221b6424644508000c36a485a0d9)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 4 73 0x25190c98416e36da0db02469482460a0122033144992034d281c4d4)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 4 70 0x2201270a8504937184641040da0492d84010186c28a2310518290) R24 8 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 4 73 0x491404304a8a05230d891a81b2230ca8947246122048180222d28a2)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 4 72 0x85a6540494db08884c10152130044169131320970908b0dc65a459) R24 8 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 4 71 0xdc2622918430838db02444b71926472440251188906011b050208) R24 8 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 4 72 0x4da2e120321425862270009c2d30635246208426818812d892250b)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 4 73 0x20532526098842e410a0096cc04a81c2490544910886e0460043862)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 4 68 0x81222166384272224c0238945046948c264c61021b6122c34d9) R25 8 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 4 70 0xb05c24b88c6938ca2c90d02502c841171046100a12445a8c28e1)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 4 72 0x8c92c21120110244c15090628e34d82cb2c94002cb60449b05029a) R25 8 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 4 67 0x992092916ca2806186010014c81082c849b49028868c661022) R25 8 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 4 73 0x420b8cb05a8096c461464368145920911a08450948266229c7184c2)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 4 73 0x131351811c0544600990a030a4e28217182540130196e24da2d090a)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 4 70 0x2050311010224829a28109c6125012040e04240217222100c4803) R26 8 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 4 72 0x8d981961989809329206381000920206030b0c19042da6e0510204)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 4 72 0x3095208e411a45020a4da66209a4d044c81b3114416014410128c8) R26 8 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 4 70 0x1c45049171128451b51089481281a8846586d34dc889822500688) R26 8 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 4 73 0x19194da30a2d22d14249034932635194d80e11004c960268c31c623)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 4 73 0x44232e364325324968311221889b85b2d26830888d948c48391000c)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 4 72 0x20410c41c30a8d18426c22504ca52291b88c6a48db22080109a8c8) R27 8 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 4 73 0x291a6200522212dc30889a84808a8a120865064108a22291444a419)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 4 72 0x2e325a7184822c35186e12435120d08908508642081184892e0500) R27 8 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 4 72 0x70250c4581030dc81105a4e20134437188a288048a29a3186a4919) R27 8 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 4 73 0x48084d101884164b6c36d410148a2822d904041a22482200c8880d8)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 4 73 0x369190a50844425a8e08ca2d02db6d369c05844205228a6d4214282)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 4 72 0x21810a7011098028812446624c98530d45190592d001025145908b) R28 8 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 4 73 0x42438116183242e26418518446192dc69125866110b4114c0210454)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 4 72 0x8607218cb9088a309824c4436585046e206329270820b4422994d0) R28 8 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 4 72 0x81345061c65a6c470211201350b08871b4032426d820088891a0cb) R28 8 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 4 73 0x211a0516c36d200c8648da32281031248185a24980a89a4d084a29c)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 4 72 0x4600947217201223008d284188800121c60a8cc8dc1122932c0621)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 4 72 0x3194488d249469a2a449185101884b72324108c7235026930546e1) R29 8 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 4 73 0x349a4520e44116934817004117040a069b8c99146c968a8482912a2)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 4 70 0x2251c4c17121008dc10040308329c6c105188b0e00d18549084c9) R29 8 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 4 72 0x51028210150a01a4a12834938d84cc0c224306168c6144dc058494) R29 8 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 4 72 0x2a310851c0c882165b06271126465b85b6646106db8d8860860514)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 4 73 0x129a0412238da6184646c088161929b203663899288081444108859)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 4 72 0x8dc2c348889308c65184829b85371b0d46d224b40409245c2a1460) R30 8 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 4 73 0x48c042245a0430108201140ca6e00996648580902985206e34a021a)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 4 72 0x3119108423136999212a406388251902101a8046a344a70185c251) R30 8 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 4 72 0x7119040c18c129a6048e004251088086282044a6590514824836e1) R30 8 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 4 73 0x14888010c885030c4cb60b8088546c461c5088988a431981090b0c2)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 4 73 0x292150481c2cb6196d86c21188e07007022599106d370c08a8e2410)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 4 70 0x96dc9038808a32a10d310b4dc25b48a2cb8a32a446050c32048c) R31 8 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 4 73 0x20a170b08c65a0c010180c41c11281b2622894004406d46917030c1)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 4 72 0x90886410910445c26180c9094d44a364804990440a050854484041) R31 8 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 4 71 0x9c20a6d188c51449330480a8d844a4c901364b2927046932496db) R31 8 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 4 73 0x451980242165320a44951b8546e004029060c4007095196cb00860a)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 4 72 0x5100582da8da6500e466469272309a4488188184508938d28980ca)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 4 72 0x2634e46986632d168305024c41b8d408b8dc8e48410997012a448b) R32 8 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 4 72 0x8c962044c20c8016c049384171884c4db4c465162451b100418894)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 4 70 0x246982840c492149c8800514db8937114e16823126a2244644918) R32 8 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 4 71 0x1242647196c46a142465420c00348209a2244526d461a6d9244694) R32 8 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (encodedSized 8 4 73 0x409361401b44245369b81924464151a28951150b70020a0a091020a)
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 4 73 0x468b8c92d00a04408d42e491101046061390160100a881809484300)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 4 72 0x2c888050b0428cc6e20898d2650284698719063311059288898209) R33 8 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 4 73 0x464a6d00c18c44500c30e15043084d02c06192e000c411448294601)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 4 72 0x24a88009a68a40b72241420a7106193008418e146070b2db51c681) R33 8 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 4 72 0x2a204c68c80a86360892106444488480b0c22e3009493400294400) R33 8 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
def R35 : Digits := (encodedSized 8 4 73 0x40630a185245186345005a2a12116190642802942a02002d9112100)
theorem u35 : PowerClaim 5 F R34 1 R34 := powOneStep 5 _ _
def r35_2 : Digits := (encodedSized 8 4 73 0x20c02cb84a10c8111122444994a25198d14d20128e30a0642502664)
theorem p35_2 : PowerClaim 5 F R34 2 r35_2 := by
  exact mulStep 5 F R34 R34 r35_2 (encodedSized 8 4 72 0x2a36580a46148406408d404991228485a52188225164c1032c0800) R34 8 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 8 4 73 0x32438c42984100c90c32888c20a481c2844184a02508d871044289b)
theorem p35_4 : PowerClaim 5 F R34 4 r35_4 := by
  exact mulStep 5 F r35_2 r35_2 r35_4 (encodedSized 8 4 72 0x8e409c8936da9123106db9188549097039106204a44536508a488a) R34 8 2 2 4 (by decide) p35_2 p35_2 (by decide)
theorem p35_5 : PowerClaim 5 F R34 5 R35 := by
  exact mulStep 5 F r35_4 R34 R35 (encodedSized 8 4 72 0x4e031189b42150a4ca41009b11c8c328a6928897140a304c6e480c) R34 8 4 1 5 (by decide) p35_4 u35 (by decide)
theorem frob35 : FrobClaim 5 F 35 R35 :=
  powerStepAt 5 F R34 R35 34 35 (by decide) frob34 p35_5
def R36 : Digits := (encodedSized 8 4 73 0x288b6602488d20106035105204d264865b0a481a6a48938d220869b)
theorem u36 : PowerClaim 5 F R35 1 R35 := powOneStep 5 _ _
def r36_2 : Digits := (encodedSized 8 4 70 0xc8538e43204982914e231269048a24c92431c0406cb689519898)
theorem p36_2 : PowerClaim 5 F R35 2 r36_2 := by
  exact mulStep 5 F R35 R35 r36_2 (encodedSized 8 4 72 0x28b71b92100a8d46a45112e065104a11c2d8111301823840924098) R35 8 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 8 4 72 0x69121b0229238911010630e24416a30e332004b70880b319301808)
theorem p36_4 : PowerClaim 5 F R35 4 r36_4 := by
  exact mulStep 5 F r36_2 r36_2 r36_4 (encodedSized 8 4 66 0x865b4c30e46524a005371b4982dc00265a443010059458848) R35 8 2 2 4 (by decide) p36_2 p36_2 (by decide)
theorem p36_5 : PowerClaim 5 F R35 5 R36 := by
  exact mulStep 5 F r36_4 R35 R36 (encodedSized 8 4 71 0x938818dc02445924870a24c49a4414a48638d41086d260329a0db) R35 8 4 1 5 (by decide) p36_4 u36 (by decide)
theorem frob36 : FrobClaim 5 F 36 R36 :=
  powerStepAt 5 F R35 R36 35 36 (by decide) frob35 p36_5
def R37 : Digits := (encodedSized 8 4 73 0x480112329125329c00165348329a7128912a1003898914801720883)
theorem u37 : PowerClaim 5 F R36 1 R36 := powOneStep 5 _ _
def r37_2 : Digits := (encodedSized 8 4 73 0x111044848069145b72464984a90429b25108b45a2832a108904a6e2)
theorem p37_2 : PowerClaim 5 F R36 2 r37_2 := by
  exact mulStep 5 F R36 R36 r37_2 (encodedSized 8 4 72 0x9192e12914da00452409310b8e126040008a0c911c7234946e20cb) R36 8 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 8 4 73 0x288b0d20a46dc80a31b84188005169a41a60c4cb610489714410262)
theorem p37_4 : PowerClaim 5 F R36 4 r37_4 := by
  exact mulStep 5 F r37_2 r37_2 r37_4 (encodedSized 8 4 72 0x28871a4c10c89014d924b8c828262471c00a64b85a45130390b31b) R36 8 2 2 4 (by decide) p37_2 p37_2 (by decide)
theorem p37_5 : PowerClaim 5 F R36 5 R37 := by
  exact mulStep 5 F r37_4 R36 R37 (encodedSized 8 4 72 0x9192a00038a148c4d09080e328366126491151369c698513911692) R36 8 4 1 5 (by decide) p37_4 u37 (by decide)
theorem frob37 : FrobClaim 5 F 37 R37 :=
  powerStepAt 5 F R36 R37 36 37 (by decide) frob36 p37_5
def R38 : Digits := (encodedSized 8 4 73 0x26da48c30b4c08826cc8632a01180db69208341b40220981c25a6c2)
theorem u38 : PowerClaim 5 F R37 1 R37 := powOneStep 5 _ _
def r38_2 : Digits := (encodedSized 8 4 72 0x6001096002113194019200da6927140ca71291c6930147002c8884)
theorem p38_2 : PowerClaim 5 F R37 2 r38_2 := by
  exact mulStep 5 F R37 R37 r38_2 (encodedSized 8 4 72 0x31b30a91c8110a44222230624e10146424c068005b6928a3809000) R37 8 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 8 4 73 0x14a42880e37092500820a084b2046815026610db0d10824430586d9)
theorem p38_4 : PowerClaim 5 F R37 4 r38_4 := by
  exact mulStep 5 F r38_2 r38_2 r38_4 (encodedSized 8 4 70 0x234040d88648144418d346148a30c8dc2c14820082e0901120498) R37 8 2 2 4 (by decide) p38_2 p38_2 (by decide)
theorem p38_5 : PowerClaim 5 F R37 5 R38 := by
  exact mulStep 5 F r38_4 R37 R38 (encodedSized 8 4 72 0x81281111a45a8a12ca2480900da8436e23206e088208c50c71a20c) R37 8 4 1 5 (by decide) p38_4 u38 (by decide)
theorem frob38 : FrobClaim 5 F 38 R38 :=
  powerStepAt 5 F R37 R38 37 38 (by decide) frob37 p38_5
def R39 : Digits := (encodedSized 8 4 72 0x4c304a04a89b4dc8c821c0c90a348a86148820368264290109248b)
theorem u39 : PowerClaim 5 F R38 1 R38 := powOneStep 5 _ _
def r39_2 : Digits := (encodedSized 8 4 73 0x211210065849360a44951c80b4838142502cc01120404c203602608)
theorem p39_2 : PowerClaim 5 F R38 2 r39_2 := by
  exact mulStep 5 F R38 R38 r39_2 (encodedSized 8 4 72 0x8136da2a36d26a28233185202985044d092204c65c4d964a20a609) R38 8 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 8 4 73 0x28e18826021024082587212d32106e28800889210907185186d460b)
theorem p39_4 : PowerClaim 5 F R38 4 r39_4 := by
  exact mulStep 5 F r39_2 r39_2 r39_4 (encodedSized 8 4 72 0x8d86c990110a6490e04010e021909b48c8646986c984909c12400b) R38 8 2 2 4 (by decide) p39_2 p39_2 (by decide)
theorem p39_5 : PowerClaim 5 F R38 5 R39 := by
  exact mulStep 5 F r39_4 R38 R39 (encodedSized 8 4 72 0x8a02842544092d108028930349988840c81a0c011042020848b4a2) R38 8 4 1 5 (by decide) p39_4 u39 (by decide)
theorem frob39 : FrobClaim 5 F 39 R39 :=
  powerStepAt 5 F R38 R39 38 39 (by decide) frob38 p39_5
def R40 : Digits := (encodedSized 8 4 72 0x45b31129109a4e07099029194a16a224264021065860c8a4464113)
theorem u40 : PowerClaim 5 F R39 1 R39 := powOneStep 5 _ _
def r40_2 : Digits := (encodedSized 8 4 73 0x304205270808280002065b6507196cb6a27204da2e20a386205a0d9)
theorem p40_2 : PowerClaim 5 F R39 2 r40_2 := by
  exact mulStep 5 F R39 R39 r40_2 (encodedSized 8 4 70 0x200614180a34ca12190444b8cc41c0e308a0a42608c0722244712) R39 8 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 8 4 73 0x340a21c00c29c80868386148110028b20b0c881c61c68b05151000b)
theorem p40_4 : PowerClaim 5 F R39 4 r40_4 := by
  exact mulStep 5 F r40_2 r40_2 r40_4 (encodedSized 8 4 72 0x8da24028841380991c2020028cc09980491b70c8130a064c924502) R39 8 2 2 4 (by decide) p40_2 p40_2 (by decide)
theorem p40_5 : PowerClaim 5 F R39 5 R40 := by
  exact mulStep 5 F r40_4 R39 R40 (encodedSized 8 4 71 0x404c18da29805389886268b2040444904520d930251c4d809480c) R39 8 4 1 5 (by decide) p40_4 u40 (by decide)
theorem frob40 : FrobClaim 5 F 40 R40 :=
  powerStepAt 5 F R39 R40 39 40 (by decide) frob39 p40_5
def R41 : Digits := (encodedSized 8 4 72 0x9026890d32a16c441110924049a0d38112cc6238436d305928c45c)
theorem u41 : PowerClaim 5 F R40 1 R40 := powOneStep 5 _ _
def r41_2 : Digits := (encodedSized 8 4 72 0x4022410432107144632893182906c40244cb8c3291920204448210)
theorem p41_2 : PowerClaim 5 F R40 2 r41_2 := by
  exact mulStep 5 F R40 R40 r41_2 (encodedSized 8 4 70 0x226632904e389c62440132105300a0128cc2122042a43180e0101) R40 8 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 8 4 73 0x488a0cc2642045246886e32ca0e20da31945a804010841403464219)
theorem p41_4 : PowerClaim 5 F R40 4 r41_4 := by
  exact mulStep 5 F r41_2 r41_2 r41_4 (encodedSized 8 4 70 0x234c105b65120271289389c46430312429485850c80c6810134d9) R40 8 2 2 4 (by decide) p41_2 p41_2 (by decide)
theorem p41_5 : PowerClaim 5 F R40 5 R41 := by
  exact mulStep 5 F r41_4 R40 R41 (encodedSized 8 4 71 0xdb8e12a10898982e29083040806a40044a02db4988c00502042d1) R40 8 4 1 5 (by decide) p41_4 u41 (by decide)
theorem frob41 : FrobClaim 5 F 41 R41 :=
  powerStepAt 5 F R40 R41 40 41 (by decide) frob40 p41_5
def R42 : Digits := (encodedSized 8 4 73 0x14c452351b8e110309321389410a8e38cc8190e00cb6a3019512298)
theorem u42 : PowerClaim 5 F R41 1 R41 := powOneStep 5 _ _
def r42_2 : Digits := (encodedSized 8 4 73 0x20083125194da50a0da2214608c02a491241b31b64209945c22485c)
theorem p42_2 : PowerClaim 5 F R41 2 r42_2 := by
  exact mulStep 5 F R41 R41 r42_2 (encodedSized 8 4 70 0xc70351c10011440084c2dc30328c221693408714444061680023) R41 8 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 8 4 73 0x39202ca8e21110c08530c144a5012824938484481180824d38e3022)
theorem p42_4 : PowerClaim 5 F R41 4 r42_4 := by
  exact mulStep 5 F r42_2 r42_2 r42_4 (encodedSized 8 4 72 0x8d464a48089811a61960385a2084d970310171c261889859113401) R41 8 2 2 4 (by decide) p42_2 p42_2 (by decide)
theorem p42_5 : PowerClaim 5 F R41 5 R42 := by
  exact mulStep 5 F r42_4 R41 R42 (encodedSized 8 4 71 0x942046588490e066069989a2611190a04e262401401068445208a) R41 8 4 1 5 (by decide) p42_4 u42 (by decide)
theorem frob42 : FrobClaim 5 F 42 R42 :=
  powerStepAt 5 F R41 R42 41 42 (by decide) frob41 p42_5
def R43 : Digits := (encodedSized 8 4 73 0x48e06904931228123026910c83117044818d14084548a20182996a0)
theorem u43 : PowerClaim 5 F R42 1 R42 := powOneStep 5 _ _
def r43_2 : Digits := (encodedSized 8 4 73 0x16c42586082e128b4008540636c33088d26244cc84364064211271c)
theorem p43_2 : PowerClaim 5 F R42 2 r43_2 := by
  exact mulStep 5 F R42 R42 r43_2 (encodedSized 8 4 72 0x24c20441351046465b50388441429942321b91c51b20a2192994dc) R42 8 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 8 4 73 0x166482410110b8130d24821128d281c4a26da6da4e08c21034c8822)
theorem p43_4 : PowerClaim 5 F R42 4 r43_4 := by
  exact mulStep 5 F r43_2 r43_2 r43_4 (encodedSized 8 4 72 0x2c17218800d96cb0a33095028135148da12205a4cb4d09118a4241) R42 8 2 2 4 (by decide) p43_2 p43_2 (by decide)
theorem p43_5 : PowerClaim 5 F R42 5 R43 := by
  exact mulStep 5 F r43_4 R42 R43 (encodedSized 8 4 72 0x29884c50b08001905b3124a24210989048518920a00a4260253858) R42 8 4 1 5 (by decide) p43_4 u43 (by decide)
theorem frob43 : FrobClaim 5 F 43 R43 :=
  powerStepAt 5 F R42 R43 42 43 (by decide) frob42 p43_5
def R44 : Digits := (encodedSized 8 4 72 0x4d05088800616a32c088941a6804904590c96a08d190144a24a44b)
theorem u44 : PowerClaim 5 F R43 1 R43 := powOneStep 5 _ _
def r44_2 : Digits := (encodedSized 8 4 73 0x42dc81c6218dc51a31804b80a0130d30026c26408d82928612d240a)
theorem p44_2 : PowerClaim 5 F R43 2 r44_2 := by
  exact mulStep 5 F R43 R43 r44_2 (encodedSized 8 4 72 0x3126e184b70a0db8d05020a44486644e122162451911385c90c6ca) R43 8 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 8 4 73 0x349392232250b0620934cb8d42e224830b11c80110a66045424881a)
theorem p44_4 : PowerClaim 5 F R43 4 r44_4 := by
  exact mulStep 5 F r44_2 r44_2 r44_4 (encodedSized 8 4 72 0x2244922d910a6a228390c21090c42062065b0cb50201a912824823) R43 8 2 2 4 (by decide) p44_2 p44_2 (by decide)
theorem p44_5 : PowerClaim 5 F R43 5 R44 := by
  exact mulStep 5 F r44_4 R43 R44 (encodedSized 8 4 72 0x50c45962268b41b4836496a28040921125113100884193194cb25b) R43 8 4 1 5 (by decide) p44_4 u44 (by decide)
theorem frob44 : FrobClaim 5 F 44 R44 :=
  powerStepAt 5 F R43 R44 43 44 (by decide) frob43 p44_5
def R45 : Digits := (encodedSized 8 4 73 0x404c0144222e36590240dc4e371144b68824c2816d17119086d160b)
theorem u45 : PowerClaim 5 F R44 1 R44 := powOneStep 5 _ _
def r45_2 : Digits := (encodedSized 8 4 72 0x84908a11124a11a84481944b10c70b3036000a26088543136a3503)
theorem p45_2 : PowerClaim 5 F R44 2 r45_2 := by
  exact mulStep 5 F R44 R44 r45_2 (encodedSized 8 4 70 0x2069391808b0816408632c96cb2014112d22117084036914d4224) R44 8 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 8 4 73 0x262060270a4810c384c90c9006945020800546824a18607080218e3)
theorem p45_4 : PowerClaim 5 F R44 4 r45_4 := by
  exact mulStep 5 F r45_2 r45_2 r45_4 (encodedSized 8 4 70 0x868444172351890c8916134600a461229051028a0d405a6640a4) R44 8 2 2 4 (by decide) p45_2 p45_2 (by decide)
theorem p45_5 : PowerClaim 5 F R44 5 R45 := by
  exact mulStep 5 F r45_4 R44 R45 (encodedSized 8 4 71 0x1042d369b8810cb84b81031b32249b81c10025801812048a31408c) R44 8 4 1 5 (by decide) p45_4 u45 (by decide)
theorem frob45 : FrobClaim 5 F 45 R45 :=
  powerStepAt 5 F R44 R45 44 45 (by decide) frob44 p45_5
def R46 : Digits := (encodedSized 8 4 73 0x22da4244808522492a262424a06191011a3003217190a000091169b)
theorem u46 : PowerClaim 5 F R45 1 R45 := powOneStep 5 _ _
def r46_2 : Digits := (encodedSized 8 4 73 0x34596a36191246207006c28a06136dc6d909204c2d000411b0928c0)
theorem p46_2 : PowerClaim 5 F R45 2 r46_2 := by
  exact mulStep 5 F R45 R45 r46_2 (encodedSized 8 4 72 0x28c6880000a060a71331b02250a2d410861a25c85a8046a4510921) R45 8 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 8 4 73 0x26146d965445180b8048484412d34c089811971051801a65c30148a)
theorem p46_4 : PowerClaim 5 F R45 4 r46_4 := by
  exact mulStep 5 F r46_2 r46_2 r46_4 (encodedSized 8 4 72 0x80b6a48422a06cb85b85310460a0584127139106ca4094db6d384a) R45 8 2 2 4 (by decide) p46_2 p46_2 (by decide)
theorem p46_5 : PowerClaim 5 F R45 5 R46 := by
  exact mulStep 5 F r46_4 R45 R46 (encodedSized 8 4 72 0x6c391c6943226cb2812c801984b61264406230490c65251a21311a) R45 8 4 1 5 (by decide) p46_4 u46 (by decide)
theorem frob46 : FrobClaim 5 F 46 R46 :=
  powerStepAt 5 F R45 R46 45 46 (by decide) frob45 p46_5
def R47 : Digits := (encodedSized 8 4 73 0x252082029c68a8437248830dc2d84cb0a104945060488064345a490)
theorem u47 : PowerClaim 5 F R46 1 R46 := powOneStep 5 _ _
def r47_2 : Digits := (encodedSized 8 4 73 0x40d02d820162348a4484a028c42229831c72120b70311900b6d98c0)
theorem p47_2 : PowerClaim 5 F R46 2 r47_2 := by
  exact mulStep 5 F R46 R46 r47_2 (encodedSized 8 4 72 0x8996040986cb8a28594439083194e368388b84326480162268b711) R46 8 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 8 4 72 0x8d82984538a30d14db4594534496d12212a34534098a245468b0e0)
theorem p47_4 : PowerClaim 5 F R46 4 r47_4 := by
  exact mulStep 5 F r47_2 r47_2 r47_4 (encodedSized 8 4 72 0x2946634e14a001a6e28a350181c0e00230d308308881888c2c86e0) R46 8 2 2 4 (by decide) p47_2 p47_2 (by decide)
theorem p47_5 : PowerClaim 5 F R46 5 R47 := by
  exact mulStep 5 F r47_4 R46 R47 (encodedSized 8 4 71 0xc830800c69300a8832082488e40046833048e028a05384365a040) R46 8 4 1 5 (by decide) p47_4 u47 (by decide)
theorem frob47 : FrobClaim 5 F 47 R47 :=
  powerStepAt 5 F R46 R47 46 47 (by decide) frob46 p47_5
def R48 : Digits := (encodedSized 8 4 73 0x36e46133223202a44034dc20c2542d228b3192440892596024928a3)
theorem u48 : PowerClaim 5 F R47 1 R47 := powOneStep 5 _ _
def r48_2 : Digits := (encodedSized 8 4 73 0x26a125b60c6039002a15086002914526a369941c3122942cb459484)
theorem p48_2 : PowerClaim 5 F R47 2 r48_2 := by
  exact mulStep 5 F R47 R47 r48_2 (encodedSized 8 4 72 0x8592c12200228840640c34a031a21844b4044144ca85c122514844) R47 8 1 1 2 (by decide) u48 u48 (by decide)
def r48_4 : Digits := (encodedSized 8 4 73 0x291388409901c92344131a2c410866468281422251250c48b6cc4dc)
theorem p48_4 : PowerClaim 5 F R47 4 r48_4 := by
  exact mulStep 5 F r48_2 r48_2 r48_4 (encodedSized 8 4 72 0x81b9240090c28222526925214536d345261b8838894e180351c4db) R47 8 2 2 4 (by decide) p48_2 p48_2 (by decide)
theorem p48_5 : PowerClaim 5 F R47 5 R48 := by
  exact mulStep 5 F r48_4 R47 R48 (encodedSized 8 4 72 0x8002d152230b2da29888b71388c8196484814944604598190e230b) R47 8 4 1 5 (by decide) p48_4 u48 (by decide)
theorem frob48 : FrobClaim 5 F 48 R48 :=
  powerStepAt 5 F R47 R48 47 48 (by decide) frob47 p48_5
def R49 : Digits := (encodedSized 8 4 73 0x32d14c870991b6d465064b4a240a2636d868b8048036c4881420080)
theorem u49 : PowerClaim 5 F R48 1 R48 := powOneStep 5 _ _
def r49_2 : Digits := (encodedSized 8 4 73 0x225248c0482a16d08c162225b92022468a01452350c70801c22004a)
theorem p49_2 : PowerClaim 5 F R48 2 r49_2 := by
  exact mulStep 5 F R48 R48 r49_2 (encodedSized 8 4 72 0x84045150c6c830a20c28a2e031468962140a2a452301310c0c9913) R48 8 1 1 2 (by decide) u49 u49 (by decide)
def r49_4 : Digits := (encodedSized 8 4 73 0x30da11424b51040868388c2d04136444526896408db64b2030c2302)
theorem p49_4 : PowerClaim 5 F R48 4 r49_4 := by
  exact mulStep 5 F r49_2 r49_2 r49_4 (encodedSized 8 4 72 0x88269242205a04b92388088232225a85b2a161b25a0e261205220b) R48 8 2 2 4 (by decide) p49_2 p49_2 (by decide)
theorem p49_5 : PowerClaim 5 F R48 5 R49 := by
  exact mulStep 5 F r49_4 R48 R49 (encodedSized 8 4 72 0x89b0dc6044580619134006220209238894da4046c9242642424514) R48 8 4 1 5 (by decide) p49_4 u49 (by decide)
theorem frob49 : FrobClaim 5 F 49 R49 :=
  powerStepAt 5 F R48 R49 48 49 (by decide) frob48 p49_5
def R50 : Digits := (encodedSized 8 4 73 0x20cc25a2ca42209c48b50a84b6187102436d82d26c40d990429c2e1)
theorem u50 : PowerClaim 5 F R49 1 R49 := powOneStep 5 _ _
def r50_2 : Digits := (encodedSized 8 4 73 0x28e48534148d94111112928800d42486028c982304046328146368a)
theorem p50_2 : PowerClaim 5 F R49 2 r50_2 := by
  exact mulStep 5 F R49 R49 r50_2 (encodedSized 8 4 72 0x91c4d28cb0920d40014030048402542c05115242dc88a48269004a) R49 8 1 1 2 (by decide) u50 u50 (by decide)
def r50_4 : Digits := (encodedSized 8 4 73 0x250289a40c0cc2098034a06613198634c22d42a00832a46182c3124)
theorem p50_4 : PowerClaim 5 F R49 4 r50_4 := by
  exact mulStep 5 F r50_2 r50_2 r50_4 (encodedSized 8 4 72 0x91425266331b72228888c10920b6636242023224a40508d36a1800) R49 8 2 2 4 (by decide) p50_2 p50_2 (by decide)
theorem p50_5 : PowerClaim 5 F R49 5 R50 := by
  exact mulStep 5 F r50_4 R49 R50 (encodedSized 8 4 72 0x2234d124c6848a031444b2c92d02cc6124a045b22281b70b6c22a1) R49 8 4 1 5 (by decide) p50_4 u50 (by decide)
theorem frob50 : FrobClaim 5 F 50 R50 :=
  powerStepAt 5 F R49 R50 49 50 (by decide) frob49 p50_5
def R51 : Digits := (encodedSized 8 4 73 0x285a2044048a38d22c42db51325460a84a6593096d442349a44a6cc)
theorem u51 : PowerClaim 5 F R50 1 R50 := powOneStep 5 _ _
def r51_2 : Digits := (encodedSized 8 4 73 0x366171a4540502db0600184cc48b05b11a6923114885042a211b720)
theorem p51_2 : PowerClaim 5 F R50 2 r51_2 := by
  exact mulStep 5 F R50 R50 r51_2 (encodedSized 8 4 72 0x8e388280a12342168a2634c329a60c51a24971104b04b88c6c980c) R50 8 1 1 2 (by decide) u51 u51 (by decide)
def r51_4 : Digits := (encodedSized 8 4 71 0xc371b2582842c805471449b1036195010c98e391020328b02184c)
theorem p51_4 : PowerClaim 5 F R50 4 r51_4 := by
  exact mulStep 5 F r51_2 r51_2 r51_4 (encodedSized 8 4 72 0x85c31a2d986371b7120d150841986210361b31c8496649083188cc) R50 8 2 2 4 (by decide) p51_2 p51_2 (by decide)
theorem p51_5 : PowerClaim 5 F R50 5 R51 := by
  exact mulStep 5 F r51_4 R50 R51 (encodedSized 8 4 70 0xa71185c8522e321222282409a8944c990b424803123281862260) R50 8 4 1 5 (by decide) p51_4 u51 (by decide)
theorem frob51 : FrobClaim 5 F 51 R51 :=
  powerStepAt 5 F R50 R51 50 51 (by decide) frob50 p51_5
def R52 : Digits := (encodedSized 8 4 73 0x43044c845271930a4cb5148c30a20538902a320c6d98dc08b8d9014)
theorem u52 : PowerClaim 5 F R51 1 R51 := powOneStep 5 _ _
def r52_2 : Digits := (encodedSized 8 4 73 0x341865184a7204a04231014828012916d351b88a4488a10a481a861)
theorem p52_2 : PowerClaim 5 F R51 2 r52_2 := by
  exact mulStep 5 F R51 R51 r52_2 (encodedSized 8 4 72 0x92369990984b69c4e208a8c929949144420a9210da69b281013248) R51 8 1 1 2 (by decide) u52 u52 (by decide)
def r52_4 : Digits := (encodedSized 8 4 73 0x22a04e35044a112451030929170905b11121430b2d160a0182080d2)
theorem p52_4 : PowerClaim 5 F R51 4 r52_4 := by
  exact mulStep 5 F r52_2 r52_2 r52_4 (encodedSized 8 4 72 0x80204009c82211128a62068811011148889844000c0944d12cc4a1) R51 8 2 2 4 (by decide) p52_2 p52_2 (by decide)
theorem p52_5 : PowerClaim 5 F R51 5 R52 := by
  exact mulStep 5 F r52_4 R51 R52 (encodedSized 8 4 72 0x8d32990414a464384c22120165111108088a61c4db459040463891) R51 8 4 1 5 (by decide) p52_4 u52 (by decide)
theorem frob52 : FrobClaim 5 F 52 R52 :=
  powerStepAt 5 F R51 R52 51 52 (by decide) frob51 p52_5
def R53 : Digits := (encodedSized 8 4 73 0x42632994e326325920a71842469c0d310c8248180d18a321404a65c)
theorem u53 : PowerClaim 5 F R52 1 R52 := powOneStep 5 _ _
def r53_2 : Digits := (encodedSized 8 4 72 0x44402121004a0610033080d391229c01c46469b28a61206008b4e0)
theorem p53_2 : PowerClaim 5 F R52 2 r53_2 := by
  exact mulStep 5 F R52 R52 r53_2 (encodedSized 8 4 72 0x2137090518d12908e024181831804042086469a61b85005201269c) R52 8 1 1 2 (by decide) u53 u53 (by decide)
def r53_4 : Digits := (encodedSized 8 4 73 0x32842d90626888848d40824406c22619026520a42a265088041a514)
theorem p53_4 : PowerClaim 5 F R52 4 r53_4 := by
  exact mulStep 5 F r53_2 r53_2 r53_4 (encodedSized 8 4 70 0x2221c41c22268448988c86370122451b0d330a0094c9204912454) R52 8 2 2 4 (by decide) p53_2 p53_2 (by decide)
theorem p53_5 : PowerClaim 5 F R52 5 R53 := by
  exact mulStep 5 F r53_4 R52 R53 (encodedSized 8 4 72 0x44c2c14d02c34920c98082186a12533220942036a381b24b109293) R52 8 4 1 5 (by decide) p53_4 u53 (by decide)
theorem frob53 : FrobClaim 5 F 53 R53 :=
  powerStepAt 5 F R52 R53 52 53 (by decide) frob52 p53_5
def R54 : Digits := (encodedSized 8 4 72 0x48c84964886445260944468181a4a42dc28408c64a0582200a0621)
theorem u54 : PowerClaim 5 F R53 1 R53 := powOneStep 5 _ _
def r54_2 : Digits := (encodedSized 8 4 73 0x190124c0da72012150189b29a1023000c300c10070872450382044c)
theorem p54_2 : PowerClaim 5 F R53 2 r54_2 := by
  exact mulStep 5 F R53 R53 r54_2 (encodedSized 8 4 72 0x2196140522d14d46888038409026d004889b0430524922e3219213) R53 8 1 1 2 (by decide) u54 u54 (by decide)
def r54_4 : Digits := (encodedSized 8 4 73 0x36d009021089261172161808c0614d42ca8488a48040442616046cb)
theorem p54_4 : PowerClaim 5 F R53 4 r54_4 := by
  exact mulStep 5 F r54_2 r54_2 r54_4 (encodedSized 8 4 72 0x21c88b46212360a9034238d48db11348061c86485951220b29c2da) R53 8 2 2 4 (by decide) p54_2 p54_2 (by decide)
theorem p54_5 : PowerClaim 5 F R53 5 R54 := by
  exact mulStep 5 F r54_4 R53 R54 (encodedSized 8 4 72 0x52245430890868c2126d311b51c72020852104104a04872405180c) R53 8 4 1 5 (by decide) p54_4 u54 (by decide)
theorem frob54 : FrobClaim 5 F 54 R54 :=
  powerStepAt 5 F R53 R54 53 54 (by decide) frob53 p54_5
def R55 : Digits := (encodedSized 8 4 72 0x2413194580d88942c44a36936da4d292421c7133010528448018d3)
theorem u55 : PowerClaim 5 F R54 1 R54 := powOneStep 5 _ _
def r55_2 : Digits := (encodedSized 8 4 73 0x471a9100e311470a49969221180951264c05445b2d13046804846e3)
theorem p55_2 : PowerClaim 5 F R54 2 r55_2 := by
  exact mulStep 5 F R54 R54 r55_2 (encodedSized 8 4 70 0x2121460168b92411b3214d02598988a48c409848249a00261984a) R54 8 1 1 2 (by decide) u55 u55 (by decide)
def r55_4 : Digits := (encodedSized 8 4 73 0x380021009a0e34912922e240108444b45260b2d94494cc85a60101b)
theorem p55_4 : PowerClaim 5 F R54 4 r55_4 := by
  exact mulStep 5 F r55_2 r55_2 r55_4 (encodedSized 8 4 72 0x25288b0246c864409a0448da89400430a4222c4110503312090324) R54 8 2 2 4 (by decide) p55_2 p55_2 (by decide)
theorem p55_5 : PowerClaim 5 F R54 5 R55 := by
  exact mulStep 5 F r55_4 R54 R55 (encodedSized 8 4 71 0x4a0c43218cb8906c870b25184960860832230c1020a201024b850) R54 8 4 1 5 (by decide) p55_4 u55 (by decide)
theorem frob55 : FrobClaim 5 F 55 R55 :=
  powerStepAt 5 F R54 R55 54 55 (by decide) frob54 p55_5
def R56 : Digits := (encodedSized 8 4 72 0x91b8032626946a22582c228360b8e22196db30325321021a45c422)
theorem u56 : PowerClaim 5 F R55 1 R55 := powOneStep 5 _ _
def r56_2 : Digits := (encodedSized 8 4 73 0x431452225205a29368c91370812408452201b4504808115147148d4)
theorem p56_2 : PowerClaim 5 F R55 2 r56_2 := by
  exact mulStep 5 F R55 R55 r56_2 (encodedSized 8 4 70 0xc60c21c3144e23232c841b68360921b68905285a24c2d3100640) R55 8 1 1 2 (by decide) u56 u56 (by decide)
def r56_4 : Digits := (encodedSized 8 4 73 0x46a06d06595086520e101040152464285168271a8d0683713418859)
theorem p56_4 : PowerClaim 5 F R55 4 r56_4 := by
  exact mulStep 5 F r56_2 r56_2 r56_4 (encodedSized 8 4 72 0x2148506e040080c24941445a8840596a280488b8632424448248d0) R55 8 2 2 4 (by decide) p56_2 p56_2 (by decide)
theorem p56_5 : PowerClaim 5 F R55 5 R56 := by
  exact mulStep 5 F r56_4 R55 R56 (encodedSized 8 4 71 0x10124b00064b44b82485144984410381a49981146460049344025c) R55 8 4 1 5 (by decide) p56_4 u56 (by decide)
theorem frob56 : FrobClaim 5 F 56 R56 :=
  powerStepAt 5 F R55 R56 55 56 (by decide) frob55 p56_5
def R57 : Digits := (encodedSized 8 4 73 0x28d84d310c82100b68092280146101c8a14412c412391141931b108)
theorem u57 : PowerClaim 5 F R56 1 R56 := powOneStep 5 _ _
def r57_2 : Digits := (encodedSized 8 4 73 0x26122d800b31a71a80b01940088250b7030a22506044d89200a430a)
theorem p57_2 : PowerClaim 5 F R56 2 r57_2 := by
  exact mulStep 5 F R56 R56 r57_2 (encodedSized 8 4 70 0xc50c5102649102996d46a044a8118d30402db904093521901703) R56 8 1 1 2 (by decide) u57 u57 (by decide)
def r57_4 : Digits := (encodedSized 8 4 72 0x4633024580006200ca29b5140497032d388380070280481320449c)
theorem p57_4 : PowerClaim 5 F R56 4 r57_4 := by
  exact mulStep 5 F r57_2 r57_2 r57_4 (encodedSized 8 4 72 0x8026016da2db8e42428ca09460b81a4419228e231109c5128d0620) R56 8 2 2 4 (by decide) p57_2 p57_2 (by decide)
theorem p57_5 : PowerClaim 5 F R56 5 R57 := by
  exact mulStep 5 F r57_4 R56 R57 (encodedSized 8 4 70 0x1b80c6e30c121961909185426311b60230920024c8101180a36a2) R56 8 4 1 5 (by decide) p57_4 u57 (by decide)
theorem frob57 : FrobClaim 5 F 57 R57 :=
  powerStepAt 5 F R56 R57 56 57 (by decide) frob56 p57_5
def R58 : Digits := (encodedSized 8 4 73 0x101852145c8c860448c25424050400446391a462642884804250248)
theorem u58 : PowerClaim 5 F R57 1 R57 := powOneStep 5 _ _
def r58_2 : Digits := (encodedSized 8 4 71 0x11a91c08b40884c00c6a28046249128d22a471341c51991a64c852)
theorem p58_2 : PowerClaim 5 F R57 2 r58_2 := by
  exact mulStep 5 F R57 R57 r58_2 (encodedSized 8 4 72 0x9108232e14c840905a29a0cc90a6c24404602502034c0693240112) R57 8 1 1 2 (by decide) u58 u58 (by decide)
def r58_4 : Digits := (encodedSized 8 4 73 0x36180586c42e11082890a03140182622516e345309b6424d86e4482)
theorem p58_4 : PowerClaim 5 F R57 4 r58_4 := by
  exact mulStep 5 F r58_2 r58_2 r58_4 (encodedSized 8 4 68 0x2496625142822234d20cc24c0cb2d14a12583006e08e020a213) R57 8 2 2 4 (by decide) p58_2 p58_2 (by decide)
theorem p58_5 : PowerClaim 5 F R57 5 R58 := by
  exact mulStep 5 F r58_4 R57 R58 (encodedSized 8 4 72 0x2005198044c249b4d902281372031011908a06460425a7000084e0) R57 8 4 1 5 (by decide) p58_4 u58 (by decide)
theorem frob58 : FrobClaim 5 F 58 R58 :=
  powerStepAt 5 F R57 R58 57 58 (by decide) frob57 p58_5
def R59 : Digits := (encodedSized 8 4 73 0x145c91a8a44226d14c965b00365229288245c60a6cb08220c721310)
theorem u59 : PowerClaim 5 F R58 1 R58 := powOneStep 5 _ _
def r59_2 : Digits := (encodedSized 8 4 73 0x32c00532d190860865a8d38d864c25264c4dc4e12d92014185242a3)
theorem p59_2 : PowerClaim 5 F R58 2 r59_2 := by
  exact mulStep 5 F R58 R58 r59_2 (encodedSized 8 4 72 0x2994a12cb0924248040e26400411239192446124648418444594a3) R58 8 1 1 2 (by decide) u59 u59 (by decide)
def r59_4 : Digits := (encodedSized 8 4 73 0x169910b6432996881016e168c41c8891000401131246e022129285b)
theorem p59_4 : PowerClaim 5 F R58 4 r59_4 := by
  exact mulStep 5 F r59_2 r59_2 r59_4 (encodedSized 8 4 72 0x91a66340a28849331c80131a0c92d125c52431425c41a844291064) R58 8 2 2 4 (by decide) p59_2 p59_2 (by decide)
theorem p59_5 : PowerClaim 5 F R58 5 R59 := by
  exact mulStep 5 F r59_4 R58 R59 (encodedSized 8 4 72 0x20c65b25971820b2011180c94840d150128020345410c2e30dc4e0) R58 8 4 1 5 (by decide) p59_4 u59 (by decide)
theorem frob59 : FrobClaim 5 F 59 R59 :=
  powerStepAt 5 F R58 R59 58 59 (by decide) frob58 p59_5
def R60 : Digits := (encodedSized 8 4 72 0x69410230231351b69c2c400089065149870928425b1028c245b854)
theorem u60 : PowerClaim 5 F R59 1 R59 := powOneStep 5 _ _
def r60_2 : Digits := (encodedSized 8 4 72 0x48230b3236440c060c4a170844c70c46309271970a0404198a189b)
theorem p60_2 : PowerClaim 5 F R59 2 r60_2 := by
  exact mulStep 5 F R59 R59 r60_2 (encodedSized 8 4 72 0x25489c52185969b48b0da45268042049192046010271a2232c091b) R59 8 1 1 2 (by decide) u60 u60 (by decide)
def r60_4 : Digits := (encodedSized 8 4 73 0x208b05448026431a6a18146db10291165c26208b0506243200a34cc)
theorem p60_4 : PowerClaim 5 F R59 4 r60_4 := by
  exact mulStep 5 F r60_2 r60_2 r60_4 (encodedSized 8 4 70 0x214032d41045084c33008128244990638422d82d332100001b498) R59 8 2 2 4 (by decide) p60_2 p60_2 (by decide)
theorem p60_5 : PowerClaim 5 F R59 5 R60 := by
  exact mulStep 5 F r60_4 R59 R60 (encodedSized 8 4 72 0x4d99184a24c19009004da2c82604d028c91849a0c2209619842664) R59 8 4 1 5 (by decide) p60_4 u60 (by decide)
theorem frob60 : FrobClaim 5 F 60 R60 :=
  powerStepAt 5 F R59 R60 59 60 (by decide) frob59 p60_5
def R61 : Digits := (encodedSized 8 4 73 0x12c062471050c44b04c1132590144911044584636e34426e2310404)
theorem u61 : PowerClaim 5 F R60 1 R60 := powOneStep 5 _ _
def r61_2 : Digits := (encodedSized 8 4 73 0x310c1211184d08032180e052429989a8630083027124cc09984a064)
theorem p61_2 : PowerClaim 5 F R60 2 r61_2 := by
  exact mulStep 5 F R60 R60 r61_2 (encodedSized 8 4 70 0x204116cb70145861380a3026840644648922dc2c86c86a305201b) R60 8 1 1 2 (by decide) u61 u61 (by decide)
def r61_4 : Digits := (encodedSized 8 4 73 0x22014e348905a81a31301b0816d145a2e22e081864012042461489a)
theorem p61_4 : PowerClaim 5 F R60 4 r61_4 := by
  exact mulStep 5 F r61_2 r61_2 r61_4 (encodedSized 8 4 72 0x8cc8630842182a24a071080b0d01016513148416db4cc883924609) R60 8 2 2 4 (by decide) p61_2 p61_2 (by decide)
theorem p61_5 : PowerClaim 5 F R60 5 R61 := by
  exact mulStep 5 F r61_4 R60 R61 (encodedSized 8 4 71 0x636012096a46ca31b68349a2981000d180168c80249804c218861) R60 8 4 1 5 (by decide) p61_4 u61 (by decide)
theorem frob61 : FrobClaim 5 F 61 R61 :=
  powerStepAt 5 F R60 R61 60 61 (by decide) frob60 p61_5
def R62 : Digits := (encodedSized 8 4 72 0x60a92240991826105a81880a6e12e269a6da44c04469b46462088a)
theorem u62 : PowerClaim 5 F R61 1 R61 := powOneStep 5 _ _
def r62_2 : Digits := (encodedSized 8 4 73 0x28cb8924448610008022c971831370960a90420431a2928034e0281)
theorem p62_2 : PowerClaim 5 F R61 2 r62_2 := by
  exact mulStep 5 F R61 R61 r62_2 (encodedSized 8 4 72 0x3214a16184c900160a69c84b2cc45469c4426e09128db8a131c080) R61 8 1 1 2 (by decide) u62 u62 (by decide)
def r62_4 : Digits := (encodedSized 8 4 73 0x10490c02c851c3180500a221840208226404200361488a31151c098)
theorem p62_4 : PowerClaim 5 F R61 4 r62_4 := by
  exact mulStep 5 F r62_2 r62_2 r62_4 (encodedSized 8 4 72 0x9128e244a06200a2e206264b5134d970488364240a89049c01085c) R61 8 2 2 4 (by decide) p62_2 p62_2 (by decide)
theorem p62_5 : PowerClaim 5 F R61 5 R62 := by
  exact mulStep 5 F r62_4 R61 R62 (encodedSized 8 4 72 0x2e32e44c482050421122104c8c09182445042546d20d16ca0cb4e2) R61 8 4 1 5 (by decide) p62_4 u62 (by decide)
theorem frob62 : FrobClaim 5 F 62 R62 :=
  powerStepAt 5 F R61 R62 61 62 (by decide) frob61 p62_5
def R63 : Digits := (encodedSized 8 4 73 0x342410c51b46064b0814242934048132c968c680509694303719701)
theorem u63 : PowerClaim 5 F R62 1 R62 := powOneStep 5 _ _
def r63_2 : Digits := (encodedSized 8 4 73 0x392204445a0a040300330c4240596496182814a30633212dc849498)
theorem p63_2 : PowerClaim 5 F R62 2 r63_2 := by
  exact mulStep 5 F R62 R62 r63_2 (encodedSized 8 4 70 0x2371460885a2c88806880d04008410494e301169161829b901021) R62 8 1 1 2 (by decide) u63 u63 (by decide)
def r63_4 : Digits := (encodedSized 8 4 73 0x28da49812408b4996a000222152368021084a80a6932127122e00e3)
theorem p63_4 : PowerClaim 5 F R62 4 r63_4 := by
  exact mulStep 5 F r63_2 r63_2 r63_4 (encodedSized 8 4 72 0x8834432528514900d84014990580590132480db6e200a2e3420223) R62 8 2 2 4 (by decide) p63_2 p63_2 (by decide)
theorem p63_5 : PowerClaim 5 F R62 5 R63 := by
  exact mulStep 5 F r63_4 R62 R63 (encodedSized 8 4 71 0x630822424d16888db65c31249b0d83246c84c30099203192406e0) R62 8 4 1 5 (by decide) p63_4 u63 (by decide)
theorem frob63 : FrobClaim 5 F 63 R63 :=
  powerStepAt 5 F R62 R63 62 63 (by decide) frob62 p63_5
def R64 : Digits := (encodedSized 8 4 73 0x30a07087213089020db0814ca04905a2204a491b4808c949924c122)
theorem u64 : PowerClaim 5 F R63 1 R63 := powOneStep 5 _ _
def r64_2 : Digits := (encodedSized 8 4 72 0x69149c10181c71940b90c81a6802637240d131b91c81185290005c)
theorem p64_2 : PowerClaim 5 F R63 2 r64_2 := by
  exact mulStep 5 F R63 R63 r64_2 (encodedSized 8 4 72 0x8030db42069b64481481489411b21865a0038c364a6c489b48111b) R63 8 1 1 2 (by decide) u64 u64 (by decide)
def r64_4 : Digits := (encodedSized 8 4 73 0x28486994c149051171b68210c3043214526044d44d82522a4298444)
theorem p64_4 : PowerClaim 5 F R63 4 r64_4 := by
  exact mulStep 5 F r64_2 r64_2 r64_4 (encodedSized 8 4 70 0x2048984432029409b48a2d485264b6cb2222998114c181248060b) R63 8 2 2 4 (by decide) p64_2 p64_2 (by decide)
theorem p64_5 : PowerClaim 5 F R63 5 R64 := by
  exact mulStep 5 F r64_4 R63 R64 (encodedSized 8 4 72 0x2cb01c40a2218d34c064441865a2c98236d149c51a32311c7038e3) R63 8 4 1 5 (by decide) p64_4 u64 (by decide)
theorem frob64 : FrobClaim 5 F 64 R64 :=
  powerStepAt 5 F R63 R64 63 64 (by decide) frob63 p64_5
def R65 : Digits := (encodedSized 8 4 73 0x468821a48988830c49a6d48d204169a0c831c4db21905a2e2622662)
theorem u65 : PowerClaim 5 F R64 1 R64 := powOneStep 5 _ _
def r65_2 : Digits := (encodedSized 8 4 73 0x48a261c5114428cb28370801a28271c8808d871285c0a271c05a018)
theorem p65_2 : PowerClaim 5 F R64 2 r65_2 := by
  exact mulStep 5 F R64 R64 r65_2 (encodedSized 8 4 72 0x8e370b9110c020301c6210126801016a20dc2610ca24c68c41a411) R64 8 1 1 2 (by decide) u65 u65 (by decide)
def r65_4 : Digits := (encodedSized 8 4 73 0x28da09285b8511242a48c06109098e16d90914240194cb20c49889b)
theorem p65_4 : PowerClaim 5 F R64 4 r65_4 := by
  exact mulStep 5 F r65_2 r65_2 r65_4 (encodedSized 8 4 72 0x32390184b2a04da25b9018627022938d10107116503032894cc11b) R64 8 2 2 4 (by decide) p65_2 p65_2 (by decide)
theorem p65_5 : PowerClaim 5 F R64 5 R65 := by
  exact mulStep 5 F r65_4 R64 R65 (encodedSized 8 4 72 0x30241a9222e162289988220a6440080e30da4e180365405a08b409) R64 8 4 1 5 (by decide) p65_4 u65 (by decide)
theorem frob65 : FrobClaim 5 F 65 R65 :=
  powerStepAt 5 F R64 R65 64 65 (by decide) frob64 p65_5
def R66 : Digits := (encodedSized 8 4 73 0x471a52466400168881b41c4dc30a7088c32642da2a020860211a454)
theorem u66 : PowerClaim 5 F R65 1 R65 := powOneStep 5 _ _
def r66_2 : Digits := (encodedSized 8 4 73 0x370051c29c09c6db70064801a6124d092308c2836ca0414c02888a2)
theorem p66_2 : PowerClaim 5 F R65 2 r66_2 := by
  exact mulStep 5 F R65 R65 r66_2 (encodedSized 8 4 72 0x24a08121885c44285162429c68369b64811164808c60285831c0db) R65 8 1 1 2 (by decide) u66 u66 (by decide)
def r66_4 : Digits := (encodedSized 8 4 73 0x18826880181122da86488a01869180851a8c06e409a71a45191a620)
theorem p66_4 : PowerClaim 5 F R65 4 r66_4 := by
  exact mulStep 5 F r66_2 r66_2 r66_4 (encodedSized 8 4 72 0x84c6613142e02248c90414819108930c40c284c2e362228b0cc4d9) R65 8 2 2 4 (by decide) p66_2 p66_2 (by decide)
theorem p66_5 : PowerClaim 5 F R65 5 R66 := by
  exact mulStep 5 F r66_4 R65 R66 (encodedSized 8 4 72 0x8914c831b89961201870b04228b0427044da6e209b0d32dc4db0e4) R65 8 4 1 5 (by decide) p66_4 u66 (by decide)
theorem frob66 : FrobClaim 5 F 66 R66 :=
  powerStepAt 5 F R65 R66 65 66 (by decide) frob65 p66_5
def R67 : Digits := (encodedSized 8 4 73 0x129b8e449a1130926c181311c2da29911300a44b8d969b71425488b)
theorem u67 : PowerClaim 5 F R66 1 R66 := powOneStep 5 _ _
def r67_2 : Digits := (encodedSized 8 4 73 0x23090c25136424c901046228086128a8a106128051a8123242c331a)
theorem p67_2 : PowerClaim 5 F R66 2 r67_2 := by
  exact mulStep 5 F R66 R66 r67_2 (encodedSized 8 4 72 0x25285120c4db8184084d189b8600c88218a30d108868282150b111) R66 8 1 1 2 (by decide) u67 u67 (by decide)
def r67_4 : Digits := (encodedSized 8 4 73 0x42216cc2822514c491284c6d87238644528980a160a40a41b694261)
theorem p67_4 : PowerClaim 5 F R66 4 r67_4 := by
  exact mulStep 5 F r67_2 r67_2 r67_4 (encodedSized 8 4 72 0x89341c66010311a80389c01801941b51445885b86420a292404412) R66 8 2 2 4 (by decide) p67_2 p67_2 (by decide)
theorem p67_5 : PowerClaim 5 F R66 5 R67 := by
  exact mulStep 5 F r67_4 R66 R67 (encodedSized 8 4 72 0x2e36500a40ca6e24091120818c10512430508a02838a261c30a69c) R66 8 4 1 5 (by decide) p67_4 u67 (by decide)
theorem frob67 : FrobClaim 5 F 67 R67 :=
  powerStepAt 5 F R66 R67 66 67 (by decide) frob66 p67_5
def R68 : Digits := (encodedSized 8 4 73 0x32626988646142894c990c29a8042420c32c30e121c0881208db049)
theorem u68 : PowerClaim 5 F R67 1 R67 := powOneStep 5 _ _
def r68_2 : Digits := (encodedSized 8 4 72 0x89345b8640134cc9036d20a46dc00c49348411050c892493860201)
theorem p68_2 : PowerClaim 5 F R67 2 r68_2 := by
  exact mulStep 5 F R67 R67 r68_2 (encodedSized 8 4 72 0x3112e121a0c309c2480dc64264109b41c4cb4890130a204a720262) R67 8 1 1 2 (by decide) u68 u68 (by decide)
def r68_4 : Digits := (encodedSized 8 4 72 0x64a30a4e071211292270b2d945b00b02169101b49084c090289224)
theorem p68_4 : PowerClaim 5 F R67 4 r68_4 := by
  exact mulStep 5 F r68_2 r68_2 r68_4 (encodedSized 8 4 70 0xb00b2938528e42810148c405b2414196410d464080b214624463) R67 8 2 2 4 (by decide) p68_2 p68_2 (by decide)
theorem p68_5 : PowerClaim 5 F R67 5 R68 := by
  exact mulStep 5 F r68_4 R67 R68 (encodedSized 8 4 71 0xc05190c46090434048810c04816c18e16e10544a18d90cb88c684) R67 8 4 1 5 (by decide) p68_4 u68 (by decide)
theorem frob68 : FrobClaim 5 F 68 R68 :=
  powerStepAt 5 F R67 R68 67 68 (by decide) frob67 p68_5
def R69 : Digits := (encodedSized 8 4 73 0x36db6932a04d02c220c88050b6484da4519094534e38916d151230b)
theorem u69 : PowerClaim 5 F R68 1 R68 := powOneStep 5 _ _
def r69_2 : Digits := (encodedSized 8 4 73 0x34838092c201051065445b0080026c480b48424451804385164a8e2)
theorem p69_2 : PowerClaim 5 F R68 2 r69_2 := by
  exact mulStep 5 F R68 R68 r69_2 (encodedSized 8 4 72 0x90b8120230904094a308250089265949c09b2436436045118d9291) R68 8 1 1 2 (by decide) u69 u69 (by decide)
def r69_4 : Digits := (encodedSized 8 4 72 0x8db4842a30cc2a08934088cc8628226d001482162402461c521510)
theorem p69_4 : PowerClaim 5 F R68 4 r69_4 := by
  exact mulStep 5 F r69_2 r69_2 r69_4 (encodedSized 8 4 72 0x81131208c65a4080c270330445149b32240220050a0586814588c9) R68 8 2 2 4 (by decide) p69_2 p69_2 (by decide)
theorem p69_5 : PowerClaim 5 F R68 5 R69 := by
  exact mulStep 5 F r69_4 R68 R69 (encodedSized 8 4 71 0x9349841331361a8020848cb6c30a02098a341b2a201b20471c323) R68 8 4 1 5 (by decide) p69_4 u69 (by decide)
theorem frob69 : FrobClaim 5 F 69 R69 :=
  powerStepAt 5 F R68 R69 68 69 (by decide) frob68 p69_5
def R70 : Digits := (encodedSized 8 4 73 0x46cc01031148108a7035234e310204825850188181b11960020820c)
theorem u70 : PowerClaim 5 F R69 1 R69 := powOneStep 5 _ _
def r70_2 : Digits := (encodedSized 8 4 73 0x491c91200a31a4480d051370a0da40941b6802106434032812c46d2)
theorem p70_2 : PowerClaim 5 F R69 2 r70_2 := by
  exact mulStep 5 F R69 R69 r70_2 (encodedSized 8 4 72 0x8446898ca2cc6d86140c206228a48b0018a111c3020d465392330b) R69 8 1 1 2 (by decide) u70 u70 (by decide)
def r70_4 : Digits := (encodedSized 8 4 73 0x410484b6646402c048b80329329a8cb2c88424e0824818224250653)
theorem p70_4 : PowerClaim 5 F R69 4 r70_4 := by
  exact mulStep 5 F r70_2 r70_2 r70_4 (encodedSized 8 4 72 0x30360b69c2c828310020310840911b68328090c6e331c4418124e4) R69 8 2 2 4 (by decide) p70_2 p70_2 (by decide)
theorem p70_5 : PowerClaim 5 F R69 5 R70 := by
  exact mulStep 5 F r70_4 R69 R70 (encodedSized 8 4 72 0x4632a000951b25b49952190a0084e20580632c00026006d86e18d0) R69 8 4 1 5 (by decide) p70_4 u70 (by decide)
theorem frob70 : FrobClaim 5 F 70 R70 :=
  powerStepAt 5 F R69 R70 69 70 (by decide) frob69 p70_5
def R71 : Digits := (encodedSized 8 4 72 0x7198d28e18d30dc05c25a2822e246292209970450a0132da809683)
theorem u71 : PowerClaim 5 F R70 1 R70 := powOneStep 5 _ _
def r71_2 : Digits := (encodedSized 8 4 72 0x2442238d331a8028c010b7231024635242904d809202020c691893)
theorem p71_2 : PowerClaim 5 F R70 2 r71_2 := by
  exact mulStep 5 F R70 R70 r71_2 (encodedSized 8 4 72 0x2646822990c485401261b2206535082586186d00e17088098cb822) R70 8 1 1 2 (by decide) u71 u71 (by decide)
def r71_4 : Digits := (encodedSized 8 4 70 0x1880a7187202190c986172000b91346200c25a49c71b0988918da)
theorem p71_4 : PowerClaim 5 F R70 4 r71_4 := by
  exact mulStep 5 F r71_2 r71_2 r71_4 (encodedSized 8 4 70 0xc66146091a68b01405828325b4a151248351a9124086c07228cb) R70 8 2 2 4 (by decide) p71_2 p71_2 (by decide)
theorem p71_5 : PowerClaim 5 F R70 5 R71 := by
  exact mulStep 5 F r71_4 R70 R71 (encodedSized 8 4 69 0x271331469b00a51a7026e061228c84c8408a320845924a2d4888) R70 8 4 1 5 (by decide) p71_4 u71 (by decide)
theorem frob71 : FrobClaim 5 F 71 R71 :=
  powerStepAt 5 F R70 R71 70 71 (by decide) frob70 p71_5
def R72 : Digits := (encodedSized 8 4 73 0x22c94c24938540e20d88895108e401950361a0d225c518043604300)
theorem u72 : PowerClaim 5 F R71 1 R71 := powOneStep 5 _ _
def r72_2 : Digits := (encodedSized 8 4 72 0x8883199096488db12486480370244889c0d95200910498624e2408)
theorem p72_2 : PowerClaim 5 F R71 2 r72_2 := by
  exact mulStep 5 F R71 R71 r72_2 (encodedSized 8 4 70 0x2281b4e44040480e221a0db6887238d408b6d212420969211c209) R71 8 1 1 2 (by decide) u72 u72 (by decide)
def r72_4 : Digits := (encodedSized 8 4 73 0x25201116620430630a08c12dc70a6933240e05234048a384848c88b)
theorem p72_4 : PowerClaim 5 F R71 4 r72_4 := by
  exact mulStep 5 F r72_2 r72_2 r72_4 (encodedSized 8 4 70 0xb45904272150a8db05a4c39228dc2a46924a08238c972044028b) R71 8 2 2 4 (by decide) p72_2 p72_2 (by decide)
theorem p72_5 : PowerClaim 5 F R71 5 R72 := by
  exact mulStep 5 F r72_4 R71 R72 (encodedSized 8 4 71 0x4a0e011110841005260424052188a4c20016008894ca290682511) R71 8 4 1 5 (by decide) p72_4 u72 (by decide)
theorem frob72 : FrobClaim 5 F 72 R72 :=
  powerStepAt 5 F R71 R72 71 72 (by decide) frob71 p72_5
def R73 : Digits := (Digits.leaf [0, 1])
theorem u73 : PowerClaim 5 F R72 1 R72 := powOneStep 5 _ _
def r73_2 : Digits := (encodedSized 8 4 73 0x11008532a06d23093085242222c909880c6d10016c12c010150288c)
theorem p73_2 : PowerClaim 5 F R72 2 r73_2 := by
  exact mulStep 5 F R72 R72 r73_2 (encodedSized 8 4 72 0x89b84b04c4980036c80616a28a46640a48c170a20381a24191c20c) R72 8 1 1 2 (by decide) u73 u73 (by decide)
def r73_4 : Digits := (encodedSized 8 4 73 0x281a05a6a46d84042d930a49c20291b0630018da26265a28c6c0503)
theorem p73_4 : PowerClaim 5 F R72 4 r73_4 := by
  exact mulStep 5 F r73_2 r73_2 r73_4 (encodedSized 8 4 72 0x2890019124e38896906148e448c68450451a4c3018203498883052) R72 8 2 2 4 (by decide) p73_2 p73_2 (by decide)
theorem p73_5 : PowerClaim 5 F R72 5 R73 := by
  exact mulStep 5 F r73_4 R72 R73 (encodedSized 8 4 72 0x8d061c0180045112a06db2980e132185249a6935114db48189b8c8) R72 8 4 1 5 (by decide) p73_4 u73 (by decide)
theorem frob73 : FrobClaim 5 F 73 R73 :=
  powerStepAt 5 F R72 R73 72 73 (by decide) frob72 p73_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 4 73 0x488a01b69c70290411025064365a8d111a2a21092c92916c44616c2) (Digits.leaf [1, 2, 2, 2, 4]) (encoded 8 4 0x2559b5b8000003090d3263b327498926ec09c66328908a0e479b44a081) (encoded 4 4 0x118008000000000000000004000000000) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 73 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 73 (by decide) (by decide) (by decide) R73 frob73 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 36 at hle
  change d ∣ 73 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor182

namespace Factor183
def F : Digits := (encodedSized 16 2 22 0x13952572a5749a21020881)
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
def R2 : Digits := (encodedSized 16 2 21 0xa49472611177a0a196437)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 16 2 19 0x2188738636653963513)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf [8, 1]) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 2 21 0x2a883a228175914773844)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 16 0x43a4555646742165) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 2 21 0x5384144477235a3569066)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x24065031995) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 2 21 0x64919244a9679a6620900)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 2 20 0x3aa85470404a35a80443) R1 6 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x68877845294) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 2 21 0x342241a15a74691868593)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 2 21 0x335922900125074935318)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 2 20 0x100484221a8675a386a8) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 2 21 0x92596553758530a128426)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 2 20 0x9270081119860a87a213) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 2 21 0x87764403852a99194451a)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 2 20 0x2640a33691254243026a) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 2 21 0x129348426037659a6a728)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 2 20 0x9818713413684272a984) R2 6 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 2 20 0xa52934a1599653755219) R2 6 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 2 21 0x1622462a156597a960202)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 2 21 0x58a1411896924808a4299)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 2 20 0x980a0589591525430210) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 2 21 0x972a339603945a335831a)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 2 20 0x351842a52557332a3805) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 2 21 0x434309168569698921915)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 2 20 0x592225a47a84321a0823) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 2 21 0x1987386724005300055a3)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 2 20 0x5922a619687366256900) R3 6 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 2 20 0x30285255075676382a17) R3 6 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 2 21 0x87906a553661a84102100)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 2 21 0x83428932840401a540846)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 2 20 0x19479154a45418315819) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 2 21 0x1332706471095224294a5)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 2 20 0x9a6260347056500680a9) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 2 21 0x843511622045873463910)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 2 20 0x16738068689650503a5a) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 2 21 0x1a88644745218a5139758)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 2 20 0x94402828491677820443) R4 6 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 2 20 0x1200564aa1607a377935) R4 6 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 2 21 0x9880445483266286a959a)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 2 21 0xa651408736807388775a3)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 2 20 0x980942663a4576919638) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 2 21 0xa7762074a84a96534a129)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 2 20 0x17720812334277455630) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 2 21 0xa87060a354085900a1144)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 2 20 0x37444388004282372367) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 2 21 0xaa8143740a641262785a6)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 2 20 0x13a6035514559030978a) R5 6 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 2 20 0x395a14aa364092668851) R5 6 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 2 21 0x376a838320a44a3918198)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 2 21 0x353058888176803668191)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 2 20 0x407a27a67316a1205060) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 2 20 0xa3733a12226459a06876)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 2 20 0x938007a40186866a6476) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 2 21 0x5a0336779a5a2609900a6)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 2 19 0x22026832889624a681a) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 2 21 0xa79198178366058413599)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 2 20 0x33956256049573952455) R6 6 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 2 20 0x258333a53a050aa25615) R6 6 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 2 21 0x265583333621033556567)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 2 21 0x8821a72955aa451438747)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 2 20 0x943a8232268662270632) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 2 21 0x353a3a246057532a11636)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 2 20 0x9292a2a116267909426a) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 2 21 0x713176977063a55330450)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 2 20 0x9992a163a16a87253384) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 2 21 0x72a607a12093507102891)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 2 20 0x5a11409a407037a220aa) R7 6 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 2 20 0xa39076964225a7564411) R7 6 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 2 21 0x48a666960252178a51224)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 2 21 0x263173819016784a694a0)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 2 20 0x416060a9303558933a15) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 2 21 0x565223a640840a0534446)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 2 20 0x419635a3733704a52105) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 2 21 0x14a52492a0a1475043713)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 2 20 0xa1087474525777a93646) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 2 21 0x789a159a9650763333222)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 2 20 0x15148009554739659537) R8 6 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 2 20 0x354047a59a14069736aa) R8 6 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 2 21 0x47891569302234302669a)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 2 21 0x289494a516a848433a454)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 2 20 0x5577499858a703360631) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 2 21 0xa03079999511178206a71)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 2 20 0x4943689a384725166714) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 2 21 0x378a2997a991672063487)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 2 20 0x74411795068444640528) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 2 20 0x9a555a88a92030a2922a)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 2 20 0x944247017a11a4376376) R9 6 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 2 19 0x348769323808094a3a8) R9 6 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 2 21 0x9638aa5a916a463121634)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 2 21 0x9a9467143a3720a7a5103)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 2 20 0x580a8aa88077a1a50199) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 2 21 0x733623560454a8384509a)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 2 20 0x4385556060a3633400aa) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 2 20 0x3a6969505a770a0a6546)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 2 20 0x6a58a694879838220a76) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 2 21 0xa606343442872829a4492)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 2 18 0x900818787987261391) R10 6 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 2 20 0x775596162614069057a5) R10 6 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 2 21 0x547288505a90106592826)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 2 21 0x621315a03169877096909)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 2 20 0x488968697a45406a4617) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 2 21 0x95752549233a19924a226)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 2 20 0x34a3a605976052a12939) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 2 21 0x151990877491256291a28)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 2 20 0x4aa14385509551663765) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 2 21 0x6503768048012670559a2)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 2 20 0x178255993576a38768a7) R11 6 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 2 20 0xa7318409a9894a990662) R11 6 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 2 21 0x46433916174509119936a)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 2 21 0x8791056543a5776378a26)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 2 20 0x39a500967877247a7a28) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 2 20 0xa796a4a5153146310683)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 2 20 0x9803638569a709790150) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 2 21 0x133328348259479a57a58)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 2 19 0x62633254009179a232a) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 2 21 0x1332177962a3990247239)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 2 20 0x1381548224a5620a6700) R12 6 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 2 20 0x54a9046814155a827180) R12 6 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 2 21 0x277865851448a34027900)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 2 20 0x75956102671a95635128)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 2 20 0x50102848167309212294) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 2 21 0xa51169a026282a46403a0)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 2 18 0x507498270597571459) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 2 21 0x439106812088036648714)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 2 20 0x74a316400a155053a2a7) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 2 21 0x178873524a5141783aa77)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 2 20 0x5996a43513461548a469) R13 6 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 2 20 0x40995162092179351a34) R13 6 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 2 21 0x705140812a5345975605a)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 2 21 0xa89382324132a577672a0)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 2 20 0x454915a536a91999a110) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 2 21 0xa928aa343a631126a4228)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 2 20 0x13609093a95312491773) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 2 21 0x680aaa68484074a236321)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 2 20 0x96547601385878a4876a) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 2 21 0x754022937a927a9049612)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 2 20 0x3a753221744a6036710a) R14 6 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 2 20 0x3638587853260a371491) R14 6 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 2 20 0x315372a392a291908927)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 2 21 0x9a20383a9962930401217)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 2 20 0x574256286003296a6645) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 2 21 0x276783395592428122317)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 2 20 0x43361776363156466879) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 2 21 0x9807134a6a1992222aa17)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 2 20 0x37473291304476a87028) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 2 21 0x8913079872a4902616230)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 2 20 0x40602339213944494145) R15 6 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 2 20 0x151a2704696566967474) R15 6 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 2 20 0x819587a9228553a04801)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 2 21 0x373560709762413411393)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 2 18 0x9121728815a523aa32) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 2 21 0x84483a07847a84a94394a)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 2 20 0x9473565a95258826283a) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 2 21 0x86168297030909129a501)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 2 19 0x2373399891485484623) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 2 21 0xa08723131552038925837)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 2 20 0x9367538794a064461915) R16 6 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 2 19 0x8802696972263073634) R16 6 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 2 21 0x6201456a0134694103377)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 2 21 0x319167800550254245644)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 2 18 0x90949aa25613184698) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 2 21 0x1495532a5547854018058)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 2 20 0x9142a13405193758aa78) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 2 21 0x820136a050576821a1055)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 2 19 0x8980a8193568955a193) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 2 21 0x31342551923215a280232)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 2 20 0x95740473582a27686061) R17 6 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 2 19 0x258225233a4a3a4a936) R17 6 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 2 19 0x1159881616996aa3953)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 2 21 0x839760389394554605408)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 2 20 0x349008a4a224986a6418) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 2 20 0xa7111782718992497493)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 2 20 0x9a943764412923748696) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 2 21 0x2a59827aa330a07a2421a)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 2 19 0x53a202a337274382660) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 2 21 0x2699649850aa94579500a)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 2 20 0x460723a4476313a84442) R18 6 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 2 20 0x1418253661048a614821) R18 6 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 2 20 0x6013968945295167a2a8)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 2 21 0x7185580897a1695872295)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 1 16 0x1a56aa641102a104) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 2 21 0x8554232a12656a421a957)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 2 20 0x5a506448689730217277) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 2 21 0x35a40990489727917a814)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 2 18 0x80003404a355741716) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 2 21 0xaa8aa0960733974036032)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 2 20 0x936164a4a07045357633) R19 6 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 2 18 0xa1897a883091179139) R19 6 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (Digits.leaf [0, 1])
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 2 21 0x673879187168730140897)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 2 18 0x32107050448817a732) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 2 21 0x69927aa9257a84421624a)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 2 20 0x3994616913a723313286) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 2 21 0x6aa61446951387a1a1078)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 2 19 0x3182a29aa2105396606) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 2 21 0x988578153401621844680)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 2 20 0x313853374a596a0411a9) R20 6 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 2 19 0xa7142482a2956985980) R20 6 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 2 21 0x7a148792245433a933823) (encoded 16 1 0x7041a184a5a) (encoded 64 2 0x118414838b51358e91859365a6995944120821ca10a141) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 11 F 3 := by
  refine ⟨coprimeStep 11 3 F R3 (encodedSized 16 2 21 0x342241a15a74691868583) (encodedSized 16 2 21 0x16121300a447526090592) (encoded 16 2 0x32737816583a02450035) (encoded 32 3 0x4663292b3bd8fb1e6b580c03800000000000000000000000) (encoded 32 3 0x80000000000000000000100800402931cd9998b6218b38c00) frob3 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 11 F 7 := by
  refine ⟨coprimeStep 11 7 F R7 (encodedSized 16 2 21 0x376a838320a44a3918188) (encodedSized 16 2 21 0x500713803950a23453534) (encoded 16 2 0x41238116718016445369) (encoded 16 3 0x100100000010000100050010080000000000520) (encoded 16 3 0x1203403603230915406a30c509200816564612002) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 21 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 21 (by decide) (by decide) (by decide) R21 frob21 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 10 at hle
  change d ∣ 21 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he7 : d = 7
  · subst d; exact coprime7
  interval_cases d <;> norm_num at *
end Factor183
