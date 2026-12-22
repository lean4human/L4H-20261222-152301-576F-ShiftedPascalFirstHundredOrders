import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor73
def F : Digits := (encodedSized 8 3 51 0x432e411881164a50464326064204c494043424)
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
def R3 : Digits := (encodedSized 8 3 48 0x62241a89446005b2086936c162065a8d90da)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 3 49 0x288905021c5236415029085031216d9102609)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (Digits.leaf [1]) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 3 49 0x348362441009366386026225365b2db2a2454)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 3 47 0x10a69480945166271809b0a24e160c7098d3) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 24 0x6997090c030169a48a) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 3 48 0x8016538210081028c126344c3038c325231a)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 3 48 0x6e30233100098a49120936122910c94548e4)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 3 45 0x40988cb65141091a0dc48a69042244c210) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 3 50 0xb60c2902c062365a2633047030d991a849088)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 3 45 0x46612012d02238238520838d3062518084) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 3 47 0xe48e32d046390a70b2984033022520606e2) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 3 50 0x144190940936d26c40007030196116d0654313)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 3 50 0x2441149b2d308c6c952465906126444a0d271a)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 3 45 0x109021a4232d92ca7106a16530648da05b) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 3 50 0x1a0da4d28a44031110426d3091218062664018)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 3 49 0x152361c6840812cb2114e088b10849b90c201) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 3 47 0x9c8a271c0930e39236da81144c51346069b) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 3 50 0x1a9234e045c4cb11244448220c45171085b683)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 3 50 0x1b42088150c10325c90350930a6134216c94e1)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 3 49 0x42a21089102c920c85949a0504608c140c802) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 3 50 0x871484371990351b2a03016a189b60c88a09c)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 3 49 0x47216c90640c225250c85b25445890009b0d3) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 3 49 0x288b09c60b6d44006088a16c311a0cb404691) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 3 49 0x24108446e08525180218db2a30a120b681249)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 3 50 0xc12351a4cb62441080068991806048c050049)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 3 49 0x44446d321320905401b2010542644e0019222) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 3 50 0x110237016d385a41c2246536830d94421026c9)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 3 49 0x16d866480a5136882002cb8632412d920c060) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 3 49 0x148304005105c28c6806538040982db6c4603) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 3 48 0x4482096488038428592a328a2c22a2680400)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 3 50 0x1870c48950c61c2d105b6183138488596e1424)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 3 47 0x11a0a40641112e449280b89a50830470a2e3) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 3 50 0x1485061880486481130b8c20cb6484d8111453)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 3 49 0x404021030a65b72385370b4847084cc72169a) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 3 48 0x8a46904849212c480305a6d24c26a08d145a) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 3 49 0x250c29a1248545214cc81329b6594090cc6c4)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 3 50 0x1c80a1110888da7038cb12089c8028c8481014)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 3 45 0x48c870882240b70b2db0411086cb80329c) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 3 48 0x65440c2c868a2118d88822c06dc02280890c)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 3 49 0x48ca2634418ca70b81c4a184152186410b4d3) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 3 45 0x100061c4442823004e448c44c21230028c) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 3 50 0xb25b4237088994c82a44196610c322384b0ca)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 3 50 0xb24108329b4c00a04182c405349a6c02504d3)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 3 47 0x11b4a04cc7018cb64c04b6c34544ca492702) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 3 48 0x84a8503225084cc8a492311065129c308254)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 3 49 0x12e45194d100071a0e3301650084519900700) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 3 46 0x1824972485b289910652612462020600011) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 3 50 0x949c05a8d866128151861a25c721211209692)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 3 49 0x201124229284a9190e47180538616928a44dc)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 3 49 0x12e08e24c089151360b2108820dc453511060) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 3 50 0x102810c200a6c20438e44812d868464141c212)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 3 47 0x1038d869161910a20960b8e4894281314811) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 3 49 0x22902909012a32a04e44cb6d130c90b68105b) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 3 49 0x30a350c2644c30448926d90148d46536232c4)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 3 50 0x91130e200a6022435240a34c00c451c7220da)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 3 49 0x148b45364a0da0d10002c124b45960a443513) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 3 50 0xb60425c11905c09a8d989b31a65869360b098)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 3 49 0x14cb86145960281b0c82028186d1442121641) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 3 49 0x181b7086430090128d02818d44a30e47182c4) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 3 50 0x1928a924123411214808258458488623444514)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 3 50 0x246402249132db0c289c848441411224251724)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 3 47 0x1000115234c381c2600936804810110da50b) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 3 50 0x864991245104a6cc09231b4622e388c21a501)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 3 49 0x14818e086445091b09a5202dc05200065a6d8) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 3 48 0x6144da0a140329b41444a5096db2da1080d0) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 3 50 0x1950244004c7242d921c6da44b21a450801864)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 3 50 0x92e469489085165c48109890b0482da912920)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 3 49 0x42136dc6d30e411352271b42000064c4c0324) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 3 50 0x195015228840a09086d131328b44188a062018)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 3 49 0x14088e38e080471131031428c464841063458) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 3 49 0x42e48446621208912a24018838a38086a269c) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 3 50 0xa4cb8e22604640c10dc9185020e026264481c)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 3 50 0x980a5026890581030dc81321491410892045a)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 3 49 0x424900c6c24636d10194486db1192c2010481) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 3 50 0x82ca71089445a64348b2626d409900192381a)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 3 49 0x14484116108a029b20b3202824a306405b51b) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 3 49 0x32588106518d99084d140b61948a40a0c4111) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 3 50 0x236611210144410d451b2816a36da4c0709241)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 3 50 0x116d29088842025040da4a061144c8c1723408)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 3 49 0x180970c8da4c371084485a10204a0442c00dc) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 3 50 0x142630212c049b1148e208931989c4624614c9)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 3 49 0x48540990a285070921c6208928628a1663481) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 3 49 0x268a8146d089b8cb81888050a61a80b61280a) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 3 50 0x1b64a25b0d36c090b81b0110546e44e2519680)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 3 50 0x238814421202834d28238236525096898806c4)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 3 49 0x18186d10622402102140d991b89380b11a713) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 3 50 0xb05c1022e371a06421928471c8d125c0a16e1)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 3 49 0x18d290028a31809c20c09082165405b6d1820) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 3 49 0x40001228c48502cb6440e30626630d08c1454) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 3 49 0x130c8da40309c60a21985c2e28cc09b84c281)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 3 50 0x232d20086812046e244848365885080a0da0c8)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 3 49 0x46092d281391a64881492344a81421a04a688) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 3 49 0x18d90126e44424ca4590606e444c414612850)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 3 49 0x19116d944c0a08505022928a200b0a04da0d0) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 3 48 0x6034106da4e331c6c145c8224a12e26012e1) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 3 49 0x22db09422260900380102349a011648044652)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 3 50 0x84c25188027222238e32246c96220249136e2)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 3 47 0x516e020202040a69189c623899503123459) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 3 50 0x1c49a8914c032040924271a2e4880450458081)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 3 49 0x104328a01190364248c0d14c32a38d38e4292) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 3 48 0x6a43206cc04361a86441a6d320a72440b649) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 3 50 0x1024161b49c5232022814902cb02449a284650)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 3 50 0xa45b24270b69966182288b91a0e40a43230cc)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 3 47 0x1214e48c188c8592cc00025450c6d4453498) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 3 50 0x118524130c30c48da8c18502602c965a6532c8)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 3 49 0x18121038126888db9036638d945984a519924) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 3 48 0x91c25c6235002c971a0936a450248c45c2c0) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 3 49 0x30102d801b8801226e10cc2e3849041894463)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 3 50 0x844162141949924088990308184304266211c)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 3 49 0x40836934648806894193232db2806c4881664) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 3 50 0x2380c6c90822118db8cb2148db46469a509322)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 3 49 0x104b60311400829391346465a4e1859490121) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 3 49 0x32c804244025224008221c2c30236590c0313) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 3 50 0x128416146a18cb8516032638604d34e226020a)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 3 50 0x1b4d025a6d409b2c286284122211391c0940cc)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 3 47 0x10371a8e412368484a8da6a3258501711310) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 3 50 0x1c8d044a70408941c8d22602c28db2990d2891)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 3 49 0x471280a06301c30c00965424c40a6e00540e0) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 3 48 0x88010a51871c4e03096094594c80604124d4) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 3 50 0x84d950391b8249210a12d10c24e325c04a043)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 3 50 0xa45b6824616c88408434a311a88b6e08a2218)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 3 49 0x46d160208129365940a89991b2214c0259659) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 3 49 0x111051025140490b51c68a11a724920320253)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 3 49 0x18120c36110d43132508cc48340b2e285a8e3) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 3 48 0x48888a8593100c00e38d140309444c24044a) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 3 50 0xa6616e32248186604026c3618318243418224)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 3 50 0x135046cb0613000004dc0cc8125146222820a2)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 3 49 0x10448416ca44480151a4cb6d971a30051c20b) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 3 50 0x1932385b69285862300a2918518112c86d1284)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 3 49 0x441c2d18836e48a340c0d00944cc90b241320) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 3 49 0x32e40e13004a22124980648c180408c40b8d2) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 3 50 0x101004e14926218530914448e0248448052040)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 3 50 0x84410d070a8e24828526644a320b0c928c250)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 3 49 0x188b71949204b0cb6909189020c429328350c) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 3 50 0x108594ca6c42600042036406528006a32c42e4)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 3 49 0x104b7084232c10da70b6144100607146c0304) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 3 49 0x291331b11a44b84c4dc4c02826608938d4924) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 3 50 0x1481c70b0508602428c885300148b2520506c2)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 3 50 0x2409468824b30891c7200c32d30e201289421b)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 3 49 0x40d400381084c8d16d40440ca6218c46d0403) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 3 49 0x151389a20028c41b0a46989208c4213614811)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 3 49 0x14e36621188c808b21b8584a44d369c261712) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 3 48 0x51460984c90201a8da8e484c0946218c431a) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 3 50 0x2069c21308245305a4898c82846d32038c9681)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 3 50 0x108d80c48e428b70b0822da4d10a2621223840)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 3 49 0x42002c386111b71c00a1082028615180a1821) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 3 50 0x1450371009361b48b88010c244009458640201)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 3 49 0x411c00b4816880492214228820a149971b461) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 3 49 0x424446044052300350365051c4c08cb8da6cc) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 3 48 0x6112a18d32d064a10c2cc12128a801088098)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 3 50 0x1c3099242a070c04c48a0a23210822a24cc008)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 3 49 0x104289b6d98882192a189951a6024c4241714) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 3 50 0x1025c8580542245182d404c81a410001644710)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 3 49 0x480b2cc0990489094049104d381c44b0a1450) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 3 49 0x30442191190d920241c0484d86208d1243288) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 3 50 0x144434238892092414ca65448b691903123493)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 3 50 0x1c4a380a45b45c6d171809402360b88b2516c2)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 3 45 0x40138826922246e38594e03038a001885a) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 3 50 0xb70871b5108a26d46429220946840d34cc6cb)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 3 49 0x48506419112e464431240b7038da90c6d2114) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 3 47 0xe291b4ca2dc29a85121a08850c70b40b8c3) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 3 50 0x931a7115104d921a41920b7133030c84e36a3)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 3 50 0x123192414a12828610249190940c21000e0102)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 3 49 0x429b20c40b90a4002c040b8e02a08424016c3) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 3 50 0xb0ca0d82936d95197108c48e20e31116e0893)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 3 49 0x465150384004a6a40240144e22840800838dc) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 3 49 0x20ca60852430120c80b2096a32a408c45c4dc) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 3 50 0x1800a8433194128842237018888234db2e1262)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 3 50 0x114e47221010986db8cc8602a188488921b80a)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 3 49 0x141889a89b00b92171c20c0d96d22448816e3) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 3 50 0x94500d851005a05905205850c89b90a4a284b)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 3 49 0x488420c4406130e34d385231070c44c21989c) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 3 49 0x144c50371964808c3004196588006d149368b) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 3 50 0x248935220204626cc0004142884538e2002694)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 3 50 0x218120926910d289408c12384891a0c94e4704)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 3 49 0x40c80c80592da60b0d944491910228b253220) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 3 50 0x232446c90912d86e22828d260a70024304124c)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 3 49 0x16196cb70800a4da69c0032a23030234a145b) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 3 49 0x28a39104e264485a2d431b888614122484119) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 3 50 0x120239032c38cc81249150a6c2614212641714)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 3 50 0x1971849164b81c6928c34a12848c385b2d24c2)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 3 49 0x140b6d21034cb40c10b30c2c40088210a2419) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 3 50 0x2085849030905450941c0c08e04d00d32ca282)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 3 49 0x42991196934918dc88c6213048884d16ca2d3) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 3 49 0x132469085b6094504544836d96942c96cc211) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (encodedSized 8 3 50 0x80546c986221a6212cc30824a84164c118240)
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 3 49 0x46a261c70805431b80a2d24212d30e28e2242)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 3 49 0x469008c84381948909a60469c602259484299) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 3 50 0x199180d985346132488b80a91b51400320a293)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 3 47 0x6224a2932c800c20971209145989944901c) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 3 49 0x168c24489c8a300b9120432440e040388071b) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
def R35 : Digits := (encodedSized 8 3 49 0x150365880a1020590e4308319622123893460)
theorem u35 : PowerClaim 5 F R34 1 R34 := powOneStep 5 _ _
def r35_2 : Digits := (encodedSized 8 3 50 0x1a0634499090047240040932cb01c2a3121318)
theorem p35_2 : PowerClaim 5 F R34 2 r35_2 := by
  exact mulStep 5 F R34 R34 r35_2 (encodedSized 8 3 49 0x10888516010c292208929906209b6c2111058) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 8 3 50 0x1425c4c189a8512a44812a42c10906644a3624)
theorem p35_4 : PowerClaim 5 F R34 4 r35_4 := by
  exact mulStep 5 F r35_2 r35_2 r35_4 (encodedSized 8 3 49 0x448b4238c94430139022095208638536c2244) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
theorem p35_5 : PowerClaim 5 F R34 5 R35 := by
  exact mulStep 5 F r35_4 R34 R35 (encodedSized 8 3 49 0x28218626824428228d16a10c20e32110212e0) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
theorem frob35 : FrobClaim 5 F 35 R35 :=
  powerStepAt 5 F R34 R35 34 35 (by decide) frob34 p35_5
def R36 : Digits := (encodedSized 8 3 50 0x214490524d451840148a5205212dc00b400059)
theorem u36 : PowerClaim 5 F R35 1 R35 := powOneStep 5 _ _
def r36_2 : Digits := (encodedSized 8 3 50 0x108e426045b1107046586e02c111185106201a)
theorem p36_2 : PowerClaim 5 F R35 2 r36_2 := by
  exact mulStep 5 F R35 R35 r36_2 (encodedSized 8 3 47 0x646e469428308946401c7232c36132806ca) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 8 3 50 0x1a48865a8dc8d420c902302448480283210224)
theorem p36_4 : PowerClaim 5 F R35 4 r36_4 := by
  exact mulStep 5 F r36_2 r36_2 r36_4 (encodedSized 8 3 49 0x411b22011805245b65986110a6db4da524510) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
theorem p36_5 : PowerClaim 5 F R35 5 R36 := by
  exact mulStep 5 F r36_4 R35 R36 (encodedSized 8 3 48 0x6e27011026c460a80c2ca8e1858312509009) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
theorem frob36 : FrobClaim 5 F 36 R36 :=
  powerStepAt 5 F R35 R36 35 36 (by decide) frob35 p36_5
def R37 : Digits := (encodedSized 8 3 50 0x194d021049b9189229237021100ca50c888010)
theorem u37 : PowerClaim 5 F R36 1 R36 := powOneStep 5 _ _
def r37_2 : Digits := (encodedSized 8 3 49 0x231b44270a8cb4e1851652812511621264202)
theorem p37_2 : PowerClaim 5 F R36 2 r37_2 := by
  exact mulStep 5 F R36 R36 r37_2 (encodedSized 8 3 49 0x171130a9098da0d231b8c441b2512ca4e1259) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 8 3 50 0x2481921c2830c88e30e170865185371144c8e1)
theorem p37_4 : PowerClaim 5 F R36 4 r37_4 := by
  exact mulStep 5 F r37_2 r37_2 r37_4 (encodedSized 8 3 47 0x1208d920326392048481b00a2446d9518652) R36 7 2 2 4 (by decide) p37_2 p37_2 (by decide)
theorem p37_5 : PowerClaim 5 F R36 5 R37 := by
  exact mulStep 5 F r37_4 R36 R37 (encodedSized 8 3 49 0x10000218dc69a5038a28e125840461c68a6cc) R36 7 4 1 5 (by decide) p37_4 u37 (by decide)
theorem frob37 : FrobClaim 5 F 37 R37 :=
  powerStepAt 5 F R36 R37 36 37 (by decide) frob36 p37_5
def R38 : Digits := (encodedSized 8 3 50 0x991209450872204426468105821c48869c802)
theorem u38 : PowerClaim 5 F R37 1 R37 := powOneStep 5 _ _
def r38_2 : Digits := (encodedSized 8 3 50 0x1a44a0c36890806148818420438a20c1020082)
theorem p38_2 : PowerClaim 5 F R37 2 r38_2 := by
  exact mulStep 5 F R37 R37 r38_2 (encodedSized 8 3 49 0x42412908634888482d08894508c408844381a) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 8 3 48 0x6a250b2d10c49124036838a04c98000104c1)
theorem p38_4 : PowerClaim 5 F R37 4 r38_4 := by
  exact mulStep 5 F r38_2 r38_2 r38_4 (encodedSized 8 3 49 0x452351941c64831c21924341425c20224489a) R37 7 2 2 4 (by decide) p38_2 p38_2 (by decide)
theorem p38_5 : PowerClaim 5 F R37 5 R38 := by
  exact mulStep 5 F r38_4 R37 R38 (encodedSized 8 3 47 0x1234d15124496e40444484c18546536d870a) R37 7 4 1 5 (by decide) p38_4 u38 (by decide)
theorem frob38 : FrobClaim 5 F 38 R38 :=
  powerStepAt 5 F R37 R38 37 38 (by decide) frob37 p38_5
def R39 : Digits := (encodedSized 8 3 50 0x85022cb8011243234db4526018982d0261890)
theorem u39 : PowerClaim 5 F R38 1 R38 := powOneStep 5 _ _
def r39_2 : Digits := (encodedSized 8 3 50 0x1261220242488a80801449c10382261b00c813)
theorem p39_2 : PowerClaim 5 F R38 2 r39_2 := by
  exact mulStep 5 F R38 R38 r39_2 (encodedSized 8 3 49 0x146048960910870a8e482261c85b44130289c) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 8 3 50 0x1c0d18582d089909161884b09409c24842128b)
theorem p39_4 : PowerClaim 5 F R38 4 r39_4 := by
  exact mulStep 5 F r39_2 r39_2 r39_4 (encodedSized 8 3 49 0x472000a6890629186414d88502544996114c4) R38 7 2 2 4 (by decide) p39_2 p39_2 (by decide)
theorem p39_5 : PowerClaim 5 F R38 5 R39 := by
  exact mulStep 5 F r39_4 R38 R39 (encodedSized 8 3 49 0x349061a22128b0624820e390008b8d144928c) R38 7 4 1 5 (by decide) p39_4 u39 (by decide)
theorem frob39 : FrobClaim 5 F 39 R39 :=
  powerStepAt 5 F R38 R39 38 39 (by decide) frob38 p39_5
def R40 : Digits := (encodedSized 8 3 50 0x2460c86465362069028481c80a1005234e3099)
theorem u40 : PowerClaim 5 F R39 1 R39 := powOneStep 5 _ _
def r40_2 : Digits := (encodedSized 8 3 50 0x1a4520436cc81040310b20489b2826a3109501)
theorem p40_2 : PowerClaim 5 F R39 2 r40_2 := by
  exact mulStep 5 F R39 R39 r40_2 (encodedSized 8 3 49 0x10538238090106994d10c16c968b08b31a061) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 8 3 50 0x144c928445862008164420a2186028940114db)
theorem p40_4 : PowerClaim 5 F R39 4 r40_4 := by
  exact mulStep 5 F r40_2 r40_2 r40_4 (encodedSized 8 3 49 0x452420105340802084b0100036610a02d370a) R39 7 2 2 4 (by decide) p40_2 p40_2 (by decide)
theorem p40_5 : PowerClaim 5 F R39 5 R40 := by
  exact mulStep 5 F r40_4 R39 R40 (encodedSized 8 3 49 0x28018dc6d18ca2640c26526434e46c831c909) R39 7 4 1 5 (by decide) p40_4 u40 (by decide)
theorem frob40 : FrobClaim 5 F 40 R40 :=
  powerStepAt 5 F R39 R40 39 40 (by decide) frob39 p40_5
def R41 : Digits := (encodedSized 8 3 50 0xb64908b71121305188a2136400cb8d8721318)
theorem u41 : PowerClaim 5 F R40 1 R40 := powOneStep 5 _ _
def r41_2 : Digits := (encodedSized 8 3 50 0x132d16646d392248c61861c8c390c8884c2822)
theorem p41_2 : PowerClaim 5 F R40 2 r41_2 := by
  exact mulStep 5 F R40 R40 r41_2 (encodedSized 8 3 49 0x149148440c6836190cc72431829a642600811) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 8 3 49 0x44132a34d93022403001134a04818a30cb888)
theorem p41_4 : PowerClaim 5 F R40 4 r41_4 := by
  exact mulStep 5 F r41_2 r41_2 r41_4 (encodedSized 8 3 49 0x445804324c41940c1026641014989038c16a1) R40 7 2 2 4 (by decide) p41_2 p41_2 (by decide)
theorem p41_5 : PowerClaim 5 F R40 5 R41 := by
  exact mulStep 5 F r41_4 R40 R41 (encodedSized 8 3 48 0x31130101c51300a40101325c64944b4e4490) R40 7 4 1 5 (by decide) p41_4 u41 (by decide)
theorem frob41 : FrobClaim 5 F 41 R41 :=
  powerStepAt 5 F R40 R41 40 41 (by decide) frob40 p41_5
def R42 : Digits := (encodedSized 8 3 50 0x148896491022613120924006d02096490644a4)
theorem u42 : PowerClaim 5 F R41 1 R41 := powOneStep 5 _ _
def r42_2 : Digits := (encodedSized 8 3 50 0x1248c04184385350c61086388c2108d968b4e4)
theorem p42_2 : PowerClaim 5 F R41 2 r42_2 := by
  exact mulStep 5 F R41 R41 r42_2 (encodedSized 8 3 49 0x128a4a24802548110430202d40d3040621504) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 8 3 50 0x1a3048442999120581109205242134180c84a3)
theorem p42_4 : PowerClaim 5 F R41 4 r42_4 := by
  exact mulStep 5 F r42_2 r42_2 r42_4 (encodedSized 8 3 49 0x46198018e131a4088502006a00804db01b882) R41 7 2 2 4 (by decide) p42_2 p42_2 (by decide)
theorem p42_5 : PowerClaim 5 F R41 5 R42 := by
  exact mulStep 5 F r42_4 R41 R42 (encodedSized 8 3 49 0x328410111324b92209b04000302100b84c68c) R41 7 4 1 5 (by decide) p42_4 u42 (by decide)
theorem frob42 : FrobClaim 5 F 42 R42 :=
  powerStepAt 5 F R41 R42 41 42 (by decide) frob41 p42_5
def R43 : Digits := (encodedSized 8 3 50 0xc6204210c88840993112c912126262410288a)
theorem u43 : PowerClaim 5 F R42 1 R42 := powOneStep 5 _ _
def r43_2 : Digits := (encodedSized 8 3 50 0x126235044097224e44c85188c912408a8c8422)
theorem p43_2 : PowerClaim 5 F R42 2 r43_2 := by
  exact mulStep 5 F R42 R42 r43_2 (encodedSized 8 3 49 0x421b0244492600506630a12c164431889b089) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 8 3 50 0x102a084a69c0e4308460701280652083051490)
theorem p43_4 : PowerClaim 5 F R42 4 r43_4 := by
  exact mulStep 5 F r43_2 r43_2 r43_4 (encodedSized 8 3 49 0x472345a28c4544a06638234a308b420513041) R42 7 2 2 4 (by decide) p43_2 p43_2 (by decide)
theorem p43_5 : PowerClaim 5 F R42 5 R43 := by
  exact mulStep 5 F r43_4 R42 R43 (encodedSized 8 3 49 0x46e361a61b4c45220592c40c281245921a60a) R42 7 4 1 5 (by decide) p43_4 u43 (by decide)
theorem frob43 : FrobClaim 5 F 43 R43 :=
  powerStepAt 5 F R42 R43 42 43 (by decide) frob42 p43_5
def R44 : Digits := (encodedSized 8 3 50 0x1a61c4d06024486034a0493853710240242324)
theorem u44 : PowerClaim 5 F R43 1 R43 := powOneStep 5 _ _
def r44_2 : Digits := (encodedSized 8 3 50 0xc64a85190a0920937140002ca0e001b61880b)
theorem p44_2 : PowerClaim 5 F R43 2 r44_2 := by
  exact mulStep 5 F R43 R43 r44_2 (encodedSized 8 3 49 0x172471b04245c6c42108112223244090a48dc) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 8 3 50 0xc48a41b45c69c11a2896a04dc8d04cb85b602)
theorem p44_4 : PowerClaim 5 F R43 4 r44_4 := by
  exact mulStep 5 F r44_2 r44_2 r44_4 (encodedSized 8 3 49 0x17097148188e04016588c005a6446992044cb) R43 7 2 2 4 (by decide) p44_2 p44_2 (by decide)
theorem p44_5 : PowerClaim 5 F R43 5 R44 := by
  exact mulStep 5 F r44_4 R43 R44 (encodedSized 8 3 49 0x16d431a8ca4040410526612cb60a0e231c8d0) R43 7 4 1 5 (by decide) p44_4 u44 (by decide)
theorem frob44 : FrobClaim 5 F 44 R44 :=
  powerStepAt 5 F R43 R44 43 44 (by decide) frob43 p44_5
def R45 : Digits := (encodedSized 8 3 50 0x136626e38d36d88921200529112c4722088000)
theorem u45 : PowerClaim 5 F R44 1 R44 := powOneStep 5 _ _
def r45_2 : Digits := (encodedSized 8 3 50 0x228c10898d270911060b90468a2a4084902422)
theorem p45_2 : PowerClaim 5 F R44 2 r45_2 := by
  exact mulStep 5 F R44 R44 r45_2 (encodedSized 8 3 49 0x44136616e245a5088404e13225146a0094649) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 8 3 50 0x139036584ca4036e05088814e440292120c0c2)
theorem p45_4 : PowerClaim 5 F R44 4 r45_4 := by
  exact mulStep 5 F r45_2 r45_2 r45_4 (encodedSized 8 3 49 0x12c881b30c0824180088c225008c62030c44b) R44 7 2 2 4 (by decide) p45_2 p45_2 (by decide)
theorem p45_5 : PowerClaim 5 F R44 5 R45 := by
  exact mulStep 5 F r45_4 R44 R45 (encodedSized 8 3 49 0x16625138192180e141864c8488606934a4002) R44 7 4 1 5 (by decide) p45_4 u45 (by decide)
theorem frob45 : FrobClaim 5 F 45 R45 :=
  powerStepAt 5 F R44 R45 44 45 (by decide) frob44 p45_5
def R46 : Digits := (encodedSized 8 3 49 0x360891286328060286309c6c82008598e3843)
theorem u46 : PowerClaim 5 F R45 1 R45 := powOneStep 5 _ _
def r46_2 : Digits := (encodedSized 8 3 47 0xcb6408a46622916c96e16638194904a34a4)
theorem p46_2 : PowerClaim 5 F R45 2 r46_2 := by
  exact mulStep 5 F R45 R45 r46_2 (encodedSized 8 3 49 0x451025368824444a61084a84b2ca91368a684) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 8 3 50 0x1b5207034cb81845108b00a2e37028634600cb)
theorem p46_4 : PowerClaim 5 F R45 4 r46_4 := by
  exact mulStep 5 F r46_2 r46_2 r46_4 (encodedSized 8 3 43 0x10a49929271c41b80492041442464b712) R45 7 2 2 4 (by decide) p46_2 p46_2 (by decide)
theorem p46_5 : PowerClaim 5 F R45 5 R46 := by
  exact mulStep 5 F r46_4 R45 R46 (encodedSized 8 3 49 0x11012600518247090d04c16842e044c2c0313) R45 7 4 1 5 (by decide) p46_4 u46 (by decide)
theorem frob46 : FrobClaim 5 F 46 R46 :=
  powerStepAt 5 F R45 R46 45 46 (by decide) frob45 p46_5
def R47 : Digits := (encodedSized 8 3 50 0x1b8226cc60326470948c2c26e3721321892918)
theorem u47 : PowerClaim 5 F R46 1 R46 := powOneStep 5 _ _
def r47_2 : Digits := (encodedSized 8 3 50 0x1850a8a20848490816201098a161929b6590db)
theorem p47_2 : PowerClaim 5 F R46 2 r47_2 := by
  exact mulStep 5 F R46 R46 r47_2 (encodedSized 8 3 47 0x11a61a6995222c00a44100826800e06d92e4) R46 7 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 8 3 50 0xb6808a110884900985b4c162260a243650708)
theorem p47_4 : PowerClaim 5 F R46 4 r47_4 := by
  exact mulStep 5 F r47_2 r47_2 r47_4 (encodedSized 8 3 49 0x40035231130cb2040618db2438414184a0411) R46 7 2 2 4 (by decide) p47_2 p47_2 (by decide)
theorem p47_5 : PowerClaim 5 F R46 5 R47 := by
  exact mulStep 5 F r47_4 R46 R47 (encodedSized 8 3 48 0x6a231986045a70c88908c2c848364000a480) R46 7 4 1 5 (by decide) p47_4 u47 (by decide)
theorem frob47 : FrobClaim 5 F 47 R47 :=
  powerStepAt 5 F R46 R47 46 47 (by decide) frob46 p47_5
def R48 : Digits := (encodedSized 8 3 50 0x824445280a8a189c2048994041234dc41b444)
theorem u48 : PowerClaim 5 F R47 1 R47 := powOneStep 5 _ _
def r48_2 : Digits := (encodedSized 8 3 50 0x1220b31925c52029929b31848a010903249200)
theorem p48_2 : PowerClaim 5 F R47 2 r48_2 := by
  exact mulStep 5 F R47 R47 r48_2 (encodedSized 8 3 49 0x464a5008942a271320c66211380b8d04e0240) R47 7 1 1 2 (by decide) u48 u48 (by decide)
def r48_4 : Digits := (encodedSized 8 3 50 0x236e30c331c3096c029c52488961c8c161b294)
theorem p48_4 : PowerClaim 5 F R47 4 r48_4 := by
  exact mulStep 5 F r48_2 r48_2 r48_4 (encodedSized 8 3 49 0x464a4242220130938844018c26d244c06111c) R47 7 2 2 4 (by decide) p48_2 p48_2 (by decide)
theorem p48_5 : PowerClaim 5 F R47 5 R48 := by
  exact mulStep 5 F r48_4 R47 R48 (encodedSized 8 3 49 0x22c382051c49082332151a10330b404289024) R47 7 4 1 5 (by decide) p48_4 u48 (by decide)
theorem frob48 : FrobClaim 5 F 48 R48 :=
  powerStepAt 5 F R47 R48 47 48 (by decide) frob47 p48_5
def R49 : Digits := (encodedSized 8 3 50 0xb8896d122365c6d25110441110908947236a4)
theorem u49 : PowerClaim 5 F R48 1 R48 := powOneStep 5 _ _
def r49_2 : Digits := (encodedSized 8 3 50 0x182c89010109131246d1893051253450089444)
theorem p49_2 : PowerClaim 5 F R48 2 r49_2 := by
  exact mulStep 5 F R48 R48 r49_2 (encodedSized 8 3 49 0x110981864160a90b50b6042a489206009b253) R48 7 1 1 2 (by decide) u49 u49 (by decide)
def r49_4 : Digits := (encodedSized 8 3 49 0x24c370302071828104080301071972100a203)
theorem p49_4 : PowerClaim 5 F R48 4 r49_4 := by
  exact mulStep 5 F r49_2 r49_2 r49_4 (encodedSized 8 3 49 0x41239112645146da6521226403216e024811a) R48 7 2 2 4 (by decide) p49_2 p49_2 (by decide)
theorem p49_5 : PowerClaim 5 F R48 5 R49 := by
  exact mulStep 5 F r49_4 R48 R49 (encodedSized 8 3 48 0x4a16c88992818d20c445871264928c921092) R48 7 4 1 5 (by decide) p49_4 u49 (by decide)
theorem frob49 : FrobClaim 5 F 49 R49 :=
  powerStepAt 5 F R48 R49 48 49 (by decide) frob48 p49_5
def R50 : Digits := (Digits.leaf [0, 1])
theorem u50 : PowerClaim 5 F R49 1 R49 := powOneStep 5 _ _
def r50_2 : Digits := (encodedSized 8 3 50 0x1b4dc52429b8482dc6c331a2034a31246226c1)
theorem p50_2 : PowerClaim 5 F R49 2 r50_2 := by
  exact mulStep 5 F R49 R49 r50_2 (encodedSized 8 3 49 0x13242d332001a8cc8224ca0e16618819010d8) R49 7 1 1 2 (by decide) u50 u50 (by decide)
def r50_4 : Digits := (encodedSized 8 3 49 0x32116615220d885008c88121a4e06436cc489)
theorem p50_4 : PowerClaim 5 F R49 4 r50_4 := by
  exact mulStep 5 F r50_2 r50_2 r50_4 (encodedSized 8 3 49 0x471384b0884e28046134e325c05089c2ca208) R49 7 2 2 4 (by decide) p50_2 p50_2 (by decide)
theorem p50_5 : PowerClaim 5 F R49 5 R50 := by
  exact mulStep 5 F r50_4 R49 R50 (encodedSized 8 3 48 0x60c0e061185b4cc6808828e0222711889511) R49 7 4 1 5 (by decide) p50_4 u50 (by decide)
theorem frob50 : FrobClaim 5 F 50 R50 :=
  powerStepAt 5 F R49 R50 49 50 (by decide) frob49 p50_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 3 50 0xb8c99222e100b21450281c64c0c404a4e40a4) (Digits.leaf [1, 3, 1, 3, 1]) (encoded 8 3 0x4514e804300b68aa810484802022cc648005401) (encoded 4 2 0x80800002400) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 26 0x8000000000000000020) (encodedSized 8 3 50 0x133036d964c49b4416004c48cc1196036c2721) (encoded 8 2 0x261948280b31c24c501) (encoded 32 4 0x1108a529926524ee4b1cf75612ace538ce2e8c1af935d0741b1941ec835d17b9ac634d14256b52ca61148310001) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 5 F 5 := by
  refine ⟨coprimeStep 5 5 F R5 (encodedSized 8 3 50 0x144190940936d26c40007030196116d065430b) (encodedSized 8 3 47 0x11851a8e249c65a52369046350081485b85a) (encoded 8 3 0x1a26225141065b51904204310b3226942a0) (encoded 4 4 0x800000000000000000000000000000000100008100024) (encoded 32 4 0x904010c0218c23198e8425482ad6439567529a973548694eb3208a4210e6258b639668a8eb320e240c6149087380e029c0308000200232082018001) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 5 F 10 := by
  refine ⟨coprimeStep 5 10 F R10 (encodedSized 8 3 50 0xb25b4237088994c82a44196610c322384b0c2) (encodedSized 8 3 50 0x888181050300a7080d09006e40a04a085449b) (encoded 8 3 0x16810c161b2420e08a269a0898216010418e0) (encoded 8 4 0x9008000408000ac20322800008000000000000000000000180000000000000000016d0) (encoded 16 4 0x1000200132120402402300000200000545700147b75a77a3a34a7a6b7932882348093a7442875c651131437631000001) frob10 (by decide) (by decide)⟩
theorem coprime25 : FrobCoprime 5 F 25 := by
  refine ⟨coprimeStep 5 25 F R25 (encodedSized 8 3 50 0x101004e14926218530914448e0248448052060) (encodedSized 8 3 49 0x184c24b8d06c949142465c9122d42a4610721) (encoded 8 3 0x4c84e212305222266191285931829c6518c1) (encoded 16 4 0x110350134323370011300360516930050000300030530720590000600060305114301202610002746612533421112001) (encoded 16 4 0x1002000000000000300020000000002003104042101002001002083074205020000000010000300000000000000000100) frob25 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 50 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 50 (by decide) (by decide) (by decide) R50 frob50 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 25 at hle
  change d ∣ 50 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he25 : d = 25
  · subst d; exact coprime25
  interval_cases d <;> norm_num at *
end Factor73

namespace Factor74
def F : Digits := (encodedSized 32 2 24 0xc1eb588a1285a26340282cc21c0ca)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 17 F 0 R0 := rootStep 17 _
def R1 : Digits := (encodedSized 2 2 18 0x20000)
theorem u1 : PowerClaim 17 F R0 1 R0 := powOneStep 17 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 17 F R0 2 r1_2 := by
  exact mulStep 17 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 17 F R0 4 r1_4 := by
  exact mulStep 17 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 5 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_8 : Digits := (encodedSized 2 1 9 0x100)
theorem p1_8 : PowerClaim 17 F R0 8 r1_8 := by
  exact mulStep 17 F r1_4 r1_4 r1_8 (Digits.leaf []) R0 5 4 4 8 (by decide) p1_4 p1_4 (by decide)
def r1_16 : Digits := (encodedSized 2 2 17 0x10000)
theorem p1_16 : PowerClaim 17 F R0 16 r1_16 := by
  exact mulStep 17 F r1_8 r1_8 r1_16 (Digits.leaf []) R0 5 8 8 16 (by decide) p1_8 p1_8 (by decide)
theorem p1_17 : PowerClaim 17 F R0 17 R1 := by
  exact mulStep 17 F r1_16 R0 R1 (Digits.leaf []) R0 5 16 1 17 (by decide) p1_16 u1 (by decide)
theorem frob1 : FrobClaim 17 F 1 R1 :=
  powerStepAt 17 F R0 R1 0 1 (by decide) frob0 p1_17
def R2 : Digits := (encodedSized 32 2 23 0x31483306903e0e31de1638217814f)
theorem u2 : PowerClaim 17 F R1 1 R1 := powOneStep 17 _ _
def r2_2 : Digits := (encodedSized 32 2 23 0x28701246f81d6363ca46818e1a8e4)
theorem p2_2 : PowerClaim 17 F R1 2 r2_2 := by
  exact mulStep 17 F R1 R1 r2_2 (encodedSized 16 1 12 0x113bc5443b63) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 32 2 23 0x40e2199438106574049388b032482)
theorem p2_4 : PowerClaim 17 F R1 4 r2_4 := by
  exact mulStep 17 F r2_2 r2_2 r2_4 (encodedSized 32 2 22 0x1e74adc8721850312f2c1874a86f) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_8 : Digits := (encodedSized 16 2 23 0x1b60c0b874cb19f6081b2c3)
theorem p2_8 : PowerClaim 17 F R1 8 r2_8 := by
  exact mulStep 17 F r2_4 r2_4 r2_8 (encodedSized 32 2 22 0x24009ef3818c6c0c53bd0b4b40c) R1 6 4 4 8 (by decide) p2_4 p2_4 (by decide)
def r2_16 : Digits := (encodedSized 32 2 23 0x2d031054c818824b50919c0571d87)
theorem p2_16 : PowerClaim 17 F R1 16 r2_16 := by
  exact mulStep 17 F r2_8 r2_8 r2_16 (encodedSized 16 2 22 0x1652c4f197895959ff15c7) R1 6 8 8 16 (by decide) p2_8 p2_8 (by decide)
theorem p2_17 : PowerClaim 17 F R1 17 R2 := by
  exact mulStep 17 F r2_16 R1 R2 (encodedSized 16 2 17 0xb2aebeeec48cd1d57) R1 6 16 1 17 (by decide) p2_16 u2 (by decide)
theorem frob2 : FrobClaim 17 F 2 R2 :=
  powerStepAt 17 F R1 R2 1 2 (by decide) frob1 p2_17
def R3 : Digits := (encodedSized 32 2 23 0x142a1c1a93b5a5310aa235e039d6f)
theorem u3 : PowerClaim 17 F R2 1 R2 := powOneStep 17 _ _
def r3_2 : Digits := (encodedSized 32 2 23 0x3ca80a82e030d060d44811ae601ce)
theorem p3_2 : PowerClaim 17 F R2 2 r3_2 := by
  exact mulStep 17 F R2 R2 r3_2 (encodedSized 32 2 22 0x10a628422348719a097a97009c50) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 32 2 23 0x408a4ac8e684a50b9c500d6b5ad2f)
theorem p3_4 : PowerClaim 17 F R2 4 r3_4 := by
  exact mulStep 17 F r3_2 r3_2 r3_4 (encodedSized 32 2 22 0x81108495b06b20a0c500a00a8ad) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_8 : Digits := (encodedSized 32 2 23 0x160852121399e322c6c4b48f525ee)
theorem p3_8 : PowerClaim 17 F R2 8 r3_8 := by
  exact mulStep 17 F r3_4 r3_4 r3_8 (encodedSized 32 2 22 0x2a42ca2791a20b40c335c710890) R2 6 4 4 8 (by decide) p3_4 p3_4 (by decide)
def r3_16 : Digits := (encodedSized 32 2 23 0x24cb60dca6352a8198761ce1385e2)
theorem p3_16 : PowerClaim 17 F R2 16 r3_16 := by
  exact mulStep 17 F r3_8 r3_8 r3_16 (encodedSized 32 2 22 0x10f5098a081043082e1b0cb4b850) R2 6 8 8 16 (by decide) p3_8 p3_8 (by decide)
theorem p3_17 : PowerClaim 17 F R2 17 R3 := by
  exact mulStep 17 F r3_16 R2 R3 (encodedSized 32 2 22 0xcf140ea6ae0b3020830dc4815ca) R2 6 16 1 17 (by decide) p3_16 u3 (by decide)
theorem frob3 : FrobClaim 17 F 3 R3 :=
  powerStepAt 17 F R2 R3 2 3 (by decide) frob2 p3_17
def R4 : Digits := (encodedSized 32 2 23 0x10645994c19c867052d4416e19d29)
theorem u4 : PowerClaim 17 F R3 1 R3 := powOneStep 17 _ _
def r4_2 : Digits := (encodedSized 32 2 23 0x2448121d0725e90894e40e01521a0)
theorem p4_2 : PowerClaim 17 F R3 2 r4_2 := by
  exact mulStep 17 F R3 R3 r4_2 (encodedSized 32 2 22 0x101839255b808411cd008467810e) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 32 2 23 0x40248804619c8784066356b43450)
theorem p4_4 : PowerClaim 17 F R3 4 r4_4 := by
  exact mulStep 17 F r4_2 r4_2 r4_4 (encodedSized 16 2 22 0xdf2855e4234db33f19e9dc) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_8 : Digits := (encodedSized 32 2 22 0x1c6841cb12d0359c233ada66158d)
theorem p4_8 : PowerClaim 17 F R3 8 r4_8 := by
  exact mulStep 17 F r4_4 r4_4 r4_8 (encodedSized 32 2 22 0x213c20b83de9391a078dee1c149) R3 6 4 4 8 (by decide) p4_4 p4_4 (by decide)
def r4_16 : Digits := (encodedSized 32 2 23 0xd0371de530de510c851818a83dca)
theorem p4_16 : PowerClaim 17 F R3 16 r4_16 := by
  exact mulStep 17 F r4_8 r4_8 r4_16 (encodedSized 32 2 20 0x49e0a4bc4c3a1691a9c1100e4) R3 6 8 8 16 (by decide) p4_8 p4_8 (by decide)
theorem p4_17 : PowerClaim 17 F R3 17 R4 := by
  exact mulStep 17 F r4_16 R3 R4 (encodedSized 32 2 22 0x1e72c070805a7038c77008e3b0e9) R3 6 16 1 17 (by decide) p4_16 u4 (by decide)
theorem frob4 : FrobClaim 17 F 4 R4 :=
  powerStepAt 17 F R3 R4 3 4 (by decide) frob3 p4_17
def R5 : Digits := (encodedSized 32 2 23 0x417071d4e7b4023a4b0628c3329c5)
theorem u5 : PowerClaim 17 F R4 1 R4 := powOneStep 17 _ _
def r5_2 : Digits := (encodedSized 32 2 23 0x312d8194e725e3335f00a0e06a02b)
theorem p5_2 : PowerClaim 17 F R4 2 r5_2 := by
  exact mulStep 17 F R4 R4 r5_2 (encodedSized 32 2 22 0x2065a8aa2bccf32586435c039c07) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 32 2 23 0x148c00d6f2b0844b107739e9340d0)
theorem p5_4 : PowerClaim 17 F R4 4 r5_4 := by
  exact mulStep 17 F r5_2 r5_2 r5_4 (encodedSized 16 2 22 0x834d8850fbb7bcca8d9de2) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_8 : Digits := (encodedSized 16 2 23 0x1f7c3336e99ffada79541bd)
theorem p5_8 : PowerClaim 17 F R4 8 r5_8 := by
  exact mulStep 17 F r5_4 r5_4 r5_8 (encodedSized 32 2 22 0x10e6bceb5060e18c4f289c43bd69) R4 6 4 4 8 (by decide) p5_4 p5_4 (by decide)
def r5_16 : Digits := (encodedSized 32 2 23 0xc0f00121230eb691a00b10d828a8)
theorem p5_16 : PowerClaim 17 F R4 16 r5_16 := by
  exact mulStep 17 F r5_8 r5_8 r5_16 (encodedSized 16 2 22 0x1e0d86930c1a19ceadf7db) R4 6 8 8 16 (by decide) p5_8 p5_8 (by decide)
theorem p5_17 : PowerClaim 17 F R4 17 R5 := by
  exact mulStep 17 F r5_16 R4 R5 (encodedSized 32 2 22 0x18478c67310c582c052904a58d25) R4 6 16 1 17 (by decide) p5_16 u5 (by decide)
theorem frob5 : FrobClaim 17 F 5 R5 :=
  powerStepAt 17 F R4 R5 4 5 (by decide) frob4 p5_17
def R6 : Digits := (encodedSized 32 2 23 0x1da13200f794a2508c8499ae62209)
theorem u6 : PowerClaim 17 F R5 1 R5 := powOneStep 17 _ _
def r6_2 : Digits := (encodedSized 32 2 23 0x11ac6bcaa5a8cc218a009180640c1)
theorem p6_2 : PowerClaim 17 F R5 2 r6_2 := by
  exact mulStep 17 F R5 R5 r6_2 (encodedSized 32 2 22 0x2d10542490ca7be09285e282dd0) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 2 23 0x5b78d1ef9b63f81659734f2)
theorem p6_4 : PowerClaim 17 F R5 4 r6_4 := by
  exact mulStep 17 F r6_2 r6_2 r6_4 (encodedSized 32 2 22 0x2014b4818110b4c0ab480ec63d85) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_8 : Digits := (encodedSized 16 2 22 0x333f90c0c63783fc97f970)
theorem p6_8 : PowerClaim 17 F R5 8 r6_8 := by
  exact mulStep 17 F r6_4 r6_4 r6_8 (encodedSized 32 2 22 0x1101286d139a553e0d391c358c4e) R5 6 4 4 8 (by decide) p6_4 p6_4 (by decide)
def r6_16 : Digits := (encodedSized 16 2 23 0x9df95587e4f8b344f9b6f1b)
theorem p6_16 : PowerClaim 17 F R5 16 r6_16 := by
  exact mulStep 17 F r6_8 r6_8 r6_16 (encodedSized 32 2 20 0x4a8901190c3ada2790b071cc4) R5 6 8 8 16 (by decide) p6_8 p6_8 (by decide)
theorem p6_17 : PowerClaim 17 F R5 17 R6 := by
  exact mulStep 17 F r6_16 R5 R6 (encodedSized 32 2 22 0x10940c608352819c65438e739028) R5 6 16 1 17 (by decide) p6_16 u6 (by decide)
theorem frob6 : FrobClaim 17 F 6 R6 :=
  powerStepAt 17 F R5 R6 5 6 (by decide) frob5 p6_17
def R7 : Digits := (encodedSized 32 2 23 0x1cc3225704916021990714cb215c2)
theorem u7 : PowerClaim 17 F R6 1 R6 := powOneStep 17 _ _
def r7_2 : Digits := (encodedSized 32 2 23 0xd6c631c65860661e063b00a10d21)
theorem p7_2 : PowerClaim 17 F R6 2 r7_2 := by
  exact mulStep 17 F R6 R6 r7_2 (encodedSized 32 2 22 0x1ea10608205e40054d2c02b82c28) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 2 23 0x3bf53794336178990423040)
theorem p7_4 : PowerClaim 17 F R6 4 r7_4 := by
  exact mulStep 17 F r7_2 r7_2 r7_4 (encodedSized 32 2 22 0x1277284181ca402dea42ca14ac2c) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_8 : Digits := (encodedSized 32 2 23 0x2c47640ad1b102731500c0c881dc5)
theorem p7_8 : PowerClaim 17 F R6 8 r7_8 := by
  exact mulStep 17 F r7_4 r7_4 r7_8 (encodedSized 32 2 22 0x127784847c18e4106a440ce30488) R6 6 4 4 8 (by decide) p7_4 p7_4 (by decide)
def r7_16 : Digits := (encodedSized 32 2 23 0x5226b5a8711e3194cd64150509b0)
theorem p7_16 : PowerClaim 17 F R6 16 r7_16 := by
  exact mulStep 17 F r7_8 r7_8 r7_16 (encodedSized 32 2 22 0x4c224d07a9700290a39cad6ac86) R6 6 8 8 16 (by decide) p7_8 p7_8 (by decide)
theorem p7_17 : PowerClaim 17 F R6 17 R7 := by
  exact mulStep 17 F r7_16 R6 R7 (encodedSized 16 2 22 0x7f88483db2ef5a99564584) R6 6 16 1 17 (by decide) p7_16 u7 (by decide)
theorem frob7 : FrobClaim 17 F 7 R7 :=
  powerStepAt 17 F R6 R7 6 7 (by decide) frob6 p7_17
def R8 : Digits := (encodedSized 32 2 23 0x340f2b8251ad45321435416b039cd)
theorem u8 : PowerClaim 17 F R7 1 R7 := powOneStep 17 _ _
def r8_2 : Digits := (encodedSized 16 2 23 0xd7a9eebf6ce53bc8d309a7c)
theorem p8_2 : PowerClaim 17 F R7 2 r8_2 := by
  exact mulStep 17 F R7 R7 r8_2 (encodedSized 32 2 22 0x1ee1a5e0040ae3a96d7312a3c066) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 32 2 23 0x112513d0e0343084061495b000c6a)
theorem p8_4 : PowerClaim 17 F R7 4 r8_4 := by
  exact mulStep 17 F r8_2 r8_2 r8_4 (encodedSized 32 2 22 0x20b62ca65b12f634c6235505a04a) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_8 : Digits := (encodedSized 32 2 23 0x8102190a5a8c80b9685a1ee59184)
theorem p8_8 : PowerClaim 17 F R7 8 r8_8 := by
  exact mulStep 17 F r8_4 r8_4 r8_8 (encodedSized 32 2 22 0x20319c4073c430a469121ca235cd) R7 6 4 4 8 (by decide) p8_4 p8_4 (by decide)
def r8_16 : Digits := (encodedSized 32 2 23 0x24ed540cf6bcc573d647b9ac03d0c)
theorem p8_16 : PowerClaim 17 F R7 16 r8_16 := by
  exact mulStep 17 F r8_8 r8_8 r8_16 (encodedSized 32 2 22 0x84415257a6020120f62970191ce) R7 6 8 8 16 (by decide) p8_8 p8_8 (by decide)
theorem p8_17 : PowerClaim 17 F R7 17 R8 := by
  exact mulStep 17 F r8_16 R7 R8 (encodedSized 32 2 22 0x18d51c8400dad0a44a4410858a0d) R7 6 16 1 17 (by decide) p8_16 u8 (by decide)
theorem frob8 : FrobClaim 17 F 8 R8 :=
  powerStepAt 17 F R7 R8 7 8 (by decide) frob7 p8_17
def R9 : Digits := (encodedSized 32 2 23 0x3de931c6a1098c004cb3c00f7a5e6)
theorem u9 : PowerClaim 17 F R8 1 R8 := powOneStep 17 _ _
def r9_2 : Digits := (encodedSized 32 2 23 0x4047018a508c340cc0801c34894a)
theorem p9_2 : PowerClaim 17 F R8 2 r9_2 := by
  exact mulStep 17 F R8 R8 r9_2 (encodedSized 32 2 22 0x2106c0e02b8b030e0c104043c204) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 32 2 22 0x1ef6b9057ac2a69d3083c4413e0d)
theorem p9_4 : PowerClaim 17 F R8 4 r9_4 := by
  exact mulStep 17 F r9_2 r9_2 r9_4 (encodedSized 32 2 22 0x215b5864908b794077042281087) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_8 : Digits := (encodedSized 16 2 23 0xb40b852ab85561d5c2232ce)
theorem p9_8 : PowerClaim 17 F R8 8 r9_8 := by
  exact mulStep 17 F r9_4 r9_4 r9_8 (encodedSized 32 2 20 0x230ce8388c53dc20902e29d27) R8 6 4 4 8 (by decide) p9_4 p9_4 (by decide)
def r9_16 : Digits := (encodedSized 32 2 23 0x246e184014082e4220c2c1e043543)
theorem p9_16 : PowerClaim 17 F R8 16 r9_16 := by
  exact mulStep 17 F r9_8 r9_8 r9_16 (encodedSized 32 2 22 0x4540209125267908b6b4ad60864) R8 6 8 8 16 (by decide) p9_8 p9_8 (by decide)
theorem p9_17 : PowerClaim 17 F R8 17 R9 := by
  exact mulStep 17 F r9_16 R8 R9 (encodedSized 16 2 22 0xf3aed02f7b324e7d8af6b5) R8 6 16 1 17 (by decide) p9_16 u9 (by decide)
theorem frob9 : FrobClaim 17 F 9 R9 :=
  powerStepAt 17 F R8 R9 8 9 (by decide) frob8 p9_17
def R10 : Digits := (encodedSized 16 2 23 0x8975be1648ad59279f5432e)
theorem u10 : PowerClaim 17 F R9 1 R9 := powOneStep 17 _ _
def r10_2 : Digits := (encodedSized 32 2 23 0x1c4f53060518882c202410835a4e5)
theorem p10_2 : PowerClaim 17 F R9 2 r10_2 := by
  exact mulStep 17 F R9 R9 r10_2 (encodedSized 32 2 22 0x8c2a92442890410cc391413c14f) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 2 23 0x6e39f624316708a4f61f42d)
theorem p10_4 : PowerClaim 17 F R9 4 r10_4 := by
  exact mulStep 17 F r10_2 r10_2 r10_4 (encodedSized 32 2 22 0x1e97818632d7000dce12cc252048) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_8 : Digits := (encodedSized 32 2 23 0x92a8400b4acc64184d399cc2384c)
theorem p10_8 : PowerClaim 17 F R9 8 r10_8 := by
  exact mulStep 17 F r10_4 r10_4 r10_8 (encodedSized 32 2 22 0x407bca41c18e0000c7814f1900e) R9 6 4 4 8 (by decide) p10_4 p10_4 (by decide)
def r10_16 : Digits := (encodedSized 32 2 23 0xcce58024010406c10b40d488106a)
theorem p10_16 : PowerClaim 17 F R9 16 r10_16 := by
  exact mulStep 17 F r10_8 r10_8 r10_16 (encodedSized 32 2 22 0x8681ce5718a40b5b02192d3a8ea) R9 6 8 8 16 (by decide) p10_8 p10_8 (by decide)
theorem p10_17 : PowerClaim 17 F R9 17 R10 := by
  exact mulStep 17 F r10_16 R9 R10 (encodedSized 32 2 22 0x16a121422818082d224aca2428a8) R9 6 16 1 17 (by decide) p10_16 u10 (by decide)
theorem frob10 : FrobClaim 17 F 10 R10 :=
  powerStepAt 17 F R9 R10 9 10 (by decide) frob9 p10_17
def R11 : Digits := (encodedSized 16 2 22 0xef71230834368bfd44b712)
theorem u11 : PowerClaim 17 F R10 1 R10 := powOneStep 17 _ _
def r11_2 : Digits := (encodedSized 16 2 23 0x201d809bc836b7011098cb6)
theorem p11_2 : PowerClaim 17 F R10 2 r11_2 := by
  exact mulStep 17 F R10 R10 r11_2 (encodedSized 16 2 22 0xd42513dddc46f6ca3cbf52) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 32 2 23 0x25aa5b525010a80910e705b05c0a1)
theorem p11_4 : PowerClaim 17 F R10 4 r11_4 := by
  exact mulStep 17 F r11_2 r11_2 r11_4 (encodedSized 32 2 22 0x8483d276a92f12c50584650c1cc) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_8 : Digits := (encodedSized 32 2 23 0x1ca35ac8a7bc26788850a44b51210)
theorem p11_8 : PowerClaim 17 F R10 8 r11_8 := by
  exact mulStep 17 F r11_4 r11_4 r11_8 (encodedSized 16 2 22 0xd9a3a8eeff58b491cd8f27) R10 6 4 4 8 (by decide) p11_4 p11_4 (by decide)
def r11_16 : Digits := (encodedSized 16 2 23 0x5a34c7106adcbc1dd437e71)
theorem p11_16 : PowerClaim 17 F R10 16 r11_16 := by
  exact mulStep 17 F r11_8 r11_8 r11_16 (encodedSized 32 2 22 0x1e0639467ad06128f0438c169500) R10 6 8 8 16 (by decide) p11_8 p11_8 (by decide)
theorem p11_17 : PowerClaim 17 F R10 17 R11 := by
  exact mulStep 17 F r11_16 R10 R11 (encodedSized 16 2 22 0x6c3db91c4a3ba5af88b108) R10 6 16 1 17 (by decide) p11_16 u11 (by decide)
theorem frob11 : FrobClaim 17 F 11 R11 :=
  powerStepAt 17 F R10 R11 10 11 (by decide) frob10 p11_17
def R12 : Digits := (encodedSized 32 2 23 0x2c2c5bd43089211a0ab6000931130)
theorem u12 : PowerClaim 17 F R11 1 R11 := powOneStep 17 _ _
def r12_2 : Digits := (encodedSized 32 2 23 0x408370ce669a0e2002173d2f4ace7)
theorem p12_2 : PowerClaim 17 F R11 2 r12_2 := by
  exact mulStep 17 F R11 R11 r12_2 (encodedSized 32 2 20 0x4902c3360f4b0817a8874bccf) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 32 2 23 0x41aa02da01c0831360173d0028580)
theorem p12_4 : PowerClaim 17 F R11 4 r12_4 := by
  exact mulStep 17 F r12_2 r12_2 r12_4 (encodedSized 16 2 22 0x1a5aec6656b61d164b446a) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_8 : Digits := (encodedSized 32 2 23 0x198d211ac80586712084bca430403)
theorem p12_8 : PowerClaim 17 F R11 8 r12_8 := by
  exact mulStep 17 F r12_4 r12_4 r12_8 (encodedSized 16 2 22 0x197212fa2e7e759b840b8f) R11 6 4 4 8 (by decide) p12_4 p12_4 (by decide)
def r12_16 : Digits := (encodedSized 16 2 23 0xa272c91bbf3307204de2aa8)
theorem p12_16 : PowerClaim 17 F R11 16 r12_16 := by
  exact mulStep 17 F r12_8 r12_8 r12_16 (encodedSized 32 2 22 0x4a42444540cf4ac21289e928c4c) R11 6 8 8 16 (by decide) p12_8 p12_8 (by decide)
theorem p12_17 : PowerClaim 17 F R11 17 R12 := by
  exact mulStep 17 F r12_16 R11 R12 (encodedSized 16 2 21 0x4cef0c639125f1d5d3470) R11 6 16 1 17 (by decide) p12_16 u12 (by decide)
theorem frob12 : FrobClaim 17 F 12 R12 :=
  powerStepAt 17 F R11 R12 11 12 (by decide) frob11 p12_17
def R13 : Digits := (encodedSized 32 2 23 0x194a2a0a46202c2958e1b1c583489)
theorem u13 : PowerClaim 17 F R12 1 R12 := powOneStep 17 _ _
def r13_2 : Digits := (encodedSized 32 2 23 0x14ac218cf540204052240cca4b92b)
theorem p13_2 : PowerClaim 17 F R12 2 r13_2 := by
  exact mulStep 17 F R12 R12 r13_2 (encodedSized 32 2 22 0x4721c90224631850d2bc6829070) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 2 23 0x67362da76cf6e28c3b8e874)
theorem p13_4 : PowerClaim 17 F R12 4 r13_4 := by
  exact mulStep 17 F r13_2 r13_2 r13_4 (encodedSized 32 2 22 0x1077c0cd000246b82330c2b6890a) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_8 : Digits := (encodedSized 32 2 23 0x3ce52c0a22a4aa2a1c6100c872889)
theorem p13_8 : PowerClaim 17 F R12 8 r13_8 := by
  exact mulStep 17 F r13_4 r13_4 r13_8 (encodedSized 32 2 22 0x412b8ce1010a6ada0740ca61210) R12 6 4 4 8 (by decide) p13_4 p13_4 (by decide)
def r13_16 : Digits := (encodedSized 32 2 22 0x2100b464719093182a82c8e540e0)
theorem p13_16 : PowerClaim 17 F R12 16 r13_16 := by
  exact mulStep 17 F r13_8 r13_8 r13_16 (encodedSized 16 2 22 0x4ad5ad878f26d2f57d3833) R12 6 8 8 16 (by decide) p13_8 p13_8 (by decide)
theorem p13_17 : PowerClaim 17 F R12 17 R13 := by
  exact mulStep 17 F r13_16 R12 R13 (encodedSized 32 2 21 0x6591a23218b6054d030d070d6b) R12 6 16 1 17 (by decide) p13_16 u13 (by decide)
theorem frob13 : FrobClaim 17 F 13 R13 :=
  powerStepAt 17 F R12 R13 12 13 (by decide) frob12 p13_17
def R14 : Digits := (encodedSized 32 2 23 0x112160d90280e831c444b46e71160)
theorem u14 : PowerClaim 17 F R13 1 R13 := powOneStep 17 _ _
def r14_2 : Digits := (encodedSized 32 2 23 0x90e5bca74a4081802f4ae0d51166)
theorem p14_2 : PowerClaim 17 F R13 2 r14_2 := by
  exact mulStep 17 F R13 R13 r14_2 (encodedSized 32 2 22 0x433314d8152a6986303d81234b0) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 32 2 23 0x24cf62103310291bd0e699004ad30)
theorem p14_4 : PowerClaim 17 F R13 4 r14_4 := by
  exact mulStep 17 F r14_2 r14_2 r14_4 (encodedSized 16 2 22 0x42b1f95489f07bf8026962) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_8 : Digits := (encodedSized 16 2 23 0x74be627ad8e70407dd2c66d)
theorem p14_8 : PowerClaim 17 F R13 8 r14_8 := by
  exact mulStep 17 F r14_4 r14_4 r14_8 (encodedSized 32 2 22 0x1a25b52728905499e780d4870209) R13 6 4 4 8 (by decide) p14_4 p14_4 (by decide)
def r14_16 : Digits := (encodedSized 32 2 23 0x41880856c088e52814c3aca3780e5)
theorem p14_16 : PowerClaim 17 F R13 16 r14_16 := by
  exact mulStep 17 F r14_8 r14_8 r14_16 (encodedSized 32 2 22 0x1e381465285037a604314a43904d) R13 6 8 8 16 (by decide) p14_8 p14_8 (by decide)
theorem p14_17 : PowerClaim 17 F R13 17 R14 := by
  exact mulStep 17 F r14_16 R13 R14 (encodedSized 32 2 22 0x16578ca38180b224020a00b041ad) R13 6 16 1 17 (by decide) p14_16 u14 (by decide)
theorem frob14 : FrobClaim 17 F 14 R14 :=
  powerStepAt 17 F R13 R14 13 14 (by decide) frob13 p14_17
def R15 : Digits := (encodedSized 32 2 23 0x300b68563684c47398f2080e53470)
theorem u15 : PowerClaim 17 F R14 1 R14 := powOneStep 17 _ _
def r15_2 : Digits := (encodedSized 32 2 23 0x470099063ae0e030eb3890739c00)
theorem p15_2 : PowerClaim 17 F R14 2 r15_2 := by
  exact mulStep 17 F R14 R14 r15_2 (encodedSized 32 2 22 0x2032810b30186610c022d042a000) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 32 2 23 0x54228db0228c06a8803bdac4392c)
theorem p15_4 : PowerClaim 17 F R14 4 r15_4 := by
  exact mulStep 17 F r15_2 r15_2 r15_4 (encodedSized 32 2 22 0x2783d874a8a948de018d8b21929) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_8 : Digits := (encodedSized 16 2 23 0x6de5290659eaa5e62149d2f)
theorem p15_8 : PowerClaim 17 F R14 8 r15_8 := by
  exact mulStep 17 F r15_4 r15_4 r15_8 (encodedSized 16 2 22 0x148474f3514c75844a8ae1) R14 6 4 4 8 (by decide) p15_4 p15_4 (by decide)
def r15_16 : Digits := (encodedSized 32 2 23 0x25057b0447a209691880114a2192a)
theorem p15_16 : PowerClaim 17 F R14 16 r15_16 := by
  exact mulStep 17 F r15_8 r15_8 r15_16 (encodedSized 32 2 22 0x45328ce4b4a6289e2818e70960d) R14 6 8 8 16 (by decide) p15_8 p15_8 (by decide)
theorem p15_17 : PowerClaim 17 F R14 17 R15 := by
  exact mulStep 17 F r15_16 R14 R15 (encodedSized 32 2 22 0x4d80d601be0932c093288c4298c) R14 6 16 1 17 (by decide) p15_16 u15 (by decide)
theorem frob15 : FrobClaim 17 F 15 R15 :=
  powerStepAt 17 F R14 R15 14 15 (by decide) frob14 p15_17
def R16 : Digits := (encodedSized 16 2 23 0xa9b73375199efd2bc347c61)
theorem u16 : PowerClaim 17 F R15 1 R15 := powOneStep 17 _ _
def r16_2 : Digits := (encodedSized 32 2 23 0x3949080a34b82604166501ab08949)
theorem p16_2 : PowerClaim 17 F R15 2 r16_2 := by
  exact mulStep 17 F R15 R15 r16_2 (encodedSized 32 2 22 0x10880442490885b8813b1b042ca6) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 32 2 23 0x3d673ba0a190305990a3394c60604)
theorem p16_4 : PowerClaim 17 F R15 4 r16_4 := by
  exact mulStep 17 F r16_2 r16_2 r16_4 (encodedSized 16 2 22 0x90d3e092c508b679169266) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_8 : Digits := (encodedSized 32 2 23 0x2847519c5205b02a4e9389e519809)
theorem p16_8 : PowerClaim 17 F R15 8 r16_8 := by
  exact mulStep 17 F r16_4 r16_4 r16_8 (encodedSized 32 2 22 0x8b531c5005021944a5182418550) R15 6 4 4 8 (by decide) p16_4 p16_4 (by decide)
def r16_16 : Digits := (encodedSized 32 2 23 0x54f0b46e41d0f2840f0c1851a401)
theorem p16_16 : PowerClaim 17 F R15 16 r16_16 := by
  exact mulStep 17 F r16_8 r16_8 r16_16 (encodedSized 32 2 22 0x1e442d4841440618b029a0b20448) R15 6 8 8 16 (by decide) p16_8 p16_8 (by decide)
theorem p16_17 : PowerClaim 17 F R15 17 R16 := by
  exact mulStep 17 F r16_16 R15 R16 (encodedSized 32 2 22 0x18d388cc139f0681eb389aa0952a) R15 6 16 1 17 (by decide) p16_16 u16 (by decide)
theorem frob16 : FrobClaim 17 F 16 R16 :=
  powerStepAt 17 F R15 R16 15 16 (by decide) frob15 p16_17
def R17 : Digits := (encodedSized 32 2 23 0x31c45c022594e11994c21469699cb)
theorem u17 : PowerClaim 17 F R16 1 R16 := powOneStep 17 _ _
def r17_2 : Digits := (encodedSized 32 2 23 0x116d3b00a0400e5892e219ed6c1ac)
theorem p17_2 : PowerClaim 17 F R16 2 r17_2 := by
  exact mulStep 17 F R16 R16 r17_2 (encodedSized 32 2 22 0x1e88044c6b42b69c8d0952d220c4) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 32 2 23 0x1422421c533c8a098ef835881b907)
theorem p17_4 : PowerClaim 17 F R16 4 r17_4 := by
  exact mulStep 17 F r17_2 r17_2 r17_4 (encodedSized 32 2 22 0x2022118b7acc77accb1a60003dac) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_8 : Digits := (encodedSized 32 2 23 0x10ea5b170616004356c730a36144a)
theorem p17_8 : PowerClaim 17 F R16 8 r17_8 := by
  exact mulStep 17 F r17_4 r17_4 r17_8 (encodedSized 32 2 22 0x1012096d8360479ca60214b59129) R16 6 4 4 8 (by decide) p17_4 p17_4 (by decide)
def r17_16 : Digits := (encodedSized 32 2 22 0xf01b4c638d000a5243060b31da9)
theorem p17_16 : PowerClaim 17 F R16 16 r17_16 := by
  exact mulStep 17 F r17_8 r17_8 r17_16 (encodedSized 32 2 22 0x204610a939c0f331895c20683844) R16 6 8 8 16 (by decide) p17_8 p17_8 (by decide)
theorem p17_17 : PowerClaim 17 F R16 17 R17 := by
  exact mulStep 17 F r17_16 R16 R17 (encodedSized 16 2 21 0x244fb72b8d67b55c59e1a) R16 6 16 1 17 (by decide) p17_16 u17 (by decide)
theorem frob17 : FrobClaim 17 F 17 R17 :=
  powerStepAt 17 F R16 R17 16 17 (by decide) frob16 p17_17
def R18 : Digits := (encodedSized 32 2 23 0x3920110075846b49ca683c6331527)
theorem u18 : PowerClaim 17 F R17 1 R17 := powOneStep 17 _ _
def r18_2 : Digits := (encodedSized 16 2 23 0x7b621121dc8b85709363ff3)
theorem p18_2 : PowerClaim 17 F R17 2 r18_2 := by
  exact mulStep 17 F R17 R17 r18_2 (encodedSized 32 2 22 0x104334c71158c42c498392203d65) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 32 2 23 0x25840b86d094e4438083ad703b58d)
theorem p18_4 : PowerClaim 17 F R17 4 r18_4 := by
  exact mulStep 17 F r18_2 r18_2 r18_4 (encodedSized 32 2 22 0x1f0698c10ac2482ca0521216bcc3) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_8 : Digits := (encodedSized 32 2 23 0x24ca7888a630af3b810514a509980)
theorem p18_8 : PowerClaim 17 F R17 8 r18_8 := by
  exact mulStep 17 F r18_4 r18_4 r18_8 (encodedSized 32 2 22 0x1a86420d38c8b09c2361c4e68d45) R17 6 4 4 8 (by decide) p18_4 p18_4 (by decide)
def r18_16 : Digits := (encodedSized 32 2 23 0x1c25418a584201515a068dc22a545)
theorem p18_16 : PowerClaim 17 F R17 16 r18_16 := by
  exact mulStep 17 F r18_8 r18_8 r18_16 (encodedSized 16 2 22 0xd262c9cbd46275084d1c18) R17 6 8 8 16 (by decide) p18_8 p18_8 (by decide)
theorem p18_17 : PowerClaim 17 F R17 17 R18 := by
  exact mulStep 17 F r18_16 R17 R18 (encodedSized 32 2 22 0x2072948238c876c14911de11906f) R17 6 16 1 17 (by decide) p18_16 u18 (by decide)
theorem frob18 : FrobClaim 17 F 18 R18 :=
  powerStepAt 17 F R17 R18 17 18 (by decide) frob17 p18_17
def R19 : Digits := (encodedSized 16 2 23 0x70baf76f3754a4cc434abb2)
theorem u19 : PowerClaim 17 F R18 1 R18 := powOneStep 17 _ _
def r19_2 : Digits := (encodedSized 32 2 23 0x601184c8799c0408503c1810344a)
theorem p19_2 : PowerClaim 17 F R18 2 r19_2 := by
  exact mulStep 17 F R18 R18 r19_2 (encodedSized 32 2 22 0x1261998d6a10a52d305946d208e9) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 32 2 23 0x46b80d6a7240419845795eb4bdc0)
theorem p19_4 : PowerClaim 17 F R18 4 r19_4 := by
  exact mulStep 17 F r19_2 r19_2 r19_4 (encodedSized 32 2 22 0x3023005588e05840c20d8f7b80a) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_8 : Digits := (encodedSized 32 2 23 0x5e413c0a5ad2d5b8f060a0e089e3)
theorem p19_8 : PowerClaim 17 F R18 8 r19_8 := by
  exact mulStep 17 F r19_4 r19_4 r19_8 (encodedSized 32 2 22 0x27316016200c730205aa09501ef) R18 6 4 4 8 (by decide) p19_4 p19_4 (by decide)
def r19_16 : Digits := (encodedSized 32 2 23 0x14a6430a64b90e0c06e6118f511e9)
theorem p19_16 : PowerClaim 17 F R18 16 r19_16 := by
  exact mulStep 17 F r19_8 r19_8 r19_16 (encodedSized 32 2 22 0x2e5c1ad308e559c8d3bce503200) R18 6 8 8 16 (by decide) p19_8 p19_8 (by decide)
theorem p19_17 : PowerClaim 17 F R18 17 R19 := by
  exact mulStep 17 F r19_16 R18 R19 (encodedSized 32 2 22 0x4f625c922de860606410e17a8a1) R18 6 16 1 17 (by decide) p19_16 u19 (by decide)
theorem frob19 : FrobClaim 17 F 19 R19 :=
  powerStepAt 17 F R18 R19 18 19 (by decide) frob18 p19_17
def R20 : Digits := (encodedSized 32 2 23 0x2ccd3a1b01b842739226106443d2c)
theorem u20 : PowerClaim 17 F R19 1 R19 := powOneStep 17 _ _
def r20_2 : Digits := (encodedSized 32 2 23 0x2063224ea54100289630050113ca6)
theorem p20_2 : PowerClaim 17 F R19 2 r20_2 := by
  exact mulStep 17 F R19 R19 r20_2 (encodedSized 32 2 22 0x1ef601101920d1252d721815906a) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 32 2 23 0x1da169042341a169c87409834a54d)
theorem p20_4 : PowerClaim 17 F R19 4 r20_4 := by
  exact mulStep 17 F r20_2 r20_2 r20_4 (encodedSized 32 2 22 0x1aa4052b7b1cc5ae01198871b4c4) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_8 : Digits := (encodedSized 32 2 23 0xdcc7a8cf514a5439a01256b3a810)
theorem p20_8 : PowerClaim 17 F R19 8 r20_8 := by
  exact mulStep 17 F r20_4 r20_4 r20_8 (encodedSized 32 2 22 0x1ea1384984026524647b8e62a920) R19 6 4 4 8 (by decide) p20_4 p20_4 (by decide)
def r20_16 : Digits := (encodedSized 32 2 23 0x2ce2630444bda01944773dec590d0)
theorem p20_16 : PowerClaim 17 F R19 16 r20_16 := by
  exact mulStep 17 F r20_8 r20_8 r20_16 (encodedSized 32 2 22 0x1282a1a0098e16000d0820972447) R19 6 8 8 16 (by decide) p20_8 p20_8 (by decide)
theorem p20_17 : PowerClaim 17 F R19 17 R20 := by
  exact mulStep 17 F r20_16 R19 R20 (encodedSized 32 2 22 0x127399f0718e36349078c4b6b5e2) R19 6 16 1 17 (by decide) p20_16 u20 (by decide)
theorem frob20 : FrobClaim 17 F 20 R20 :=
  powerStepAt 17 F R19 R20 19 20 (by decide) frob19 p20_17
def R21 : Digits := (encodedSized 32 2 23 0x260b4b126735ce0112271c0b19988)
theorem u21 : PowerClaim 17 F R20 1 R20 := powOneStep 17 _ _
def r21_2 : Digits := (encodedSized 32 2 23 0x3dee390e31040f72a0c6b04150a07)
theorem p21_2 : PowerClaim 17 F R20 2 r21_2 := by
  exact mulStep 17 F R20 R20 r21_2 (encodedSized 32 2 22 0x4f0b4440ba036048b6882c140cc) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 32 2 23 0x21ec69546781ce718b05212128549)
theorem p21_4 : PowerClaim 17 F R20 4 r21_4 := by
  exact mulStep 17 F r21_2 r21_2 r21_4 (encodedSized 32 2 22 0x8c101c410c80310032960b80844) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_8 : Digits := (encodedSized 32 2 23 0x25cf20d217c1f053a007acee3a840)
theorem p21_8 : PowerClaim 17 F R20 8 r21_8 := by
  exact mulStep 17 F r21_4 r21_4 r21_8 (encodedSized 32 2 22 0x1af831406c1f0035097984f2aa03) R20 6 4 4 8 (by decide) p21_4 p21_4 (by decide)
def r21_16 : Digits := (encodedSized 32 2 23 0x3ceb71e090bc8a628f000e0a429b0)
theorem p21_16 : PowerClaim 17 F R20 16 r21_16 := by
  exact mulStep 17 F r21_8 r21_8 r21_16 (encodedSized 32 2 22 0x1aa490ea11050624a7139642100c) R20 6 8 8 16 (by decide) p21_8 p21_8 (by decide)
theorem p21_17 : PowerClaim 17 F R20 17 R21 := by
  exact mulStep 17 F r21_16 R20 R21 (encodedSized 32 2 22 0x18903402300ae6c200318a3501af) R20 6 16 1 17 (by decide) p21_16 u21 (by decide)
theorem frob21 : FrobClaim 17 F 21 R21 :=
  powerStepAt 17 F R20 R21 20 21 (by decide) frob20 p21_17
def R22 : Digits := (encodedSized 32 2 23 0x11cf82dc6198c9638904b0af02d30)
theorem u22 : PowerClaim 17 F R21 1 R21 := powOneStep 17 _ _
def r22_2 : Digits := (encodedSized 32 2 22 0x20319cb06bc6633ca22b50d7820b)
theorem p22_2 : PowerClaim 17 F R21 2 r22_2 := by
  exact mulStep 17 F R21 R21 r22_2 (encodedSized 32 2 22 0x1ac80d62441a42ac46714c918147) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 32 2 23 0x18c87b5ca81184700e970106135a0)
theorem p22_4 : PowerClaim 17 F R21 4 r22_4 := by
  exact mulStep 17 F r22_2 r22_2 r22_4 (encodedSized 32 2 20 0xb000021284adcb7984283d67) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_8 : Digits := (encodedSized 32 2 22 0x6922d0d7920830d4310d4881121)
theorem p22_8 : PowerClaim 17 F R21 8 r22_8 := by
  exact mulStep 17 F r22_4 r22_4 r22_8 (encodedSized 16 2 22 0x266014a5c5cc9cc6c4f285) R21 6 4 4 8 (by decide) p22_4 p22_4 (by decide)
def r22_16 : Digits := (encodedSized 16 2 23 0x7d264876c58d15873a0643c)
theorem p22_16 : PowerClaim 17 F R21 16 r22_16 := by
  exact mulStep 17 F r22_8 r22_8 r22_16 (encodedSized 32 2 20 0x4b20b331c123de1441eb49164) R21 6 8 8 16 (by decide) p22_8 p22_8 (by decide)
theorem p22_17 : PowerClaim 17 F R21 17 R22 := by
  exact mulStep 17 F r22_16 R21 R22 (encodedSized 32 2 22 0x18338c68228c580d090a484014c8) R21 6 16 1 17 (by decide) p22_16 u22 (by decide)
theorem frob22 : FrobClaim 17 F 22 R22 :=
  powerStepAt 17 F R21 R22 21 22 (by decide) frob21 p22_17
def R23 : Digits := (Digits.leaf [0, 1])
theorem u23 : PowerClaim 17 F R22 1 R22 := powOneStep 17 _ _
def r23_2 : Digits := (encodedSized 32 2 23 0x120b2306d19c0861926740c8125ec)
theorem p23_2 : PowerClaim 17 F R22 2 r23_2 := by
  exact mulStep 17 F R22 R22 r23_2 (encodedSized 32 2 22 0x2090412b80dcd12c481850e705a4) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 32 2 23 0x144e29cc02bdd013cb0415f02b421)
theorem p23_4 : PowerClaim 17 F R22 4 r23_4 := by
  exact mulStep 17 F r23_2 r23_2 r23_4 (encodedSized 32 2 22 0x2085358f0242c3ad4a7198b4b970) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_8 : Digits := (encodedSized 16 2 23 0x9bb36f758ea9381c2bb365c)
theorem p23_8 : PowerClaim 17 F R22 8 r23_8 := by
  exact mulStep 17 F r23_4 r23_4 r23_8 (encodedSized 32 2 22 0x10b09c2a29c6539d2e1a40f53e04) R22 6 4 4 8 (by decide) p23_4 p23_4 (by decide)
def r23_16 : Digits := (encodedSized 32 2 23 0x298121c6f540c1011080a4cc3b0c8)
theorem p23_16 : PowerClaim 17 F R22 16 r23_16 := by
  exact mulStep 17 F r23_8 r23_8 r23_16 (encodedSized 32 2 22 0x1a7624c263d846a1cd1100614100) R22 6 8 8 16 (by decide) p23_8 p23_8 (by decide)
theorem p23_17 : PowerClaim 17 F R22 17 R23 := by
  exact mulStep 17 F r23_16 R22 R23 (encodedSized 16 2 22 0x671d1b239bd578f8986286) R22 6 16 1 17 (by decide) p23_16 u23 (by decide)
theorem frob23 : FrobClaim 17 F 23 R23 :=
  powerStepAt 17 F R22 R23 22 23 (by decide) frob22 p23_17
theorem coprime1 : FrobCoprime 17 F 1 := by
  refine ⟨coprimeStep 17 1 F R1 (encodedSized 32 2 18 0x2000000000000000000200) (encodedSized 16 2 23 0xd49e6953c394a176efe3c50) (encoded 16 2 0xd0189e985573b0ce5) (encoded 64 3 0xc2c94527e18df8dd86d7eee39b9e9ebba98eda6fa1b5dd3cb0121cc283) (encoded 4 0 0x800) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 17 F.flat).Monic ∧ Irreducible (asPoly 17 F.flat) ∧
    (asPoly 17 F.flat).natDegree = 23 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  apply certifyPackedFactor 17 F 23 (by decide) (by decide) (by decide) R23 frob23 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 11 at hle
  change d ∣ 23 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor74

namespace Factor75
def F : Digits := (encodedSized 4 2 21 0x12a2a546016)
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
def R3 : Digits := (encodedSized 4 2 20 0xa8668a9448)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 5 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf [0, 2, 2, 2, 1, 1, 0, 1]) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 2 20 0x5486699404)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 2 19 0x28458a9828)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 2 19 0x198a262988) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 18 0x604192104) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 2 20 0xa26506aa51)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 2 19 0x2461990102)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 2 19 0x1981a9588a) R4 6 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 2 18 0x89a299559) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 2 19 0x221181256a)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 2 20 0x6892928a12)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 2 19 0x1aa2548115) R5 6 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 2 19 0x218a21a898) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 2 20 0x6641968096)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 2 20 0x81a10a8084)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 2 17 0x1045a2006) R6 6 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 2 18 0x48225aaa6) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 2 20 0x5966888099)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 2 20 0x66442a8a41)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 19 0x156a450a88) R7 6 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 19 0x1568950822) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 2 20 0x6990441a04)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 2 19 0x1158196192)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 2 19 0x18220222a1) R8 6 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 2 18 0x568500a65) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 2 17 0x216869a91)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 2 19 0x1a12821864)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 2 19 0x1421106864) R9 6 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 2 18 0x528025025) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 2 20 0x8860218451)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 2 20 0x6006954566)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 1 13 0x1289989) R10 6 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 1 16 0x90518a86) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 2 20 0x8416a26644)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 2 19 0x101402041a)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 2 19 0x1040656441) R11 6 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 2 18 0x861502951) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 2 19 0x2664125602)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 2 20 0xa289a68a59)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 2 19 0x1254892091) R12 6 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 2 19 0x1485644116) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 2 20 0xa0a96496a0)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 2 20 0x821088212a)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 2 17 0x156154601) R13 6 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 2 18 0x688a20156) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 2 19 0x1928586a06)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 2 20 0x91948688a5)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 2 19 0x1a1a101529) R14 6 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 2 19 0x1021a4a682) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 2 19 0x106a048629)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 2 20 0x64a26980a4)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 2 17 0x15290502a) R15 6 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 2 18 0x54a582625) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 2 20 0x8008a49928)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 2 20 0x5222418840)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 2 17 0x110950856) R16 6 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 2 18 0x561505a98) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 2 19 0x2899852a16)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 2 20 0x444958905a)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 2 19 0x1169022606) R17 6 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 2 19 0x21a188418a) R17 6 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 2 20 0x9a05665554)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 2 20 0x6889111a61)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 2 17 0x1aa2a1128) R18 6 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 2 18 0x860586595) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (Digits.leaf [0, 1])
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 2 19 0x225a8a4012)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 2 19 0x15a22a0a5a) R19 6 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 2 18 0x624658688) R19 6 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 2 20 0x9522a40840) (Digits.leaf [1, 1, 2]) (encoded 4 2 0x6220054065) (encoded 2 0 0x40) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 2 18 0x9504998a1) (encoded 4 0 0x2449) (encoded 8 2 0x149289949a200448049) (Digits.leaf [0, 0, 0, 0, 1]) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 2 20 0x5486699400) (encodedSized 4 2 20 0x4114629608) (encoded 4 2 0x1619a05a25) (encoded 8 3 0x129255b84c4c931104a441492289) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 3 F 5 := by
  refine ⟨coprimeStep 3 5 F R5 (encodedSized 4 2 20 0xa26506aa59) (encodedSized 4 2 20 0xa985084961) (encoded 4 2 0x184aa90694) (encoded 8 2 0xa2480000008400000000000) (encoded 4 3 0x1a6a40008a51001bf400) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 3 F 10 := by
  refine ⟨coprimeStep 3 10 F R10 (encodedSized 4 2 17 0x216869a99) (encodedSized 4 2 20 0xa058148560) (encoded 4 1 0x50682085) (encoded 4 2 0x240000000000005) (encoded 8 3 0x24028805005150131048b451000) frob10 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 20 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 20 (by decide) (by decide) (by decide) R20 frob20 (by rfl)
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
end Factor75
