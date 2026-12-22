import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor184
def F : Digits := (encodedSized 16 2 24 0x147942529229121120446206)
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
def R2 : Digits := (encodedSized 16 2 23 0x4215a871250142a54405365)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 2 23 0x7a55475870738448925958a)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 2 22 0x1795433a58663056570462) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 2 23 0xa091a231014404629604937)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x746081a8558) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 2 23 0x9117a40367175638a42a840)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 2 22 0x1729a668552573711875aa) R1 6 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x9912a8041a1) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 2 23 0x181a991a987038685762916)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 2 23 0x1078565281670038066905a)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 2 22 0x57401349739a3a15733108) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 2 23 0x6011216104a24108a137733)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 2 22 0x171946a801758667603877) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 2 23 0x737267091266562aa946665)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 2 22 0x2424881794861790a19aa9) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 2 23 0x5142a194353790529676206)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 2 22 0x50612614383335a27093a5) R2 6 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 2 22 0x904067a2070a201197a044) R2 6 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 2 23 0x16697972585436406654a5a)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 2 23 0x59709811467826503911071)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 2 22 0x1109903a797993530154a4) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 2 23 0x63238844813026aa7486455)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 2 22 0x3156488442198596a35173) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 2 23 0x37300868741212804680370)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 2 22 0x65335a363a76517a615115) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 2 23 0xa646a4868a1178244a70808)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 2 22 0x962a87810924a6946a1306) R3 6 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 2 22 0xa265491749494a7703646a) R3 6 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 8 2 22 0x341e570c27fae0da5)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 2 23 0x5139760854376743571888a)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 2 22 0x189088a661939049590084) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 2 23 0x95960257702984925280779)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 2 22 0x3970a5663a682027a96396) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 2 23 0x97a5088a434396905335296)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 2 22 0x9141057626461317964033) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 2 23 0xa445592366919a86754a874)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 2 22 0x4036a62aa9126509964449) R4 6 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 2 22 0xa2aa8329a6983911861774) R4 6 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 2 22 0x8a2a2a7869267510a71692)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 2 23 0x1574952621424109a8aa561)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 2 20 0x3355a9a5510540268524) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 2 23 0x74779a6356458789a929527)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 2 22 0x1686283582978a2883899a) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 2 23 0x54655727389a07962476342)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 2 21 0x9584781a71a7529529120) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 2 23 0x1aa28598776a6205817351a)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 2 22 0x369438997321637540468a) R5 6 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 2 21 0x67815589a760401883268) R5 6 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 2 23 0x461711277413a7465846385)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 2 23 0x1a54470a0733a4552218998)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 2 20 0x932283015a713a2204a3) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 2 23 0xa8143637a32258958151045)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 2 22 0x1567504593101367770058) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 2 23 0x87776795405a965a4806096)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 2 21 0x39777804735aa08249108) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 2 23 0x451248954a30359834381a3)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 2 22 0x9a33760a759a6343214690) R6 6 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 2 21 0xa71a6637138a151784812) R6 6 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 2 23 0x482533484849158aa610043)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 2 23 0x3378216988221aa53a7a068)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 2 22 0x56784835aa1a699420a851) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 2 23 0x620a98a31a2153751469618)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 2 22 0x945540a362284806652832) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 2 22 0xa523a1232370656a177024)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 2 22 0x23305894879a0391667126) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 2 23 0x4655497482936781099749a)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 2 20 0x184a2605419159518731) R7 6 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 2 22 0x5614066a9a49a591315006) R7 6 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 2 23 0x95319721a73270353a23a28)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 2 23 0x3850208132a16409083552a)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 2 22 0x501100235a408082213809) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 2 23 0x42950929275578127826328)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 2 22 0x915536a594975016a245a8) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 2 23 0x51174997247968107287a66)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 2 22 0x59082a7438963301187293) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 2 23 0x727545448440082206451a1)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 2 22 0x3991566084546066518834) R8 6 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 2 22 0x67a51a1810508914266791) R8 6 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 2 22 0xa83108345414a661a54530)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 2 23 0x51702426616992a149a2759)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 2 22 0x48810425112715550306a0) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 2 23 0x8954a8a4a39058176728425)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 2 22 0x3930a13949926a28560509) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 2 22 0xa164147a748a2297619264)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 2 22 0x6930321a39177665a58176) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 2 23 0xa8a02a435974170390a7634)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 2 20 0x15629479119940993722) R9 6 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 2 22 0x2492925a215a8420184a39) R9 6 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 2 22 0x264050a868a77461844a85)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 2 23 0x254896234063654568673a2)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 2 20 0x12a51526518528a49627) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 2 23 0x2135a92a264a65060950a04)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 2 22 0x4489a103a383696131a630) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 2 23 0x2295461226603721a347a43)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 2 21 0x91a6069a8a100242a9055) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 2 23 0x593735a302a202375744715)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 2 22 0x430a131806391065450728) R10 6 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 2 21 0x67307aa60419aa6955a31) R10 6 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 2 23 0x70874890a263709a934a091)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 2 23 0x389878181a916a840877858)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 2 20 0x483a8130a01102755071) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 2 23 0x36a94906a2a750794636345)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 2 22 0x917a700441116565319498) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 2 23 0x64047958194386a023566a4)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 2 21 0x662902044943041295319) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 2 23 0x17a750688166224124654a3)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 2 22 0x335216324304114a004884) R11 6 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 2 21 0x214665318154404881596) R11 6 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 2 23 0x1a9662498a6377324900a52)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 2 23 0x66970a091a9386835419942)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 2 22 0x523582141650818a870969) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 2 23 0xa652100746654a2a8806a95)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 2 22 0x35449a0553279062837439) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 2 23 0x119721587691561083a3056)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 2 22 0x445449a9166508a61563a9) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 2 23 0x64179479410a093a5177357)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 2 22 0x19912916a723a137520a03) R12 6 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 2 22 0x932257a72a49467601235a) R12 6 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 2 23 0x6550748a711242749978089)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 2 23 0x16238416359991a12a71603)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 2 22 0x15346a3a11988823193072) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 2 23 0x86825323158606826523475)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 2 22 0x18158673553a870007aa88) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 2 23 0x9a2055117898128558a2247)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 2 22 0x8a09146852895508981446) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 2 23 0xa59966865a3653894aa1191)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 2 22 0x4a23622783689a5093aa68) R13 6 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 2 22 0xaa6943a07881aa27386588) R13 6 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 2 23 0x1644554063301a024036971)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 2 23 0x2847981033673204493a387)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 2 22 0x34417395899277a9520385) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 2 23 0xa5aa0740733130898340950)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 2 22 0x45a3a968433156773a505a) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 2 23 0x34784a26a70955a37103906)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 2 22 0x553a07973212a689a5a82a) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 2 23 0xaa95862267a758235a88320)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 2 22 0x9aa13468445666a1970a76) R14 6 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 2 22 0x5217554334aa52a33a6a09) R14 6 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 2 23 0x63891921643370476091031)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 2 23 0x14046293338067016a82273)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 2 22 0x1854298288665687a20337) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 2 23 0x655559a4567305380086621)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 2 22 0x144a286255984655257235) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 2 23 0x7a251349056588722018611)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 2 22 0x6640a064514a5853639250) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 2 23 0x7062a0493122137608a6a15)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 2 22 0x5a93a004046aa872390523) R15 6 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 2 22 0x7362989191a56403380408) R15 6 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 2 23 0x381a2283480242a1a73a041)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 2 23 0x46212366581135218226630)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 2 22 0x32a9552423348a2228a962) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 2 23 0x13357533552835815562512)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 2 22 0x56465871022113a5543297) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 2 23 0x6a258107a225a4787219458)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 2 22 0x68581399068941a235514a) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 2 22 0x933a7374506a2466030890)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 2 22 0x3916a4aa952649a65a22a7) R16 6 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 2 21 0xa5929485a1795a03911a9) R16 6 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 2 23 0x4a34820357973a282194a06)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 2 23 0x99435326978859623669a73)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 2 22 0x9139596403805677217627) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 2 23 0xa77579a79a3a12299537430)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 2 22 0x43320870479929a5380617) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 2 23 0x63474a7a84523342251a240)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 2 22 0x83897105a44768107a1690) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 2 23 0x3878775a788007908833613)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 2 22 0x326a59a58a4a3395637095) R17 6 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 2 22 0x91a1498681799020198245) R17 6 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 2 23 0xa34641433a4315222954524)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 2 23 0x51614545946290709a938a2)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 2 22 0x5530170167428916303722) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 2 23 0x864a719548276638a795255)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 2 22 0x3944721339402017311449) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 2 23 0x67171022940810686014959)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 2 22 0xa95122a3a826931a265469) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 2 23 0x17406374199396519a05a32)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 2 22 0x365975a04698501437a894) R18 6 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 2 22 0x40655736258943380a69a5) R18 6 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 2 23 0x62a810715550a8589074997)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 2 23 0x7990666489699575210a314)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 2 22 0x1113180a01045604776882) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 2 23 0x70749aa02654938a5036770)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 2 22 0x5719631014a4071248a72a) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 2 23 0x80a31943a977741a76a70a7)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 2 22 0x45681613757207a1502838) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 2 23 0x2a866a6a506864a658a53a0)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 2 22 0x98a339746888679402507a) R19 6 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 2 22 0x94638365560a6226939378) R19 6 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 2 23 0x23a759903285797665a4094)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 2 23 0x75764445190005805696a04)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 2 22 0x31031882884207802381a2) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 2 23 0x94851a35285724690723863)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 2 22 0x56993196041264498627a4) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 2 23 0x97378713804623409947688)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 2 22 0xa22222254148531736a414) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 2 23 0x5566a8a4448484709198064)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 2 22 0x409884216a81060097852a) R20 6 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 2 22 0x8880649574603345117a64) R20 6 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 2 23 0x8a63a99630942948058253a)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 2 23 0xa6a766a1648706065a30723)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 2 22 0x474986629739185a356084) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 2 23 0x88307728260a62747882801)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 2 22 0x1675161319106142366125) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 2 23 0x80560808065004a48aaa514)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 2 22 0x59620a8877a43323807a50) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 2 23 0x46a9121a91140722183a127)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 2 22 0x9878146a2370a940216817) R21 6 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 2 22 0x83a364648975014798a043) R21 6 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (Digits.leaf [0, 1])
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 2 23 0x60704870a84a842560a9053)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 2 22 0x93006723a4241558495307) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 2 23 0x9a932546750522a27949459)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 2 22 0x3a19756637660602480960) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 2 23 0x3370543942a860421346517)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 2 22 0x637a3777460a668839aa91) R22 6 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 2 23 0x79a7580aa14860991163071)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 2 22 0x94511823406257a5a88038) R22 6 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 2 22 0x1656704631744916210519) R22 6 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 2 23 0x5a119578971a18404107097) (encoded 16 1 0x51627513189) (encoded 32 3 0x121cea631ea6aed61b0e5405e4414ab1214240005) (Digits.leaf [0, 2, 6]) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 23 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 23 (by decide) (by decide) (by decide) R23 frob23 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 11 at hle
  change d ∣ 23 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor184

namespace Factor185
def F : Digits := (encodedSized 16 3 41 0x15730310233199485a4a38a95891441a9a5765946)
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
def R2 : Digits := (encodedSized 16 3 40 0x193663a1293649a69a7553487128858232177581)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 3 40 0x428016a07567a181758744921091090852333964)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (Digits.leaf [3, 8, 7, 6, 1]) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 3 40 0x81816a501431044365210a6aa811585a28953453)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x44468a21555) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 3 40 0x6781825a018172a2494453763345a4158a177710)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 3 39 0x9420431279aa72835a170522716538903459827) R1 7 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x6a431137409) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 3 40 0x274781658a1901659566502a094070444a321965)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 3 40 0x647a4a05932a434851a771a8549342038a316606)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 3 39 0x124756923a6848329202207921981746a447321) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 3 40 0x46893a30a8411913074694448993a8a736497a73)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 3 39 0x302350271618632049899629375251aa88a1580) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 3 40 0x7230426324a616a1581a42566367041a8354250a)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 3 39 0x40221249291a30605071a431014867885232298) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 3 40 0x610025734625aa691611684868261a2409040881)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 3 39 0x537750275846141126253251032965713906460) R2 7 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 3 39 0x63371a657808a566a50849aa32873a95837a473) R2 7 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 3 40 0x1052667318905a23038613842381379a9a722277)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 3 40 0x59a3a05403199064aa8802449a39415831498964)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 3 39 0x4889a1a657253882845a6234702428726590439) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 3 39 0x743a563036229805966841572851a39a8796237)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 3 39 0x3953130a67326505526077a6070185740895117) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 3 40 0x86194023a69a6a23396a747091783aa870675905)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 3 38 0x397a66a5417034242910323030a7a987280a85) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 3 40 0xa632441013970a714641a31a491112480865a935)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 3 39 0x97922aa69482822492a34043222a75901415447) R3 7 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 3 39 0x945627734138386900592547725434740342683) R3 7 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 3 40 0x4907138a42482a29020722019421337060a68921)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 3 40 0x66528480001596626947199a0a6854a344994678)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 3 39 0x1666231183941009003323549a3014a8143a5a5) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 3 40 0x36269251004003a6669094a875a9022548858a5a)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 3 39 0x32a03006411743499060287607a4403185a66a9) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 3 40 0x6093692668446950a285630897285a943a086034)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 3 39 0x3281487a3559546a5098aa62368574236196460) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 3 40 0x53078323a78a8623109113721124289073311426)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 3 39 0x37841830629a64206514771736974a931a39659) R4 7 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 3 39 0x5011a09147415767975a86a599125a786a77625) R4 7 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 3 40 0x79876936357998916923945468633976205a9438)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 3 40 0x1546a4215431a257a219480582a36147a6377247)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 3 39 0x53980a2717a812640a104929a0701043872458a) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 3 40 0x121765565a24298073387871a34826380309a686)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 3 39 0x151978642585968144849336866019035437829) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 3 39 0x8a6757844960627879259379550a4694a918679)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 3 39 0x4898862337282175a954502070575403570a885) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 3 40 0x7988799a22891a932361310176461487706a3191)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 3 37 0x95944736a32390723a867977252867246a3a6) R5 7 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 3 39 0x631a534768487325741a3589470a17509443278) R5 7 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 3 40 0x34464092a0373097625678619884341377843851)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 3 40 0xa2246976233a167a41a673aa06868485a0446703)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 3 39 0x5251851a63a19010a5a29a03653338762647401) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 3 40 0x6a26675312116117736983793395226932133948)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 3 39 0x125217775613a697808702313381519aa610292) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 3 40 0x1a981001308a530932869283344901088343a834)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 3 39 0x922a58128113a24388460238671285180a8a44a) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 3 40 0x3670838688590821745450a81984664145813765)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 3 39 0x1437a9a5091a15a86a68836a540a71297713930) R6 7 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 3 39 0xa86543660a661361158375a650971687087a591) R6 7 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 3 40 0x75501673073a0042548076a46a255131946aa382)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 3 40 0xaa5a66a697911857599580315a21013463778714)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 3 39 0x915955167594848664480a15353513439087005) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 3 40 0x587a10a1074101676194086a9890172448805628)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 3 39 0x18a40452270a2a4124a13586882a2a5a366a555) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 3 40 0x47069973774232a3688569408367608987571429)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 3 39 0x4227757681046642a236250501433a1770a0389) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 3 40 0x329013a9586a8263616883a87277226392865220)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 3 39 0x592474642077134a598904a85a94251a2849548) R7 7 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 3 39 0x969300784716124239343831a035806a1557797) R7 7 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 3 40 0xa0328a9813432083a741a150a9a6032351644909)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 3 40 0x2a77603470a8006457010672a32a08294433a451)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 3 39 0x510667aa99120973a86432518614973a7107a66) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 3 39 0x85a96261969758324a842823110000761749a63)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 3 39 0x490574875745707a48556841665103120714777) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 3 40 0x2153363308985710682903aa6a28957aa3282788)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 3 38 0x1497298281143141358304a975911926037307) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 3 40 0x857973226032a8a3813314377938a970477379a0)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 3 39 0x467a38515463a302a46247a3675648212220047) R8 7 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 3 39 0x14a9a875619309679691024156095a714261984) R8 7 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 3 40 0x50933726aa33aa49481a32a438a044743a756488)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 3 40 0x164713aa6009473a70a398736527040718734aa0)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 3 39 0x16117a145231044a38a7258516729aa20995748) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 3 40 0x1a625755887481210a6506a30260702a22969348)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 3 39 0x1720154838066743434a05046275320145966a6) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 3 39 0x7a021826671496a44023546035509a2323704a6)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 3 39 0xa67074879a13076271991385551276404494580) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 3 40 0x6a4277767317032759318312262125aaa954a098)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 3 37 0x55790024564223994787975753a7630206751) R9 7 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 3 39 0x59065a34620a83855a954058295312145106527) R9 7 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 3 40 0x32784a646575263036983a4535229a2916809021)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 3 40 0xa057774470929825a811261332a563aa8a141301)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 3 39 0x371065359002a5837070470793939a499003575) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 3 39 0x865a74357868403843aa764447a411286a137aa)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 3 39 0x168033172979a50299125467918226914096134) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 3 40 0x6a8a528943713237485144324598857799521118)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 3 38 0x767844761480a4820538107018947872826821) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 3 40 0x2a37a086700245182509876356a9aa6277134603)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 3 39 0x362a01759082242479482594480833059891a21) R10 7 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 3 39 0xa070996420a016489175a308937706391894362) R10 7 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 3 40 0x587a2493865aa71524996aa25a4019405a649682)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 3 40 0x1a12aa79221aa0950a354057028a889719100a77)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 3 39 0x9052587a60047045370204a567594379a98212a) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 3 40 0x526317350a5923210aa452328151685517126448)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 3 39 0x14934a69335182a89a99a0004a1901a85941955) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 3 40 0xa39683625a3517a0767672385633269350916a50)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 3 39 0x47509126329a4a0361608a7232567a917068515) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 3 39 0x1538602166a6201721106842921411956407a01)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 3 39 0x106937338937a0a258a62648a34512851217459) R11 7 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 3 38 0x326962420a2859280288746189a31212915149) R11 7 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 3 40 0x8180350666688212343578225a96865718662676)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 3 39 0x6041769aa461a01a114958aaa73656625016180)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 3 39 0x3a8585a678995a50933a7a43653a6278635a468) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 3 40 0x5a1705a15808113174a0400760355a4146485385)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 3 37 0x373505202aa05aa2a931a880088a38a091a91) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 3 40 0x155081603324641169a406965475970245777339)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 3 39 0x39a833350a9529485a7816398844893042a5a22) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 3 40 0x50091313023004034a017620933240659a984287)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 3 39 0x153892049878a2a4995a4548034469160971185) R12 7 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 3 39 0x33a4a0022189309a0a202025380575011542325) R12 7 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 3 40 0x916734071907651a011399763043a95150200373)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 3 40 0x945a5162a909551023171aa1981205a57727540a)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 3 39 0x94261642158590699a960aa505026a67a21a658) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 3 40 0x9524534572a9a7459622247495a63a6a47065069)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 3 39 0x48567a0355067a48643a6446071059879101466) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 3 40 0x70648512776074854550814447256a3629994812)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 3 39 0x68008822941a3099556a228100746243a7a9425) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 3 40 0x1648707a103977774769a967728a7615aa193988)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 3 39 0x5896905a4861536a6849437838543a199501813) R13 7 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 3 39 0x890741a43410755aa4136a24275675961a97522) R13 7 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 3 40 0x38763739a5aa10905883115097522379166a1308)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 3 40 0x737a16984204655a774304696409432228159537)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 3 39 0x49343a1463874564036457890a57009a884a324) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 3 39 0x997a5075829514756aa6475317950a157699a85)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 3 39 0x56935a5685945820518091491857aa728728120) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 3 40 0x405055a07564a75433a7792610a15441212219a4)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 3 38 0x44145a8a1527650901082345207536689795a0) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 3 39 0x777377157687a19179680905a9a650011012604)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 3 39 0x58958086608128a1a385353729133613805a212) R14 7 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 3 38 0x8859802125496a020536373237290535453738) R14 7 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 3 40 0x45402835080945179727448208788a7877a08449)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 3 40 0x72546288091a754205a8a939a482368032aa5545)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 3 39 0x936444997071836438856a33a49804386959158) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 3 40 0x314a549541513338640115592625173a28375291)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 3 39 0x53287203877702274863014a63a63a463496384) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 3 40 0x3a59046aa7931036a30662577222359084563739)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 3 39 0x9420267859694a0822078502692401379a70509) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 3 40 0xa44aa51222030a20a545333409a5030374696922)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 3 39 0x9437541592a26a0a76071509a2813547a81a064) R15 7 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 3 39 0x8872a879697299a839a03266150632870497603) R15 7 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 3 40 0xa588a8946486581503a09320378756557984538a)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 3 40 0x98232364345894028a1a2a308138928301894212)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 3 39 0x54295814a879a4125563500a6a973677057a104) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 3 40 0x4690477a8767a934400034aa301a739880970264)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 3 39 0x432a419920749a2761988549977589702908270) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 3 39 0x2a1276a3aa41212758973352133114223278892)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 3 39 0x58777507a79813243a40a1a140896a694601872) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 3 40 0x709140396219a966777a51a631689370a122586a)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 3 37 0x4997a85604961a85a6951082a21549856632a) R16 7 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 3 39 0x658005a29526521a96159117289362772a82236) R16 7 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 3 40 0x4341570735377614a811a5499743a6409a263196)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 3 40 0x81a4607a635391a41a0664aa72044aa95348a337)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 3 39 0x1701a932767492955531590250600a04329553a) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 3 40 0x60335460aa9703798453424685486077453a7372)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 3 39 0x9412a97a9388786358074614353584335648a06) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 3 40 0x78324374994885a29917855437422415874a2875)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 3 39 0x5578190076979308483a3874602a07297738968) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 3 40 0x8610525323a4792772286248a028089574527a44)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 3 39 0x5aa76578587875482932a7137a980a622292359) R17 7 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 3 39 0x38a25082233267268657a77302a4a782972a802) R17 7 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 3 40 0x40134069066139156a825655aa47278322a3a763)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 3 40 0x722783853661154978a68591103a2009957124a3)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 3 39 0x5a020a352519483524a47974485840768827790) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 3 39 0x92a61a777336917131a7231563a184182070432)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 3 39 0x53460086542741256546a804a01544a01001523) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 3 40 0x8198a39271123132a40833264799929768152076)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 3 38 0x3957160883050390695143297a4a1723130761) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 3 40 0x6a61728757989a6306a414448825a485655a8826)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 3 39 0x9471459439639353474824aa085985463068135) R18 7 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 3 39 0x24011375599997754472187823656714664a6a0) R18 7 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 3 39 0x795a3a3787036a425957a6257aa1720a1878527)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 3 40 0x32592329494a537256386353505a86063334495a)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 3 39 0x58a26573095321644135268424a41250657a119) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 3 40 0x4a74359869567466a83749237520244a82183101)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 3 39 0x9045989a81a77460633830878439359a1090720) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 3 40 0x596091a64489234265a111a7472a0662a4501223)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 3 39 0x54a0549353214989653038495a4374123332780) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 3 40 0x16436a1314a71064878530377640a505a1429270)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 3 39 0x3992434940667790a76a2713941362370695697) R19 7 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 3 39 0x4424428a3a991427a82a40628516a3261268778) R19 7 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 3 40 0x9a008786715157a2091a9729547a8a81a8083486)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 3 40 0x940045a831a7831973639827a928359695257a71)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 3 37 0x527109749a2580a689180a43aa81022401608) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 3 39 0x30227535298554a952418006546a9741036a634)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 3 39 0x48352149a69634a403675a760423099a7772445) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 3 40 0x36490754770107719275a1a16056913546436439)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 3 37 0xaa8a598834221537448187860521555334815) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 3 40 0x7934a670a793074724181a65a99839689a3465a0)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 3 39 0x929587894471a525129343aa145499900172328) R20 7 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 3 38 0x52400aa1280340a22038764133513018167a0a) R20 7 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 3 39 0x348784906693640353284959669216176300014)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 3 40 0x7375a01583435375612459979245202021590916)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 3 39 0x4690897346533977486939627a4a34115716575) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 3 39 0x1980349a823901702664503a632198897734897)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 3 39 0x569a0732169267a892579220900a63a4149a643) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 3 40 0x810794606670a401199121a825a7336764370866)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 3 38 0x921161404519327667910a4930a7901626a366) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 3 40 0x72933247a72a0a3a31a56081a8833242598819a4)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 3 39 0x9465230144362472589166a7839348168905989) R21 7 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 3 39 0x84366812748233a45377282a035a55584857257) R21 7 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 3 40 0x851117769361383521220950250922394310784a)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 3 40 0x121674a809133180073a55793599957685606417)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 3 37 0x9174875778a9434406712481556823485a627) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 3 40 0x331291265410788aa40a54737094517529926938)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 3 39 0x1a4037a76344270171964336927247104865745) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 3 40 0x297802940144a642a73894389061454659813971)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 3 38 0x99826306a2444293046165a41392161a627937) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 3 40 0xa82796306255a6aa3a0367352904267804a36769)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 3 39 0x4517439a16470319209297710255954975aa416) R22 7 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 3 38 0x8288666003122a5388652454864a714788a058) R22 7 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 3 40 0x1892a49564a563697971808340828786a7a30186)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 3 40 0x15a9146849567401835766776980412a7305a761)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 3 39 0x921245141925458815818059120683906694150) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 3 40 0x2845a047852085427126a9969622059751322442)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 3 39 0x152407257a8649533570364aa80835a022014a9) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 3 40 0x8a007871921143aa275a704955796083803a5742)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 3 39 0x55353789496682477317443586a0a0716317493) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 3 40 0xa706487909821084370793531a02a777959a704a)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 3 39 0x951a71a458029138520683010aa2656562724aa) R23 7 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 3 39 0x339124057240858942978488789491650a00841) R23 7 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 3 40 0xa4683749a326305795389092a427676638461a07)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 3 40 0x804161259705592333a44325653a7a5618703467)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 3 39 0x1091a7327937497374a1658a07a528515826823) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 3 40 0x191390153a5365a306941415a9962536aaa36359)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 3 39 0x9a6a131a18621712041499534a246476aa38923) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 3 40 0x9aa68047164514421a09578a50a5153967179645)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 3 39 0x1149542853a542428651827357a212574a4446a) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 3 40 0x548855480100679a2aaa230558463a3643715011)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 3 39 0x46223203125895834740559410aa63268258924) R24 7 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 3 39 0x58a8a910514444400a050a9071186917a506109) R24 7 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 3 40 0x3670556a915340862a688a51730903622970a34a)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 3 40 0x476a1353821627a8701a201686081a3516636364)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 3 39 0x197804a5494604330a1594aa863660473265052) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 3 40 0x5744592179458543229100aa78768859a9268168)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 3 39 0x59610890001369a289262a11a3429569675a605) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 3 40 0x836970311263471772662757856a996427070597)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 3 39 0x6597497661a540625600693378551a31224688a) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 3 40 0x4636709203148992371a814971300a610515006a)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 3 39 0x93588101835946637a882925460145971111111) R25 7 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 3 39 0x7808913049705988741a0425a97408594a6a27a) R25 7 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 3 40 0x827536818459630361a5159198929653a7022276)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 3 40 0x51a954a5a5525614191537746aa8417147a50a97)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 3 39 0x9257362357001937a6a33620414235a74a7967a) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 3 40 0x990847a2410475711661a89a897782937837a100)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 3 39 0x366779a5a63880503588569a7977a525216067a) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 3 40 0xa41319022439080589668a43a111129902a78a78)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 3 39 0x510a806229a8564061874744675aa778a403346) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 3 40 0x6299604668890583802858994230067759378425)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 3 39 0x19656984798405134a17a2aa984a0745a78a828) R26 7 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 3 39 0x778790037a04832711577585453036873906100) R26 7 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (encodedSized 16 3 40 0x128a08530a08213087a923aa0020773834038033)
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 3 40 0x7305771807402360a500291343a3776039a41504)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 3 39 0x998011616289259603239989037524777205989) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 3 40 0x633739575a7a364672a695842211006164a6a767)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 3 39 0x56a75a7a843753a946712aa729974a998316097) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 3 40 0x7806a68885886a6802aa7971216098a0a6037490)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 3 39 0x4584181a8932205a00239a94aa02a5431823987) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 3 40 0x4584a88071355a0870725205986504a6a24a4461)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 3 39 0x5a159365294549117228197a1352a8166328449) R27 7 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 3 39 0xa999265794434942a60996860250747598663a6) R27 7 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
def R29 : Digits := (encodedSized 16 3 39 0x6177791630424807a107241866781a460705850)
theorem u29 : PowerClaim 11 F R28 1 R28 := powOneStep 11 _ _
def r29_2 : Digits := (encodedSized 16 3 40 0x3159234465105a663729268a4975610358812a43)
theorem p29_2 : PowerClaim 11 F R28 2 r29_2 := by
  exact mulStep 11 F R28 R28 r29_2 (encodedSized 16 3 39 0x1a7a89249a1125280aa0a478054a4723aa07791) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 16 3 40 0x410a7a05708961a3860a886a78923a3443416821)
theorem p29_4 : PowerClaim 11 F R28 4 r29_4 := by
  exact mulStep 11 F r29_2 r29_2 r29_4 (encodedSized 16 3 39 0x959154599111a7535657a248382031740014345) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 16 3 40 0x38670997a517903364777752473a52a461352661)
theorem p29_5 : PowerClaim 11 F R28 5 r29_5 := by
  exact mulStep 11 F r29_4 R28 r29_5 (encodedSized 16 3 39 0x406531538a38605288a07629061502326209874) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 16 3 40 0x2680408642176645a79716464a50a3592665236a)
theorem p29_10 : PowerClaim 11 F R28 10 r29_10 := by
  exact mulStep 11 F r29_5 r29_5 r29_10 (encodedSized 16 3 39 0x93028237136368088520041385063a321571224) R28 7 5 5 10 (by decide) p29_5 p29_5 (by decide)
theorem p29_11 : PowerClaim 11 F R28 11 R29 := by
  exact mulStep 11 F r29_10 R28 R29 (encodedSized 16 3 39 0x2001244926933a4066260593037270084700925) R28 7 10 1 11 (by decide) p29_10 u29 (by decide)
theorem frob29 : FrobClaim 11 F 29 R29 :=
  powerStepAt 11 F R28 R29 28 29 (by decide) frob28 p29_11
def R30 : Digits := (encodedSized 16 3 40 0x9a611a36181254381823aa66477986561a87192a)
theorem u30 : PowerClaim 11 F R29 1 R29 := powOneStep 11 _ _
def r30_2 : Digits := (encodedSized 16 3 40 0x97089914509a611344a1911a5570495629632757)
theorem p30_2 : PowerClaim 11 F R29 2 r30_2 := by
  exact mulStep 11 F R29 R29 r30_2 (encodedSized 16 3 37 0x3821586743736653918119690478020280038) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 16 3 40 0x212518455039680110aa61014a92899151095165)
theorem p30_4 : PowerClaim 11 F R29 4 r30_4 := by
  exact mulStep 11 F r30_2 r30_2 r30_4 (encodedSized 16 3 39 0x478a4883a67440072788633567947a408488170) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 16 3 40 0x30077928076833a3964591051967345a00a26962)
theorem p30_5 : PowerClaim 11 F R29 5 r30_5 := by
  exact mulStep 11 F r30_4 R29 r30_5 (encodedSized 16 3 38 0x13544261301188a46684312a47793756394847) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 16 3 40 0x5377496937443141098381398031184855499887)
theorem p30_10 : PowerClaim 11 F R29 10 r30_10 := by
  exact mulStep 11 F r30_5 r30_5 r30_10 (encodedSized 16 3 39 0x9a8429623495a424aa271362171658a19388335) R29 7 5 5 10 (by decide) p30_5 p30_5 (by decide)
theorem p30_11 : PowerClaim 11 F R29 11 R30 := by
  exact mulStep 11 F r30_10 R29 R30 (encodedSized 16 3 38 0x85a75669100a743162824836090722a89a0262) R29 7 10 1 11 (by decide) p30_10 u30 (by decide)
theorem frob30 : FrobClaim 11 F 30 R30 :=
  powerStepAt 11 F R29 R30 29 30 (by decide) frob29 p30_11
def R31 : Digits := (encodedSized 16 3 40 0x5223a60772a49a8a15889059628a50a246928174)
theorem u31 : PowerClaim 11 F R30 1 R30 := powOneStep 11 _ _
def r31_2 : Digits := (encodedSized 16 3 40 0x25545a32684064370937a120588367317083147a)
theorem p31_2 : PowerClaim 11 F R30 2 r31_2 := by
  exact mulStep 11 F R30 R30 r31_2 (encodedSized 16 3 39 0x4675430a76a29959654030a8176613253221514) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 16 3 39 0xa01131068721a7089a4725a19a87a9547aa8136)
theorem p31_4 : PowerClaim 11 F R30 4 r31_4 := by
  exact mulStep 11 F r31_2 r31_2 r31_4 (encodedSized 16 3 39 0x4062092a240853703aa81948176600519768221) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_5 : Digits := (encodedSized 16 3 40 0x83a362469a2a22a91a3479160167a977510a96a7)
theorem p31_5 : PowerClaim 11 F R30 5 r31_5 := by
  exact mulStep 11 F r31_4 R30 r31_5 (encodedSized 16 3 38 0x2214999556437823813483214307989314a487) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
def r31_10 : Digits := (encodedSized 16 3 40 0x882966348879486a347578674253949857204212)
theorem p31_10 : PowerClaim 11 F R30 10 r31_10 := by
  exact mulStep 11 F r31_5 r31_5 r31_10 (encodedSized 16 3 39 0x93313404a857002072aa485168816a2268720a6) R30 7 5 5 10 (by decide) p31_5 p31_5 (by decide)
theorem p31_11 : PowerClaim 11 F R30 11 R31 := by
  exact mulStep 11 F r31_10 R30 R31 (encodedSized 16 3 39 0x610040355200aa840558443a66479a43570780a) R30 7 10 1 11 (by decide) p31_10 u31 (by decide)
theorem frob31 : FrobClaim 11 F 31 R31 :=
  powerStepAt 11 F R30 R31 30 31 (by decide) frob30 p31_11
def R32 : Digits := (encodedSized 16 3 40 0x380379a43701914174a15121051426184a480365)
theorem u32 : PowerClaim 11 F R31 1 R31 := powOneStep 11 _ _
def r32_2 : Digits := (encodedSized 16 3 40 0x143a176466550242320034816355458459456722)
theorem p32_2 : PowerClaim 11 F R31 2 r32_2 := by
  exact mulStep 11 F R31 R31 r32_2 (encodedSized 16 3 39 0x3505a71a3a3650a0a920842075a44a396714756) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 16 3 40 0x9148068153235744aa078a5a2136a7696a280165)
theorem p32_4 : PowerClaim 11 F R31 4 r32_4 := by
  exact mulStep 11 F r32_2 r32_2 r32_4 (encodedSized 16 3 39 0x130947831696933791596354124226935697499) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_5 : Digits := (encodedSized 16 3 40 0x50029133286aaa862883945867360a4a5515a264)
theorem p32_5 : PowerClaim 11 F R31 5 r32_5 := by
  exact mulStep 11 F r32_4 R31 r32_5 (encodedSized 16 3 39 0x17921788127659a23041312a324211577aa174a) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
def r32_10 : Digits := (encodedSized 16 3 40 0x4259127719248840111523a94112107572154219)
theorem p32_10 : PowerClaim 11 F R31 10 r32_10 := by
  exact mulStep 11 F r32_5 r32_5 r32_10 (encodedSized 16 3 39 0x37a0a95aaa0175489364244723aa189a5338343) R31 7 5 5 10 (by decide) p32_5 p32_5 (by decide)
theorem p32_11 : PowerClaim 11 F R31 11 R32 := by
  exact mulStep 11 F r32_10 R31 R32 (encodedSized 16 3 39 0x96a70522215a82a32226464105a766a28065407) R31 7 10 1 11 (by decide) p32_10 u32 (by decide)
theorem frob32 : FrobClaim 11 F 32 R32 :=
  powerStepAt 11 F R31 R32 31 32 (by decide) frob31 p32_11
def R33 : Digits := (encodedSized 16 3 40 0x7022a6993a5a988a07539aa4220488355466323a)
theorem u33 : PowerClaim 11 F R32 1 R32 := powOneStep 11 _ _
def r33_2 : Digits := (encodedSized 16 3 40 0xa379693645858a87a045091a73534a0795004110)
theorem p33_2 : PowerClaim 11 F R32 2 r33_2 := by
  exact mulStep 11 F R32 R32 r33_2 (encodedSized 16 3 39 0x9387165813948344835627783347615a0171146) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 16 3 40 0x5470313a005a91269660a488325a178659340a02)
theorem p33_4 : PowerClaim 11 F R32 4 r33_4 := by
  exact mulStep 11 F r33_2 r33_2 r33_4 (encodedSized 16 3 39 0x10a4111872971046837a88284931371760467a7) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_5 : Digits := (encodedSized 16 3 40 0x1465a471195175904917a920359a62943a03a4a6)
theorem p33_5 : PowerClaim 11 F R32 5 r33_5 := by
  exact mulStep 11 F r33_4 R32 r33_5 (encodedSized 16 3 39 0x4a845aa6321a73402826865aa35419631730068) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
def r33_10 : Digits := (encodedSized 16 3 39 0x849a93a4130a752207a56599114675a9264105a)
theorem p33_10 : PowerClaim 11 F R32 10 r33_10 := by
  exact mulStep 11 F r33_5 r33_5 r33_10 (encodedSized 16 3 39 0x13643732849a1452a4568359a5490850a856118) R32 7 5 5 10 (by decide) p33_5 p33_5 (by decide)
theorem p33_11 : PowerClaim 11 F R32 11 R33 := by
  exact mulStep 11 F r33_10 R32 R33 (encodedSized 16 3 38 0x20150a947a41a4876716760531054339318983) R32 7 10 1 11 (by decide) p33_10 u33 (by decide)
theorem frob33 : FrobClaim 11 F 33 R33 :=
  powerStepAt 11 F R32 R33 32 33 (by decide) frob32 p33_11
def R34 : Digits := (encodedSized 16 3 40 0x616669763a621a513582887a5357a4355133a873)
theorem u34 : PowerClaim 11 F R33 1 R33 := powOneStep 11 _ _
def r34_2 : Digits := (encodedSized 16 3 40 0x9144909780260460413a500184382187209a9632)
theorem p34_2 : PowerClaim 11 F R33 2 r34_2 := by
  exact mulStep 11 F R33 R33 r34_2 (encodedSized 16 3 39 0x58856a1a544071037042634767a847773182699) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 16 3 40 0x932a751697641683472167978499059111412405)
theorem p34_4 : PowerClaim 11 F R33 4 r34_4 := by
  exact mulStep 11 F r34_2 r34_2 r34_4 (encodedSized 16 3 39 0x490524557712a10a0a159a82272351717a55579) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_5 : Digits := (encodedSized 16 3 40 0x8712705334a7285a36202a7a755378a7669a3509)
theorem p34_5 : PowerClaim 11 F R33 5 r34_5 := by
  exact mulStep 11 F r34_4 R33 r34_5 (encodedSized 16 3 39 0x8352700557240a5472217568a0985726a977315) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
def r34_10 : Digits := (encodedSized 16 3 40 0x48a5a67985876409104581a7aa08615797616a81)
theorem p34_10 : PowerClaim 11 F R33 10 r34_10 := by
  exact mulStep 11 F r34_5 r34_5 r34_10 (encodedSized 16 3 39 0x9185265426640a030190699457aa0684a439326) R33 7 5 5 10 (by decide) p34_5 p34_5 (by decide)
theorem p34_11 : PowerClaim 11 F R33 11 R34 := by
  exact mulStep 11 F r34_10 R33 R34 (encodedSized 16 3 39 0x645a54615a8527771785934784048637a242573) R33 7 10 1 11 (by decide) p34_10 u34 (by decide)
theorem frob34 : FrobClaim 11 F 34 R34 :=
  powerStepAt 11 F R33 R34 33 34 (by decide) frob33 p34_11
def R35 : Digits := (encodedSized 16 3 40 0x973704549a84364975a713758099a37a659a0a47)
theorem u35 : PowerClaim 11 F R34 1 R34 := powOneStep 11 _ _
def r35_2 : Digits := (encodedSized 16 3 40 0x3198086409949667978759771756509164a3876a)
theorem p35_2 : PowerClaim 11 F R34 2 r35_2 := by
  exact mulStep 11 F R34 R34 r35_2 (encodedSized 16 3 39 0x381389713962765a044a1869932542827126709) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 16 3 40 0x489132319963545248238627a47822287207153a)
theorem p35_4 : PowerClaim 11 F R34 4 r35_4 := by
  exact mulStep 11 F r35_2 r35_2 r35_4 (encodedSized 16 3 39 0x950473594786843849727949099331167a3a744) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
def r35_5 : Digits := (encodedSized 16 3 40 0xa3aa6046549136605293644199328817371079a3)
theorem p35_5 : PowerClaim 11 F R34 5 r35_5 := by
  exact mulStep 11 F r35_4 R34 r35_5 (encodedSized 16 3 39 0x295484409a26a1290a1a82a5a34569609a0aa3a) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
def r35_10 : Digits := (encodedSized 16 3 40 0x13a29a1847229a9552726109012a725a20212633)
theorem p35_10 : PowerClaim 11 F R34 10 r35_10 := by
  exact mulStep 11 F r35_5 r35_5 r35_10 (encodedSized 16 3 39 0x1046245680aa74871a06771174031337a192271) R34 7 5 5 10 (by decide) p35_5 p35_5 (by decide)
theorem p35_11 : PowerClaim 11 F R34 11 R35 := by
  exact mulStep 11 F r35_10 R34 R35 (encodedSized 16 3 39 0x605325104918a661440534a859039635a329694) R34 7 10 1 11 (by decide) p35_10 u35 (by decide)
theorem frob35 : FrobClaim 11 F 35 R35 :=
  powerStepAt 11 F R34 R35 34 35 (by decide) frob34 p35_11
def R36 : Digits := (encodedSized 16 3 40 0x1477979723910623470335a68183353a97441a5a)
theorem u36 : PowerClaim 11 F R35 1 R35 := powOneStep 11 _ _
def r36_2 : Digits := (encodedSized 16 3 40 0x842260679006065061616aa006a5744982865706)
theorem p36_2 : PowerClaim 11 F R35 2 r36_2 := by
  exact mulStep 11 F R35 R35 r36_2 (encodedSized 16 3 39 0x47767464a98a9683061115969837938552a9379) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 16 3 40 0x901a091299212762382aa504416a41669528a212)
theorem p36_4 : PowerClaim 11 F R35 4 r36_4 := by
  exact mulStep 11 F r36_2 r36_2 r36_4 (encodedSized 16 3 39 0x9809362542066248999a89aa235a7209144a842) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
def r36_5 : Digits := (encodedSized 16 3 40 0x78a43231302988015117554351aa2aa345882289)
theorem p36_5 : PowerClaim 11 F R35 5 r36_5 := by
  exact mulStep 11 F r36_4 R35 r36_5 (encodedSized 16 3 39 0x4a22850666a7880a48677041a87a1008114120a) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
def r36_10 : Digits := (encodedSized 16 3 40 0x80375264a3565717475204362788344601617234)
theorem p36_10 : PowerClaim 11 F R35 10 r36_10 := by
  exact mulStep 11 F r36_5 r36_5 r36_10 (encodedSized 16 3 39 0x5a992810075243183566a849931028129969870) R35 7 5 5 10 (by decide) p36_5 p36_5 (by decide)
theorem p36_11 : PowerClaim 11 F R35 11 R36 := by
  exact mulStep 11 F r36_10 R35 R36 (encodedSized 16 3 39 0x640664870a36a19472419823509661571070273) R35 7 10 1 11 (by decide) p36_10 u36 (by decide)
theorem frob36 : FrobClaim 11 F 36 R36 :=
  powerStepAt 11 F R35 R36 35 36 (by decide) frob35 p36_11
def R37 : Digits := (encodedSized 16 3 39 0x7786281454a2671a908a2aa124131149a34a442)
theorem u37 : PowerClaim 11 F R36 1 R36 := powOneStep 11 _ _
def r37_2 : Digits := (encodedSized 16 3 40 0x836562475273908979702413211543a110332621)
theorem p37_2 : PowerClaim 11 F R36 2 r37_2 := by
  exact mulStep 11 F R36 R36 r37_2 (encodedSized 16 3 39 0x13866879a7219260271a15747804a8300266390) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 16 3 40 0x57398400266511217099940267736a5217971990)
theorem p37_4 : PowerClaim 11 F R36 4 r37_4 := by
  exact mulStep 11 F r37_2 r37_2 r37_4 (encodedSized 16 3 39 0x935a26427142a02389343476a950221a5204a72) R36 7 2 2 4 (by decide) p37_2 p37_2 (by decide)
def r37_5 : Digits := (encodedSized 16 3 40 0x631328aa2539168417aa608324120951957a9058)
theorem p37_5 : PowerClaim 11 F R36 5 r37_5 := by
  exact mulStep 11 F r37_4 R36 r37_5 (encodedSized 16 3 39 0x52a48641322763556079240a4a90679a3137016) R36 7 4 1 5 (by decide) p37_4 u37 (by decide)
def r37_10 : Digits := (encodedSized 16 3 39 0x78a4758a6505658918638156118581479038025)
theorem p37_10 : PowerClaim 11 F R36 10 r37_10 := by
  exact mulStep 11 F r37_5 r37_5 r37_10 (encodedSized 16 3 39 0x3a542858133a6251424078134035a958a946648) R36 7 5 5 10 (by decide) p37_5 p37_5 (by decide)
theorem p37_11 : PowerClaim 11 F R36 11 R37 := by
  exact mulStep 11 F r37_10 R36 R37 (encodedSized 16 3 38 0x71426a83a1a646915051983571535263966078) R36 7 10 1 11 (by decide) p37_10 u37 (by decide)
theorem frob37 : FrobClaim 11 F 37 R37 :=
  powerStepAt 11 F R36 R37 36 37 (by decide) frob36 p37_11
def R38 : Digits := (encodedSized 16 3 40 0x8162252677331757193a9a46826740588a45949a)
theorem u38 : PowerClaim 11 F R37 1 R37 := powOneStep 11 _ _
def r38_2 : Digits := (encodedSized 16 3 40 0x86244876695945062679163166477aa907821317)
theorem p38_2 : PowerClaim 11 F R37 2 r38_2 := by
  exact mulStep 11 F R37 R37 r38_2 (encodedSized 16 3 37 0x573709374a41555768026391959770aa69415) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 16 3 40 0xa614638428620921656769a49726132778a906a6)
theorem p38_4 : PowerClaim 11 F R37 4 r38_4 := by
  exact mulStep 11 F r38_2 r38_2 r38_4 (encodedSized 16 3 39 0x973817168360000a94233590a511a2148a59629) R37 7 2 2 4 (by decide) p38_2 p38_2 (by decide)
def r38_5 : Digits := (encodedSized 16 3 40 0x774975a26a34361a79a815124905439274792875)
theorem p38_5 : PowerClaim 11 F R37 5 r38_5 := by
  exact mulStep 11 F r38_4 R37 r38_5 (encodedSized 16 3 38 0x444695a1266649634153136a177929225aa163) R37 7 4 1 5 (by decide) p38_4 u38 (by decide)
def r38_10 : Digits := (encodedSized 16 3 40 0x67713376666951974a391833196a795607622a5a)
theorem p38_10 : PowerClaim 11 F R37 10 r38_10 := by
  exact mulStep 11 F r38_5 r38_5 r38_10 (encodedSized 16 3 39 0x57296572925879577940a969570360035320608) R37 7 5 5 10 (by decide) p38_5 p38_5 (by decide)
theorem p38_11 : PowerClaim 11 F R37 11 R38 := by
  exact mulStep 11 F r38_10 R37 R38 (encodedSized 16 3 38 0x927698742417077263674575234782521619a9) R37 7 10 1 11 (by decide) p38_10 u38 (by decide)
theorem frob38 : FrobClaim 11 F 38 R38 :=
  powerStepAt 11 F R37 R38 37 38 (by decide) frob37 p38_11
def R39 : Digits := (encodedSized 16 3 40 0x9738320877288607998a536797122183728449a5)
theorem u39 : PowerClaim 11 F R38 1 R38 := powOneStep 11 _ _
def r39_2 : Digits := (encodedSized 16 3 40 0x819a92430082a4a07074a48360a7019a05263809)
theorem p39_2 : PowerClaim 11 F R38 2 r39_2 := by
  exact mulStep 11 F R38 R38 r39_2 (encodedSized 16 3 39 0x9437437a04722454879419a528378a408836146) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 16 3 40 0x9a7925995123a537459144845861615000610033)
theorem p39_4 : PowerClaim 11 F R38 4 r39_4 := by
  exact mulStep 11 F r39_2 r39_2 r39_4 (encodedSized 16 3 39 0x94708a5787630075aa55686a7a8a19643788a02) R38 7 2 2 4 (by decide) p39_2 p39_2 (by decide)
def r39_5 : Digits := (encodedSized 16 3 39 0x8a877625077a0023203867a749484061a259344)
theorem p39_5 : PowerClaim 11 F R38 5 r39_5 := by
  exact mulStep 11 F r39_4 R38 r39_5 (encodedSized 16 3 39 0x6438a9a98237607963a78361a5a243888292a98) R38 7 4 1 5 (by decide) p39_4 u39 (by decide)
def r39_10 : Digits := (encodedSized 16 3 40 0x72608249770020552441a9a1a1207a21813513a5)
theorem p39_10 : PowerClaim 11 F R38 10 r39_10 := by
  exact mulStep 11 F r39_5 r39_5 r39_10 (encodedSized 16 3 37 0x95850991816a08794326428251955aa145800) R38 7 5 5 10 (by decide) p39_5 p39_5 (by decide)
theorem p39_11 : PowerClaim 11 F R38 11 R39 := by
  exact mulStep 11 F r39_10 R38 R39 (encodedSized 16 3 39 0x1765819268a21078a0170a40709387642575912) R38 7 10 1 11 (by decide) p39_10 u39 (by decide)
theorem frob39 : FrobClaim 11 F 39 R39 :=
  powerStepAt 11 F R38 R39 38 39 (by decide) frob38 p39_11
def R40 : Digits := (Digits.leaf [0, 1])
theorem u40 : PowerClaim 11 F R39 1 R39 := powOneStep 11 _ _
def r40_2 : Digits := (encodedSized 16 3 40 0x7304113134204a07a259343853052273a5901428)
theorem p40_2 : PowerClaim 11 F R39 2 r40_2 := by
  exact mulStep 11 F R39 R39 r40_2 (encodedSized 16 3 39 0x47727085164465809a74a26a61495535a037511) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 16 3 40 0x27488a363a09060309493236a4749aa6a766602a)
theorem p40_4 : PowerClaim 11 F R39 4 r40_4 := by
  exact mulStep 11 F r40_2 r40_2 r40_4 (encodedSized 16 3 39 0x56a4702637a13257134518398054997884a34a9) R39 7 2 2 4 (by decide) p40_2 p40_2 (by decide)
def r40_5 : Digits := (encodedSized 16 3 40 0x9623266498360473898995a748339640a7698a20)
theorem p40_5 : PowerClaim 11 F R39 5 r40_5 := by
  exact mulStep 11 F r40_4 R39 r40_5 (encodedSized 16 3 39 0x7982a862a95a3398528746869444021195713a1) R39 7 4 1 5 (by decide) p40_4 u40 (by decide)
def r40_10 : Digits := (encodedSized 16 3 40 0x62830032a6a3a5a556587aa19495937232853637)
theorem p40_10 : PowerClaim 11 F R39 10 r40_10 := by
  exact mulStep 11 F r40_5 r40_5 r40_10 (encodedSized 16 3 39 0x4000a5aaa4386350a438991a2160871080a4578) R39 7 5 5 10 (by decide) p40_5 p40_5 (by decide)
theorem p40_11 : PowerClaim 11 F R39 11 R40 := by
  exact mulStep 11 F r40_10 R39 R40 (encodedSized 16 3 39 0xaa67526314934078a0866528473918147032a44) R39 7 10 1 11 (by decide) p40_10 u40 (by decide)
theorem frob40 : FrobClaim 11 F 40 R40 :=
  powerStepAt 11 F R39 R40 39 40 (by decide) frob39 p40_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 3 40 0x534766181509aa47a7278700452a967969089863) (encoded 16 1 0x50245938aa9) (encoded 64 3 0x830831c924b38e34d1c62cf4986617647a48a38a589f96595d7204db7638a171c54e34b185) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 3 40 0x193663a1293649a69a7553487128858232177571) (encodedSized 16 3 40 0x22a045857792616a5597777526356a49894a2009) (encoded 16 3 0x2a36a14469690515045627462467a07a008a595) (encoded 32 4 0x300c0000000000000000000000000000000000000000000000000000100a52010e021669d62a624ef4416c42dab59822) (encoded 32 4 0x8022438ca82128a39b5bbed165a2d4c710f56dac3ed9404cc123890280000000100000000000000000000000000000) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 11 F 4 := by
  refine ⟨coprimeStep 11 4 F R4 (encodedSized 16 3 40 0x1052667318905a23038613842381379a9a722267) (encodedSized 16 3 40 0x7a1a653907a393591415a21211332260407a7244) (encoded 16 3 0x7829193978001869120807920a776472723362a) (encoded 64 4 0xc508100000000000000000004200510310d0154d718b54701228d39b41b4883154989d23e08d881c99479679b69560e1c30c00c91c40020c8003) (encoded 32 4 0xa5489295b22e02000600000000000000000a00000000000000000000000000000000000000000010000000000000) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 11 F 5 := by
  refine ⟨coprimeStep 11 5 F R5 (encodedSized 16 3 40 0x4907138a42482a29020722019421337060a68911) (encodedSized 16 3 40 0xa901073104290047133163217799230301696498) (encoded 16 3 0x7362a82a067198938015236089317515566a3a3) (encoded 64 4 0x1000000c00000c52445865c74998545a589d89191c9da6e89746a6863aa8a21f688ec8a59a57258d961b30d2504584d33cb101040080141) (encoded 16 4 0x38101057700a7000000000000000000000000000000000000000000000000000000000000000000) frob5 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 11 F 8 := by
  refine ⟨coprimeStep 11 8 F R8 (encodedSized 16 3 40 0x75501673073a0042548076a46a255131946aa372) (encodedSized 16 3 39 0x149a41548a47816aa1389180182a14734a05536) (encoded 16 3 0x79549024a6648182203814284a34508633a180) (encoded 32 4 0x108002080000000000020000020ace028c01000e713c00001204100e989ed29c080024624407490e3324240804010000) (encoded 16 4 0x23008f938924303717000000010810000809001001000000010620000000000000003030101) frob8 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 11 F 10 := by
  refine ⟨coprimeStep 11 10 F R10 (encodedSized 16 3 40 0x50933726aa33aa49481a32a438a044743a756478) (encodedSized 16 3 40 0x136527819522549945a3702810183a0294831a8a) (encoded 16 3 0x51a50195547305a09573567192a811746886954) (encoded 32 4 0x2110800000000000000000000000000200020002006040c5000050121626d40c188ec678c3d671ac6a18d840000300000) (encoded 32 4 0x672a0d061a344bef00ddae4a16080c0a5880400000015070280000000000000000000000000000000008c4019905) frob10 (by decide) (by decide)⟩
theorem coprime20 : FrobCoprime 11 F 20 := by
  refine ⟨coprimeStep 11 20 F R20 (encodedSized 16 3 39 0x795a3a3787036a425957a6257aa1720a1878517) (encodedSized 16 3 39 0x872a72a9149769295128330091375a029368274) (encoded 16 3 0x163068287951801a8a228502a0a839833724a) (encoded 32 3 0x402436084abfcca9992af6542829a8154a9c94806009c23) (encoded 64 4 0x52873524945dc65472385f9e44587204cc59939248f38535814d6d15080030000030000000000000000000000000000c0000000002000000000) frob20 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 40 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 40 (by decide) (by decide) (by decide) R40 frob40 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 20 at hle
  change d ∣ 40 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he8 : d = 8
  · subst d; exact coprime8
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he20 : d = 20
  · subst d; exact coprime20
  interval_cases d <;> norm_num at *
end Factor185

namespace Factor186
def F : Digits := (encodedSized 32 3 62 0x21a102b62e14b0d66094cd01de01a2366044280e55910c6554c17554a73ac634852aaeb382ab5)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 23 F 0 R0 := rootStep 23 _
def R1 : Digits := (encodedSized 2 2 24 0x800000)
theorem u1 : PowerClaim 23 F R0 1 R0 := powOneStep 23 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 23 F R0 2 r1_2 := by
  exact mulStep 23 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 23 F R0 4 r1_4 := by
  exact mulStep 23 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 6 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 23 F R0 5 r1_5 := by
  exact mulStep 23 F r1_4 R0 r1_5 (Digits.leaf []) R0 6 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 23 F R0 10 r1_10 := by
  exact mulStep 23 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 6 5 5 10 (by decide) p1_5 p1_5 (by decide)
def r1_11 : Digits := (encodedSized 2 1 12 0x800)
theorem p1_11 : PowerClaim 23 F R0 11 r1_11 := by
  exact mulStep 23 F r1_10 R0 r1_11 (Digits.leaf []) R0 6 10 1 11 (by decide) p1_10 u1 (by decide)
def r1_22 : Digits := (encodedSized 2 2 23 0x400000)
theorem p1_22 : PowerClaim 23 F R0 22 r1_22 := by
  exact mulStep 23 F r1_11 r1_11 r1_22 (Digits.leaf []) R0 6 11 11 22 (by decide) p1_11 p1_11 (by decide)
theorem p1_23 : PowerClaim 23 F R0 23 R1 := by
  exact mulStep 23 F r1_22 R0 R1 (Digits.leaf []) R0 6 22 1 23 (by decide) p1_22 u1 (by decide)
theorem frob1 : FrobClaim 23 F 1 R1 :=
  powerStepAt 23 F R0 R1 0 1 (by decide) frob0 p1_23
def R2 : Digits := (encodedSized 32 3 61 0x71a4e795435016ab8a88b1a4f41d4a7728c52d1cba8d691c40171586891883ce092b455454c9)
theorem u2 : PowerClaim 23 F R1 1 R1 := powOneStep 23 _ _
def r2_2 : Digits := (encodedSized 2 3 47 0x400000000000)
theorem p2_2 : PowerClaim 23 F R1 2 r2_2 := by
  exact mulStep 23 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 32 3 61 0x14791231c5096340349e0e4b607b1527908ab1566312c339c9edb4407ab8961956f441af73c4c)
theorem p2_4 : PowerClaim 23 F R1 4 r2_4 := by
  exact mulStep 23 F r2_2 r2_2 r2_4 (encodedSized 32 2 32 0xd88c19e458c11498ab04c4c95cced13088b2246) R1 7 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 32 3 61 0x107a5d67bc354c0a7642b110ec429144b516318e6d81a463d261a44358d88b380a07b48d5d62e)
theorem p2_5 : PowerClaim 23 F R1 5 r2_5 := by
  exact mulStep 23 F r2_4 R1 r2_5 (encodedSized 32 2 23 0x52403520d251cd5bd16754a4155a7) R1 7 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 32 3 61 0x9854538d9a7a06322bd88a88655850512930222b23c1679b429848af586cb8bc6279e0033015)
theorem p2_10 : PowerClaim 23 F R1 10 r2_10 := by
  exact mulStep 23 F r2_5 r2_5 r2_10 (encodedSized 32 3 60 0x1c6d629084942a77adebb3aa433442b35031d14680d902000f324d194c0c510e108144096d0) R1 7 5 5 10 (by decide) p2_5 p2_5 (by decide)
def r2_11 : Digits := (encodedSized 32 3 61 0xa7017052e53a080b2104911272acd759980e02534a3a2953010046132821639dd02ccaa83c22)
theorem p2_11 : PowerClaim 23 F R1 11 r2_11 := by
  exact mulStep 23 F r2_10 R1 r2_11 (encodedSized 32 2 23 0x24f27d425709871b1086056663561) R1 7 10 1 11 (by decide) p2_10 u2 (by decide)
def r2_22 : Digits := (encodedSized 32 3 61 0xfb2d0669923241928208c988805cc25b1c210adf0a35208a22a7b1d06858a429961a8e38008b)
theorem p2_22 : PowerClaim 23 F R1 22 r2_22 := by
  exact mulStep 23 F r2_11 r2_11 r2_22 (encodedSized 32 3 60 0x44e35b2295a91ef3aecb6bc48742348a5ac112008b6844a0a71952a70d70ab5080c4a82090f) R1 7 11 11 22 (by decide) p2_11 p2_11 (by decide)
theorem p2_23 : PowerClaim 23 F R1 23 R2 := by
  exact mulStep 23 F r2_22 R1 R2 (encodedSized 32 2 23 0x3ce361a92499cd98e34a16a3a8150) R1 7 22 1 23 (by decide) p2_22 u2 (by decide)
theorem frob2 : FrobClaim 23 F 2 R2 :=
  powerStepAt 23 F R1 R2 1 2 (by decide) frob1 p2_23
def R3 : Digits := (encodedSized 32 3 61 0xd6464605acd03d6861194929afa514103882a44eb22d3190e2389a0214df0941694b2ca918aa)
theorem u3 : PowerClaim 23 F R2 1 R2 := powOneStep 23 _ _
def r3_2 : Digits := (encodedSized 32 3 61 0x61926b7a0efaa1ca4442f9444d4d116216c89b9096a4330b2826c2c040ecd056cb7196461407)
theorem p3_2 : PowerClaim 23 F R2 2 r3_2 := by
  exact mulStep 23 F R2 R2 r3_2 (encodedSized 32 3 60 0x1c1ae954e3841a78992894ec0b4e8e2b2cb7a0c813924a59069ac6c65841196a254e9191cc9) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 32 3 61 0x135248e9d4330a1c24c604440801512f48812540e219496a88651a93458422195e628a505d526)
theorem p3_4 : PowerClaim 23 F R2 4 r3_4 := by
  exact mulStep 23 F r3_2 r3_2 r3_4 (encodedSized 32 3 60 0x6808c98eaf40ed26b03160655481b59c1676b82a19d29a8cf24050c9b2cf11186a9e4c18c6d) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 32 3 61 0x953634ad14d7a5b65a2859a115914c81da517482699e31329ce0c426715e243ea48924f68d4b)
theorem p3_5 : PowerClaim 23 F R2 5 r3_5 := by
  exact mulStep 23 F r3_4 R2 r3_5 (encodedSized 32 3 60 0x944426cd2682e7143ced825e431623ad24b9aa0fa520669020928e99026014c5074534099cd) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 32 3 61 0x70888d33a16918f1a0dcf439629a4652b5a9856522026d8a02e700258c8b301ca668ce624cac)
theorem p3_10 : PowerClaim 23 F R2 10 r3_10 := by
  exact mulStep 23 F r3_5 r3_5 r3_10 (encodedSized 32 3 60 0x61e4f888b6316d4218e88a105ad8660416700d7292c729818d95611ab810155a560c6999a03) R2 7 5 5 10 (by decide) p3_5 p3_5 (by decide)
def r3_11 : Digits := (encodedSized 32 3 61 0x1a14f17892074832046cd598ce5496583ea3b566f1a80304aa7b4a3559280aa529242949a68b)
theorem p3_11 : PowerClaim 23 F R2 11 r3_11 := by
  exact mulStep 23 F r3_10 R2 r3_11 (encodedSized 32 3 60 0x18a5670a2180c628aea86a2c4a2d254b18d916cf915299cdd595681b14527154b7c04871c09) R2 7 10 1 11 (by decide) p3_10 u3 (by decide)
def r3_22 : Digits := (encodedSized 32 3 61 0xe59ab32a14f655eeb1d7141e0c448cb6d5209ca116566f58c4791283a28a222645008c42b890)
theorem p3_22 : PowerClaim 23 F R2 22 r3_22 := by
  exact mulStep 23 F r3_11 r3_11 r3_22 (encodedSized 32 3 60 0xc0d68cea29826399ea46c8556520a99c835a144b246a1ca51939b59cd33984b2951e7a08e5) R2 7 11 11 22 (by decide) p3_11 p3_11 (by decide)
theorem p3_23 : PowerClaim 23 F R2 23 R3 := by
  exact mulStep 23 F r3_22 R2 R3 (encodedSized 32 3 60 0x355d3686099c1555bc606c8a9550a05cd059952f7ac3378ec751a628a8413066e0ca42121e2) R2 7 22 1 23 (by decide) p3_22 u3 (by decide)
theorem frob3 : FrobClaim 23 F 3 R3 :=
  powerStepAt 23 F R2 R3 2 3 (by decide) frob2 p3_23
def R4 : Digits := (encodedSized 32 3 61 0x30c2ae1d5d01ce14254eab586bab4b5ab190ac5c30904852aaf3106722d6a5d0e120d40854e9)
theorem u4 : PowerClaim 23 F R3 1 R3 := powOneStep 23 _ _
def r4_2 : Digits := (encodedSized 32 3 61 0x1175812018c79b188852638bdb38cc27a94ae4c8a60995603c21415e2aca058196b3aeb503d64)
theorem p4_2 : PowerClaim 23 F R3 2 r4_2 := by
  exact mulStep 23 F R3 R3 r4_2 (encodedSized 32 3 60 0x414e1958967154361a167ad0c02c27a1611154d60d9d599e2e2020254924acdc679109409f5) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 32 3 61 0x12901119029689217822e705521cc6d4886b909011215691ced3c9905aa8aad587752c794688)
theorem p4_4 : PowerClaim 23 F R3 4 r4_4 := by
  exact mulStep 23 F r4_2 r4_2 r4_4 (encodedSized 32 3 60 0x68dc7159a86428e022a309ecc5cd33440e179db5491281cdc97944f51ab48b0920c88e8b613) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 32 3 60 0x235a363e69a88715198942aac6c45034407395150b026a326012d006852a5ce4d2c24d40128)
theorem p4_5 : PowerClaim 23 F R3 5 r4_5 := by
  exact mulStep 23 F r4_4 R3 r4_5 (encodedSized 32 3 60 0x6c9835cdaa7b00e70de5710f38806e1324d75ac09114769da4a84e64212e155c7aa4aa7942a) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 32 3 61 0x632c46020446496221631b38207158a9c826630b363e666aa02aa0a20a8125a9c12550754a60)
theorem p4_10 : PowerClaim 23 F R3 10 r4_10 := by
  exact mulStep 23 F r4_5 r4_5 r4_10 (encodedSized 32 3 58 0x21319c02781d033e6c711a6ad2a748d13b36479cd012ced5aa5a200cce645425ca202008e) R3 7 5 5 10 (by decide) p4_5 p4_5 (by decide)
def r4_11 : Digits := (encodedSized 32 3 61 0x18c945324521d80d802caaa4a724d1194e4e4ad422ce943486f1490538ce8604441d9f24d8d3)
theorem p4_11 : PowerClaim 23 F R3 11 r4_11 := by
  exact mulStep 23 F r4_10 R3 r4_11 (encodedSized 32 3 60 0x48e604be11245ed30c94198e9280f66dacb1c4f3126070b4a20c1d59d06420d3460eb542c55) R3 7 10 1 11 (by decide) p4_10 u4 (by decide)
def r4_22 : Digits := (encodedSized 32 3 61 0x64bdcab58eb5cdf49b1b521d430cd566ccac4358b335729bc1052a4b0b55094e944449204250)
theorem p4_22 : PowerClaim 23 F R3 22 r4_22 := by
  exact mulStep 23 F r4_11 r4_11 r4_22 (encodedSized 32 3 60 0xaa722ae2b6144a650429218c1d24350aa89a102ac0c989192994ce2b1e260c9540d940d940) R3 7 11 11 22 (by decide) p4_11 p4_11 (by decide)
theorem p4_23 : PowerClaim 23 F R3 23 R4 := by
  exact mulStep 23 F r4_22 R3 R4 (encodedSized 32 3 60 0x4cec192e84884b56bca57cd63a0047711d43d4d12d5cdb2aab795a64d64b9b8312cc82ac645) R3 7 22 1 23 (by decide) p4_22 u4 (by decide)
theorem frob4 : FrobClaim 23 F 4 R4 :=
  powerStepAt 23 F R3 R4 3 4 (by decide) frob3 p4_23
def R5 : Digits := (encodedSized 32 3 61 0x2a0808aa405a3d45800640cd4c74104896712b8015be13708b26d1e31800d5150bac47393e2e)
theorem u5 : PowerClaim 23 F R4 1 R4 := powOneStep 23 _ _
def r5_2 : Digits := (encodedSized 32 3 61 0x154cc47a584c6a88b6bc4e1d269ac5aa7906b912d18ade04cc6c0b4416a56ba4a7159d4c24960)
theorem p5_2 : PowerClaim 23 F R4 2 r5_2 := by
  exact mulStep 23 F R4 R4 r5_2 (encodedSized 32 3 60 0x4d189a95b2459240cd4e09c0123df319295151c4385440c9ce74e2d9422043212018ec704d1) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 32 3 61 0x125cdf68adf2740c438ecb8c8c70d988a22a829a1129628719906428a68cae621ee115296440c)
theorem p5_4 : PowerClaim 23 F R4 4 r5_4 := by
  exact mulStep 23 F r5_2 r5_2 r5_4 (encodedSized 32 3 60 0x219631ad8209182226cc6d4ee4c56e6c2484324f328a0559e308491650929b50e911ec19e26) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 32 3 61 0x280863ab48a82912704e4244888500d554b13a89595a1689cd31490e52476ad8c60a1081b92c)
theorem p5_5 : PowerClaim 23 F R4 5 r5_5 := by
  exact mulStep 23 F r5_4 R4 r5_5 (encodedSized 32 3 60 0x451ea534b358a08981e5631c1395c14d5cc2b44cad6b631c91024e05184e9bd68b240653ad5) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 32 3 61 0xf6cd917ccaa3b43229a858bd88a1a297d4b54d48dad83535acb605ad22904718b14c1a938acc)
theorem p5_10 : PowerClaim 23 F R4 10 r5_10 := by
  exact mulStep 23 F r5_5 r5_5 r5_10 (encodedSized 32 3 60 0x23921480b422cd664c516d4ce98e6250d0b91a2793db3b594013ecf986a4690465a0a052de3) R4 7 5 5 10 (by decide) p5_5 p5_5 (by decide)
def r5_11 : Digits := (encodedSized 32 3 61 0x10508cbab59685891a9e0d6247503913289144a2557a6b26cda05d069480c3902c011e4c412d5)
theorem p5_11 : PowerClaim 23 F R4 11 r5_11 := by
  exact mulStep 23 F r5_10 R4 r5_11 (encodedSized 32 3 60 0xb26cc91c4f9c5b21528b598247812c0d647330567d2c650a62531b55d662801ea401262122e) R4 7 10 1 11 (by decide) p5_10 u5 (by decide)
def r5_22 : Digits := (encodedSized 32 3 61 0x169b2ac288a0a309662ecb390c72c582706415d234228cab14ea2a9a7092945d44941e665c101)
theorem p5_22 : PowerClaim 23 F R4 22 r5_22 := by
  exact mulStep 23 F r5_11 r5_11 r5_22 (encodedSized 32 3 60 0x1ca245c2cb22e29952437bdf4a2a0624615b5973601ed1a8402b0b48d866328e7031087c1ea) R4 7 11 11 22 (by decide) p5_11 p5_11 (by decide)
theorem p5_23 : PowerClaim 23 F R4 23 R5 := by
  exact mulStep 23 F r5_22 R4 R5 (encodedSized 32 3 60 0xa36217398e5d920722c1b1a4b14ca8930204b948052a7ac12860dcc885f57bde6109c8a302e) R4 7 22 1 23 (by decide) p5_22 u5 (by decide)
theorem frob5 : FrobClaim 23 F 5 R5 :=
  powerStepAt 23 F R4 R5 4 5 (by decide) frob4 p5_23
def R6 : Digits := (encodedSized 32 3 61 0x33887438a36706ae0da8e820f19191250c012cea171d62714a521d4e286834b9a7639225ba0d)
theorem u6 : PowerClaim 23 F R5 1 R5 := powOneStep 23 _ _
def r6_2 : Digits := (encodedSized 32 3 61 0x91ba807c954688e46862f8564b93562acd5642d7592c76548a72cab675188726aea2a642580d)
theorem p6_2 : PowerClaim 23 F R5 2 r6_2 := by
  exact mulStep 23 F R5 R5 r6_2 (encodedSized 32 3 60 0x21ed13a9d63a40768dacaa5943a28d0b6950a5855bd4e8a09319a68aaaa0a16a91ca459846c) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 32 3 61 0x5926045a40ba544272204955e77a0a24a150702b6155d04904040c87755ac59e4c059c872d6d)
theorem p6_4 : PowerClaim 23 F R5 4 r6_4 := by
  exact mulStep 23 F r6_2 r6_2 r6_4 (encodedSized 32 3 60 0x64c4e6aa533a0ec2c680080d622c1100502089ce190cca4c748d6122d66402c0d639364146e) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 32 3 61 0x61b5801b025386b4109c4612477990b7162e4a1ce89ed23225318aad8b27152aac7d9a9188a8)
theorem p6_5 : PowerClaim 23 F R5 5 r6_5 := by
  exact mulStep 23 F r6_4 R5 r6_5 (encodedSized 32 3 60 0x52e12896aaa20d1381cdb4ad08b0749a224a1e0d31234748c63c1426528992c6338c5134625) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 32 3 61 0xa600a04bab09cd48290b48b9352d4ac94aac2394440955305f35be2a8ce564bd66b598551623)
theorem p6_10 : PowerClaim 23 F R5 10 r6_10 := by
  exact mulStep 23 F r6_5 r6_5 r6_10 (encodedSized 32 3 60 0x6828c001a4a527669135134cd7baaf5d86405a7280eb2524c731688a1a653b1a89b9931cac4) R5 7 5 5 10 (by decide) p6_5 p6_5 (by decide)
def r6_11 : Digits := (encodedSized 32 3 61 0x8a0d406a67479850b220dab5c23d44d7ce09b3909484cd895034a6530b14608065935e650a43)
theorem p6_11 : PowerClaim 23 F R5 11 r6_11 := by
  exact mulStep 23 F r6_10 R5 r6_11 (encodedSized 32 3 60 0xa502d0b48c1596e89d32032756816f626b080083685698b12230a2053c030d1ac8442c0b6cf) R5 7 10 1 11 (by decide) p6_10 u6 (by decide)
def r6_22 : Digits := (encodedSized 32 3 61 0x11811961c1d16c1d37a66d39d3209dd51462731407100f342c681884c8caa184141282897ccc8)
theorem p6_22 : PowerClaim 23 F R5 22 r6_22 := by
  exact mulStep 23 F r6_11 r6_11 r6_22 (encodedSized 32 3 60 0x90e119b206104522062868ac32b5c89ae0b550c5b062d60df51b9a8122aa2c86844c48740eb) R5 7 11 11 22 (by decide) p6_11 p6_11 (by decide)
theorem p6_23 : PowerClaim 23 F R5 23 R6 := by
  exact mulStep 23 F r6_22 R5 R6 (encodedSized 32 3 60 0x5c16e21d715b4936c8c5154e803448138b23a92a138c9418e530d24245348a8e285093294a8) R5 7 22 1 23 (by decide) p6_22 u6 (by decide)
theorem frob6 : FrobClaim 23 F 6 R6 :=
  powerStepAt 23 F R5 R6 5 6 (by decide) frob5 p6_23
def R7 : Digits := (encodedSized 32 3 60 0x80c80a81091d960636744a207134c0286873a0a103a0c992d3124347b28ca2a15080748580e)
theorem u7 : PowerClaim 23 F R6 1 R6 := powOneStep 23 _ _
def r7_2 : Digits := (encodedSized 32 3 60 0xb4e49380c315000a31c933046154a58d9d33240542a0550c8622ea150ea899ded3d9d44aeb2)
theorem p7_2 : PowerClaim 23 F R6 2 r7_2 := by
  exact mulStep 23 F R6 R6 r7_2 (encodedSized 32 3 60 0x4a928aa24c751a48c1ec1b482839c698e62b51e84a0928312e884734ac5030d671424b3be05) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 32 3 61 0xe889d692c94180ed23df47c9ce52234aacd3a49ca03993609083a442981064255223972130c1)
theorem p7_4 : PowerClaim 23 F R6 4 r7_4 := by
  exact mulStep 23 F r7_2 r7_2 r7_4 (encodedSized 32 3 58 0x27b44a19152c7358f9524c554f25b62438a2858a2c83eceaa5b191574894ed330711c4ab) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 32 3 61 0x127d5707122162886acda114ce01a980812b34a4f148e69986963313398652200910d004b4681)
theorem p7_5 : PowerClaim 23 F R6 5 r7_5 := by
  exact mulStep 23 F r7_4 R6 r7_5 (encodedSized 32 3 60 0x9bd759502615a0e0b125789533b645508b33410ba9e0daccb142ab381664655a08254828df1) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 32 3 61 0x13154ed905a25ceb39ca5654ad309d746d5c9385a7995c764e4da018a7d2501220910d8fb1815)
theorem p7_10 : PowerClaim 23 F R6 10 r7_10 := by
  exact mulStep 23 F r7_5 r7_5 r7_10 (encodedSized 32 3 60 0x125956b9a9a592f336346344b59e562c5098acf473a491d9c1948c71d2a6991400c6b26120a) R6 7 5 5 10 (by decide) p7_5 p7_5 (by decide)
def r7_11 : Digits := (encodedSized 32 3 61 0x7130d44cece292d604c337022564ec18928b044c109a954555644dad1048b1026f0cd3444acc)
theorem p7_11 : PowerClaim 23 F R6 11 r7_11 := by
  exact mulStep 23 F r7_10 R6 r7_11 (encodedSized 32 3 60 0x5b69450471885a99be36120e822590201e50b90a9bdc0424aa3c1f58d994b0ccd79ce670913) R6 7 10 1 11 (by decide) p7_10 u7 (by decide)
def r7_22 : Digits := (encodedSized 32 3 61 0xea5a0a711a621ed66adc4495a230635029558ca702302d94cc074cc39406111cc5482aa71d07)
theorem p7_22 : PowerClaim 23 F R6 22 r7_22 := by
  exact mulStep 23 F r7_11 r7_11 r7_22 (encodedSized 32 3 60 0x18a50781501894779cab748aaaadc5694e3749af71a10885b561df502ce562e6bad24c9108c) R6 7 11 11 22 (by decide) p7_11 p7_11 (by decide)
theorem p7_23 : PowerClaim 23 F R6 23 R7 := by
  exact mulStep 23 F r7_22 R6 R7 (encodedSized 32 3 60 0x985cd1c98d10e422126b49c2c2b8f1836333c19293830611889bc06a5180988621818f74573) R6 7 22 1 23 (by decide) p7_22 u7 (by decide)
theorem frob7 : FrobClaim 23 F 7 R7 :=
  powerStepAt 23 F R6 R7 6 7 (by decide) frob6 p7_23
def R8 : Digits := (encodedSized 32 3 61 0x1209aaa1b9a138c2940de969a51a8d708a9ae38d0d6d0093ce4e859cda4cc069624508107024e)
theorem u8 : PowerClaim 23 F R7 1 R7 := powOneStep 23 _ _
def r8_2 : Digits := (encodedSized 32 3 61 0x132be0c9adc719529389e964cb423da70c076b14923b02e38dec18ed5229ef18a632bc0f3a531)
theorem p8_2 : PowerClaim 23 F R7 2 r8_2 := by
  exact mulStep 23 F R7 R7 r8_2 (encodedSized 32 3 58 0x613a08f6be03911d463e27708645b08a126103a5433aacd8250f51e11241a531c16b184e) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 32 3 61 0x543ec56b129acd9060c51521ae65822616b1a328c8a4c010aa4918f62140833e66a2c0b21a75)
theorem p8_4 : PowerClaim 23 F R7 4 r8_4 := by
  exact mulStep 23 F r8_2 r8_2 r8_4 (encodedSized 32 3 60 0x8352b3cd40126a82d44f2386f5112f31c47935352466c23eac51571725e6b00289251228044) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 32 3 61 0x1198d0aa8cc118832524b0b5906a44ebb2e333b573894a5b4a6942d708219521696009484bdc3)
theorem p8_5 : PowerClaim 23 F R7 5 r8_5 := by
  exact mulStep 23 F r8_4 R7 r8_5 (encodedSized 32 3 59 0x2e21a9c4e988c63a565245a9354a090c634c0e87b9c900a486d4e6351338c86c0a1478ad04) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 32 3 61 0x40287342105a228b6ce25559e911d6f6d9d29c9029585333c9490a4c281a8a82064bd749802b)
theorem p8_10 : PowerClaim 23 F R7 10 r8_10 := by
  exact mulStep 23 F r8_5 r8_5 r8_10 (encodedSized 32 3 60 0x6b0f2a101098c152c1b6a3169125806124350110826841583482c136140959527882cca21e1) R7 7 5 5 10 (by decide) p8_5 p8_5 (by decide)
def r8_11 : Digits := (encodedSized 32 3 61 0x159c4d5620a6595d36d486240a6ab248186649b80303e6692dae48a08a9a84895602aece356c3)
theorem p8_11 : PowerClaim 23 F R7 11 r8_11 := by
  exact mulStep 23 F r8_10 R7 r8_11 (encodedSized 32 3 59 0x4a262cc06251d5ac1271d1f21be63b3aa3739ee245b202e4853585084622be2c306908cec5) R7 7 10 1 11 (by decide) p8_10 u8 (by decide)
def r8_22 : Digits := (encodedSized 32 3 61 0x46994e28e423ac2b3a2a4422c803a6f3855280ac06450035522900ab1d845429ec9408990ed6)
theorem p8_22 : PowerClaim 23 F R7 22 r8_22 := by
  exact mulStep 23 F r8_11 r8_11 r8_22 (encodedSized 32 3 60 0x23224701cca00cb44aa539191344069a48b10834249d0605627d1ee2420f8598d5bc6c62672) R7 7 11 11 22 (by decide) p8_11 p8_11 (by decide)
theorem p8_23 : PowerClaim 23 F R7 23 R8 := by
  exact mulStep 23 F r8_22 R7 R8 (encodedSized 32 3 59 0x4a4310c7362662ac80174c839c6218d8ef301c74c59461ac68410360a8171e31b304e5304e) R7 7 22 1 23 (by decide) p8_22 u8 (by decide)
theorem frob8 : FrobClaim 23 F 8 R8 :=
  powerStepAt 23 F R7 R8 7 8 (by decide) frob7 p8_23
def R9 : Digits := (encodedSized 32 3 61 0x5224ad31d0b5368f22df291e503964db4eb48382c01e93245e81458c3bde734e636acc14500e)
theorem u9 : PowerClaim 23 F R8 1 R8 := powOneStep 23 _ _
def r9_2 : Digits := (encodedSized 32 3 61 0x16239d59b5e8b3c3554e3331e069d490921af732b49240284c8d42d442204499940a100e7a244)
theorem p9_2 : PowerClaim 23 F R8 2 r9_2 := by
  exact mulStep 23 F R8 R8 r9_2 (encodedSized 32 3 60 0x12ca653626b390f0450aab4ad3016714850a240ba59030a503601f23cd024b5609c1323bdd3) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 32 3 61 0xb118c584e0391aa55094f58a6c0da0a62447a35242814759cc95246b2d81234de68b63323471)
theorem p9_4 : PowerClaim 23 F R8 4 r9_4 := by
  exact mulStep 23 F r9_2 r9_2 r9_4 (encodedSized 32 3 60 0xb807946242a5c15a0ac044e755860b18af50014680cb190913c0c43114a80ea911515a86ac) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 32 3 61 0xf652b538e66614a6520c722d8968ed40cc432c28358245a0c8b55260149d3b356e43d841c22e)
theorem p9_5 : PowerClaim 23 F R8 5 r9_5 := by
  exact mulStep 23 F r9_4 R8 r9_5 (encodedSized 32 3 60 0x728289060b728cb5a6d5715a118267586146a096490d578d29a2192959130a22e650253c083) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 32 3 61 0x12008d140682189897c0c354c4d710126b16555901584400484e5ceb4410ea0d19260836b4921)
theorem p9_10 : PowerClaim 23 F R8 10 r9_10 := by
  exact mulStep 23 F r9_5 r9_5 r9_10 (encodedSized 32 3 60 0x95275032c06c0a7825225d96e21235a12512ba130cc8334ce4901419b62d6c1329c46e30846) R8 7 5 5 10 (by decide) p9_5 p9_5 (by decide)
def r9_11 : Digits := (encodedSized 32 3 61 0xb80dd5639764196718cf12cd473c90a04c52909698492a3a8b00592aa0e0b02568a4d8fa4e28)
theorem p9_11 : PowerClaim 23 F R8 11 r9_11 := by
  exact mulStep 23 F r9_10 R8 r9_11 (encodedSized 32 3 60 0x142634c8a964156885b690051b4cc61568a226629c988606a49296078aa38c482331673a694) R8 7 10 1 11 (by decide) p9_10 u9 (by decide)
def r9_22 : Digits := (encodedSized 32 3 61 0x155914892c961b66c511c849a764986588591995483cd158be2783eafa29ae9d4b479e6f5ba48)
theorem p9_22 : PowerClaim 23 F R8 22 r9_22 := by
  exact mulStep 23 F r9_11 r9_11 r9_22 (encodedSized 32 3 60 0x306359a4964a6a833e29122aa05200a504370251309ea026ad512c965a2a32e2db12d240e12) R8 7 11 11 22 (by decide) p9_11 p9_11 (by decide)
theorem p9_23 : PowerClaim 23 F R8 23 R9 := by
  exact mulStep 23 F r9_22 R8 R9 (encodedSized 32 3 60 0x508e690cce5ac085052221cef99e8c3d2cf6860fb50348b8e86910b6cc948c251020a265994) R8 7 22 1 23 (by decide) p9_22 u9 (by decide)
theorem frob9 : FrobClaim 23 F 9 R9 :=
  powerStepAt 23 F R8 R9 8 9 (by decide) frob8 p9_23
def R10 : Digits := (encodedSized 32 3 61 0xf44dd14a0b261df23b8b600168a2d315bda2212d244a0ea90087b8365ae2483c537b82cb0520)
theorem u10 : PowerClaim 23 F R9 1 R9 := powOneStep 23 _ _
def r10_2 : Digits := (encodedSized 32 3 61 0x6b018572d20458485d433235550ba2e791683228903c6674c6d684426b4d518169895f353e06)
theorem p10_2 : PowerClaim 23 F R9 2 r10_2 := by
  exact mulStep 23 F R9 R9 r10_2 (encodedSized 32 3 60 0x13cb022cb598287aae81110b03cce49a825820c3a9e16858747a1f3524296368b83ce323174) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 32 3 61 0x642e08101a06bd0d6b129b0649a1ea5b54866b8138499118ab6a02a5290a1ab985659cf25227)
theorem p10_4 : PowerClaim 23 F R9 4 r10_4 := by
  exact mulStep 23 F r10_2 r10_2 r10_4 (encodedSized 32 3 60 0x6d675a9ad69c2162c6263aea99d8a929cf0708c96b202598117362084036700322d8437ae74) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 32 3 61 0x15212ab3a852a89c9529a4311ae5ad097260f1a021b54cea15886c4b6558b498d82588ccad982)
theorem p10_5 : PowerClaim 23 F R9 5 r10_5 := by
  exact mulStep 23 F r10_4 R9 r10_5 (encodedSized 32 3 60 0x3adabb59ca98d4b798e0118881104d4858d204a35894990cc962150805857ba0bb50c26c495) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 32 3 61 0x35cd305926b142a03d96c8d027a8db3609540056c416323d6a86a0029ad733304780ec543e92)
theorem p10_10 : PowerClaim 23 F R9 10 r10_10 := by
  exact mulStep 23 F r10_5 r10_5 r10_10 (encodedSized 32 3 60 0x20d21654c51456383d8954469656d192ad339d3232a5409c464ca9411eac6a46482e3161447) R9 7 5 5 10 (by decide) p10_5 p10_5 (by decide)
def r10_11 : Digits := (encodedSized 32 3 61 0x156aeca7b5536a2304296d3852899e0b054035d04d18823b2513419762b4d488cac198e060265)
theorem p10_11 : PowerClaim 23 F R9 11 r10_11 := by
  exact mulStep 23 F r10_10 R9 r10_11 (encodedSized 32 3 60 0x79aab1850b9c00c78ce2aa12b914c4294ca32a439596b88d56a8df555195a2525b3dc6b3603) R9 7 10 1 11 (by decide) p10_10 u10 (by decide)
def r10_22 : Digits := (encodedSized 32 3 61 0x5430522994d0ae0f6a42d43a25711f0b38e18a4322554a121d6ab5a48a5e86954d9d15260924)
theorem p10_22 : PowerClaim 23 F R9 22 r10_22 := by
  exact mulStep 23 F r10_11 r10_11 r10_22 (encodedSized 32 3 60 0x23525aa833086b1149281a1afb1d728ac51a4ece7b4a29b02e7b48f73a09b1655b25872a581) R9 7 11 11 22 (by decide) p10_11 p10_11 (by decide)
theorem p10_23 : PowerClaim 23 F R9 23 R10 := by
  exact mulStep 23 F r10_22 R9 R10 (encodedSized 32 3 60 0x13206248d2a50362c48b30a28608cf2187039d8d78ca23a575a59a7881313148a4126555492) R9 7 22 1 23 (by decide) p10_22 u10 (by decide)
theorem frob10 : FrobClaim 23 F 10 R10 :=
  powerStepAt 23 F R9 R10 9 10 (by decide) frob9 p10_23
def R11 : Digits := (encodedSized 32 3 61 0xf2112b3cdc832d07b5a4e0324520503002340ac08051c1319b1aa2d485a8c14dcba28eeb5014)
theorem u11 : PowerClaim 23 F R10 1 R10 := powOneStep 23 _ _
def r11_2 : Digits := (encodedSized 32 3 61 0x91c47189a240cde58a4e5839f1402cf7aa93904aba8e559a8286ae26b35243a5443c80b88ca8)
theorem p11_2 : PowerClaim 23 F R10 2 r11_2 := by
  exact mulStep 23 F R10 R10 r11_2 (encodedSized 32 3 60 0x93cc1b35cd54629709acad4e7680080cdf610d8354d07a34b1122532a54a4c8521adc33c544) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 32 3 61 0x4a2de815644a90958d5220499468d4f926c25d0914a513b3a8c2b1b695a76396d51da0278e29)
theorem p11_4 : PowerClaim 23 F R10 4 r11_4 := by
  exact mulStep 23 F r11_2 r11_2 r11_4 (encodedSized 32 3 60 0x64d514c129341c10a1eb7416098d8f9050a2ade011986600f582de51460f30a0a7052179267) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 32 3 61 0x1273e508d2522240f885e8041169923618445908f2202b464e52004c661636ad9f531d0821960)
theorem p11_5 : PowerClaim 23 F R10 5 r11_5 := by
  exact mulStep 23 F r11_4 R10 r11_5 (encodedSized 32 3 60 0x74d44a55f323d5128e531cca7841a52592b7a16e629c058560142613252fac1e272e6210d60) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 32 3 61 0x1018842059251088320c54389ed821c51c8e87d52c54ea88492742de542c8b2b50841103410d0)
theorem p11_10 : PowerClaim 23 F R10 10 r11_10 := by
  exact mulStep 23 F r11_5 r11_5 r11_10 (encodedSized 32 3 60 0x14d43655821458d32e2c63e452581470ccc74132ac8d63d9453210b3a0478dab3510b515648) R10 7 5 5 10 (by decide) p11_5 p11_5 (by decide)
def r11_11 : Digits := (encodedSized 32 3 61 0x9206919d48d82c0d352cb14dd6522830a403a408e5a9ce180b17448571da3ac1527a9eb7b0e6)
theorem p11_11 : PowerClaim 23 F R10 11 r11_11 := by
  exact mulStep 23 F r11_10 R10 r11_11 (encodedSized 32 3 60 0x50a56a81220d48a64c49841667565683052851098bd8a7812299e947a4a701174ad56f30123) R10 7 10 1 11 (by decide) p11_10 u11 (by decide)
def r11_22 : Digits := (encodedSized 32 3 61 0x5341a798c412b543341297a874b5804954f1438cd710f2154c7989049202b40a56954cb18189)
theorem p11_22 : PowerClaim 23 F R10 22 r11_22 := by
  exact mulStep 23 F r11_11 r11_11 r11_22 (encodedSized 32 3 60 0x6394740112394537c06360e4a6b531596b4042169c8a43549284aac3d96893ca0658106a195) R10 7 11 11 22 (by decide) p11_11 p11_11 (by decide)
theorem p11_23 : PowerClaim 23 F R10 23 R11 := by
  exact mulStep 23 F r11_22 R10 R11 (encodedSized 32 3 60 0x324239ce6c9902965a204b00c5314542916688f3842a75d273700a22a8d18d04f64da8798ea) R10 7 22 1 23 (by decide) p11_22 u11 (by decide)
theorem frob11 : FrobClaim 23 F 11 R11 :=
  powerStepAt 23 F R10 R11 10 11 (by decide) frob10 p11_23
def R12 : Digits := (encodedSized 32 3 61 0xd5bd8b73ec6206221b0b43166b3add55d5484186d6b994929f2738ad82426080645bdae628ca)
theorem u12 : PowerClaim 23 F R11 1 R11 := powOneStep 23 _ _
def r12_2 : Digits := (encodedSized 32 3 61 0x298e213247520a76602a189e6a729aea5446612733a9eb816527ce8431c8d954caa4e338996a)
theorem p12_2 : PowerClaim 23 F R11 2 r12_2 := by
  exact mulStep 23 F R11 R11 r12_2 (encodedSized 32 3 60 0x92a6b7b0493a90a812c59ba0f0d62d6b2839a0412ba556496f3a9ee342cf1b935b55aca0cac) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 32 3 61 0xb9166a980d389080399caa2ca899aafa0c646b58871a1110420a4a94a5187b0d0f64a1505220)
theorem p12_4 : PowerClaim 23 F R11 4 r12_4 := by
  exact mulStep 23 F r12_2 r12_2 r12_4 (encodedSized 32 3 60 0x20dc0951e2b58134b1528ca50620565aecf5a9ee136cb9b0ceac8cf09d017262979c56134d3) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 32 3 61 0x253c514892b2b58f651ac1c0ad298b119150a0dcc5a82310d4f538806864f498728ce2ca2d04)
theorem p12_5 : PowerClaim 23 F R11 5 r12_5 := by
  exact mulStep 23 F r12_4 R11 r12_5 (encodedSized 32 3 60 0x22d02a582262d102b0891954572c67a3c684d690b40489a445b0ccfb5602631f0926c454a02) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 32 3 61 0x3a180e4d4421cd25ad00c441043d1070a2ca02210410563d6ce82cf442616515c4826278d4e5)
theorem p12_10 : PowerClaim 23 F R11 10 r12_10 := by
  exact mulStep 23 F r12_5 r12_5 r12_10 (encodedSized 32 3 60 0x236ab3d9021012838648a9da86a0c41c1a7a34806952e9d2151948615a509c2a07200185806) R11 7 5 5 10 (by decide) p12_5 p12_5 (by decide)
def r12_11 : Digits := (encodedSized 32 3 61 0x2a84f482d029358d80088380ad31ec55b0d25b2a41152f0220a50ea08ba76348c1128f52b472)
theorem p12_11 : PowerClaim 23 F R11 11 r12_11 := by
  exact mulStep 23 F r12_10 R11 r12_11 (encodedSized 32 3 60 0xb388c0cc053cc0c4c64d4ae4ea4e80b192d5120d216a60898fb1c65b26858bdc20948a918e5) R11 7 10 1 11 (by decide) p12_10 u12 (by decide)
def r12_22 : Digits := (encodedSized 32 3 61 0x4abd894048b9d4b57ae6fa16c9a0d680ce507daa1b113553d9299c610da1159d8b124cf2b1f0)
theorem p12_22 : PowerClaim 23 F R11 22 r12_22 := by
  exact mulStep 23 F r12_11 r12_11 r12_22 (encodedSized 32 3 60 0x22d2900dac7a6c008c14905d61164e7b8ea8b9e1a49732890f0be90438939204db4a0b6c487) R11 7 11 11 22 (by decide) p12_11 p12_11 (by decide)
theorem p12_23 : PowerClaim 23 F R11 23 R12 := by
  exact mulStep 23 F r12_22 R11 R12 (encodedSized 32 3 60 0x7488915695ab0b4b0ecfb2d2d34c68445115a46a91ccd1388803062006a91a9f35a2c188106) R11 7 22 1 23 (by decide) p12_22 u12 (by decide)
theorem frob12 : FrobClaim 23 F 12 R12 :=
  powerStepAt 23 F R11 R12 11 12 (by decide) frob11 p12_23
def R13 : Digits := (encodedSized 32 3 61 0x6ab42e3142465a8f6d56c3866060145754a1951cb642202824c23d718563570e2059656328e6)
theorem u13 : PowerClaim 23 F R12 1 R12 := powOneStep 23 _ _
def r13_2 : Digits := (encodedSized 32 3 61 0x1448e44c4f10b0ea6559370e25425757d43284587412a71da16aa28a58c2b94ceea187061cb3)
theorem p13_2 : PowerClaim 23 F R12 2 r13_2 := by
  exact mulStep 23 F R12 R12 r13_2 (encodedSized 32 3 60 0x4088ea9de472596b45868a06f1b0d21b90861cf3a99958cdeb34d6903cb634236858cf858d1) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 32 3 61 0x434911618ad0da888c2246c8056b8e12ca620b48844922a3c63051ab154a192d8f008246acd0)
theorem p13_4 : PowerClaim 23 F R12 4 r13_4 := by
  exact mulStep 23 F r13_2 r13_2 r13_4 (encodedSized 32 3 60 0xbe6209c43354ca782a218a2b449b259648449b49188a48dcdb3cd122d4602086abdb355400) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 32 3 61 0xfa8a4f791323110c7c1a631e154280f50e86851ce5a6068c1ec1248544a702985143ea571e07)
theorem p13_5 : PowerClaim 23 F R12 5 r13_5 := by
  exact mulStep 23 F r13_4 R12 r13_5 (encodedSized 32 3 60 0x305331c1e789a346564694516209ca19e418d930a2456a21347aa8220e910862483cd290a44) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 32 3 61 0x951882a16915489019e32786ab5084c336167b4c318ed053e73438b61a0110c8c0704b1a44ae)
theorem p13_10 : PowerClaim 23 F R12 10 r13_10 := by
  exact mulStep 23 F r13_5 r13_5 r13_10 (encodedSized 32 3 60 0x9398778527120f69490564e282244d53401390ea1d54d040ceb2a0a3a1216b8c050e8d45011) R12 7 5 5 10 (by decide) p13_5 p13_5 (by decide)
def r13_11 : Digits := (encodedSized 32 3 61 0x142bd66500d3808a53d48342293a116b8946a1a9720964b6b976426476226008e567d00c7254d)
theorem p13_11 : PowerClaim 23 F R12 11 r13_11 := by
  exact mulStep 23 F r13_10 R12 r13_11 (encodedSized 32 3 60 0x151440926f10ed5398e501649011b31c5514522328a7604927ac946a81470044313ece3a9b1) R12 7 10 1 11 (by decide) p13_10 u13 (by decide)
def r13_22 : Digits := (encodedSized 32 3 61 0xd03164959e9acac54cce799eb6715c88c141242a31cd805c92d13c166c6545854344902910e9)
theorem p13_22 : PowerClaim 23 F R12 22 r13_22 := by
  exact mulStep 23 F r13_11 r13_11 r13_22 (encodedSized 32 3 60 0x49c366d1133906d6d4820852f6c863395a569ea8301e7524d1ad8c36cec72cde929ca72596c) R12 7 11 11 22 (by decide) p13_11 p13_11 (by decide)
theorem p13_23 : PowerClaim 23 F R12 23 R13 := by
  exact mulStep 23 F r13_22 R12 R13 (encodedSized 32 3 60 0x4514c6068a29d65b44d5a314875a15728ad9d916815965d2707c66c18653a142c8c14a6b644) R12 7 22 1 23 (by decide) p13_22 u13 (by decide)
theorem frob13 : FrobClaim 23 F 13 R13 :=
  powerStepAt 23 F R12 R13 12 13 (by decide) frob12 p13_23
def R14 : Digits := (encodedSized 32 3 61 0x12088871c6506326d35a0672aa528400099058c1ecaaa05ad20b6882b192b54292154d5054472)
theorem u14 : PowerClaim 23 F R13 1 R13 := powOneStep 23 _ _
def r14_2 : Digits := (encodedSized 32 3 61 0x1690625a38407994022ecc4d645634c63a016b11839c1c55d6114c2401d9e74a1ecb15404a225)
theorem p14_2 : PowerClaim 23 F R13 2 r14_2 := by
  exact mulStep 23 F R13 R13 r14_2 (encodedSized 32 3 60 0x6a4d52c132599b048103b298a48e7061c4a3214ca50f69a2c0b14476a68c2a2ca989a1a54b3) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 32 3 61 0x9a0a427bd32131211452729ca39890623ecd09c8213ec8830725a127998044d8c72a0a53cec9)
theorem p14_4 : PowerClaim 23 F R13 4 r14_4 := by
  exact mulStep 23 F r14_2 r14_2 r14_4 (encodedSized 32 3 60 0xa62859cd653d40151e91cec37c922736aa199728b44340d6d4dacc0054e72514051521b06f) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 32 3 61 0x149512372d684018f686b369975108af9c6748544e984cb25236319b57496e6a14e9414b8aaaa)
theorem p14_5 : PowerClaim 23 F R13 5 r14_5 := by
  exact mulStep 23 F r14_4 R13 r14_5 (encodedSized 32 3 60 0x40a66b0dec5ca099592f68e42b15a245a906ad2145581435c1b205574531a94684168d42c81) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 32 3 61 0x143a949260b201b6344469400b9414519044058c043d2d318637d8d270616906c48109412864)
theorem p14_10 : PowerClaim 23 F R13 10 r14_10 := by
  exact mulStep 23 F r14_5 r14_5 r14_10 (encodedSized 32 3 60 0x4d4600d4727c68c6524b188098962111e252c0c1b5a217bca5814d45bcb1b30322b89374d95) R13 7 5 5 10 (by decide) p14_5 p14_5 (by decide)
def r14_11 : Digits := (encodedSized 32 3 61 0x1310e8071e338462eb540d9328f8bcef78c0fb18440a6489140619ad4932625220e9cdc82316b)
theorem p14_11 : PowerClaim 23 F R13 11 r14_11 := by
  exact mulStep 23 F r14_10 R13 r14_11 (encodedSized 32 3 60 0x345a4780a22944533472535a384d52840563acd4aaeb154090a58b0394a852dae3d40594185) R13 7 10 1 11 (by decide) p14_10 u14 (by decide)
def r14_22 : Digits := (encodedSized 32 3 61 0xbacdc390a4f9290f7810c7cd6399e11731c61b5e61ae7369254508e18523371ec51340c514f0)
theorem p14_22 : PowerClaim 23 F R13 22 r14_22 := by
  exact mulStep 23 F r14_11 r14_11 r14_22 (encodedSized 32 3 60 0x839c0689166ba92512149a10c52d324028495a9534d0698223a0400ab9c35c4cb045a263c85) R13 7 11 11 22 (by decide) p14_11 p14_11 (by decide)
theorem p14_23 : PowerClaim 23 F R13 23 R14 := by
  exact mulStep 23 F r14_22 R13 R14 (encodedSized 32 3 60 0xa3cec98c23a226f54dc894d6b82a4f21e5338ccd0206b6998b230edb3d4d949143355634aa7) R13 7 22 1 23 (by decide) p14_22 u14 (by decide)
theorem frob14 : FrobClaim 23 F 14 R14 :=
  powerStepAt 23 F R13 R14 13 14 (by decide) frob13 p14_23
def R15 : Digits := (encodedSized 32 3 61 0x1010536600705b931550c911de8696a584620918126088838069588c38ce8633883b581622e36)
theorem u15 : PowerClaim 23 F R14 1 R14 := powOneStep 23 _ _
def r15_2 : Digits := (encodedSized 32 3 61 0xc43d88008532300862cee7528e5d16a734ed9ad80b1811a35051a21043ec40c8d614c8d0b003)
theorem p15_2 : PowerClaim 23 F R14 2 r15_2 := by
  exact mulStep 23 F R14 R14 r15_2 (encodedSized 32 3 60 0x12ecd93ed0211e948d4004a9040dc493000095d66940a340844b9802b0d0334102b9476c46c) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 32 3 61 0x6138f461e957b02d0d28442d8b3a260388834b08e49d86036558252c5496a3183338a6b18e89)
theorem p15_4 : PowerClaim 23 F R14 4 r15_4 := by
  exact mulStep 23 F r15_2 r15_2 r15_4 (encodedSized 32 3 60 0x308612bd237bc68815b57c6340bac015a0dac00c43a34a1df1014a4a51568054b421a40b540) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 32 3 61 0x96a42c8a560a017568aad5a0c14d00d245f0440cf92eb66bd363b4157c92884c2ba366f0bd32)
theorem p15_5 : PowerClaim 23 F R14 5 r15_5 := by
  exact mulStep 23 F r15_4 R14 r15_5 (encodedSized 32 3 60 0x80d893c0d494c6204a69319ce15529214e784c484ade41ce66948755088004e1109885a5ab4) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 32 3 61 0x16d4697482182cf63a0e163c463c1b5a3a6e0ac890822f6b450a9ea7205aa721335ad6a20210)
theorem p15_10 : PowerClaim 23 F R14 10 r15_10 := by
  exact mulStep 23 F r15_5 r15_5 r15_10 (encodedSized 32 3 60 0x63cec39d75390138a1e9725aba91223467442466122c66b11180a935acb5a95644d1c843007) R14 7 5 5 10 (by decide) p15_5 p15_5 (by decide)
def r15_11 : Digits := (encodedSized 32 3 61 0xe7425351d2dad951526ceaadb45a24881ece6bd2973df0ad5cc0d454558b405661745094c6af)
theorem p15_11 : PowerClaim 23 F R14 11 r15_11 := by
  exact mulStep 23 F r15_10 R14 r15_11 (encodedSized 32 3 60 0x92811395340a5b21c973416a312d31028ce53dc599ec6191f174c43b364d2162a0a8660bc4d) R14 7 10 1 11 (by decide) p15_10 u15 (by decide)
def r15_22 : Digits := (encodedSized 32 3 61 0x131cc8e71083804d3790c4815f540c679c58154ec02414a41885448b3610a281c20628f3732c8)
theorem p15_22 : PowerClaim 23 F R14 22 r15_22 := by
  exact mulStep 23 F r15_11 r15_11 r15_22 (encodedSized 32 3 60 0x63033a32d61846caa982a3e870b69540e4912a0008ca449c0b60d767282c52c635490720012) R14 7 11 11 22 (by decide) p15_11 p15_11 (by decide)
theorem p15_23 : PowerClaim 23 F R14 23 R15 := by
  exact mulStep 23 F r15_22 R14 R15 (encodedSized 32 3 60 0xa1ec0a0616099ad6b5f40b9b2418f01552c2a274938906d2a679665094c00526f2a67480128) R14 7 22 1 23 (by decide) p15_22 u15 (by decide)
theorem frob15 : FrobClaim 23 F 15 R15 :=
  powerStepAt 23 F R14 R15 14 15 (by decide) frob14 p15_23
def R16 : Digits := (encodedSized 32 3 61 0x118522ad875696009cca45b873b48445c8b482184521215b04073ac77448f395a9aa5c514820)
theorem u16 : PowerClaim 23 F R15 1 R15 := powOneStep 23 _ _
def r16_2 : Digits := (encodedSized 32 3 61 0x454255a25c35d632341c81120b1ae70855c60360e291c28322d2b1832520653092a9c48414ea)
theorem p16_2 : PowerClaim 23 F R15 2 r16_2 := by
  exact mulStep 23 F R15 R15 r16_2 (encodedSized 32 3 60 0x1bcf36d6cc41954aad463ac733a62a650ea0bc6c00124038c990e753946b935a113a8b20a10) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 32 3 61 0x111ec729a520c6901cea74452218d345b090520a31a98715a659896794d847142f43d2ba912c)
theorem p16_4 : PowerClaim 23 F R15 4 r16_4 := by
  exact mulStep 23 F r16_2 r16_2 r16_4 (encodedSized 32 3 60 0x848ac48dcf48cf08d14b3bc8eb0966aac4c5ccee93d288a234a3e0da8ea482ea9a5196315a2) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 32 3 61 0x155d8b31c4880bab5805a87b53251e743248780e361b1e488d3500cc29aced59de832691abaa7)
theorem p16_5 : PowerClaim 23 F R15 5 r16_5 := by
  exact mulStep 23 F r16_4 R15 r16_5 (encodedSized 32 3 60 0x8492d71c85348c9b34881a69274ea2a4cca0cc29588939c4c03c5a3355702a9b09baaf758f5) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 32 3 61 0x1101e5303cd2452c30ad470a02c2c268795736a8a39cc33552cb99ac8694e0894a7acc7159004)
theorem p16_10 : PowerClaim 23 F R15 10 r16_10 := by
  exact mulStep 23 F r16_5 r16_5 r16_10 (encodedSized 32 3 60 0x25424789084cc8668e4f58ab47408c434ee901429282ea4d6f109f08100570823ac667a984c) R15 7 5 5 10 (by decide) p16_5 p16_5 (by decide)
def r16_11 : Digits := (encodedSized 32 3 61 0x97aa7653a67680c5ac902789a670c2aa34a27d2653457229106658475861328aa0320ec85985)
theorem p16_11 : PowerClaim 23 F R15 11 r16_11 := by
  exact mulStep 23 F r16_10 R15 r16_11 (encodedSized 32 3 60 0x9bd402a2506128432e040d9a52b54e7994829803941c51b16cb5265618ce421a7181f130050) R15 7 10 1 11 (by decide) p16_10 u16 (by decide)
def r16_22 : Digits := (encodedSized 32 3 61 0x61c5aa4dad600c048aecc9ade0216d48020024003198549c6d680c6b8846e1318a04833a56b4)
theorem p16_22 : PowerClaim 23 F R15 22 r16_22 := by
  exact mulStep 23 F r16_11 r16_11 r16_22 (encodedSized 32 3 60 0x616cc3b18e73d8730dcab4816805ea21a60922612b12673189118ce706602c62509024406c9) R15 7 11 11 22 (by decide) p16_11 p16_11 (by decide)
theorem p16_23 : PowerClaim 23 F R15 23 R16 := by
  exact mulStep 23 F r16_22 R15 R16 (encodedSized 32 3 60 0x22944b4d704b900a82d29c2b4acaa31a0a7348ee8466b1ac2aa55048d0900c8e685833a4dea) R15 7 22 1 23 (by decide) p16_22 u16 (by decide)
theorem frob16 : FrobClaim 23 F 16 R16 :=
  powerStepAt 23 F R15 R16 15 16 (by decide) frob15 p16_23
def R17 : Digits := (encodedSized 32 3 61 0x353c0a33691289afb2461890c2b11434a69429e6f44d407c44b3ba3053e31a892fa2c8c0896a)
theorem u17 : PowerClaim 23 F R16 1 R16 := powOneStep 23 _ _
def r17_2 : Digits := (encodedSized 32 3 61 0x7a54eaa54944542e71d292104b50dae3cc8713c29291eb8d8eb6bd6e295e300675a32cb5a9d6)
theorem p17_2 : PowerClaim 23 F R16 2 r17_2 := by
  exact mulStep 23 F R16 R16 r17_2 (encodedSized 32 3 60 0x9523836403d212480d4696017b5c42484b631727cd705d0143d0e653a5109c0c8941579a6b) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 32 3 61 0x112b80290cd494d51886d35552d8323318da932da075995025c391c144c486908c1184e9abed5)
theorem p17_4 : PowerClaim 23 F R16 4 r17_4 := by
  exact mulStep 23 F r17_2 r17_2 r17_4 (encodedSized 32 3 60 0x185949b66d55a410a1c4895b45006fb2551801ce446255b841694b2ac2089b8c5746106b1ea) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 32 3 61 0xe5b945b452b1a12b128cf38232b4e4e0991124845a4250485108842b54cce620a0131f1a1ccc)
theorem p17_5 : PowerClaim 23 F R16 5 r17_5 := by
  exact mulStep 23 F r17_4 R16 r17_5 (encodedSized 32 3 60 0x8c187a390b884a16b8477bd8b74e0cac80101e6c5a1b665a2d6b089051ac8d9d16920a4a2a6) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 32 3 61 0xf9b6670b8231d0c894035994c915068b0c432385083d68984e8351e55082f61c2da0e7434a92)
theorem p17_10 : PowerClaim 23 F R16 10 r17_10 := by
  exact mulStep 23 F r17_5 r17_5 r17_10 (encodedSized 32 3 60 0x6500211ed0a92887128f4b048680e82566b9186d13aa46c9ec7d98162e3385ac344c11b1426) R16 7 5 5 10 (by decide) p17_5 p17_5 (by decide)
def r17_11 : Digits := (encodedSized 32 3 61 0x97b0107bdef93093a0c852a5e95ac253c0064d405044c05ba120ac6883ceb60962aaea3638ac)
theorem p17_11 : PowerClaim 23 F R16 11 r17_11 := by
  exact mulStep 23 F r17_10 R16 r17_11 (encodedSized 32 3 60 0x78d8b019127bd0c0b96c6966e196528944d920cf44ce272e243bc4843d004a50e4d06eb12c6) R16 7 10 1 11 (by decide) p17_10 u17 (by decide)
def r17_22 : Digits := (encodedSized 32 3 61 0x10909ea1a2c053e411082a9c52268069b56543584d782d6a2aaa72d0f53cc84c14eb1c4d54551)
theorem p17_22 : PowerClaim 23 F R16 22 r17_22 := by
  exact mulStep 23 F r17_11 r17_11 r17_22 (encodedSized 32 3 60 0x61590325540c52c5048eb58a0989667a4143ae4795101149522184da18a933ab0052719a291) R16 7 11 11 22 (by decide) p17_11 p17_11 (by decide)
theorem p17_23 : PowerClaim 23 F R16 23 R17 := by
  exact mulStep 23 F r17_22 R16 R17 (encodedSized 32 3 60 0x8102f0002d7d061b51f4b49052dacd9ac8b6aa60a05f592495012d251e140260d6ade14b9e5) R16 7 22 1 23 (by decide) p17_22 u17 (by decide)
theorem frob17 : FrobClaim 23 F 17 R17 :=
  powerStepAt 23 F R16 R17 16 17 (by decide) frob16 p17_23
def R18 : Digits := (encodedSized 32 3 61 0x13308f124e0a3909119583a85683320e7bc530c4290363071e728880a8b56c24dec5d6287ae07)
theorem u18 : PowerClaim 23 F R17 1 R17 := powOneStep 23 _ _
def r18_2 : Digits := (encodedSized 32 3 61 0x103d09258d8fa916f4457371a4a2d1095a90e715b5a96291488a49a07b10e82958e588ae4aeac)
theorem p18_2 : PowerClaim 23 F R17 2 r18_2 := by
  exact mulStep 23 F R17 R17 r18_2 (encodedSized 32 3 60 0x494b5a45a74c1b59bc6183d118a5f1130e13000274901988ce6c8e37a8155bc077a04340842) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 32 3 61 0xa0a0ed418d63c1c683dd18bea62a468ac00fa8a363ba8801983b28454c6c61c0a48802460ded)
theorem p18_4 : PowerClaim 23 F R17 4 r18_4 := by
  exact mulStep 23 F r18_2 r18_2 r18_4 (encodedSized 32 3 60 0x1ba272d5254c68e735a59b0d6955496223311cb17050e63ea1809683d0209345171d710c8af) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 32 3 61 0x462a648a0cc95a4e525439b216888e599ed0984809d8ab642c84c6af90ad362a8b4a20a810a4)
theorem p18_5 : PowerClaim 23 F R17 5 r18_5 := by
  exact mulStep 23 F r18_4 R17 r18_5 (encodedSized 32 3 60 0x3922eac52074d432ac05238b03b814394ee340a8038a1551ac7544f74caaa4103822ccb3966) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 32 3 61 0xf295d05000a5882e884823bd9163e130c15071d4d62aa35a836589a2a8269149cc34e5558633)
theorem p18_10 : PowerClaim 23 F R17 10 r18_10 := by
  exact mulStep 23 F r18_5 r18_5 r18_10 (encodedSized 32 3 60 0x82d087ae66558c2709c5404b02919401d6380a72640edaa534514cfb08007a073049e07114d) R17 7 5 5 10 (by decide) p18_5 p18_5 (by decide)
def r18_11 : Digits := (encodedSized 32 3 61 0xc52ec5735202cc80b548e95ab403ecd94d8e9206d90cd4b154242c3255203448f1a18497c9cf)
theorem p18_11 : PowerClaim 23 F R17 11 r18_11 := by
  exact mulStep 23 F r18_10 R17 r18_11 (encodedSized 32 3 60 0xb14d310969a2ea9356a169a8f256314d60e8159458535329f4350d47c86a74c0722ac26a690) R17 7 10 1 11 (by decide) p18_10 u18 (by decide)
def r18_22 : Digits := (encodedSized 32 3 61 0x12900907b9a56513072e2e69c6a22c940860884c866c836932b058e437b0d1a3e270302110421)
theorem p18_22 : PowerClaim 23 F R17 22 r18_22 := by
  exact mulStep 23 F r18_11 r18_11 r18_22 (encodedSized 32 3 60 0x3114d4b174825620bd831bec8b38af94a1403a888b6441d02b49193a19c73d26a890a38d4c3) R17 7 11 11 22 (by decide) p18_11 p18_11 (by decide)
theorem p18_23 : PowerClaim 23 F R17 23 R18 := by
  exact mulStep 23 F r18_22 R17 R18 (encodedSized 32 3 60 0x44e4d91182188e20d2ac40c82b56751a56e53a87741c40161203905709965582844d334daca) R17 7 22 1 23 (by decide) p18_22 u18 (by decide)
theorem frob18 : FrobClaim 23 F 18 R18 :=
  powerStepAt 23 F R17 R18 17 18 (by decide) frob17 p18_23
def R19 : Digits := (encodedSized 32 3 61 0xcabcd58048a526152c10943071850145ade334a28596044a0ac9b2607d1690961449a6d7aaa6)
theorem u19 : PowerClaim 23 F R18 1 R18 := powOneStep 23 _ _
def r19_2 : Digits := (encodedSized 32 3 61 0x2aadaea068a49245246b668446602c38a16b50ccf2d96633de1899ef8866d528354490492846)
theorem p19_2 : PowerClaim 23 F R18 2 r19_2 := by
  exact mulStep 23 F R18 R18 r19_2 (encodedSized 32 3 60 0x816319990953e90182c19c5ed1c583722ae9199151a6d204057cecd79249b30e6995852b1cd) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 32 3 61 0x613228254ca7be4864a12a120242604288a92acd6982109d23303cb552dcca00d540cd4889f0)
theorem p19_4 : PowerClaim 23 F R18 4 r19_4 := by
  exact mulStep 23 F r19_2 r19_2 r19_4 (encodedSized 32 3 60 0x22c7693e65125813347693e1662cc500003024f514acab1ca76d90caacf6049e012cac12a2d) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 32 3 61 0x82c022a486da49eda904b805c5231e48184294a695902f691349d269748c61a4269b8aa29ed0)
theorem p19_5 : PowerClaim 23 F R18 5 r19_5 := by
  exact mulStep 23 F r19_4 R18 r19_5 (encodedSized 32 3 60 0xb19ad329d54bd150c8d0784b50366e9ae9453866600473850348033851ea700d4149ec33cb5) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 32 3 61 0x9621cdb49b16d26a88e72380480da405ac680b4ad6a910859106d1ca7c648a8644a11ac8da33)
theorem p19_10 : PowerClaim 23 F R18 10 r19_10 := by
  exact mulStep 23 F r19_5 r19_5 r19_10 (encodedSized 32 3 60 0x94291321c1822b15248b41d106c4323aece218e430c475ce918d0059488a3d0d670402b38a8) R18 7 5 5 10 (by decide) p19_5 p19_5 (by decide)
def r19_11 : Digits := (encodedSized 32 3 61 0x45daa92da554d66812941524646d52f79641246cc04da2714a5692421557440d256a1c47898b)
theorem p19_11 : PowerClaim 23 F R18 11 r19_11 := by
  exact mulStep 23 F r19_10 R18 r19_11 (encodedSized 32 3 60 0x54c0458a55326ab72e1098cf14b820314f4920ea8066ca950e8947039ec0a4e6a200cf518a8) R18 7 10 1 11 (by decide) p19_10 u19 (by decide)
def r19_22 : Digits := (encodedSized 32 3 61 0xc798e48540d5c8099a5484b40f4b8d4ad86f544ca59475a8e92925f13d560689cf504e4a4d75)
theorem p19_22 : PowerClaim 23 F R18 22 r19_22 := by
  exact mulStep 23 F r19_11 r19_11 r19_22 (encodedSized 32 3 60 0x80e826d9ab180443a40bb16512d6260ae89298b56be4c69dd505515a91cb95acc684a0ac893) R18 7 11 11 22 (by decide) p19_11 p19_11 (by decide)
theorem p19_23 : PowerClaim 23 F R18 23 R19 := by
  exact mulStep 23 F r19_22 R18 R19 (encodedSized 32 3 60 0xab82a556b44c2017be418926d124332b9b2a14d570db3a29411baa6352a2039823ad249382a) R18 7 22 1 23 (by decide) p19_22 u19 (by decide)
theorem frob19 : FrobClaim 23 F 19 R19 :=
  powerStepAt 23 F R18 R19 18 19 (by decide) frob18 p19_23
def R20 : Digits := (encodedSized 32 3 61 0x87160e8012d2a9f4248a09d166002068519679474884709d4b59ace494a31781aa8a9f2348c7)
theorem u20 : PowerClaim 23 F R19 1 R19 := powOneStep 23 _ _
def r20_2 : Digits := (encodedSized 32 3 61 0x108aa23282c3a24d13ac8e004a524675625a008c333012901a131302622e6c59e2b790c1204b5)
theorem p20_2 : PowerClaim 23 F R19 2 r20_2 := by
  exact mulStep 23 F R19 R19 r20_2 (encodedSized 32 3 60 0x33ece09d095462b8b9ef388a6b59526c652b14537a1e6b4a5024287b55c1724e1990b25c6c4) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 32 3 61 0x13abad63ba6c71de17323330e8e90c473be133414b63d53481ef28c8a4396434def7482e3b182)
theorem p20_4 : PowerClaim 23 F R19 4 r20_4 := by
  exact mulStep 23 F r20_2 r20_2 r20_4 (encodedSized 32 3 60 0x1b103451a9605f32b6ab996849c9283d5466a6b4acce01886930e6a00d30738b35dad692236) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 32 3 61 0xc252234da0d0914132ceeab2d47c1ee848ac6258c445d5552743a2870228a24189a14f6a4134)
theorem p20_5 : PowerClaim 23 F R19 5 r20_5 := by
  exact mulStep 23 F r20_4 R19 r20_5 (encodedSized 32 3 60 0xaa4a55805078a4d13865940e02840fa4289898f1051743a9803292baccd269509439cf84024) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 32 3 61 0x880aaa89520606c5a55cd4061699dc1282266b1201857090e4fb58d35ae8953ac61d123ab633)
theorem p20_10 : PowerClaim 23 F R19 10 r20_10 := by
  exact mulStep 23 F r20_5 r20_5 r20_10 (encodedSized 32 3 60 0x35556a2da6952265ac72b4814541278a0eb320ac99cea124739dad62c8216d0330c9463d265) R19 7 5 5 10 (by decide) p20_5 p20_5 (by decide)
def r20_11 : Digits := (encodedSized 32 3 61 0x12480cf18c2784521346233c6150554312df421a12ab94c6b65459260646350ce123be2e84934)
theorem p20_11 : PowerClaim 23 F R19 11 r20_11 := by
  exact mulStep 23 F r20_10 R19 r20_11 (encodedSized 32 3 60 0x22ea38060a420d6ad0a220a7328174abc2880da8608e43d0ee7d00f22a8320a951a04554516) R19 7 10 1 11 (by decide) p20_10 u20 (by decide)
def r20_22 : Digits := (encodedSized 32 3 61 0x10a818d01ab24d163b12330a588a2867758f03ad737c8cda56125a5cf9359584e164ce499b9c4)
theorem p20_22 : PowerClaim 23 F R19 22 r20_22 := by
  exact mulStep 23 F r20_11 r20_11 r20_22 (encodedSized 32 3 60 0x10246258f269453948ec7ad527820439c851592a01ded1a6743426132e865a82c328c431849) R19 7 11 11 22 (by decide) p20_11 p20_11 (by decide)
theorem p20_23 : PowerClaim 23 F R19 23 R20 := by
  exact mulStep 23 F r20_22 R19 R20 (encodedSized 32 3 60 0x41556b0ed51306b8306008ead9a2218c495a908809ea015a4b4aa0391d076b0b3a38d213903) R19 7 22 1 23 (by decide) p20_22 u20 (by decide)
theorem frob20 : FrobClaim 23 F 20 R20 :=
  powerStepAt 23 F R19 R20 19 20 (by decide) frob19 p20_23
def R21 : Digits := (encodedSized 32 3 61 0x73b44b33ab0580a1620933d18162c45029f5a292d95541421b5734212c60ea9c6e640b432476)
theorem u21 : PowerClaim 23 F R20 1 R20 := powOneStep 23 _ _
def r21_2 : Digits := (encodedSized 32 3 61 0xf6a593aacc96ac8629810282345c66262cb2a955039d73a40f49bd40904a304269b424a4424b)
theorem p21_2 : PowerClaim 23 F R20 2 r21_2 := by
  exact mulStep 23 F R20 R20 r21_2 (encodedSized 32 3 60 0x9592d3a5e1a365152484794f1aa49379ad56d8ec885a919c8e5b4ab68d0c0c4ed00a8753524) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 32 3 61 0x4484a53210883129356511a1ef7a9f1715261ac603cd122c2b4b35200d92f8300ca8e806848d)
theorem p21_4 : PowerClaim 23 F R20 4 r21_4 := by
  exact mulStep 23 F r21_2 r21_2 r21_4 (encodedSized 32 3 60 0x910d628920354a6b18ca7a4a2a918a444ae01def4528c6266f5a92c206481ae601a90b61a6f) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 32 3 61 0x1278a518840f5365070dc28cc490024a034c4b20eb0028389675540602a566952880c81089822)
theorem p21_5 : PowerClaim 23 F R20 5 r21_5 := by
  exact mulStep 23 F r21_4 R20 r21_5 (encodedSized 32 3 60 0x49208439c4485238a61489c93016ad7059028da4909cb6c0f2a59af748164a40018925885ed) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 32 3 61 0x10289080a6144254779d3199085a9564a2e8c0286a254a7b199382034606ac5cc6831c287a222)
theorem p21_10 : PowerClaim 23 F R20 10 r21_10 := by
  exact mulStep 23 F r21_5 r21_5 r21_10 (encodedSized 32 3 60 0x126531cacf7404f7d832219e683e04a2d485a0a92000a8c455a2aa278d1184e6c8d64e90a76) R20 7 5 5 10 (by decide) p21_5 p21_5 (by decide)
def r21_11 : Digits := (encodedSized 32 3 61 0xb30988540e4a85213a6401ad95141f122a6e52e06636ae9d10e30c6a0d271014291453382170)
theorem p21_11 : PowerClaim 23 F R20 11 r21_11 := by
  exact mulStep 23 F r21_10 R20 r21_11 (encodedSized 32 3 60 0x6d410488b601dc052aa51c42421844090d023146321f553151a50219c20c8a44a3b54da4d01) R20 7 10 1 11 (by decide) p21_10 u21 (by decide)
def r21_22 : Digits := (encodedSized 32 3 61 0xb6b96f0b1e3421423bec115a820022d2a8641d5263218c24aca525cface6b185168d60b50431)
theorem p21_22 : PowerClaim 23 F R20 22 r21_22 := by
  exact mulStep 23 F r21_11 r21_11 r21_22 (encodedSized 32 3 60 0x32e431b8d374913102201a16a7b5eb934857c68c6954a4a107999e572e6c64da55852d8c9a7) R20 7 11 11 22 (by decide) p21_11 p21_11 (by decide)
theorem p21_23 : PowerClaim 23 F R20 23 R21 := by
  exact mulStep 23 F r21_22 R20 R21 (encodedSized 32 3 60 0x9a4ca79e0aac4003350931e43b1deea926d82554236b070dc511c7139ed298148810a9754e9) R20 7 22 1 23 (by decide) p21_22 u21 (by decide)
theorem frob21 : FrobClaim 23 F 21 R21 :=
  powerStepAt 23 F R20 R21 20 21 (by decide) frob20 p21_23
def R22 : Digits := (encodedSized 32 3 61 0x63c5ae9cd4fa2986585b0b128f8b84854e7392266745a4224d64b6509b669580d624ceb6c1c7)
theorem u22 : PowerClaim 23 F R21 1 R21 := powOneStep 23 _ _
def r22_2 : Digits := (encodedSized 32 3 61 0x14726055c5cf529924388e1ad2b73895315d30b1a230ace719b4b4629701e1525056b86e8192b)
theorem p22_2 : PowerClaim 23 F R21 2 r22_2 := by
  exact mulStep 23 F R21 R21 r22_2 (encodedSized 32 3 60 0x18cf09885314db310ec01da524c14b299267d2d64080010a4b5c8461348972655410a4a9dc5) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 32 3 61 0xf024e84b042948d4b3d704c1e914604956b30268c758159324c29e50218f43c2d4190d1b164d)
theorem p22_4 : PowerClaim 23 F R21 4 r22_4 := by
  exact mulStep 23 F r22_2 r22_2 r22_4 (encodedSized 32 3 60 0x4d930b0550250c1a3ceb654ce21e6249d63a12759aa230ba65045ec8d414a1e090218669d4f) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 32 3 61 0x268c622ba51911f668acd4b602239286ba205cc68aa42b311282116204a0a235a6081c85044f)
theorem p22_5 : PowerClaim 23 F R21 5 r22_5 := by
  exact mulStep 23 F r22_4 R21 r22_5 (encodedSized 32 3 60 0x682a0058f181e715498e24e71a20717b5b1a42a1a290e8d09208134404af1b065aa29052d6e) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 32 3 61 0xd33101712b0582488456f4563115280522321d90190422201117ce2a4302698013414ad499f5)
theorem p22_10 : PowerClaim 23 F R21 10 r22_10 := by
  exact mulStep 23 F r22_5 r22_5 r22_10 (encodedSized 32 3 60 0x208e4450693d6b06a6a798a45391aeb240d63175628d5619a23ad913a1a47215073e3419acd) R21 7 5 5 10 (by decide) p22_5 p22_5 (by decide)
def r22_11 : Digits := (encodedSized 32 3 61 0x15086308a28b302a61162564d2d234b61b84b290498460da01929210b9966e6108d3b9f270c66)
theorem p22_11 : PowerClaim 23 F R21 11 r22_11 := by
  exact mulStep 23 F r22_10 R21 r22_11 (encodedSized 32 3 60 0xb4e892b04778142738e108496705cf0a10b7d5cf39608b4ca70c9682ca6d8c14d059eb83942) R21 7 10 1 11 (by decide) p22_10 u22 (by decide)
def r22_22 : Digits := (encodedSized 32 3 61 0x13009d669d848a14933e31b2494136157d1e1144a811c725aa00348a982e078d97452629a4ead)
theorem p22_22 : PowerClaim 23 F R21 22 r22_22 := by
  exact mulStep 23 F r22_11 r22_11 r22_22 (encodedSized 32 3 60 0x23e2f64c815424f72593729aa832ab2486e852d145a6b050205488f08cd55012421d0401880) R21 7 11 11 22 (by decide) p22_11 p22_11 (by decide)
theorem p22_23 : PowerClaim 23 F R21 23 R22 := by
  exact mulStep 23 F r22_22 R21 R22 (encodedSized 32 3 60 0x902109386502a0b7c4cf6d0c1090b35dac8936132c21064caf880967591110629238d00056a) R21 7 22 1 23 (by decide) p22_22 u22 (by decide)
theorem frob22 : FrobClaim 23 F 22 R22 :=
  powerStepAt 23 F R21 R22 21 22 (by decide) frob21 p22_23
def R23 : Digits := (encodedSized 32 3 61 0x1151c148909583d2b9156d01542835280d9aa04c423d9f578153a5113ac68f4ae91abc62785e9)
theorem u23 : PowerClaim 23 F R22 1 R22 := powOneStep 23 _ _
def r23_2 : Digits := (encodedSized 32 3 61 0xe9816eb04951d4e85d1c56cca698de37a4c0a4d4b516d005822402916c4680c2a4696cb62202)
theorem p23_2 : PowerClaim 23 F R22 2 r23_2 := by
  exact mulStep 23 F R22 R22 r23_2 (encodedSized 32 3 60 0x689cc21ce3456b0986c7796843a189481f653df07118069843b190b80acc52d25700a874dcb) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 32 3 61 0x1588a2a2c5c98b654b0ec600029449b55b8911b831286d4791c63bdaf831b0219ea58a6f99ca4)
theorem p23_4 : PowerClaim 23 F R22 4 r23_4 := by
  exact mulStep 23 F r23_2 r23_2 r23_4 (encodedSized 32 3 60 0x639eb8be88618c0abeb122ed2b386d3964951127748a85458e74dce0c54d1208f0aa0c290a0) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 32 3 61 0x691644380658996f91923818905a990744ed248e03b0ee75a611c1e0291c74d0514a454980ed)
theorem p23_5 : PowerClaim 23 F R22 5 r23_5 := by
  exact mulStep 23 F r23_4 R22 r23_5 (encodedSized 32 3 60 0x5a0e74a8b21908e51e76595426adf265848b199162c359426f7b50881513734e9329cf62404) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 32 3 61 0x4ab80a6952c30ea02bc306412f2518b894222a9e390a96b15e912ad1208cc9a4a60c52a9aec3)
theorem p23_10 : PowerClaim 23 F R22 10 r23_10 := by
  exact mulStep 23 F r23_5 r23_5 r23_10 (encodedSized 32 3 60 0x6cdb43c42e88826a3263122c672a277d9760964f0be8b49c466321491a63115365008ab0069) R22 7 5 5 10 (by decide) p23_5 p23_5 (by decide)
def r23_11 : Digits := (encodedSized 32 3 61 0x15b486e5d2ae6341172c905b52454d46a1a604bca7436d1a2d8f094f563cf62cd0e420a688473)
theorem p23_11 : PowerClaim 23 F R22 11 r23_11 := by
  exact mulStep 23 F r23_10 R22 r23_11 (encodedSized 32 3 60 0xbd68845d041c6d3064c8a56e91ce150494140b14b845734228440f15a3371826a8c8458516) R22 7 10 1 11 (by decide) p23_10 u23 (by decide)
def r23_22 : Digits := (encodedSized 32 3 61 0xe72a2e11423028e2a36ac09c524a4af4b1c01d1d20a4698c0684490f6d0004154b8312c83421)
theorem p23_22 : PowerClaim 23 F R22 22 r23_22 := by
  exact mulStep 23 F r23_11 r23_11 r23_22 (encodedSized 32 3 60 0x201528b2b009a944d5b68bdb6a4c0ea38afb3d2565284089114c84132d30a05f0895f379a84) R22 7 11 11 22 (by decide) p23_11 p23_11 (by decide)
theorem p23_23 : PowerClaim 23 F R22 23 R23 := by
  exact mulStep 23 F r23_22 R22 R23 (encodedSized 32 3 60 0x79aa081cd675a33809adaa8a85004b9d1f02a860a886f1adae75011b56d3054ab2423104a61) R22 7 22 1 23 (by decide) p23_22 u23 (by decide)
theorem frob23 : FrobClaim 23 F 23 R23 :=
  powerStepAt 23 F R22 R23 22 23 (by decide) frob22 p23_23
def R24 : Digits := (encodedSized 32 3 61 0x100bcf593ad3b288d499ed5194faba4a758acab28a2c15438553b298e5414c8d2432b694310aa)
theorem u24 : PowerClaim 23 F R23 1 R23 := powOneStep 23 _ _
def r24_2 : Digits := (encodedSized 32 3 61 0x1075a421b693a824832e1222ea46d9356a285b1d0f026a72a8329c12a6d2d6918743896aac5aa)
theorem p24_2 : PowerClaim 23 F R23 2 r24_2 := by
  exact mulStep 23 F R23 R23 r24_2 (encodedSized 32 3 60 0x694875cea814a716b02baa08ab0c8d3d122446671cc714c0ae50c6c4c5759226f4550bb56d6) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 32 3 61 0xcad81360e32a9a50938f1acd43709b38b1220810838e307b49533481a391319a24a0e4872cf1)
theorem p24_4 : PowerClaim 23 F R23 4 r24_4 := by
  exact mulStep 23 F r24_2 r24_2 r24_4 (encodedSized 32 3 60 0x1a0846b1ad155072b4520b4314c5226846e3c082125733b00c65906222856aac1ac64f3a0f0) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 32 3 61 0x1125228812a2ca4919c754c96a2094443ab618294682457b0c3641eb98535830845802665608)
theorem p24_5 : PowerClaim 23 F R23 5 r24_5 := by
  exact mulStep 23 F r24_4 R23 r24_5 (encodedSized 32 3 60 0xa5247a466c599e7aacb032cf6438ec628ca885ac3d9c0180ac032c302ecc6d6b45bdee79c48) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 32 3 61 0x80188c6ac76450d67b116a0d8a7897029a8213491a31927d4e04b81091cef608c37da5545613)
theorem p24_10 : PowerClaim 23 F R23 10 r24_10 := by
  exact mulStep 23 F r24_5 r24_5 r24_10 (encodedSized 32 3 60 0x8eceb1cc7ab0aba98732d5a5911d3aa26e3c8292b08154855651ed448e7b3173790e5528cc) R23 7 5 5 10 (by decide) p24_5 p24_5 (by decide)
def r24_11 : Digits := (encodedSized 32 3 61 0xf755823126010a03a56567b1cc7c8a95bd872cc6c2d84b641ea03c8a858347cad41048501de1)
theorem p24_11 : PowerClaim 23 F R23 11 r24_11 := by
  exact mulStep 23 F r24_10 R23 r24_11 (encodedSized 32 3 60 0xab42d90a708bea41c96d034a86c0241b0498a836782c3a0a2f704e78aac39858b59a332c607) R23 7 10 1 11 (by decide) p24_10 u24 (by decide)
def r24_22 : Digits := (encodedSized 32 3 61 0x14a816fa5863b5a245390e6acaa1c2ad358310c2a8602424094da31c188cc9199cd809ed9a58d)
theorem p24_22 : PowerClaim 23 F R23 22 r24_22 := by
  exact mulStep 23 F r24_11 r24_11 r24_22 (encodedSized 32 3 60 0x92e513d0478a020a1cd12984ba148a1410752d0273e81890a1731c538c6921cf3535132d906) R23 7 11 11 22 (by decide) p24_11 p24_11 (by decide)
theorem p24_23 : PowerClaim 23 F R23 23 R24 := by
  exact mulStep 23 F r24_22 R23 R24 (encodedSized 32 3 60 0x9286d69934ac8352b4252292c210357b98fa28c41120c522303a6487586d2dac9a5aa6b3d04) R23 7 22 1 23 (by decide) p24_22 u24 (by decide)
theorem frob24 : FrobClaim 23 F 24 R24 :=
  powerStepAt 23 F R23 R24 23 24 (by decide) frob23 p24_23
def R25 : Digits := (encodedSized 32 3 61 0x7214a5a08c25050164aa64d28c6554c9480950a3241a54189d0328f153d807b986110ef82087)
theorem u25 : PowerClaim 23 F R24 1 R24 := powOneStep 23 _ _
def r25_2 : Digits := (encodedSized 32 3 61 0x1031e15889e7151e6a89b6b3d93ac1cc492079892481d2c1d5c494461796466c92d0a9c7a2a43)
theorem p25_2 : PowerClaim 23 F R24 2 r25_2 := by
  exact mulStep 23 F R24 R24 r25_2 (encodedSized 32 3 60 0x198263b90178811245a320d2ba558685832a9ec9940a498e2864a07929af6d54e6c5e77b669) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 32 3 61 0x125d0155a4e9a0861b2e0744803b3ca8815261b23651a10098a48299018df3219497355128ab5)
theorem p25_4 : PowerClaim 23 F R24 4 r25_4 := by
  exact mulStep 23 F r25_2 r25_2 r25_4 (encodedSized 32 3 60 0x1956d6d5ea5a00475069b5540acd6f2a8656b5120c1d41062623514aad500a15365aa743d06) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 32 3 61 0x2a922021e1598e062542c3d2640ce289a286042679c2a000e10000e5320e6059927165009063)
theorem p25_5 : PowerClaim 23 F R24 5 r25_5 := by
  exact mulStep 23 F r25_4 R24 r25_5 (encodedSized 32 3 60 0x656492d8e9ad03643924990d190941028f388decb4cc60be682ada1186354b4409846cacca0) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 32 3 61 0x21194928285b12a8451445a434525228498422c6711a72648836c045b0e9473de321c6b9360b)
theorem p25_10 : PowerClaim 23 F R24 10 r25_10 := by
  exact mulStep 23 F r25_5 r25_5 r25_10 (encodedSized 32 3 60 0x22ea23b28f98d2c04062710341910362cb50526c6c628b0115810078b8814988302c16952a1) R24 7 5 5 10 (by decide) p25_5 p25_5 (by decide)
def r25_11 : Digits := (encodedSized 32 3 60 0x9beab89ceaa58b693ca60cec551a6aa91029b1d63886c51e2c339217446cad9d63a8326046c)
theorem p25_11 : PowerClaim 23 F R24 11 r25_11 := by
  exact mulStep 23 F r25_10 R24 r25_11 (encodedSized 32 3 60 0x489e4105c849d46a90763502da5a4489eb628e2821e89321c5408e702c9112e6f8c10644d94) R24 7 10 1 11 (by decide) p25_10 u25 (by decide)
def r25_22 : Digits := (encodedSized 32 3 60 0x64948815f1b046849a1393184440ab8c02b6d8287446e9d80b9260783a76acc130da401b182)
theorem p25_22 : PowerClaim 23 F R24 22 r25_22 := by
  exact mulStep 23 F r25_11 r25_11 r25_22 (encodedSized 32 3 58 0x2025b54a9d56353dcc5117550a631956f940290a66fa51679586d2cd0843576a814c6ce55) R24 7 11 11 22 (by decide) p25_11 p25_11 (by decide)
theorem p25_23 : PowerClaim 23 F R24 23 R25 := by
  exact mulStep 23 F r25_22 R24 R25 (encodedSized 32 3 59 0x22152522b0d6d301c6d2d64374a242d0d5b2df262162b18c1250e20ba88590caab6c4a8c25) R24 7 22 1 23 (by decide) p25_22 u25 (by decide)
theorem frob25 : FrobClaim 23 F 25 R25 :=
  powerStepAt 23 F R24 R25 24 25 (by decide) frob24 p25_23
def R26 : Digits := (encodedSized 32 3 61 0x975a4771a8a091c6184ab242a658224049d220d311bc659908c4894e1b90351190591b1a9c6e)
theorem u26 : PowerClaim 23 F R25 1 R25 := powOneStep 23 _ _
def r26_2 : Digits := (encodedSized 32 3 61 0xa9aad500de4890ef904831c56254692155479c5554d1003a51184c3199043410cda9dae791d4)
theorem p26_2 : PowerClaim 23 F R25 2 r26_2 := by
  exact mulStep 23 F R25 R25 r26_2 (encodedSized 32 3 60 0x19e687aa6d3c113b2623635cb80092005d28a2d1abcce0adc8509cc03da5041ac8a6cd228b4) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 32 3 61 0x86521092ac3542737d9c4b1c2a1489683c7382c49630f192633ac50840dcc71a2251ded72e05)
theorem p26_4 : PowerClaim 23 F R25 4 r26_4 := by
  exact mulStep 23 F r26_2 r26_2 r26_4 (encodedSized 32 3 60 0x410cc212745084d604c8090632b8c0a160d5bc51434e7419cf7a493425e445531790d219cd5) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 32 3 61 0x2255e58b94b044134a66b8c4cd94d01b328852dce01956306291b0c301528a5ab1b3a87156b0)
theorem p26_5 : PowerClaim 23 F R25 5 r26_5 := by
  exact mulStep 23 F r26_4 R25 r26_5 (encodedSized 32 3 60 0x539c4195aa22c66441ae6a9126244581ac34ba0c3daca900c2a19325a2842a4cf1c95225802) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 32 3 61 0x4a4a3221803524c7989350468f28e6e93e4a889149a863620c188510a5a4a21150114c389170)
theorem p26_10 : PowerClaim 23 F R25 10 r26_10 := by
  exact mulStep 23 F r26_5 r26_5 r26_10 (encodedSized 32 3 60 0x2310a758b60142b0086368935a3a138566fa2d92908c77ce684356293e9564aa993d6a45912) R25 7 5 5 10 (by decide) p26_5 p26_5 (by decide)
def r26_11 : Digits := (encodedSized 32 3 61 0x1659554901a959e94ace504c5ee18d6f98e350b2555482339524b564788ad2309b4215e489d6c)
theorem p26_11 : PowerClaim 23 F R25 11 r26_11 := by
  exact mulStep 23 F r26_10 R25 r26_11 (encodedSized 32 3 60 0x2b6aa4892e3d9120c16a72429921429da0eaba111d0cb446203154c1d6cb4c45229e4628913) R25 7 10 1 11 (by decide) p26_10 u26 (by decide)
def r26_22 : Digits := (encodedSized 32 3 61 0x4aa594a9ab060e874a0e47184c4d5e75c4e379c6aa462aab01403c0f9a62984d6f220e7a16c9)
theorem p26_22 : PowerClaim 23 F R25 22 r26_22 := by
  exact mulStep 23 F r26_11 r26_11 r26_22 (encodedSized 32 3 60 0x82d2b01966b212484a74a134348147d88721911b108b1cc024ce0895028a28e65daa91ac8d) R25 7 11 11 22 (by decide) p26_11 p26_11 (by decide)
theorem p26_23 : PowerClaim 23 F R25 23 R26 := by
  exact mulStep 23 F r26_22 R25 R26 (encodedSized 32 3 60 0x2d0287aab2b29e4989b1a09756a866ac140340d0500d05ae6f14d46a34b3a1850346a6a880a) R25 7 22 1 23 (by decide) p26_22 u26 (by decide)
theorem frob26 : FrobClaim 23 F 26 R26 :=
  powerStepAt 23 F R25 R26 25 26 (by decide) frob25 p26_23
def R27 : Digits := (encodedSized 32 3 61 0xc6000b404d4712074248654a04314f5012476d853785d3b04ae986c15c4e81d82a3c0d3ab973)
theorem u27 : PowerClaim 23 F R26 1 R26 := powOneStep 23 _ _
def r27_2 : Digits := (encodedSized 32 3 61 0x2930a69147531ccf019ed48996a8a883d50c68a690348e89c0c685e9159ac180e84ae7508121)
theorem p27_2 : PowerClaim 23 F R26 2 r27_2 := by
  exact mulStep 23 F R26 R26 r27_2 (encodedSized 32 3 60 0x62a856a256234b0214eb2d8966a4b588d8798293288004916b634a24bc6b34e2469e432c5c6) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 32 3 61 0x1371c0804e67401f69d432190b521cea680353888740c818b42f9443395249a48cd695859482a)
theorem p27_4 : PowerClaim 23 F R26 4 r27_4 := by
  exact mulStep 23 F r27_2 r27_2 r27_4 (encodedSized 32 3 60 0x25a22355a64040b048e8908a8059f1238928d4aa9d112108254a5e62b6c72b947b00c8a9150) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 32 3 61 0x6080ed549a01d0832d944425f46ba53836b3a5086b356043cb57c2c1b22c3650eb5c0506d8c9)
theorem p27_5 : PowerClaim 23 F R26 5 r27_5 := by
  exact mulStep 23 F r27_4 R26 r27_5 (encodedSized 32 3 60 0x5386b70961181ea3300d596d25da508398aad5e70d4237da730a24f70952850a0711a713d8f) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 32 3 61 0x662c25040a96be9628e0602c0e6ce2503a812500b991e09a2af114b112ad14c223792888d215)
theorem p27_10 : PowerClaim 23 F R26 10 r27_10 := by
  exact mulStep 23 F r27_5 r27_5 r27_10 (encodedSized 32 3 60 0x6da4ba392a93d360242b2c0e6b34e95d0497168618d4a2c2c77300f40c96149cb2ae65a94f0) R26 7 5 5 10 (by decide) p27_5 p27_5 (by decide)
def r27_11 : Digits := (encodedSized 32 3 61 0xd7d54f0bdec19d488b04b045c2a0d4393c8a0142c095134351135a618818d854250ce51195ef)
theorem p27_11 : PowerClaim 23 F R26 11 r27_11 := by
  exact mulStep 23 F r27_10 R26 r27_11 (encodedSized 32 3 60 0x4012b79caa8a8905588f72c01ad892a14316b221319cb1a6a974ce11d06399914ad66201dea) R26 7 10 1 11 (by decide) p27_10 u27 (by decide)
def r27_22 : Digits := (encodedSized 32 3 61 0x41d0654d4655945688c1043194622688bd700ad036950f30268b592641e221d9521991103ccf)
theorem p27_22 : PowerClaim 23 F R26 22 r27_22 := by
  exact mulStep 23 F r27_11 r27_11 r27_22 (encodedSized 32 3 60 0x43ac410dc0894c2024e062447188a12acf330696821eb08db1a190e89c853096a1ae804aaaa) R26 7 11 11 22 (by decide) p27_11 p27_11 (by decide)
theorem p27_23 : PowerClaim 23 F R26 23 R27 := by
  exact mulStep 23 F r27_22 R26 R27 (encodedSized 32 3 60 0x684620d0f05bd141013269076ab2aa348c7aaa4f70d0584a55145d18a0446cc404902129448) R26 7 22 1 23 (by decide) p27_22 u27 (by decide)
theorem frob27 : FrobClaim 23 F 27 R27 :=
  powerStepAt 23 F R26 R27 26 27 (by decide) frob26 p27_23
def R28 : Digits := (encodedSized 32 3 61 0x8a1d0b29c90b540c8d17170163a91c87c5446948d000d2655a69c6a61a126342d09526178d13)
theorem u28 : PowerClaim 23 F R27 1 R27 := powOneStep 23 _ _
def r28_2 : Digits := (encodedSized 32 3 61 0xc5154769aa7112af5c5097c1531a5e47821189d4b0c19003889a1c0200c873312a62ca00aace)
theorem p28_2 : PowerClaim 23 F R27 2 r28_2 := by
  exact mulStep 23 F R27 R27 r28_2 (encodedSized 32 3 60 0x31a566d1cb8cc2b931359d60094434485269549653ab1ac13152dd420dd2ace440a1cb55156) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 32 3 61 0xc618a103d5404407791b51027002656930a79b10a3be00acd814324a91c82524c440867206af)
theorem p28_4 : PowerClaim 23 F R27 4 r28_4 := by
  exact mulStep 23 F r28_2 r28_2 r28_4 (encodedSized 32 3 60 0x310826d869151ec51a827b46cb2ab17b1a6049e14a112028c0455a40460050190091898440d) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 32 3 60 0x98241328f6b46d1082b3ad9037282164ea6aca2820e6822536018e8a9dcb6ce61340726b6c3)
theorem p28_5 : PowerClaim 23 F R27 5 r28_5 := by
  exact mulStep 23 F r28_4 R27 r28_5 (encodedSized 32 3 60 0x31aad8ba6e240b20b5691c24b5b1a74a2219381049ce86a4c1784a004855655c2389886c914) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 32 3 61 0xb488e87cdef3b12e9223023655688a8352a68a44541c0a7ca0e242555852985a8e22a8c4812b)
theorem p28_10 : PowerClaim 23 F R27 10 r28_10 := by
  exact mulStep 23 F r28_5 r28_5 r28_10 (encodedSized 32 3 58 0x2076192a5aecc6c2c3442242b62c50aa95d560780ac2418e89a510aed32a5468261671641) R27 7 5 5 10 (by decide) p28_5 p28_5 (by decide)
def r28_11 : Digits := (encodedSized 32 3 61 0xe191818d883a98c440e00a80a41d22a2351113990504e238ced80c22312c27152f8c9ef14012)
theorem p28_11 : PowerClaim 23 F R27 11 r28_11 := by
  exact mulStep 23 F r28_10 R27 r28_11 (encodedSized 32 3 60 0x8c0cd9114298cac2bd8892ac9b46b17342a0986342448321ab0b1ab5d8a868c4d642a3148e8) R27 7 10 1 11 (by decide) p28_10 u28 (by decide)
def r28_22 : Digits := (encodedSized 32 3 61 0x1643d2b9c68d5a8e0b14865b800945e67d9a55824e6b5416b2ac3ce214d026681cb08e4634894)
theorem p28_22 : PowerClaim 23 F R27 22 r28_22 := by
  exact mulStep 23 F r28_11 r28_11 r28_22 (encodedSized 32 3 60 0x60e069a955b24556a1d212a4a1312214ab572ac2945ca1d9f084a2b304eb7ac745b58508e09) R27 7 11 11 22 (by decide) p28_11 p28_11 (by decide)
theorem p28_23 : PowerClaim 23 F R27 23 R28 := by
  exact mulStep 23 F r28_22 R27 R28 (encodedSized 32 3 60 0x590d4836759cc756d450605eca8cf15d0a76443652cc959a8d924ea83561aa9a38b64f1184f) R27 7 22 1 23 (by decide) p28_22 u28 (by decide)
theorem frob28 : FrobClaim 23 F 28 R28 :=
  powerStepAt 23 F R27 R28 27 28 (by decide) frob27 p28_23
def R29 : Digits := (encodedSized 32 3 61 0x142ba73401511a4e4359d36ca2e9c22cabe802add00d6881d9163b1201144d13d330ce508590b)
theorem u29 : PowerClaim 23 F R28 1 R28 := powOneStep 23 _ _
def r29_2 : Digits := (encodedSized 32 3 61 0x674c07a05164a5055448739630850cc5c10615ac0539237a180828f6354a068d0ab5065636d6)
theorem p29_2 : PowerClaim 23 F R28 2 r29_2 := by
  exact mulStep 23 F R28 R28 r29_2 (encodedSized 32 3 60 0x90d6c3896621470a25102981389a6d69c830d6a9acd32155300ca1518504ac08fb45158ce23) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 32 3 61 0x1490a62656a979128051711b2ab4d98e4a88010ed0138868012d9d84c35615609d5a5401100d5)
theorem p29_4 : PowerClaim 23 F R28 4 r29_4 := by
  exact mulStep 23 F r29_2 r29_2 r29_4 (encodedSized 32 3 60 0x6c53039431850274566e6dac212a9342e367192db49d624e6895674354e6a45658d6b63b5ea) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 32 3 61 0x73bdb57ce965b4551364f70444025603b19563ca370dc204e0f6b146031b578881b143659d93)
theorem p29_5 : PowerClaim 23 F R28 5 r29_5 := by
  exact mulStep 23 F r29_4 R28 r29_5 (encodedSized 32 3 60 0xb41ca3c1eeac8090d006286801140672c830592c9ba07121e87a0246c989685a5b01a400531) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 32 3 61 0xd5a22cb18d37c22530c33702416024c08d059c1d16ba105296860a316b9a2298a19a46439e2e)
theorem p29_10 : PowerClaim 23 F R28 10 r29_10 := by
  exact mulStep 23 F r29_5 r29_5 r29_10 (encodedSized 32 3 60 0x18d89026c36b1e03c4a82a0c2ad96068c0c322c5148258592a08c67a11f03aa21300460b016) R28 7 5 5 10 (by decide) p29_5 p29_5 (by decide)
def r29_11 : Digits := (encodedSized 32 3 61 0xe3142a42d888340b83802799940cd56ab2c4489c84a4282ace81ad66855420d1ca425c42a924)
theorem p29_11 : PowerClaim 23 F R28 11 r29_11 := by
  exact mulStep 23 F r29_10 R28 r29_11 (encodedSized 32 3 60 0x638c50a1f141504a22044386279da4714cab16548cde7b121000d8ab11003b1c502c0e48547) R28 7 10 1 11 (by decide) p29_10 u29 (by decide)
def r29_22 : Digits := (encodedSized 32 3 61 0x733c340b9f1240d679994b20823b8c54d16249c8b3a9f6145ef44a307aa46294046c17083122)
theorem p29_22 : PowerClaim 23 F R28 22 r29_22 := by
  exact mulStep 23 F r29_11 r29_11 r29_22 (encodedSized 32 3 60 0x6494f91c53ab28e38208029c0525ad8858e4214a9564cb49e3712476ce828bd832bce301d50) R28 7 11 11 22 (by decide) p29_11 p29_11 (by decide)
theorem p29_23 : PowerClaim 23 F R28 23 R29 := by
  exact mulStep 23 F r29_22 R28 R29 (encodedSized 32 3 60 0x544609c8099c52350904b1e4692a6a8112d438c262a4a158b2398928ba51310ea9215504215) R28 7 22 1 23 (by decide) p29_22 u29 (by decide)
theorem frob29 : FrobClaim 23 F 29 R29 :=
  powerStepAt 23 F R28 R29 28 29 (by decide) frob28 p29_23
def R30 : Digits := (encodedSized 32 3 61 0x7811354962b61e7500aa960ad41d62f50c82759cc1318f29e4301aaa3cdcf1d26c4804d014c5)
theorem u30 : PowerClaim 23 F R29 1 R29 := powOneStep 23 _ _
def r30_2 : Digits := (encodedSized 32 3 61 0x15294f600443905e008653112a673a691b5e1a10d18a9c612236abe748c93438ce4110ab4c5f3)
theorem p30_2 : PowerClaim 23 F R29 2 r30_2 := by
  exact mulStep 23 F R29 R29 r30_2 (encodedSized 32 3 60 0x49ce4b04466162460a2b98a818150313048b06364162f5306190496a58400d515850a813cb2) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 32 3 61 0x10b1e959244c8827683da67464c040034c53674c16b362b049c1952c1448435a0cd686463c8eb)
theorem p30_4 : PowerClaim 23 F R29 4 r30_4 := by
  exact mulStep 23 F r30_2 r30_2 r30_4 (encodedSized 32 3 60 0x25a483a0efa1a2db0ea848c654d98b20c670ce830312d129f31548633615785cb238c568689) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 32 3 61 0x4b0caa190b62bca803ac264e80a90c6098448c6d58296e3a8cf9a6a4a482d714e449d42645a4)
theorem p30_5 : PowerClaim 23 F R29 5 r30_5 := by
  exact mulStep 23 F r30_4 R29 r30_5 (encodedSized 32 3 60 0xac1e72992d9868b4aa8055a2350182ac8038860e6b941048624a48f1b849050877bac400e36) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 32 3 61 0x93b4b15c9cd20cc78c0234440921d0b4320508a146b6cc500ec4a1c18c04372874b1ac5598f0)
theorem p30_10 : PowerClaim 23 F R29 10 r30_10 := by
  exact mulStep 23 F r30_5 r30_5 r30_10 (encodedSized 32 3 60 0x858a82cc8289d92644d2acda233ed0355d63b570620c07c0c58cd0d03e657488fa18eb4b920) R29 7 5 5 10 (by decide) p30_5 p30_5 (by decide)
def r30_11 : Digits := (encodedSized 32 3 61 0x30a41208c30944ee121c0a96ab1504198cef65a0a724637a03269c01782c604895199c953104)
theorem p30_11 : PowerClaim 23 F R29 11 r30_11 := by
  exact mulStep 23 F r30_10 R29 r30_11 (encodedSized 32 3 60 0x995af400c46c6c62298001e25440754beb042e054c9721064a0c52c638e4b00d354e0481ec6) R29 7 10 1 11 (by decide) p30_10 u30 (by decide)
def r30_22 : Digits := (encodedSized 32 3 60 0x7ca0185430a8dc65d0af4d2b4096a31042571c355a8110d43478c8baa050aceb21a6d660e44)
theorem p30_22 : PowerClaim 23 F R29 22 r30_22 := by
  exact mulStep 23 F r30_11 r30_11 r30_22 (encodedSized 32 3 60 0x4d2033d940312028454f9556f7aad2a4da2399493d4c93c2c4625ed4b4a78ce669b50b0b0d1) R29 7 11 11 22 (by decide) p30_11 p30_11 (by decide)
theorem p30_23 : PowerClaim 23 F R29 23 R30 := by
  exact mulStep 23 F r30_22 R29 R30 (encodedSized 32 3 59 0x685aa27123c13848094d04c0a6300924e4004385049645f323db6558a18c656ab24a10d6f) R29 7 22 1 23 (by decide) p30_22 u30 (by decide)
theorem frob30 : FrobClaim 23 F 30 R30 :=
  powerStepAt 23 F R29 R30 29 30 (by decide) frob29 p30_23
def R31 : Digits := (encodedSized 32 3 61 0xab30f494d0845472a85421b205a82c514a4899ca8004423d44240c4e3350628daeb1e53ad184)
theorem u31 : PowerClaim 23 F R30 1 R30 := powOneStep 23 _ _
def r31_2 : Digits := (encodedSized 32 3 61 0x138922cb3447691e938a31191ca3360959615344c199d6db3a4b635cb2c405a18b04d6062492c)
theorem p31_2 : PowerClaim 23 F R30 2 r31_2 := by
  exact mulStep 23 F R30 R30 r31_2 (encodedSized 32 3 60 0x1b9005d4f33ac966086d5d2b68a914b16158856e1d4ada18ed72c2a328738bded91e4ab2885) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 32 3 60 0x7d8b31848c43425454c640524a498c53c628ce2653554b4dce7c4ce51861a9e8b645056d8ac)
theorem p31_4 : PowerClaim 23 F R30 4 r31_4 := by
  exact mulStep 23 F r31_2 r31_2 r31_4 (encodedSized 32 3 60 0x8268c5b4062a8d6a04e1a468ab1642559e200a8e5250d5262a3407425a8e3c823a490aac243) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_5 : Digits := (encodedSized 32 3 61 0x153a95478cd559d9690ac80cac319a0879ed573984b4e1049587798eca054d34d75710551a5d2)
theorem p31_5 : PowerClaim 23 F R30 5 r31_5 := by
  exact mulStep 23 F r31_4 R30 r31_5 (encodedSized 32 3 59 0x35ad9a2129cec83848a259800d99529108a160d1512e7b4a25d60e79e930be9443450391c2) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
def r31_10 : Digits := (encodedSized 32 3 61 0x156314f358f2b12489cecd10960000346b62ba0a2042233746625856295903ab4027b62752ccd)
theorem p31_10 : PowerClaim 23 F R30 10 r31_10 := by
  exact mulStep 23 F r31_5 r31_5 r31_10 (encodedSized 32 3 60 0x238e415a836b50ca444700c6b6d6a329dd1412299356838d2841c001568338ace7193394151) R30 7 5 5 10 (by decide) p31_5 p31_5 (by decide)
def r31_11 : Digits := (encodedSized 32 3 61 0x158984c739220a4ae50dee13a23245d35b0b39c4b0914f12c668b46552990b3d9312383223407)
theorem p31_11 : PowerClaim 23 F R30 11 r31_11 := by
  exact mulStep 23 F r31_10 R30 r31_11 (encodedSized 32 3 60 0x4d2d2832652a92a944ec1a9eb32ca95258c1364e2ccc66141382acd5b054518c23d12a292b1) R30 7 10 1 11 (by decide) p31_10 u31 (by decide)
def r31_22 : Digits := (encodedSized 32 3 61 0x961561938a98b26c7cc307d64ea52a760e2b0d82d41c6c944548b229b35074900f635c5704e5)
theorem p31_22 : PowerClaim 23 F R30 22 r31_22 := by
  exact mulStep 23 F r31_11 r31_11 r31_22 (encodedSized 32 3 60 0x250860b907ab86d4c4cb45a2a294032ca27851831c1f584e0d1403049d41610c513c47391c1) R30 7 11 11 22 (by decide) p31_11 p31_11 (by decide)
theorem p31_23 : PowerClaim 23 F R30 23 R31 := by
  exact mulStep 23 F r31_22 R30 R31 (encodedSized 32 3 60 0x8916c2bc6065867a99f63a0850946531deca9543b22d60566d0348aab52b63a025a1cf1c8e1) R30 7 22 1 23 (by decide) p31_22 u31 (by decide)
theorem frob31 : FrobClaim 23 F 31 R31 :=
  powerStepAt 23 F R30 R31 30 31 (by decide) frob30 p31_23
def R32 : Digits := (encodedSized 32 3 61 0x4191b57458f13045521ab7800a746af3124d351aea1c45b089468a4c94eb4b15d3ac20d621a1)
theorem u32 : PowerClaim 23 F R31 1 R31 := powOneStep 23 _ _
def r32_2 : Digits := (encodedSized 32 3 61 0x1641c88ac0008d9e1a342b2b094300442258263863131712b901548b161810858f46284a7a2d0)
theorem p32_2 : PowerClaim 23 F R31 2 r32_2 := by
  exact mulStep 23 F R31 R31 r32_2 (encodedSized 32 3 60 0x44a26654262ae14b58f5441150b928699506214144d0583ecc4a88f65596315053d4b161120) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 32 3 61 0x4029f472527a567054d343823494d07b2932b0e21b0624031138d48f4492361c53aca5699176)
theorem p32_4 : PowerClaim 23 F R31 4 r32_4 := by
  exact mulStep 23 F r32_2 r32_2 r32_4 (encodedSized 32 3 60 0x98222209009552154d1a450228a020ca56085e8228d2110c3a3110251c77cd4b9594f80595) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_5 : Digits := (encodedSized 32 3 61 0x1620e107a471abe453b1a87b42a88e2c4cdd09a566b18693aa1658a0f88cb15b9406a2036a664)
theorem p32_5 : PowerClaim 23 F R31 5 r32_5 := by
  exact mulStep 23 F r32_4 R31 r32_5 (encodedSized 32 3 60 0x889a13b443a96681b28ea44223507691e8a21d3445542b48ea6944c60650518cea96151c424) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
def r32_10 : Digits := (encodedSized 32 3 61 0xf7ce721c9e211a730a94d5b90713e70002568a1c4704e5302c590c83439957916aa956c5850e)
theorem p32_10 : PowerClaim 23 F R31 10 r32_10 := by
  exact mulStep 23 F r32_5 r32_5 r32_10 (encodedSized 32 3 60 0xbac8758321a2140b9ae204a1808c71b092488a8620d392d6e2a99489e8e2b2522a5d192eb6) R31 7 5 5 10 (by decide) p32_5 p32_5 (by decide)
def r32_11 : Digits := (encodedSized 32 3 61 0x42298803481a3980a08537912141e71624a3b4a2f5154d33d427b24f1ad2011eac3a9aa6aa60)
theorem p32_11 : PowerClaim 23 F R31 11 r32_11 := by
  exact mulStep 23 F r32_10 R31 r32_11 (encodedSized 32 3 60 0x621e3518e7a34ca1954b880cda35756bc4a6aa0d92c60191b35d60e309f1aa831551f290a52) R31 7 10 1 11 (by decide) p32_10 u32 (by decide)
def r32_22 : Digits := (encodedSized 32 3 61 0x87b5b4754f35adea35832551626da4a01a23851f45966688e8c8d80a350493d86472cc68ccec)
theorem p32_22 : PowerClaim 23 F R31 22 r32_22 := by
  exact mulStep 23 F r32_11 r32_11 r32_22 (encodedSized 32 3 60 0x841a91bd11638d66ac364118a631ec0218a144a02cc926b130610962ca69995e45226122d26) R31 7 11 11 22 (by decide) p32_11 p32_11 (by decide)
theorem p32_23 : PowerClaim 23 F R31 23 R32 := by
  exact mulStep 23 F r32_22 R31 R32 (encodedSized 32 3 60 0x5c2ae391af6bcb3a390709c902863482544024a994d764d90b9286425074406cd8390879dab) R31 7 22 1 23 (by decide) p32_22 u32 (by decide)
theorem frob32 : FrobClaim 23 F 32 R32 :=
  powerStepAt 23 F R31 R32 31 32 (by decide) frob31 p32_23
def R33 : Digits := (encodedSized 32 3 61 0xfac510108715329101a203bcc18ae7419d8021876a0109aa8b3800837261322e8279c858a531)
theorem u33 : PowerClaim 23 F R32 1 R32 := powOneStep 23 _ _
def r33_2 : Digits := (encodedSized 32 3 61 0x7140a522e55aba335544da800ca086322970180728500e40ab56c6769314e01e0509552298ab)
theorem p33_2 : PowerClaim 23 F R32 2 r33_2 := by
  exact mulStep 23 F R32 R32 r33_2 (encodedSized 32 3 60 0x8218768e8e708ee89830ab9646b687421a3b108234c15a0da0048f4488000028e9b8ee6d265) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 32 3 61 0x10aa1ca3804a29c1291090814ef7848f8805200ec860ec210028a11c134e242c0a2011b033109)
theorem p33_4 : PowerClaim 23 F R32 4 r33_4 := by
  exact mulStep 23 F r33_2 r33_2 r33_4 (encodedSized 32 3 60 0x188a8a0684b54c949d910cd1064c8d3ced3496ca93e966a222434d68d0c0a30e478e04158ad) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_5 : Digits := (encodedSized 32 3 60 0x6cc049c2ca4b5c085813045a0782445a84f2ccec1a9156bc2881deba55727b800b2e1491ecb)
theorem p33_5 : PowerClaim 23 F R32 5 r33_5 := by
  exact mulStep 23 F r33_4 R32 r33_5 (encodedSized 32 3 60 0x958ee19ea48a56199a2b5548bb28400a10d35621008d09ce1031a10ad9d049e6083a8f034a1) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
def r33_10 : Digits := (encodedSized 32 3 61 0x5a1d709b271928f04d1c053821430c935268b58646d02f032ae93192538cfa41609c0d661887)
theorem p33_10 : PowerClaim 23 F R32 10 r33_10 := by
  exact mulStep 23 F r33_5 r33_5 r33_10 (encodedSized 32 3 58 0x103754709808844da74d87444cc7706b112c56b164290ca5b29042c52a949aa5494164c2c) R32 7 5 5 10 (by decide) p33_5 p33_5 (by decide)
def r33_11 : Digits := (encodedSized 32 3 61 0xc644a169d53ab884a3de1215ef185733b9c988094358a330acc3b8ad0308e23cc5aaa2e83091)
theorem p33_11 : PowerClaim 23 F R32 11 r33_11 := by
  exact mulStep 23 F r33_10 R32 r33_11 (encodedSized 32 3 60 0xa18291ba164c06c34526b3a6711c8194930844b562936716444acd45247212c4862a036b4e5) R32 7 10 1 11 (by decide) p33_10 u33 (by decide)
def r33_22 : Digits := (encodedSized 32 3 61 0x98d8f60d1432b4f432d25125422996f20dc1a3676914861ce6b801d27d1e170848a9a286b2cb)
theorem p33_22 : PowerClaim 23 F R32 22 r33_22 := by
  exact mulStep 23 F r33_11 r33_11 r33_22 (encodedSized 32 3 60 0x31984aa5aaa158972249290a0954f43c18c042112c5e82d1aa78c017a2000914a098b1119b6) R32 7 11 11 22 (by decide) p33_11 p33_11 (by decide)
theorem p33_23 : PowerClaim 23 F R32 23 R33 := by
  exact mulStep 23 F r33_22 R32 R33 (encodedSized 32 3 60 0x6b633b2e7390c4020c05410a59826f781a04ce53805d3a20d100074aced5904aa054b3b2d63) R32 7 22 1 23 (by decide) p33_22 u33 (by decide)
theorem frob33 : FrobClaim 23 F 33 R33 :=
  powerStepAt 23 F R32 R33 32 33 (by decide) frob32 p33_23
def R34 : Digits := (encodedSized 32 3 61 0x14a284a238ca0da748801259c4e8b846094ee4b133215a2886d58b635458d62d882981b63894c)
theorem u34 : PowerClaim 23 F R33 1 R33 := powOneStep 23 _ _
def r34_2 : Digits := (encodedSized 32 3 61 0xb949e80b801aa0c80bd66a84c68a011a9eaf40665955cb489d1789a61544123da74364779c51)
theorem p34_2 : PowerClaim 23 F R33 2 r34_2 := by
  exact mulStep 23 F R33 R33 r34_2 (encodedSized 32 3 60 0x938420227511c0fad9afa2915529c4996721a8d68cce9038c0a2e899a614aba0f19ecd150e2) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 32 3 61 0x115c6102a02b42c130b0091a8233d22a1cdcda8aa24058b44453206119b494734727c62db3ea3)
theorem p34_4 : PowerClaim 23 F R33 4 r34_4 := by
  exact mulStep 23 F r34_2 r34_2 r34_4 (encodedSized 32 3 60 0x358653d9a0a3a469c9e9abe461552170da4725c2ac9ec64dc814d4768dc862535828d58ca12) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_5 : Digits := (encodedSized 32 3 61 0x30086c2ae71399858ace668a827860841aa954ed5a81d1aaa22049d69c58a9542520a0a79e55)
theorem p34_5 : PowerClaim 23 F R33 5 r34_5 := by
  exact mulStep 23 F r34_4 R33 r34_5 (encodedSized 32 3 60 0x139037b0cb701f40b1aea15af051a04b16e8351603e330cda91380e555688ad291812945a08) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
def r34_10 : Digits := (encodedSized 32 3 61 0x1192d956a40f411848b06d45a6e934aab21d3a396a2d910935500b9e262929414e6a048904c6c)
theorem p34_10 : PowerClaim 23 F R33 10 r34_10 := by
  exact mulStep 23 F r34_5 r34_5 r34_10 (encodedSized 32 3 60 0x4b85693e2c85088b026d11d0b9a62d5ac443042245130400f1b29efb24f1391c090cd5726c4) R33 7 5 5 10 (by decide) p34_5 p34_5 (by decide)
def r34_11 : Digits := (encodedSized 32 3 61 0x229d76505e59015094e90418d23b4e3005b45c4d15468b1a22fb152722625834f06497193174)
theorem p34_11 : PowerClaim 23 F R33 11 r34_11 := by
  exact mulStep 23 F r34_10 R33 r34_11 (encodedSized 32 3 60 0x110c0a1cac12a53959b0480461988bb1ecb4d8c4b2de0851a3754465a18a42aa6922110b240) R33 7 10 1 11 (by decide) p34_10 u34 (by decide)
def r34_22 : Digits := (encodedSized 32 3 60 0x9820e442768c6ceaa2000bea56d9e0ab54a88de78385291e917a9cd0d4eab2c54a9c8139550)
theorem p34_22 : PowerClaim 23 F R33 22 r34_22 := by
  exact mulStep 23 F r34_11 r34_11 r34_22 (encodedSized 32 3 60 0x24065b3629991b63a9e51ca4671147914a9086285d4efb550414ca9696c3b3c2c79dc121c0f) R33 7 11 11 22 (by decide) p34_11 p34_11 (by decide)
theorem p34_23 : PowerClaim 23 F R33 23 R34 := by
  exact mulStep 23 F r34_22 R33 R34 (encodedSized 32 3 59 0x26d0b588c8350502e0390d67328cf7a86e11ab139851a412202170030029216e03922a9c28) R33 7 22 1 23 (by decide) p34_22 u34 (by decide)
theorem frob34 : FrobClaim 23 F 34 R34 :=
  powerStepAt 23 F R33 R34 33 34 (by decide) frob33 p34_23
def R35 : Digits := (encodedSized 32 3 61 0xa0493179a49651686a8c052ed0086a0019f65cd0f518222b2246d660402c815a41a858869884)
theorem u35 : PowerClaim 23 F R34 1 R34 := powOneStep 23 _ _
def r35_2 : Digits := (encodedSized 32 3 61 0xb1942298469aa08f3488b40c540a1099d2703950670a0d206059412eb1d554396d99975910e2)
theorem p35_2 : PowerClaim 23 F R34 2 r35_2 := by
  exact mulStep 23 F R34 R34 r35_2 (encodedSized 32 3 60 0x4a5b50ccd5216857a552a9ac6a2de68ac819aa06151038886d614353ac0c4a9c508049a5595) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 32 3 61 0x9930429a0e0449f555563a3e833cc465b9ef81a5488e6171428549d62aed4b4a734cd342bc46)
theorem p35_4 : PowerClaim 23 F R34 4 r35_4 := by
  exact mulStep 23 F r35_2 r35_2 r35_4 (encodedSized 32 3 60 0x33910aa8885a6503d834819b21aa696a0e52d1cf400523948e15a2263c5023072950634c521) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
def r35_5 : Digits := (encodedSized 32 3 61 0x60c106999952c0258d915856935492e996b5785167d140a3ecab258b9d0d30100a7bd67339a7)
theorem p35_5 : PowerClaim 23 F R34 5 r35_5 := by
  exact mulStep 23 F r35_4 R34 r35_5 (encodedSized 32 3 60 0x9be6e74453280291dac054de54064b08689310f06b1324214b13ea74327171a478086641a82) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
def r35_10 : Digits := (encodedSized 32 3 61 0xe7d1885c26a09276139b18c8451b84b13ab5352a5ab02689c4baca483a56a53ea609cd401086)
theorem p35_10 : PowerClaim 23 F R34 10 r35_10 := by
  exact mulStep 23 F r35_5 r35_5 r35_10 (encodedSized 32 3 60 0x6d861a8ad430552548a90311669d88959877058b3460824c444c424255636996dacd15855ad) R34 7 5 5 10 (by decide) p35_5 p35_5 (by decide)
def r35_11 : Digits := (encodedSized 32 3 61 0xe2d97319905582c8998693b8c3019681c6268ca2815a8e98436aa80c888aba4813132531a154)
theorem p35_11 : PowerClaim 23 F R34 11 r35_11 := by
  exact mulStep 23 F r35_10 R34 r35_11 (encodedSized 32 3 60 0x204001a0e49b6430a287b58ef6c2407c59263c2d320c274046689ce88512654718c5532a014) R34 7 10 1 11 (by decide) p35_10 u35 (by decide)
def r35_22 : Digits := (encodedSized 32 3 61 0xd014d31504b8808ca4267a460d442b51462cb28c28222f12436395e06b1821c20da40418adb1)
theorem p35_22 : PowerClaim 23 F R34 22 r35_22 := by
  exact mulStep 23 F r35_11 r35_11 r35_22 (encodedSized 32 3 60 0x636901108b2b406a50258c688a4e0ab38cf532a6939683d5e69cac41a1764aacc289b5236a4) R34 7 11 11 22 (by decide) p35_11 p35_11 (by decide)
theorem p35_23 : PowerClaim 23 F R34 23 R35 := by
  exact mulStep 23 F r35_22 R34 R35 (encodedSized 32 3 60 0x382ad54def84a2054542a0c36416846557508607a4aae53db124ed60028623cf5896807b90f) R34 7 22 1 23 (by decide) p35_22 u35 (by decide)
theorem frob35 : FrobClaim 23 F 35 R35 :=
  powerStepAt 23 F R34 R35 34 35 (by decide) frob34 p35_23
def R36 : Digits := (encodedSized 32 3 61 0x478211a82b2544453ac74a4a001d9b39bdc273690401e59844f751b49494e12de0205e71b826)
theorem u36 : PowerClaim 23 F R35 1 R35 := powOneStep 23 _ _
def r36_2 : Digits := (encodedSized 32 3 61 0x156225364d46021ac0550652524505c7909c322d249acca1886a9a416982319888c22c2050168)
theorem p36_2 : PowerClaim 23 F R35 2 r36_2 := by
  exact mulStep 23 F R35 R35 r36_2 (encodedSized 32 3 60 0x43c2884e73105ef18941412c55cdc87d83124e4d69a53b4c5478e530cd4b706696c664130b3) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 32 3 61 0x188a112aaad006ac4488921409148483196d2cc257b64d64a112140788428725a5450072ad6f)
theorem p36_4 : PowerClaim 23 F R35 4 r36_4 := by
  exact mulStep 23 F r36_2 r36_2 r36_4 (encodedSized 32 3 60 0x245e20183474e0b719a933d6f3a5a575a0891c23001483060e0d0b0098879b6d59358f81d6a) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
def r36_5 : Digits := (encodedSized 32 3 61 0xf754b208a4670a229ae8d22de2aa969095364462cb4a4b30c93398424855393c492bad2aba70)
theorem p36_5 : PowerClaim 23 F R35 5 r36_5 := by
  exact mulStep 23 F r36_4 R35 r36_5 (encodedSized 32 3 60 0x5581238240735697b644b11ceac0a984173544e8a1484359767b9c683a423b4e7119d6885c1) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
def r36_10 : Digits := (encodedSized 32 3 61 0x4718d051c4d9c62e5a26622ccc816ae4b8300218e130c03964c20c7179c5100214730e69c502)
theorem p36_10 : PowerClaim 23 F R35 10 r36_10 := by
  exact mulStep 23 F r36_5 r36_5 r36_10 (encodedSized 32 3 60 0x92e4e91047655f593dadabaa911970b40e63140b92982855922a2073166e8914a884223416b) R35 7 5 5 10 (by decide) p36_5 p36_5 (by decide)
def r36_11 : Digits := (encodedSized 32 3 61 0x452a141590d246a154880218465206a050473966a631c63b56f742cd50a8d656c0a89216ada5)
theorem p36_11 : PowerClaim 23 F R35 11 r36_11 := by
  exact mulStep 23 F r36_10 R35 r36_11 (encodedSized 32 3 60 0x8a1ce208b36594b4c113a94e21810a610a1112090ce064440e3ba339452029ab59956da816a) R35 7 10 1 11 (by decide) p36_10 u36 (by decide)
def r36_22 : Digits := (encodedSized 32 3 61 0xf8823198dc0410f5ac0adb2c768186a14991a169273e08a4a95344a419eb3aba357888049048)
theorem p36_22 : PowerClaim 23 F R35 22 r36_22 := by
  exact mulStep 23 F r36_11 r36_11 r36_22 (encodedSized 32 3 60 0x84870104d3629d2ad42d3c6691816d44da6b4089044881ade20b041735c4041b27026308843) R35 7 11 11 22 (by decide) p36_11 p36_11 (by decide)
theorem p36_23 : PowerClaim 23 F R35 23 R36 := by
  exact mulStep 23 F r36_22 R35 R36 (encodedSized 32 3 60 0x6514f9441388a548a1c824089454a85240fb22c9b04076d5b4880532aa624c8ec48136940aa) R35 7 22 1 23 (by decide) p36_22 u36 (by decide)
theorem frob36 : FrobClaim 23 F 36 R36 :=
  powerStepAt 23 F R35 R36 35 36 (by decide) frob35 p36_23
def R37 : Digits := (encodedSized 32 3 61 0x14329ec145623d46284d0e9c96533ec1ab9263ce458b5d68ac0f4018060c4a932a82ba430a6a6)
theorem u37 : PowerClaim 23 F R36 1 R36 := powOneStep 23 _ _
def r37_2 : Digits := (encodedSized 32 3 61 0x2aacf58318f725a123a661d8a0958e9a0003b398a908cfa100f391a1a0db12a2a33a1e645925)
theorem p37_2 : PowerClaim 23 F R36 2 r37_2 := by
  exact mulStep 23 F R36 R36 r37_2 (encodedSized 32 3 60 0x831000d10772e2f7182341164011036ad4d3bd56a8c612ce6771854192477898252e2f74dd3) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 32 3 61 0xd5896eb06567542c8b982850831200b42c693c889aa884140c0128a8018a4a3869898b67c069)
theorem p37_4 : PowerClaim 23 F R36 4 r37_4 := by
  exact mulStep 23 F r37_2 r37_2 r37_4 (encodedSized 32 3 60 0x22c75134489bd324a003146c62a2106cdc90a2c54acccb519298488a4c13a024d7b2c1a3acf) R36 7 2 2 4 (by decide) p37_2 p37_2 (by decide)
def r37_5 : Digits := (encodedSized 32 3 61 0x79acf0ab88e0b050b21154a4630be839d473949434350d9d992696239b4224096c889804c4e6)
theorem p37_5 : PowerClaim 23 F R36 5 r37_5 := by
  exact mulStep 23 F r37_4 R36 r37_5 (encodedSized 32 3 60 0x30c8a24ac638cee2d1ea045e01a0c6514907a4ef880257beb6019f36c0529c2b561a0f53dd6) R36 7 4 1 5 (by decide) p37_4 u37 (by decide)
def r37_10 : Digits := (encodedSized 32 3 61 0x1089247429829506740ab291554892a8a8acfb3e753142c1108f74505338567b8e9001416cd6a)
theorem p37_10 : PowerClaim 23 F R36 10 r37_10 := by
  exact mulStep 23 F r37_5 r37_5 r37_10 (encodedSized 32 3 60 0x1a914a26015280a02470735146ce2d955807b6a3b30cf3558b6227565605640294c82b6396a) R36 7 5 5 10 (by decide) p37_5 p37_5 (by decide)
def r37_11 : Digits := (encodedSized 32 3 61 0xe634efab048821e5459b68b9a06a656990a6851951402d605b2602057b2958bc2b505660b66a)
theorem p37_11 : PowerClaim 23 F R36 11 r37_11 := by
  exact mulStep 23 F r37_10 R36 r37_11 (encodedSized 32 3 60 0x93981acc424baae586cd03ced905cf80c53924200309104c49399565a8e57c481a80232c515) R36 7 10 1 11 (by decide) p37_10 u37 (by decide)
def r37_22 : Digits := (encodedSized 32 3 61 0x4181b6a310271d10441650064804d86619693d8f640e096422c940ef43d48a15cb43de841e51)
theorem p37_22 : PowerClaim 23 F R36 22 r37_22 := by
  exact mulStep 23 F r37_11 r37_11 r37_22 (encodedSized 32 3 60 0x609b008843b55602d6d06c06313cc9115f328111940c17ad451ca6688e6082a26a31e20c150) R36 7 11 11 22 (by decide) p37_11 p37_11 (by decide)
theorem p37_23 : PowerClaim 23 F R36 23 R37 := by
  exact mulStep 23 F r37_22 R36 R37 (encodedSized 32 3 60 0x829d69194b88952a52cb01502445f58d4aa64c90a30891ccad7956f7c5e0a81a74a2c72da75) R36 7 22 1 23 (by decide) p37_22 u37 (by decide)
theorem frob37 : FrobClaim 23 F 37 R37 :=
  powerStepAt 23 F R36 R37 36 37 (by decide) frob36 p37_23
def R38 : Digits := (encodedSized 32 3 61 0x894c40995e25bd4a09d089d5d45b8ae41de188c6c1c98801c683c1c26bd64ac0e511d027468f)
theorem u38 : PowerClaim 23 F R37 1 R37 := powOneStep 23 _ _
def r38_2 : Digits := (encodedSized 32 3 61 0xea4ce8716cb2518b79906b2da9645af4526022dc17506d49c44ac850798eb5d5d3494ce02072)
theorem p38_2 : PowerClaim 23 F R37 2 r38_2 := by
  exact mulStep 23 F R37 R37 r38_2 (encodedSized 32 3 60 0x48452b2e6e596b250acb955cc2a1334d529290d103d067c49182c438a2a18aa42221a059d6e) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 32 3 61 0x1438de461073b08ac02dd46c80993ce57c4a47c0e60450984ad001955188c851dd19b16f5a160)
theorem p38_4 : PowerClaim 23 F R37 4 r38_4 := by
  exact mulStep 23 F r38_2 r38_2 r38_4 (encodedSized 32 3 60 0x64cd0a0e87a8a3441dec18142a18857c9ef38449649765aab465a0eb0ac169d515ce55b3556) R37 7 2 2 4 (by decide) p38_2 p38_2 (by decide)
def r38_5 : Digits := (encodedSized 32 3 61 0x5605200494b99ab58c9810144a8395649442610926922d9cc2349cca0b8080dac49808e0b564)
theorem p38_5 : PowerClaim 23 F R37 5 r38_5 := by
  exact mulStep 23 F r38_4 R37 r38_5 (encodedSized 32 3 60 0x4d5301b02195a08a468da54538c647281b2501ae0a484684ed53a9074663299a721a231a8a2) R37 7 4 1 5 (by decide) p38_4 u38 (by decide)
def r38_10 : Digits := (encodedSized 32 3 61 0x62caca31260225b26b10d08caa912136500132da8054102224512dab1289444433212402c4ce)
theorem p38_10 : PowerClaim 23 F R37 10 r38_10 := by
  exact mulStep 23 F r38_5 r38_5 r38_10 (encodedSized 32 3 60 0x10e641cac56490d959c45bd117824114153a04828b8b6992c4025495d0447baa31cab5200d6) R37 7 5 5 10 (by decide) p38_5 p38_5 (by decide)
def r38_11 : Digits := (encodedSized 32 3 61 0x6051e7b1ed103d0d52a28458e92982c3bdf214dd06d2b5aa48473287249ce6150d83df37d689)
theorem p38_11 : PowerClaim 23 F R37 11 r38_11 := by
  exact mulStep 23 F r38_10 R37 r38_11 (encodedSized 32 3 60 0x2c18e71ce96a1517a906ab6879c2c651a6810944a25cd5040924555b29a723570a552e19534) R37 7 10 1 11 (by decide) p38_10 u38 (by decide)
def r38_22 : Digits := (encodedSized 32 3 61 0x4aaec7628ca9840328e8b3b0e2b3c5602c4ea0e7410410609957d8cd3a2ac62c11286ad15042)
theorem p38_22 : PowerClaim 23 F R37 22 r38_22 := by
  exact mulStep 23 F r38_11 r38_11 r38_22 (encodedSized 32 3 60 0x6aa04781c96c874a99864bd0a63e041ba433418e1d2c558a0398da91d8890c6aa0189240152) R37 7 11 11 22 (by decide) p38_11 p38_11 (by decide)
theorem p38_23 : PowerClaim 23 F R37 23 R38 := by
  exact mulStep 23 F r38_22 R37 R38 (encodedSized 32 3 60 0x5cd35a32c58bcc8831532d2221290baa4642342f04c2038d0a6c9b54a1f18b1a64b07348a0d) R37 7 22 1 23 (by decide) p38_22 u38 (by decide)
theorem frob38 : FrobClaim 23 F 38 R38 :=
  powerStepAt 23 F R37 R38 37 38 (by decide) frob37 p38_23
def R39 : Digits := (encodedSized 32 3 61 0x12bd932b9e71c1ea651e240eb02ca6118ad379ec634c731d04f82dee9d8019a53200dec40591)
theorem u39 : PowerClaim 23 F R38 1 R38 := powOneStep 23 _ _
def r39_2 : Digits := (encodedSized 32 3 61 0x7139e1888ed8229399a468cde1ab8292819158461042d598509a0e8c24d0d6406c42201750c9)
theorem p39_2 : PowerClaim 23 F R38 2 r39_2 := by
  exact mulStep 23 F R38 R38 r39_2 (encodedSized 32 3 60 0x946a7655224d581752b613c0e644169ad34110f4499908050b3396e00dca6b2acb258c42647) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 32 3 61 0x13a266a8024a01888834a52003324dad98266b44f63da761cc525b483a0da501e896b2a5b0428)
theorem p39_4 : PowerClaim 23 F R38 4 r39_4 := by
  exact mulStep 23 F r39_2 r39_2 r39_4 (encodedSized 32 3 60 0x18807b144d31df6142d25b8d131a85a48942426c485ee1aa0c6cec0654d34ba4355121214d5) R38 7 2 2 4 (by decide) p39_2 p39_2 (by decide)
def r39_5 : Digits := (encodedSized 32 3 61 0x88d160186d5b21885d67485641006164da8d1bc50410f1b2aca5261330eca6ac0eb3c117b985)
theorem p39_5 : PowerClaim 23 F R38 5 r39_5 := by
  exact mulStep 23 F r39_4 R38 r39_5 (encodedSized 32 3 60 0x7145644e104004099c63982692b4818088a58a758485183c8a188860c25014d132a48968ec0) R38 7 4 1 5 (by decide) p39_4 u39 (by decide)
def r39_10 : Digits := (encodedSized 32 3 61 0xb1b1aa8806da9a1162c26a240d1562530881b20cb3b9ed6818140411552c43823671e4913604)
theorem p39_10 : PowerClaim 23 F R38 10 r39_10 := by
  exact mulStep 23 F r39_5 r39_5 r39_10 (encodedSized 32 3 60 0x9064a70e02539a9430f6586ad300746c4ee7392fac120b20a9b3851ad414130e58101420e01) R38 7 5 5 10 (by decide) p39_5 p39_5 (by decide)
def r39_11 : Digits := (encodedSized 32 3 61 0x5491001a1215d11063433234b3535b19b562181a60c82a656a5aae0212aa1211e5751298b207)
theorem p39_11 : PowerClaim 23 F R38 11 r39_11 := by
  exact mulStep 23 F r39_10 R38 r39_11 (encodedSized 32 3 60 0x9ccc62960f7b4a2638d3104512b5502518140a6b944c73bdf55a4897d1ee1c64c3cad67c828) R38 7 10 1 11 (by decide) p39_10 u39 (by decide)
def r39_22 : Digits := (encodedSized 32 3 61 0x678c636356c3ba5024a949b5646496aa16a3b11347411402a252adcb2260e095a194130935a5)
theorem p39_22 : PowerClaim 23 F R38 22 r39_22 := by
  exact mulStep 23 F r39_11 r39_11 r39_22 (encodedSized 32 3 60 0x14e01705365956b610c774066b40a6700a0801b439294059c479a060ce6759df2b488a7d681) R38 7 11 11 22 (by decide) p39_11 p39_11 (by decide)
theorem p39_23 : PowerClaim 23 F R38 23 R39 := by
  exact mulStep 23 F r39_22 R38 R39 (encodedSized 32 3 60 0x14c860ade92464782c33604630c18d5bc217b1eb5262320551456299dad6b3a6a2d52dad1d1) R38 7 22 1 23 (by decide) p39_22 u39 (by decide)
theorem frob39 : FrobClaim 23 F 39 R39 :=
  powerStepAt 23 F R38 R39 38 39 (by decide) frob38 p39_23
def R40 : Digits := (encodedSized 32 3 61 0x137542a79a2d4d4a420eb514a4021eb191acc68021799651384120e282a2ce2a98f50d0f15492)
theorem u40 : PowerClaim 23 F R39 1 R39 := powOneStep 23 _ _
def r40_2 : Digits := (encodedSized 32 3 61 0x10b41094d2ea4df270d90945e492c400b942985162c12db05e20546e1b8a749a8e54ab500244)
theorem p40_2 : PowerClaim 23 F R39 2 r40_2 := by
  exact mulStep 23 F R39 R39 r40_2 (encodedSized 32 3 60 0xa46a01960428e68b04021a2b91e747a445b39c21ac94522661d981956d6b4256244a17a8a7) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 32 3 61 0x744152b1e69951ee4086514e112c1f0a11ca350e834525888d2a2a4a935a7005e61d2078b851)
theorem p40_4 : PowerClaim 23 F R39 4 r40_4 := by
  exact mulStep 23 F r40_2 r40_2 r40_4 (encodedSized 32 3 60 0x84d35a64db49e103ea0228a9b01243ca45226964da622ba0390281595c61168d3555662d2c) R39 7 2 2 4 (by decide) p40_2 p40_2 (by decide)
def r40_5 : Digits := (encodedSized 32 3 61 0x138c6429ae0c204024d5d21b18b7b28833a33a022a6c14444d8e2d94c84e6344de61203510142)
theorem p40_5 : PowerClaim 23 F R39 5 r40_5 := by
  exact mulStep 23 F r40_4 R39 r40_5 (encodedSized 32 3 60 0x3b515aa624b02c771152b1e6b48de32559163c6b31c4a3d602215b3a54060c68e722457da46) R39 7 4 1 5 (by decide) p40_4 u40 (by decide)
def r40_10 : Digits := (encodedSized 32 3 61 0x16a44814188d24cea6524d05ab01b6271ae6ea15cb2be7581d6aa96a26a1a7259403a93312855)
theorem p40_10 : PowerClaim 23 F R39 10 r40_10 := by
  exact mulStep 23 F r40_5 r40_5 r40_10 (encodedSized 32 3 60 0x8251545649b55c972a086d2af4b4896828c055f660c4a6c5e925a2394c078156f2d6a2308f4) R39 7 5 5 10 (by decide) p40_5 p40_5 (by decide)
def r40_11 : Digits := (encodedSized 32 3 61 0x168c47104a0c284c98a1866118409ece0442032432680f523541a281455620598870c6ce21e21)
theorem p40_11 : PowerClaim 23 F R39 11 r40_11 := by
  exact mulStep 23 F r40_10 R39 r40_11 (encodedSized 32 3 60 0xb41c17912f8d20874882699f672ec4b14101da8d3c4d6905e13b900108e0251707918282526) R39 7 10 1 11 (by decide) p40_10 u40 (by decide)
def r40_22 : Digits := (encodedSized 32 3 61 0xf30d05116b42d416019ec34aa021d74b39a5ad26110e3375281a21f5680ac2910f38a95346af)
theorem p40_22 : PowerClaim 23 F R39 22 r40_22 := by
  exact mulStep 23 F r40_11 r40_11 r40_22 (encodedSized 32 3 60 0xae294a9c13da964c589532d4138d4814d02ae029cd49936b465a22082b0a22a7a42424a6a7) R39 7 11 11 22 (by decide) p40_11 p40_11 (by decide)
theorem p40_23 : PowerClaim 23 F R39 23 R40 := by
  exact mulStep 23 F r40_22 R39 R40 (encodedSized 32 3 60 0x7d0ea9297558205aa64e82cacad6b1640515ae87021d1081f4ac5b26d51633d541d2c5485a8) R39 7 22 1 23 (by decide) p40_22 u40 (by decide)
theorem frob40 : FrobClaim 23 F 40 R40 :=
  powerStepAt 23 F R39 R40 39 40 (by decide) frob39 p40_23
def R41 : Digits := (encodedSized 32 3 61 0xa7c2628528f50900714c820e20398a4105d13c1d381e82532cea82267b567a9d025416a38050)
theorem u41 : PowerClaim 23 F R40 1 R40 := powOneStep 23 _ _
def r41_2 : Digits := (encodedSized 32 3 61 0xd2a4e68d5108386d095d601c429ce4c63665b0245118f27dace3d0c24b5163369534c6aa9994)
theorem p41_2 : PowerClaim 23 F R40 2 r41_2 := by
  exact mulStep 23 F R40 R40 r41_2 (encodedSized 32 3 60 0x82a942b826158f3006105486411d67889244992858936a88518a5035a5342bd518bd8003629) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 32 3 61 0x104b48aa425404c6c7322a75905325d39bea6690f02a4b398684310a4a85124cec3354069d921)
theorem p41_4 : PowerClaim 23 F R40 4 r41_4 := by
  exact mulStep 23 F r41_2 r41_2 r41_4 (encodedSized 32 3 60 0x41c08549a8b1411728f13b993124050092a64231225042808b3bc112106694111482645cd53) R40 7 2 2 4 (by decide) p41_2 p41_2 (by decide)
def r41_5 : Digits := (encodedSized 32 3 61 0x9452d403a8251c2f08420a39350bc8f94deb224d41a98ea49931ce6f54064401450d8a142db6)
theorem p41_5 : PowerClaim 23 F R40 5 r41_5 := by
  exact mulStep 23 F r41_4 R40 r41_5 (encodedSized 32 3 60 0x2d98e9c4280cdf35a1d362e4d68d8d8b02c510ad142d24d561106556c4722953122eb56c442) R40 7 4 1 5 (by decide) p41_4 u41 (by decide)
def r41_10 : Digits := (encodedSized 32 3 61 0xf4a0a98c84821d89814c530cee72183912c2ab0015ba951488c01c8d7ba3314230730b43d6d1)
theorem p41_10 : PowerClaim 23 F R40 10 r41_10 := by
  exact mulStep 23 F r41_5 r41_5 r41_10 (encodedSized 32 3 60 0x644c07804b8cdf4401d605987830058a0f68cc2412a141ce92288ac50623454c04090b89e08) R40 7 5 5 10 (by decide) p41_5 p41_5 (by decide)
def r41_11 : Digits := (encodedSized 32 3 61 0x8999b050914b312b8c1c2299af2425548c4b934f5316061568b026b4a39469056381e8f34c74)
theorem p41_11 : PowerClaim 23 F R40 11 r41_11 := by
  exact mulStep 23 F r41_10 R40 r41_11 (encodedSized 32 3 60 0x49241ac50c0526b2bcb212214a322a391a518253340f574e2ab1109b546a14ad6aa14594612) R40 7 10 1 11 (by decide) p41_10 u41 (by decide)
def r41_22 : Digits := (encodedSized 32 3 61 0xd3c808a340e8814c726749cc6bb1488359eca090f02cad782d6b24874c616188a7510852d40e)
theorem p41_22 : PowerClaim 23 F R40 22 r41_22 := by
  exact mulStep 23 F r41_11 r41_11 r41_22 (encodedSized 32 3 60 0x92a487a6632b9c455086128439ce1411e6a62eb58d1069425222a684cd6e795c3158f28024e) R40 7 11 11 22 (by decide) p41_11 p41_11 (by decide)
theorem p41_23 : PowerClaim 23 F R40 23 R41 := by
  exact mulStep 23 F r41_22 R40 R41 (encodedSized 32 3 60 0x8d8cd7b94a1206ea0d0d9d5a9501c20d42748d6043cb69800a958233948044625941322cad4) R40 7 22 1 23 (by decide) p41_22 u41 (by decide)
theorem frob41 : FrobClaim 23 F 41 R41 :=
  powerStepAt 23 F R40 R41 40 41 (by decide) frob40 p41_23
def R42 : Digits := (encodedSized 32 3 61 0x135a5e7224ef0c24901e08906d21acd25a1542b22670acf0b0c1350a09d1422a0e65b50e1196f)
theorem u42 : PowerClaim 23 F R41 1 R41 := powOneStep 23 _ _
def r42_2 : Digits := (encodedSized 32 3 61 0x97b8f49263648ac273ec6086813b484a964aa2c4a454e9188cd135070800fb41e2891ac240d0)
theorem p42_2 : PowerClaim 23 F R41 2 r42_2 := by
  exact mulStep 23 F R41 R41 r42_2 (encodedSized 32 3 60 0x4402174a2c3bc4d7ca7182dc80d96878c01915a02922c94e6b2d5c50548f904d670e13096d2) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 32 3 61 0x258a07b3c86749cd34a416b6096354fb4da439e5519282a404cb30d448d4d24e0e95ad4901f3)
theorem p42_4 : PowerClaim 23 F R41 4 r42_4 := by
  exact mulStep 23 F r42_2 r42_2 r42_4 (encodedSized 32 3 60 0x61445b0894a12a118d5203aaca39814b6a73916101ca43465594410244f39104c5c4ae2b0e8) R41 7 2 2 4 (by decide) p42_2 p42_2 (by decide)
def r42_5 : Digits := (encodedSized 32 3 61 0x669872584cc9ce84896450922a1c2566c52daadf43a86a0d8e42a863a2dd6554aa2ccc9a4545)
theorem p42_5 : PowerClaim 23 F R41 5 r42_5 := by
  exact mulStep 23 F r42_4 R41 r42_5 (encodedSized 32 3 60 0xa1675b586a1580e628463384ea31349282a3bdc72b22c9a5d372d610ba94a396b324e170480) R41 7 4 1 5 (by decide) p42_4 u42 (by decide)
def r42_10 : Digits := (encodedSized 32 3 61 0x111a473a08063c52e2ccc95b5c6ad2a7b30884a1b535290a44655b2083a4c362a02b58707d823)
theorem p42_10 : PowerClaim 23 F R41 10 r42_10 := by
  exact mulStep 23 F r42_5 r42_5 r42_10 (encodedSized 32 3 60 0x696d2046212b9118988e4cc4b1d652456077d6868a544581e25420931505758212444a0266c) R41 7 5 5 10 (by decide) p42_5 p42_5 (by decide)
def r42_11 : Digits := (encodedSized 32 3 61 0xc32442181406a813550026d1a3129508998c23621601a3a8284895d584e800b286018409482b)
theorem p42_11 : PowerClaim 23 F R41 11 r42_11 := by
  exact mulStep 23 F r42_10 R41 r42_11 (encodedSized 32 3 60 0x4829494668a82a51910f31a8f20cc5212503a86e61d500a4e08801635ab56a596550868cd10) R41 7 10 1 11 (by decide) p42_10 u42 (by decide)
def r42_22 : Digits := (encodedSized 32 3 61 0xf62deb69c03a98a330cad9d1cb2a8826982d9a642358609d80964280815a35b6d630d470a4cd)
theorem p42_22 : PowerClaim 23 F R41 22 r42_22 := by
  exact mulStep 23 F r42_11 r42_11 r42_22 (encodedSized 32 3 60 0x3022071ecf32aa9024f0616b5008b69c62da0d124464db127484acf444efb5992795c364c0f) R41 7 11 11 22 (by decide) p42_11 p42_11 (by decide)
theorem p42_23 : PowerClaim 23 F R41 23 R42 := by
  exact mulStep 23 F r42_22 R41 R42 (encodedSized 32 3 60 0x62c6f89db665445a4ec288e885d17570596358f2240d3a14660826d7c52f6389361dca82e47) R41 7 22 1 23 (by decide) p42_22 u42 (by decide)
theorem frob42 : FrobClaim 23 F 42 R42 :=
  powerStepAt 23 F R41 R42 41 42 (by decide) frob41 p42_23
def R43 : Digits := (encodedSized 32 3 61 0xf851a43b836600e629429325e6884222a875089af1b6b1b2ad12d88d3b12f0c1d25b865b4433)
theorem u43 : PowerClaim 23 F R42 1 R42 := powOneStep 23 _ _
def r43_2 : Digits := (encodedSized 32 3 61 0x132b2316d92b880307562324e748bcea1c6d178dea3aa298546c9300e602c4355d4310969c4a1)
theorem p43_2 : PowerClaim 23 F R42 2 r43_2 := by
  exact mulStep 23 F R42 R42 r43_2 (encodedSized 32 3 60 0x82e2788d6da5809302ca71a01484ac490018daa974c6b3d48a22e4facd7102d0e6cd4c190e3) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 32 3 61 0xa5d0c76cd4d2baa44b9a9986c58b5ad9152f004422c92a4390768d93210b19c9a7b26452344d)
theorem p43_4 : PowerClaim 23 F R42 4 r43_4 := by
  exact mulStep 23 F r43_2 r43_2 r43_4 (encodedSized 32 3 60 0x835523c12e1d88fa8e0e19d114825022285b2d47815ab9ce094ce80015f1596656d6b08c5a6) R42 7 2 2 4 (by decide) p43_2 p43_2 (by decide)
def r43_5 : Digits := (encodedSized 32 3 61 0x9a59f60bea4aa5460992788cb64b09475142b186cb59c78a60129a5162cb30c5004212d08a82)
theorem p43_5 : PowerClaim 23 F R42 5 r43_5 := by
  exact mulStep 23 F r43_4 R42 r43_5 (encodedSized 32 3 60 0x33a864062f210f64841460dd109136a28b1032361c8ec42a89215e9a11ea22eca7aa8a94a87) R42 7 4 1 5 (by decide) p43_4 u43 (by decide)
def r43_10 : Digits := (encodedSized 32 3 61 0xf7a2422a0053ae8b1a1a21d2358560722c4e83e348c67403cc321454b2d073aca973aa4738b6)
theorem p43_10 : PowerClaim 23 F R42 10 r43_10 := by
  exact mulStep 23 F r43_5 r43_5 r43_10 (encodedSized 32 3 60 0x60c2621e4cb10522a8cd6ad031850d454625caca8150353527530221308d0542c30dec15569) R42 7 5 5 10 (by decide) p43_5 p43_5 (by decide)
def r43_11 : Digits := (encodedSized 32 3 60 0x2d0cf7c1894c5ce33540a1e341954928c1540923b467573421315486a9a1b1630b088ab15ea)
theorem p43_11 : PowerClaim 23 F R42 11 r43_11 := by
  exact mulStep 23 F r43_10 R42 r43_11 (encodedSized 32 3 60 0x491efb280f2a00769e4c6b80d50d819a21689072001cd7960c655ef2a2355d47140acab1d21) R42 7 10 1 11 (by decide) p43_10 u43 (by decide)
def r43_22 : Digits := (encodedSized 32 3 61 0x103ae618b62228ab0349156d9d1635247ac272be13646a783e4c54eb07d17419a607d47698822)
theorem p43_22 : PowerClaim 23 F R42 22 r43_22 := by
  exact mulStep 23 F r43_11 r43_11 r43_22 (encodedSized 32 3 58 0x4e7ca654a80f78cef31a74b0d2a03961059ae3c52a3cc80b48b3809c2956803954c04074) R42 7 11 11 22 (by decide) p43_11 p43_11 (by decide)
theorem p43_23 : PowerClaim 23 F R42 23 R43 := by
  exact mulStep 23 F r43_22 R42 R43 (encodedSized 32 3 60 0x29472209ed34a6a396d1b22aa1a095145299acc96b2834baccb00734440b33041ab2814b6c6) R42 7 22 1 23 (by decide) p43_22 u43 (by decide)
theorem frob43 : FrobClaim 23 F 43 R43 :=
  powerStepAt 23 F R42 R43 42 43 (by decide) frob42 p43_23
def R44 : Digits := (encodedSized 32 3 61 0xa9d16f14da2a2ad0b50544cdc360d245c8909280ab21113d42d12e07489c7b3282159283bd6c)
theorem u44 : PowerClaim 23 F R43 1 R43 := powOneStep 23 _ _
def r44_2 : Digits := (encodedSized 32 3 61 0x83b022ace230ca268d9f21b507219428524a6284b5d1a56057223048125f369ec39a8698b04e)
theorem p44_2 : PowerClaim 23 F R43 2 r44_2 := by
  exact mulStep 23 F R43 R43 r44_2 (encodedSized 32 3 60 0x9096a6a8046844358d64b4d803216aa28877a02cabc040202c185360bab0734526aac9814d6) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 32 3 60 0x630c70b8718a9c0480c455661109ae714028100a61540a0906a210b5cd249c5a25b2d649013)
theorem p44_4 : PowerClaim 23 F R43 4 r44_4 := by
  exact mulStep 23 F r44_2 r44_2 r44_4 (encodedSized 32 3 60 0x90a29b2ab4956abacc09a426789ac1a3d4864450201493564e4aa4280d83445805b59544c6f) R43 7 2 2 4 (by decide) p44_2 p44_2 (by decide)
def r44_5 : Digits := (encodedSized 32 3 61 0x10842214a972b398e6a0ca30df0b3d6c2c416490209b947039e44ae02a04059b8087084640189)
theorem p44_5 : PowerClaim 23 F R43 5 r44_5 := by
  exact mulStep 23 F r44_4 R43 r44_5 (encodedSized 32 3 59 0x4d13a02ad89043ad8a45d60a99c43710f5001cc6ba7255a603c1304d1e36b96c7922a03408) R43 7 4 1 5 (by decide) p44_4 u44 (by decide)
def r44_10 : Digits := (encodedSized 32 3 61 0x13454ed90133529b6500098dad38120a43df51402724a8f04a2f81eb092c0fa0a31b39752a0e2)
theorem p44_10 : PowerClaim 23 F R43 10 r44_10 := by
  exact mulStep 23 F r44_5 r44_5 r44_10 (encodedSized 32 3 60 0x18de342a6029c10620a834ca018cd048e726cacb5b9d51c86f1122945a4171d6099a289c892) R43 7 5 5 10 (by decide) p44_5 p44_5 (by decide)
def r44_11 : Digits := (encodedSized 32 3 61 0xd5322f6d2739ca45852d690561635736964e348696060f3b8f2525efb5121725e111ec1b4860)
theorem p44_11 : PowerClaim 23 F R43 11 r44_11 := by
  exact mulStep 23 F r44_10 R43 r44_11 (encodedSized 32 3 60 0x486ac1246b448564c16a4381184089b39611a8e468e682b1b194aa54d1a0591ea0460733ac4) R43 7 10 1 11 (by decide) p44_10 u44 (by decide)
def r44_22 : Digits := (encodedSized 32 3 61 0x127dad244145230b099d056810d59814881b28a561a059220eb4190952b888580e66226555a84)
theorem p44_22 : PowerClaim 23 F R43 22 r44_22 := by
  exact mulStep 23 F r44_11 r44_11 r44_22 (encodedSized 32 3 60 0x45803825d6b5a6875a6b916c1438f2318c342696082285a6408a66c2296113a5329a0555102) R43 7 11 11 22 (by decide) p44_11 p44_11 (by decide)
theorem p44_23 : PowerClaim 23 F R43 23 R44 := by
  exact mulStep 23 F r44_22 R43 R44 (encodedSized 32 3 60 0x8b44c6250d3b8246a2af70845a92408123504c0103d34ac22f9516e02a7463a26a0d6750a4e) R43 7 22 1 23 (by decide) p44_22 u44 (by decide)
theorem frob44 : FrobClaim 23 F 44 R44 :=
  powerStepAt 23 F R43 R44 43 44 (by decide) frob43 p44_23
def R45 : Digits := (encodedSized 32 3 61 0x12a14b290667bc3404044126cc4b60d4c42d1a4cc4444220a6d5d2c518a935accc511ee83d46)
theorem u45 : PowerClaim 23 F R44 1 R44 := powOneStep 23 _ _
def r45_2 : Digits := (encodedSized 32 3 61 0xa5d6b591e4fb45b65c68472402928c37b6228d00f892a31910b6d208944319bc74a05ae5c572)
theorem p45_2 : PowerClaim 23 F R44 2 r45_2 := by
  exact mulStep 23 F R44 R44 r45_2 (encodedSized 32 3 60 0x412d27b1531a0e6b5a8a0aec10c4c624636a0d6c1a5123158e9ade181155681eca1eb62ae26) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 32 3 61 0x13234aeb124b4bc461b0b17d005259e348d6493c2d58083086d542ca37a500b0025a09f1254b2)
theorem p45_4 : PowerClaim 23 F R44 4 r45_4 := by
  exact mulStep 23 F r45_2 r45_2 r45_4 (encodedSized 32 3 60 0x41506122560040a495603880f748e645574108b1859f310664512c913672704405ccef939e8) R44 7 2 2 4 (by decide) p45_2 p45_2 (by decide)
def r45_5 : Digits := (encodedSized 32 3 61 0x95ae6d78cc2584e149980aadaa491b39d268639526aea2535ea8414d5b0153b6ad814c490c27)
theorem p45_5 : PowerClaim 23 F R44 5 r45_5 := by
  exact mulStep 23 F r45_4 R44 r45_5 (encodedSized 32 3 60 0x31054354c10262ea1e326b28668484b0c801aa821c5c52c840b106e60d4908a6f230090a2d6) R44 7 4 1 5 (by decide) p45_4 u45 (by decide)
def r45_10 : Digits := (encodedSized 32 3 61 0x36a8903be166d0ef8a821ad481b502003135516aa9c16949080a4262022c8a84f58acc724d6e)
theorem p45_10 : PowerClaim 23 F R44 10 r45_10 := by
  exact mulStep 23 F r45_5 r45_5 r45_10 (encodedSized 32 3 60 0x6090569682645a345a724cd1029ca40841414c2358cca69a16306490424792e95899214ae11) R44 7 5 5 10 (by decide) p45_5 p45_5 (by decide)
def r45_11 : Digits := (encodedSized 32 3 61 0xe7bd221ba207b5203026a4b86715a2eab9412b4200ce0cb1c8ba58cb402a792874a42a1354b0)
theorem p45_11 : PowerClaim 23 F R44 11 r45_11 := by
  exact mulStep 23 F r45_10 R44 r45_11 (encodedSized 32 3 60 0x3ce457da87aa8e38b8631498201e616c16369a4019ed465893ad224204c665acd4a46690a10) R44 7 10 1 11 (by decide) p45_10 u45 (by decide)
def r45_22 : Digits := (encodedSized 32 3 60 0x689ca1a188252678b5acb15c89ad33809b47448842e0c698f2b26a279e8b040d6a29368152d)
theorem p45_22 : PowerClaim 23 F R44 22 r45_22 := by
  exact mulStep 23 F r45_11 r45_11 r45_22 (encodedSized 32 3 60 0x646923898044e6bacaa521ccc83c149996e7a80fa1a837c02233190b22a67d0486049438405) R44 7 11 11 22 (by decide) p45_11 p45_11 (by decide)
theorem p45_23 : PowerClaim 23 F R44 23 R45 := by
  exact mulStep 23 F r45_22 R44 R45 (encodedSized 32 3 59 0x3ec11441174006910f4b45961c92c629c388a2f5accab44b069a93318c98bc849a25591d91) R44 7 22 1 23 (by decide) p45_22 u45 (by decide)
theorem frob45 : FrobClaim 23 F 45 R45 :=
  powerStepAt 23 F R44 R45 44 45 (by decide) frob44 p45_23
def R46 : Digits := (encodedSized 32 3 61 0xa28a136458a351c35988e4cc81741ee355e2612627c9135354940ca3a8584942cc009ad11070)
theorem u46 : PowerClaim 23 F R45 1 R45 := powOneStep 23 _ _
def r46_2 : Digits := (encodedSized 32 3 61 0xeb05ed211155a9d6b10a89ae01920009a8d182e66639ac7904631270318136928b7da48aaa81)
theorem p46_2 : PowerClaim 23 F R45 2 r46_2 := by
  exact mulStep 23 F R45 R45 r46_2 (encodedSized 32 3 60 0xa5932ac330d103939b63446d395e568855141b22d50700ccf11d209092982a2329045a4451) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 32 3 61 0x76c44c259240c0421bea4b3c820ba7149c1389cd30b80c3858ca9d32818d654c8a35987690a9)
theorem p46_4 : PowerClaim 23 F R45 4 r46_4 := by
  exact mulStep 23 F r46_2 r46_2 r46_4 (encodedSized 32 3 60 0x619a749d268a6c519d213c8e93b6ab40e4573c64385a42460f895c1319765b6a72c1c5199a4) R45 7 2 2 4 (by decide) p46_2 p46_2 (by decide)
def r46_5 : Digits := (encodedSized 32 3 61 0x732d8843408299442811288828911cf641a20cc8a6b8265ce90724c05d9b14a254449e80b50b)
theorem p46_5 : PowerClaim 23 F R45 5 r46_5 := by
  exact mulStep 23 F r46_4 R45 r46_5 (encodedSized 32 3 60 0x3c8685b08d859326c5e40418c70ac54d5ee5ae932c2a5a08d332e92a90618a9a31ac907b40d) R45 7 4 1 5 (by decide) p46_4 u46 (by decide)
def r46_10 : Digits := (encodedSized 32 3 61 0x269e2d439b5756025504b1ac833063484cc9799e4ad87142c521ade08c56422154604c9604d1)
theorem p46_10 : PowerClaim 23 F R45 10 r46_10 := by
  exact mulStep 23 F r46_5 r46_5 r46_10 (encodedSized 32 3 60 0x1b07671cd56b9107284c7268baac4f5459300d292d9aa6192b73c22a880003584398afb05b1) R45 7 5 5 10 (by decide) p46_5 p46_5 (by decide)
def r46_11 : Digits := (encodedSized 32 3 61 0x104254c2806da2e0e88db1154001510a012cb8ae298950a9c6118586979ec64448b4244d0d168)
theorem p46_11 : PowerClaim 23 F R45 11 r46_11 := by
  exact mulStep 23 F r46_10 R45 r46_11 (encodedSized 32 3 60 0x154942b8496b451aa4c1736312b0816b5d12294a748905490152150808c713e1414460728f6) R45 7 10 1 11 (by decide) p46_10 u46 (by decide)
def r46_22 : Digits := (encodedSized 32 3 61 0x1544e0c04c6873dc49d8237b146532c150a27982604c02133920454c98d8cd00554b46a4a06d6)
theorem p46_22 : PowerClaim 23 F R45 22 r46_22 := by
  exact mulStep 23 F r46_11 r46_11 r46_22 (encodedSized 32 3 60 0x182162382d956b3a065278227ac5ea09ed1b20e9944e97012228da6ac05315107715ac89da2) R45 7 11 11 22 (by decide) p46_11 p46_11 (by decide)
theorem p46_23 : PowerClaim 23 F R45 23 R46 := by
  exact mulStep 23 F r46_22 R45 R46 (encodedSized 32 3 60 0xa81cb695432ba3648c722a2714804f8b8e309ead6410f2b115796a701104259a4b38ee5594b) R45 7 22 1 23 (by decide) p46_22 u46 (by decide)
theorem frob46 : FrobClaim 23 F 46 R46 :=
  powerStepAt 23 F R45 R46 45 46 (by decide) frob45 p46_23
def R47 : Digits := (encodedSized 32 3 61 0x10a2916a4dc51da605b9a99a1611b1f6b14e2625d334e367b2c46312e23c670bdc92a2037546d)
theorem u47 : PowerClaim 23 F R46 1 R46 := powOneStep 23 _ _
def r47_2 : Digits := (encodedSized 32 3 61 0x165b567649e6290cb321ea89a8ba2d0b319a9200536466b9d5857016a9d9d1255f09a07342c45)
theorem p47_2 : PowerClaim 23 F R46 2 r47_2 := by
  exact mulStep 23 F R46 R46 r47_2 (encodedSized 32 3 60 0x4028c4a072411ab7a1e053a031990f68cea5b4f6120493882f9b4210b2431c06471d70736a1) R46 7 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 32 3 61 0x7b288db18e6aacef79e81244ee78665aaeac810cfac4125c605436897c060ad2819aa8310a34)
theorem p47_4 : PowerClaim 23 F R46 4 r47_4 := by
  exact mulStep 23 F r47_2 r47_2 r47_4 (encodedSized 32 3 60 0x80c1b44d55315290df531e2f7a0b18c64a31e114bc83411aba41d63bd910148f8ad282ac29) R46 7 2 2 4 (by decide) p47_2 p47_2 (by decide)
def r47_5 : Digits := (encodedSized 32 3 61 0x592dad6d4ce91433b50ea158c55d8a395aa184132596b11914b3bda58b02292dc8631499024a)
theorem p47_5 : PowerClaim 23 F R46 5 r47_5 := by
  exact mulStep 23 F r47_4 R46 r47_5 (encodedSized 32 3 60 0x8673a99a9a55e335048a800e53814438a16d4ce5a1a568a076a2697d1ec4264592e16622a6) R46 7 4 1 5 (by decide) p47_4 u47 (by decide)
def r47_10 : Digits := (encodedSized 32 3 61 0x32a0c79a0489b9a87be02b00e4795c54b18eb4068519348d5cd95a488a9af7acb31bdac4350c)
theorem p47_10 : PowerClaim 23 F R46 10 r47_10 := by
  exact mulStep 23 F r47_5 r47_5 r47_10 (encodedSized 32 3 60 0x14528090c54a8008d971308e83962694d363d82b82d5479cce18163389ef9c216612c7554c2) R46 7 5 5 10 (by decide) p47_5 p47_5 (by decide)
def r47_11 : Digits := (encodedSized 32 3 61 0x80d14619d0d0928b61491a8dad095a054a46242677ca9024c109ac8009e814d0ea4b28142129)
theorem p47_11 : PowerClaim 23 F R46 11 r47_11 := by
  exact mulStep 23 F r47_10 R46 r47_11 (encodedSized 32 3 60 0x3b0a0335514ae898004d040013ce2228184980d56c2ab9466234ad22340a8412954206b09cc) R46 7 10 1 11 (by decide) p47_10 u47 (by decide)
def r47_22 : Digits := (encodedSized 32 3 61 0x99be517a9742d84e82a6d1c0c174274800730a4a4a3cd282649142a1852086352c5aac04c210)
theorem p47_22 : PowerClaim 23 F R46 22 r47_22 := by
  exact mulStep 23 F r47_11 r47_11 r47_22 (encodedSized 32 3 60 0x95535326633a54454ec83022a3c20128222a59f103ecb1ac04439081b8e67d5e32185523e22) R46 7 11 11 22 (by decide) p47_11 p47_11 (by decide)
theorem p47_23 : PowerClaim 23 F R46 23 R47 := by
  exact mulStep 23 F r47_22 R46 R47 (encodedSized 32 3 60 0xa9e89438c1040168960e4ae149c53032622408ce6a6b43aad3a896374d0f138c04985021e25) R46 7 22 1 23 (by decide) p47_22 u47 (by decide)
theorem frob47 : FrobClaim 23 F 47 R47 :=
  powerStepAt 23 F R46 R47 46 47 (by decide) frob46 p47_23
def R48 : Digits := (encodedSized 32 3 61 0x30c42524db661df14a16c941d523ec74dace7c8242c6114c5048cd6d8a8ad586ad3a14da44d1)
theorem u48 : PowerClaim 23 F R47 1 R47 := powOneStep 23 _ _
def r48_2 : Digits := (encodedSized 32 3 61 0x13b4a2105806962b6228d4d80490407825498c92d7b2106a628aac6388e6c4ce45608e158974)
theorem p48_2 : PowerClaim 23 F R47 2 r48_2 := by
  exact mulStep 23 F R47 R47 r48_2 (encodedSized 32 3 60 0x1c002a1e95828c21b4c381de1802324cc855bd5134a500d0113b04b901ad8ae4870d6d10246) R47 7 1 1 2 (by decide) u48 u48 (by decide)
def r48_4 : Digits := (encodedSized 32 3 60 0x23629b5ad54029310903b0c92aca62542ac09d41499a2056a71a56b141a6831f30a633729c7)
theorem p48_4 : PowerClaim 23 F R47 4 r48_4 := by
  exact mulStep 23 F r48_2 r48_2 r48_4 (encodedSized 32 3 60 0xb66180e8353d4d90d439415164a421420299eb0019338920b2b98c6d673ac2d021a7202256) R47 7 2 2 4 (by decide) p48_2 p48_2 (by decide)
def r48_5 : Digits := (encodedSized 32 3 61 0xb724109ae0b7c0ea321b5308d6a0a8d396899da70a06301200a15211a34e4491ed64e4e40530)
theorem p48_5 : PowerClaim 23 F R47 5 r48_5 := by
  exact mulStep 23 F r48_4 R47 r48_5 (encodedSized 32 3 59 0x4a2b85070388ee7b9b6aca23b2196516333d9d24314c10a96b28a1320b368921015340b2b4) R47 7 4 1 5 (by decide) p48_4 u48 (by decide)
def r48_10 : Digits := (encodedSized 32 3 61 0xc454ab751ae9316a8409211116a4c699c18d9d442b2c88612915a8346b1d40106525a7240a21)
theorem p48_10 : PowerClaim 23 F R47 10 r48_10 := by
  exact mulStep 23 F r48_5 r48_5 r48_10 (encodedSized 32 3 60 0x30e4ca1461745870aa350b1270253472c610c28d295262bdea421ee55664aad543586ba95f6) R47 7 5 5 10 (by decide) p48_5 p48_5 (by decide)
def r48_11 : Digits := (encodedSized 32 3 61 0x1621c0e54cf629cd500585748d01d0658a44614167322947d50e11ccd68a8ba09e960c4570e88)
theorem p48_11 : PowerClaim 23 F R47 11 r48_11 := by
  exact mulStep 23 F r48_10 R47 r48_11 (encodedSized 32 3 60 0x43c92251a7705279da444464a026c9b216e400b56506039e2b1ce525aaca8ca2d4d19519489) R47 7 10 1 11 (by decide) p48_10 u48 (by decide)
def r48_22 : Digits := (encodedSized 32 3 61 0x414863950c2331b10486e45845626a9910482246a14ce5a8a45aa6291969568a569956010669)
theorem p48_22 : PowerClaim 23 F R47 22 r48_22 := by
  exact mulStep 23 F r48_11 r48_11 r48_22 (encodedSized 32 3 60 0xb9cb90e6d302217ad25495eb581a02c6ac93607185624306c3bc87a38358d48caa68f73de7) R47 7 11 11 22 (by decide) p48_11 p48_11 (by decide)
theorem p48_23 : PowerClaim 23 F R47 23 R48 := by
  exact mulStep 23 F r48_22 R47 R48 (encodedSized 32 3 60 0x908d498d475cd9194cb35b04141e4faa02223184212097cd065522398c31301248d6a82b113) R47 7 22 1 23 (by decide) p48_22 u48 (by decide)
theorem frob48 : FrobClaim 23 F 48 R48 :=
  powerStepAt 23 F R47 R48 47 48 (by decide) frob47 p48_23
def R49 : Digits := (encodedSized 32 3 61 0xb14eaf995079c80fa3c496c24359561a3ac2550962c4b632ec823cc4689600be098ca4a8c232)
theorem u49 : PowerClaim 23 F R48 1 R48 := powOneStep 23 _ _
def r49_2 : Digits := (encodedSized 32 3 61 0xe52531215246ce27b12070596739e2f1554fa2e84756ce00d71726a5a2267755f1606449d4a0)
theorem p49_2 : PowerClaim 23 F R48 2 r49_2 := by
  exact mulStep 23 F R48 R48 r49_2 (encodedSized 32 3 60 0x4d240516440bd11944d599eae6d190a426c0bdc1044d46d05452c67838d3308b2198555c6c5) R48 7 1 1 2 (by decide) u49 u49 (by decide)
def r49_4 : Digits := (encodedSized 32 3 61 0x14ad1407d58721d9318d02704e32800a1a0064453043510acd2d334d491566b42055594b61c64)
theorem p49_4 : PowerClaim 23 F R48 4 r49_4 := by
  exact mulStep 23 F r49_2 r49_2 r49_4 (encodedSized 32 3 60 0x63caa1ba543cd755cc6b58cb2432072b22b22560b411014d6ea3e3110ea5a1dce21e522b562) R48 7 2 2 4 (by decide) p49_2 p49_2 (by decide)
def r49_5 : Digits := (encodedSized 32 3 61 0x15120d669c0e834346c15662ecc289d2739f5634053bc0ca9445005712d54460a6452c41b2581)
theorem p49_5 : PowerClaim 23 F R48 5 r49_5 := by
  exact mulStep 23 F r49_4 R48 r49_5 (encodedSized 32 3 60 0x7006034aa393e686b46f5cce43cdd16a483b1c8f14d52858c35a0299bd2ba3a26430e385041) R48 7 4 1 5 (by decide) p49_4 u49 (by decide)
def r49_10 : Digits := (encodedSized 32 3 61 0x10ac28583e80aa5826594a32ca37c0ada346e5a6757d063802801ae89654841a649250b5ad681)
theorem p49_10 : PowerClaim 23 F R48 10 r49_10 := by
  exact mulStep 23 F r49_5 r49_5 r49_10 (encodedSized 32 3 60 0x22e661c13590987accab3a02b458ac3a5f058a40a29a59a628522634815598ea53ca31432a0) R48 7 5 5 10 (by decide) p49_5 p49_5 (by decide)
def r49_11 : Digits := (encodedSized 32 3 60 0x19a6951808540935182a3b4d37b5d1381d20894ca80d26840c11c65a9c034c0d14d10b432c9)
theorem p49_11 : PowerClaim 23 F R48 11 r49_11 := by
  exact mulStep 23 F r49_10 R48 r49_11 (encodedSized 32 3 60 0x1222b01e26051c9aa8ae2b8736d0277a08582528b49131ae2f1346a740720b96b5455513073) R48 7 10 1 11 (by decide) p49_10 u49 (by decide)
def r49_22 : Digits := (encodedSized 32 3 61 0x74c966919f2882406900794129284837b6330060b726c1b36c39a5c4654e63ba24795e78c555)
theorem p49_22 : PowerClaim 23 F R48 22 r49_22 := by
  exact mulStep 23 F r49_11 r49_11 r49_22 (encodedSized 32 3 58 0x124642492ccac69e960912258d756c055624a0205155d62f1094a7a60089934a8e09216b0) R48 7 11 11 22 (by decide) p49_11 p49_11 (by decide)
theorem p49_23 : PowerClaim 23 F R48 23 R49 := by
  exact mulStep 23 F r49_22 R48 R49 (encodedSized 32 3 60 0xab443541ad818c70c2aab3ac06d40ea4a83a49c181a2e79d4a281c4711f344901434a0320e3) R48 7 22 1 23 (by decide) p49_22 u49 (by decide)
theorem frob49 : FrobClaim 23 F 49 R49 :=
  powerStepAt 23 F R48 R49 48 49 (by decide) frob48 p49_23
def R50 : Digits := (encodedSized 32 3 61 0xd0ad021098c9848b028ec0bac82d5caa0d359060f8328d7b1ec2342b3490c91e6428d0b8b553)
theorem u50 : PowerClaim 23 F R49 1 R49 := powOneStep 23 _ _
def r50_2 : Digits := (encodedSized 32 3 61 0x114d8eda49c38b88a68d343c57042a6e514ef308115128b29d6f32645194aa352735058f49d71)
theorem p50_2 : PowerClaim 23 F R49 2 r50_2 := by
  exact mulStep 23 F R49 R49 r50_2 (encodedSized 32 3 60 0x33d7350894616a3028b449d41988eca8e74a8d8a95a0e819745b9675ccd00126724982451d3) R49 7 1 1 2 (by decide) u50 u50 (by decide)
def r50_4 : Digits := (encodedSized 32 3 61 0x12a3e4f548745acc24c2b03046e43c9352d5168a42714f5aa8ef4d522918e68b92b13926ab648)
theorem p50_4 : PowerClaim 23 F R49 4 r50_4 := by
  exact mulStep 23 F r50_2 r50_2 r50_4 (encodedSized 32 3 60 0x6c40c804e91380e3d23398a23b364c908ce5d67281e6591ad193a4233aa502a541c907a3689) R49 7 2 2 4 (by decide) p50_2 p50_2 (by decide)
def r50_5 : Digits := (encodedSized 32 3 61 0x55268368e088a65384cc130e29749d0248ed9cce609d81abc430c66611080395a702962628d2)
theorem p50_5 : PowerClaim 23 F R49 5 r50_5 := by
  exact mulStep 23 F r50_4 R49 r50_5 (encodedSized 32 3 60 0x730559586bad64d4424030093b14c5155d4586d264a32745e0621c2805a3459cb13e3298e86) R49 7 4 1 5 (by decide) p50_4 u50 (by decide)
def r50_10 : Digits := (encodedSized 32 3 61 0x136d8600544c30d03636a0a42d13b14899586191e54a1f3318b5a16b631c804b008309007b94e)
theorem p50_10 : PowerClaim 23 F R49 10 r50_10 := by
  exact mulStep 23 F r50_5 r50_5 r50_10 (encodedSized 32 3 60 0x118d0235164019061483399b0189aea80113d95173164310b62210724904ad1d0781555c4c6) R49 7 5 5 10 (by decide) p50_5 p50_5 (by decide)
def r50_11 : Digits := (encodedSized 32 3 61 0x15235065c9c56c2a385aa0920b283cc30d92871e6d84d499196aa52904d29040d0165583a384e)
theorem p50_11 : PowerClaim 23 F R49 11 r50_11 := by
  exact mulStep 23 F r50_10 R49 r50_11 (encodedSized 32 3 60 0x14a6e412cb68aa89b0a11b16f244c8a002c50a00404a08458e5cc06731056c44a32eb489873) R49 7 10 1 11 (by decide) p50_10 u50 (by decide)
def r50_22 : Digits := (encodedSized 32 3 61 0x10b1641586aca4a2e19a2b0a1128bcc264d12398960b1446a2495ce8ab0634205c43a4910be36)
theorem p50_22 : PowerClaim 23 F R49 22 r50_22 := by
  exact mulStep 23 F r50_11 r50_11 r50_22 (encodedSized 32 3 60 0x20e60a019433a8a312c75d2148107684183929f6321e54464572cf19d99291cc90c66625145) R49 7 11 11 22 (by decide) p50_11 p50_11 (by decide)
theorem p50_23 : PowerClaim 23 F R49 23 R50 := by
  exact mulStep 23 F r50_22 R49 R50 (encodedSized 32 3 60 0x798b2a31e78d5702188ba550a65a331d26828d239cd367ac94925531a2163240fb32ce75067) R49 7 22 1 23 (by decide) p50_22 u50 (by decide)
theorem frob50 : FrobClaim 23 F 50 R50 :=
  powerStepAt 23 F R49 R50 49 50 (by decide) frob49 p50_23
def R51 : Digits := (encodedSized 32 3 61 0xea9c544522a1b8f07902a6d4d10ca6d0997092dd39a44f72424641c6485943c147688aa330c1)
theorem u51 : PowerClaim 23 F R50 1 R50 := powOneStep 23 _ _
def r51_2 : Digits := (encodedSized 32 3 61 0x142810483c692458379e6e6c1c4a86c86a460224abb32b1aa8001b9c9521b61550c5aad68552a)
theorem p51_2 : PowerClaim 23 F R50 2 r51_2 := by
  exact mulStep 23 F R50 R50 r51_2 (encodedSized 32 3 60 0x44a258a987520922aa6fb00c7751d64da2d3a5a04382c848338246a238e0004240a00374db4) R50 7 1 1 2 (by decide) u51 u51 (by decide)
def r51_4 : Digits := (encodedSized 32 3 61 0x9a36af6b0694056400155644d274e82ab4a40aca115a2483a22a48414566333a4d5d28d70541)
theorem p51_4 : PowerClaim 23 F R50 4 r51_4 := by
  exact mulStep 23 F r51_2 r51_2 r51_4 (encodedSized 32 3 60 0x49ec74bc608ca6d0346b9b90359a4429a2a6b9edaa014235752c5b491d1552a8e8180e956c8) R50 7 2 2 4 (by decide) p51_2 p51_2 (by decide)
def r51_5 : Digits := (encodedSized 32 3 61 0x20d9531a10ab29e2aad54b286d41ca57d216559ae5587400070500108d15579282599e148d29)
theorem p51_5 : PowerClaim 23 F R50 5 r51_5 := by
  exact mulStep 23 F r51_4 R50 r51_5 (encodedSized 32 3 60 0x1388aa9502121c1355c2985088981575635302d10c8e8330e548da12b4201d94e7196c085b2) R50 7 4 1 5 (by decide) p51_4 u51 (by decide)
def r51_10 : Digits := (encodedSized 32 3 61 0x16ca2e780ce94a0430527002ca3d9b600d220c8462b24953c68a1acd9d1a74184b2126f396cb)
theorem p51_10 : PowerClaim 23 F R50 10 r51_10 := by
  exact mulStep 23 F r51_5 r51_5 r51_10 (encodedSized 32 3 60 0x2012d7d214540473ceb452820b0d4a4585158c414d273189f54bdcf49c044508e68a2a1096b) R50 7 5 5 10 (by decide) p51_5 p51_5 (by decide)
def r51_11 : Digits := (encodedSized 32 3 61 0x13b8b561964311ec906b16a80d305ac2b1685584d8a215154d451ab2709351d9a62a0a030a2b)
theorem p51_11 : PowerClaim 23 F R50 11 r51_11 := by
  exact mulStep 23 F r51_10 R50 r51_11 (encodedSized 32 3 60 0x6cc422268d1d6ca9cdc11144d6d64fa80c86318329d2a10d8e058d06184aa3848a00020d210) R50 7 10 1 11 (by decide) p51_10 u51 (by decide)
def r51_22 : Digits := (encodedSized 32 3 61 0x109ce38110328cae5208e98e924a1931b069b38ef9becb01c027345343d141acf2845267202a)
theorem p51_22 : PowerClaim 23 F R50 22 r51_22 := by
  exact mulStep 23 F r51_11 r51_11 r51_22 (encodedSized 32 3 60 0xb6ad33e10246564113352dd3716401baa278db105952b4e06b0dd69a6b4a5a47121a2734e2) R50 7 11 11 22 (by decide) p51_11 p51_11 (by decide)
theorem p51_23 : PowerClaim 23 F R50 23 R51 := by
  exact mulStep 23 F r51_22 R50 R51 (encodedSized 32 3 60 0x68473715950c8eb44ed292e400b0d20a933ac12c34172135161c935a28f6ac62618689395e9) R50 7 22 1 23 (by decide) p51_22 u51 (by decide)
theorem frob51 : FrobClaim 23 F 51 R51 :=
  powerStepAt 23 F R50 R51 50 51 (by decide) frob50 p51_23
def R52 : Digits := (encodedSized 32 3 61 0x120db14254f4ac072192b236c7a89919d1b6a38645c5a59c4a3405543cd656d021a36b461452)
theorem u52 : PowerClaim 23 F R51 1 R51 := powOneStep 23 _ _
def r52_2 : Digits := (encodedSized 32 3 61 0x10040b15ced61552c6c42c99e405b0ce1319284dd500aa7849528b451998152414c6a4eb65525)
theorem p52_2 : PowerClaim 23 F R51 2 r52_2 := by
  exact mulStep 23 F R51 R51 r52_2 (encodedSized 32 3 60 0x604a10d52180a0db3915532813856798a8c05988896b030880152816962b7a4569d4e86c502) R51 7 1 1 2 (by decide) u52 u52 (by decide)
def r52_4 : Digits := (encodedSized 32 3 61 0xd7ae073be8840e3651d56605327990e2010244685520d092296625a93808081916ab9d6ad2cd)
theorem p52_4 : PowerClaim 23 F R51 4 r52_4 := by
  exact mulStep 23 F r52_2 r52_2 r52_4 (encodedSized 32 3 60 0x1d246321f5a423638a8b515a9aaad25cd0c8111219ab2b3448b30a3a9ecc8824f73ce653251) R51 7 2 2 4 (by decide) p52_2 p52_2 (by decide)
def r52_5 : Digits := (encodedSized 32 3 61 0x123d9d45965499d64781e9aa1c8a940713ce8949d12b5c63304d88062035823857490eb398c6b)
theorem p52_5 : PowerClaim 23 F R51 5 r52_5 := by
  exact mulStep 23 F r52_4 R51 r52_5 (encodedSized 32 3 60 0xa88025c1c9ab0ac31515331e9825ab1a6154394c6a8c82988e549e21c64028d87691d561556) R51 7 4 1 5 (by decide) p52_4 u52 (by decide)
def r52_10 : Digits := (encodedSized 32 3 61 0x1039930939274da84649ec3d4cd5d9e81ac834199150ce47d1f51b1e98be4d49a156c0339aced)
theorem p52_10 : PowerClaim 23 F R51 10 r52_10 := by
  exact mulStep 23 F r52_5 r52_5 r52_10 (encodedSized 32 3 60 0x152ce6c8b65ba25111d2994024d2055adab2c8a6951f494e21401541250909a497566521daf) R51 7 5 5 10 (by decide) p52_5 p52_5 (by decide)
def r52_11 : Digits := (encodedSized 32 3 61 0x154aa708b1b2282949b110a156931696b2595b14f2a8a8b19c2d394c245a2c9b9c9791ef98180)
theorem p52_11 : PowerClaim 23 F R51 11 r52_11 := by
  exact mulStep 23 F r52_10 R51 r52_11 (encodedSized 32 3 60 0x88c151ce4c9020e610c30088f1108a616cb18a2f0a4e40a1ea18cae605696bab0a32d2aa205) R51 7 10 1 11 (by decide) p52_10 u52 (by decide)
def r52_22 : Digits := (encodedSized 32 3 61 0x72cc95a126e7b0cc55ad3485a775468a59258b99288da8932459183243de2620ac502670a675)
theorem p52_22 : PowerClaim 23 F R51 22 r52_22 := by
  exact mulStep 23 F r52_11 r52_11 r52_22 (encodedSized 32 3 60 0x2182d93cd3a25496aa60344887b0ea39153a86a099dae389d2ad0d32328c5d0ed154f46a6d6) R51 7 11 11 22 (by decide) p52_11 p52_11 (by decide)
theorem p52_23 : PowerClaim 23 F R51 23 R52 := by
  exact mulStep 23 F r52_22 R51 R52 (encodedSized 32 3 60 0x3128ca10ac0aab53aea3382aa859558c9f3125340be2f2a5cb658cbabd3655547349f6b12ca) R51 7 22 1 23 (by decide) p52_22 u52 (by decide)
theorem frob52 : FrobClaim 23 F 52 R52 :=
  powerStepAt 23 F R51 R52 51 52 (by decide) frob51 p52_23
def R53 : Digits := (encodedSized 32 3 61 0x163b5b2b49a79b0e4aa53583d2204880232d61c68154c898ae0f158606884a9d06b9516e8808c)
theorem u53 : PowerClaim 23 F R52 1 R52 := powOneStep 23 _ _
def r53_2 : Digits := (encodedSized 32 3 61 0xa14eb271a00a352d18910544d11592610a6730cb31ca448bd71605e41943692de22367129812)
theorem p53_2 : PowerClaim 23 F R52 2 r53_2 := by
  exact mulStep 23 F R52 R52 r53_2 (encodedSized 32 3 60 0x9e4340c48ab1875b5502cdb149465a25c09c8e13917460191a4903046013a2b521c732c848) R52 7 1 1 2 (by decide) u53 u53 (by decide)
def r53_4 : Digits := (encodedSized 32 3 61 0x16b12a5180d0289ab080d42254c03c2058c0db36475b26c4b24c6910cb1a234024a116005d8e9)
theorem p53_4 : PowerClaim 23 F R52 4 r53_4 := by
  exact mulStep 23 F r53_2 r53_2 r53_4 (encodedSized 32 3 60 0x4250019a808c43644e6a7d5b02580f9c9c61800564686a25a8016d07c02e9380c404330040f) R52 7 2 2 4 (by decide) p53_2 p53_2 (by decide)
def r53_5 : Digits := (encodedSized 32 3 61 0x17ba09a28cf2046d849e041a83aaa0f8aad10a2cf621ed88cebaad8f489f1a3a919ccc7aa62b)
theorem p53_5 : PowerClaim 23 F R52 5 r53_5 := by
  exact mulStep 23 F r53_4 R52 r53_5 (encodedSized 32 3 60 0xb4eafadad09d10f99c348dac8320aa649629be072c6d29a1c58a472a118d44d8d80e2d6d185) R52 7 4 1 5 (by decide) p53_4 u53 (by decide)
def r53_10 : Digits := (encodedSized 32 3 61 0x5a8c769a46cb462a4584f31d0671ecea1528148ed3cd673a50200434344c2029ec544478b424)
theorem p53_10 : PowerClaim 23 F R52 10 r53_10 := by
  exact mulStep 23 F r53_5 r53_5 r53_10 (encodedSized 32 3 60 0x9a893b996289c78c26d7223000cc878cc2a9c068ac75b44d0681cba9256719f64d628b0556) R52 7 5 5 10 (by decide) p53_5 p53_5 (by decide)
def r53_11 : Digits := (encodedSized 32 3 61 0xe90e2e80066306a8246134b9f490cee8a1a1305d06d568324ee79123282627884eb4163aae33)
theorem p53_11 : PowerClaim 23 F R52 11 r53_11 := by
  exact mulStep 23 F r53_10 R52 r53_11 (encodedSized 32 3 60 0x2b58c0324e921406094398d65109d13cdd252c159bad01b4e604134b02c4a1664834e585ac8) R52 7 10 1 11 (by decide) p53_10 u53 (by decide)
def r53_22 : Digits := (encodedSized 32 3 61 0x4a0c0363def0c86861825130467ba0e2496681c6a106d5816765cecf4c96a7b9ae335c02184b)
theorem p53_22 : PowerClaim 23 F R52 22 r53_22 := by
  exact mulStep 23 F r53_11 r53_11 r53_22 (encodedSized 32 3 60 0x626ad1b8eb2a52262275ac0d3824730bed14a4d30c2a96b94a585d510d4154e2d080d3239c9) R52 7 11 11 22 (by decide) p53_11 p53_11 (by decide)
theorem p53_23 : PowerClaim 23 F R52 23 R53 := by
  exact mulStep 23 F r53_22 R52 R53 (encodedSized 32 3 60 0x224ce290ca2adf645668518a2399e272c3298e86602af3d968244b52a9d68d4630151624a96) R52 7 22 1 23 (by decide) p53_22 u53 (by decide)
theorem frob53 : FrobClaim 23 F 53 R53 :=
  powerStepAt 23 F R52 R53 52 53 (by decide) frob52 p53_23
def R54 : Digits := (encodedSized 32 3 61 0xf140d6785ab98de692e76926702a915510738000e3acef0acb2618c23ce26642cd9d8c5292b4)
theorem u54 : PowerClaim 23 F R53 1 R53 := powOneStep 23 _ _
def r54_2 : Digits := (encodedSized 32 3 61 0xa730a4ab029038b24d0314c5204d270a0910059c8700f3ab4891d8c61b4d46d96b9c92c25912)
theorem p54_2 : PowerClaim 23 F R53 2 r54_2 := by
  exact mulStep 23 F R53 R53 r54_2 (encodedSized 32 3 60 0xa2548bd6a928017c5f02348d08d80b0e1494c026d0ad1a0a071e10a058c590c182ce79ba66) R53 7 1 1 2 (by decide) u54 u54 (by decide)
def r54_4 : Digits := (encodedSized 32 3 61 0x705434abe50a41e5182807c57658c711148909947ad204b2eb43ca4009106601ee9156bad627)
theorem p54_4 : PowerClaim 23 F R53 4 r54_4 := by
  exact mulStep 23 F r54_2 r54_2 r54_4 (encodedSized 32 3 60 0x44c949c82e78dec318464c6124c0f0216543c94f622848242870c88140d0aa4e1282cc7a40e) R53 7 2 2 4 (by decide) p54_2 p54_2 (by decide)
def r54_5 : Digits := (encodedSized 32 3 61 0xe3b16208526094867d20f606706292c218ee5da43315a57b01474e2f7a20b8b204788105024f)
theorem p54_5 : PowerClaim 23 F R53 5 r54_5 := by
  exact mulStep 23 F r54_4 R53 r54_5 (encodedSized 32 3 60 0x82a033b1b501107a39a3289431294e9cd6fad6411a548129098c1ac186b190cce1c5e3a4100) R53 7 4 1 5 (by decide) p54_4 u54 (by decide)
def r54_10 : Digits := (encodedSized 32 3 61 0xf5058838e2f1cde2238505200e1228f011a1aa46d6528c24e0661829604ce915c96cd672d2a7)
theorem p54_10 : PowerClaim 23 F R53 10 r54_10 := by
  exact mulStep 23 F r54_5 r54_5 r54_10 (encodedSized 32 3 60 0x600e75a556ab0016344740e914da5544a4000d6a005ea69ccd45264351a70096348c202c6c6) R53 7 5 5 10 (by decide) p54_5 p54_5 (by decide)
def r54_11 : Digits := (encodedSized 32 3 61 0x8394622927404596b12233d44475ab4512405228eaac6b7aa0d28194725ea486d5090a81bd62)
theorem p54_11 : PowerClaim 23 F R53 11 r54_11 := by
  exact mulStep 23 F r54_10 R53 r54_11 (encodedSized 32 3 60 0x44a23a391343e16005ad5adaa9cc06198674bdd06948d1b9f0180731098624c106c0f3aa945) R53 7 10 1 11 (by decide) p54_10 u54 (by decide)
def r54_22 : Digits := (encodedSized 32 3 61 0x9a22040bd5245155906758be2c685627bc8ca0c462d4ac99410b1d8f54ca8935af82e2d0a04c)
theorem p54_22 : PowerClaim 23 F R53 22 r54_22 := by
  exact mulStep 23 F r54_11 r54_11 r54_22 (encodedSized 32 3 60 0x90a894ba831d64425a512d5408594305a30230a2ab23003d4f029ea5510d2164623dc8442a4) R53 7 11 11 22 (by decide) p54_11 p54_11 (by decide)
theorem p54_23 : PowerClaim 23 F R53 23 R54 := by
  exact mulStep 23 F r54_22 R53 R54 (encodedSized 32 3 60 0x7192204623ab2a743ce912a493888a71091550091362970c20109f4a99f4a1589b19a799847) R53 7 22 1 23 (by decide) p54_22 u54 (by decide)
theorem frob54 : FrobClaim 23 F 54 R54 :=
  powerStepAt 23 F R53 R54 53 54 (by decide) frob53 p54_23
def R55 : Digits := (encodedSized 32 3 61 0xb239b5448a87c6725894c591448596711ca38b627a2a960c268ac2b314e85a844380ea38d402)
theorem u55 : PowerClaim 23 F R54 1 R54 := powOneStep 23 _ _
def r55_2 : Digits := (encodedSized 32 3 61 0x6aa4058b4037bd2d33562748e4824a8181f18c8478c533b19c0a1df19a2274102e388606a50d)
theorem p55_2 : PowerClaim 23 F R54 2 r55_2 := by
  exact mulStep 23 F R54 R54 r55_2 (encodedSized 32 3 60 0x94da910dd2728433286a6b15502c16990ed21563381f0451d2388ce311c3816c841540a4662) R54 7 1 1 2 (by decide) u55 u55 (by decide)
def r55_4 : Digits := (encodedSized 32 3 61 0xa9a5c30cdcb92aaf5192a91d8f31a356441543ce639a087aa6962a4131caf9d6a789a31388ec)
theorem p55_4 : PowerClaim 23 F R54 4 r55_4 := by
  exact mulStep 23 F r55_2 r55_2 r55_4 (encodedSized 32 3 60 0x6a484452c729cc41a80d2012d9c4b52ce4010e075bc861ada720433956818c9af838f51d822) R54 7 2 2 4 (by decide) p55_2 p55_2 (by decide)
def r55_5 : Digits := (encodedSized 32 3 61 0xa480ec31048892c56bc492d9443a5e4555f15bec55a0e38ad29000c32bc0214a3258e4ab242e)
theorem p55_5 : PowerClaim 23 F R54 5 r55_5 := by
  exact mulStep 23 F r55_4 R54 r55_5 (encodedSized 32 3 60 0x644ed9d0eb6bdaaaa0c219aa58ad440481192ed04a27550e44550346892c44cc0a802733aa2) R54 7 4 1 5 (by decide) p55_4 u55 (by decide)
def r55_10 : Digits := (encodedSized 32 3 61 0x10394d3821910a548809a4822701ade77cd89000883494b391c15bd52298550d523819b359e27)
theorem p55_10 : PowerClaim 23 F R54 10 r55_10 := by
  exact mulStep 23 F r55_5 r55_5 r55_10 (encodedSized 32 3 60 0x42c41a14126be27946aa6a5cd08dc2615969b843610b3252616c043aca04839ac1b8d284689) R54 7 5 5 10 (by decide) p55_5 p55_5 (by decide)
def r55_11 : Digits := (encodedSized 32 3 61 0x11398f53a087704644a8d2082c3a30d0020e12ae12048e9446913368d4012983590741ae9d402)
theorem p55_11 : PowerClaim 23 F R54 11 r55_11 := by
  exact mulStep 23 F r55_10 R54 r55_11 (encodedSized 32 3 60 0x5324aabc234916c409b163403325f683a64a30ad00803735e959a078b86ca3264728a318ea0) R54 7 10 1 11 (by decide) p55_10 u55 (by decide)
def r55_22 : Digits := (encodedSized 32 3 61 0x32b66d28908835b489a734014d55413949274ac2bb54e48a2a6a9a0931cf6b0d153583699e80)
theorem p55_22 : PowerClaim 23 F R54 22 r55_22 := by
  exact mulStep 23 F r55_11 r55_11 r55_22 (encodedSized 32 3 60 0x6caa48d5702bc33a21b36848d126a01ade87ac0a489278d9adb29ce3c2293140902c0d3d195) R54 7 11 11 22 (by decide) p55_11 p55_11 (by decide)
theorem p55_23 : PowerClaim 23 F R54 23 R55 := by
  exact mulStep 23 F r55_22 R54 R55 (encodedSized 32 3 60 0xb34e884975b18a88ae2db14701bc2999cf1ac4a0946a1718b46ba478d2339be0b40d8f144c1) R54 7 22 1 23 (by decide) p55_22 u55 (by decide)
theorem frob55 : FrobClaim 23 F 55 R55 :=
  powerStepAt 23 F R54 R55 54 55 (by decide) frob54 p55_23
def R56 : Digits := (encodedSized 32 3 61 0x1404aa6629313304b6018c2ae53b31095c5e26c58a230e0b540e33dce28de478e467124c11288)
theorem u56 : PowerClaim 23 F R55 1 R55 := powOneStep 23 _ _
def r56_2 : Digits := (encodedSized 32 3 61 0x80a143719101c06514e368d8555d9a29884b6004649de2556af79061408b4a1814056957d840)
theorem p56_2 : PowerClaim 23 F R55 2 r56_2 := by
  exact mulStep 23 F R55 R55 r56_2 (encodedSized 32 3 60 0x334efa1420809ad738824166d1941243ac3098b181deca28c94d6cc7a011b4566ac1e128875) R55 7 1 1 2 (by decide) u56 u56 (by decide)
def r56_4 : Digits := (encodedSized 32 3 61 0x7a41e42ad058c04c7551683626829417a1ce09484430a69da8b9b469a12c934405248d26b4f6)
theorem p56_4 : PowerClaim 23 F R55 4 r56_4 := by
  exact mulStep 23 F r56_2 r56_2 r56_4 (encodedSized 32 3 60 0x954252c156511d242db43268575448a5042432318b4369a9ce4c2560c46fb4e5171e557d48b) R55 7 2 2 4 (by decide) p56_2 p56_2 (by decide)
def r56_5 : Digits := (encodedSized 32 3 61 0x7acd31aca4a6c4f2ad5c0015735c4c1988cc7caab4d8b160c533310c119358b44c3a2718b841)
theorem p56_5 : PowerClaim 23 F R55 5 r56_5 := by
  exact mulStep 23 F r56_4 R55 r56_5 (encodedSized 32 3 60 0x42800a4eac215b261935091d6200b17a4d6299b2919134aa12996c31502e91201ab64e6208d) R55 7 4 1 5 (by decide) p56_4 u56 (by decide)
def r56_10 : Digits := (encodedSized 32 3 61 0x100913191a0a4b44211cf55a9e31d1ee1cd169206142d35a4d8d4d08555a810d072aa50474515)
theorem p56_10 : PowerClaim 23 F R55 10 r56_10 := by
  exact mulStep 23 F r56_5 r56_5 r56_10 (encodedSized 32 3 60 0x1bd63084d4b190d9c56e9d54b59c0b20cb1104204bcc053c812184269c934b5ae780c14c1ea) R55 7 5 5 10 (by decide) p56_5 p56_5 (by decide)
def r56_11 : Digits := (encodedSized 32 3 61 0x157c96b5928d93a74351f0932c489e8b2d040241950200068c849ba2d599efac12b8283623103)
theorem p56_11 : PowerClaim 23 F R55 11 r56_11 := by
  exact mulStep 23 F r56_10 R55 r56_11 (encodedSized 32 3 60 0x7b8900a0cf92d657b40d302741b6cb01ce724e22b24434a02679a88115a863642209521b08f) R55 7 10 1 11 (by decide) p56_10 u56 (by decide)
def r56_22 : Digits := (encodedSized 32 3 61 0xe34cf69bdefa466332a900500d93e2f33cee9b892118036ac64230ea816438cc22ab12a52652)
theorem p56_22 : PowerClaim 23 F R55 22 r56_22 := by
  exact mulStep 23 F r56_11 r56_11 r56_22 (encodedSized 32 3 60 0x216cd93889ab4ce2064620d2058116398c15bd2109dcf2466a824b471aa294140801b0935f0) R55 7 11 11 22 (by decide) p56_11 p56_11 (by decide)
theorem p56_23 : PowerClaim 23 F R55 23 R56 := by
  exact mulStep 23 F r56_22 R55 R56 (encodedSized 32 3 60 0x83863718468c10f8c1638a2b35aea4a9056b212db32419cde26c5367d00f556c2a346d010c9) R55 7 22 1 23 (by decide) p56_22 u56 (by decide)
theorem frob56 : FrobClaim 23 F 56 R56 :=
  powerStepAt 23 F R55 R56 55 56 (by decide) frob55 p56_23
def R57 : Digits := (encodedSized 32 3 61 0x1023860531b2755a984a019205610aaf2352d8a06cb3e962800b83e8011e509b24539820381e5)
theorem u57 : PowerClaim 23 F R56 1 R56 := powOneStep 23 _ _
def r57_2 : Digits := (encodedSized 32 3 60 0xab121740d49cd51805cdb18b3334d4222418a12f3ca246be367a8433b52b836a68b6d4030a8)
theorem p57_2 : PowerClaim 23 F R56 2 r57_2 := by
  exact mulStep 23 F R56 R56 r57_2 (encodedSized 32 3 60 0x4ba954c1874288c4488cb11f40042551e5344424721eb54946a9e2722a84010e1610ea29692) R56 7 1 1 2 (by decide) u57 u57 (by decide)
def r57_4 : Digits := (encodedSized 32 3 61 0xb92a15459709580323aa598c896a829129076b0cf74a5252e0a834908b9932129238c548b4f1)
theorem p57_4 : PowerClaim 23 F R56 4 r57_4 := by
  exact mulStep 23 F r57_2 r57_2 r57_4 (encodedSized 32 3 58 0x915988f941884c1e6309b2035cc519740c9f0130034804e14c8f456d32008a19a718b14b) R56 7 2 2 4 (by decide) p57_2 p57_2 (by decide)
def r57_5 : Digits := (encodedSized 32 3 61 0x6529a5534621b9a2a20021997023c6b30de51d920ac0c201e15696c81b596a05675a0650a1ed)
theorem p57_5 : PowerClaim 23 F R56 5 r57_5 := by
  exact mulStep 23 F r57_4 R56 r57_5 (encodedSized 32 3 60 0x68aa3125e653116719e33d8ec5282f7252e6502db05096899559ca01d616ab1f013d4000d33) R56 7 4 1 5 (by decide) p57_4 u57 (by decide)
def r57_10 : Digits := (encodedSized 32 3 61 0xd4b6455d97219a41540202444e355b48c4e5ac46168da63885470a15596545480b48885a1867)
theorem p57_10 : PowerClaim 23 F R56 10 r57_10 := by
  exact mulStep 23 F r57_5 r57_5 r57_10 (encodedSized 32 3 60 0x6bdcd455723112a841949ce72b4c72aa0482cd414d86041460259eb6cc71a4e55709a3601cb) R56 7 5 5 10 (by decide) p57_5 p57_5 (by decide)
def r57_11 : Digits := (encodedSized 32 3 61 0xa1c0a2088a348505b14b3246b14998f450a632e4b01e0da8a881890c209c4b3cb0511a6204d4)
theorem p57_11 : PowerClaim 23 F R56 11 r57_11 := by
  exact mulStep 23 F r57_10 R56 r57_11 (encodedSized 32 3 60 0x3b28138dae1912a011e1946911bed450ca16a66769d877b88b6057238e6a45907209c871d05) R56 7 10 1 11 (by decide) p57_10 u57 (by decide)
def r57_22 : Digits := (encodedSized 32 3 61 0x6b1c347cce5012c120c6a0305208573804b6111246b6623c1d22c58e52d679b96d00e40356a7)
theorem p57_22 : PowerClaim 23 F R56 22 r57_22 := by
  exact mulStep 23 F r57_11 r57_11 r57_22 (encodedSized 32 3 60 0x41853292a3521c97b1ee68ecd3050f4c9654266274a31b215492073182915ba0b0984a79e56) R56 7 11 11 22 (by decide) p57_11 p57_11 (by decide)
theorem p57_23 : PowerClaim 23 F R56 23 R57 := by
  exact mulStep 23 F r57_22 R56 R57 (encodedSized 32 3 60 0x2d59538ec39c92f0c52a4b670839c00c80a24a8883466ab075944f52a1e36becc62d7144e29) R56 7 22 1 23 (by decide) p57_22 u57 (by decide)
theorem frob57 : FrobClaim 23 F 57 R57 :=
  powerStepAt 23 F R56 R57 56 57 (by decide) frob56 p57_23
def R58 : Digits := (encodedSized 32 3 61 0xa48c67b1512142c0ac81281911112aa9a8c04a2ad12805845eb7b904a520a492435d2525b587)
theorem u58 : PowerClaim 23 F R57 1 R57 := powOneStep 23 _ _
def r58_2 : Digits := (encodedSized 32 3 61 0x4a9c2aa48ef518336180702ab14d00451d60a28685c66a4bc5068c41b54e2108e5ad2968d10d)
theorem p58_2 : PowerClaim 23 F R57 2 r58_2 := by
  exact mulStep 23 F R57 R57 r58_2 (encodedSized 32 3 60 0x1a8704d1c26a9755540d716cb1b160ad00c35643aa42f038836ad4142212406d4b45226b491) R57 7 1 1 2 (by decide) u58 u58 (by decide)
def r58_4 : Digits := (encodedSized 32 3 61 0xa592b1820e65b53110948b0a8b58cccb3264616366aaac80d048b6120b5ec482166cec2b5530)
theorem p58_4 : PowerClaim 23 F R57 4 r58_4 := by
  exact mulStep 23 F r58_2 r58_2 r58_4 (encodedSized 32 3 60 0x838425828d9388e611058d64792cd188e8f5d0601ced182a8f6552a0d0365544338d0320c04) R57 7 2 2 4 (by decide) p58_2 p58_2 (by decide)
def r58_5 : Digits := (encodedSized 32 3 61 0xd68600aa8c2a353070c4c2d84544d732440223075742412a1444c8d0aaea3ab90f4cc4e7450c)
theorem p58_5 : PowerClaim 23 F R57 5 r58_5 := by
  exact mulStep 23 F r58_4 R57 r58_5 (encodedSized 32 3 60 0xb28ad8d02641eca099085b69038908a3184238ce11d309d8cf9b693ac4647500e6096991ecc) R57 7 4 1 5 (by decide) p58_4 u58 (by decide)
def r58_10 : Digits := (encodedSized 32 3 61 0x46252591149639e170cf33caaf21d8b8182481867a4130424633ba060d441a48c86066071860)
theorem p58_10 : PowerClaim 23 F R57 10 r58_10 := by
  exact mulStep 23 F r58_5 r58_5 r58_10 (encodedSized 32 3 60 0x4209028e224d4461a56cb1290500e64c0898d5c702a8a456afa16533a806a28850c440b4194) R57 7 5 5 10 (by decide) p58_5 p58_5 (by decide)
def r58_11 : Digits := (encodedSized 32 3 61 0x35c604729c42d4cd5b94674520114427a412039555198f690ad04ce57520400a10ab194180f2)
theorem p58_11 : PowerClaim 23 F R57 11 r58_11 := by
  exact mulStep 23 F r58_10 R57 r58_11 (encodedSized 32 3 60 0x91a8a51dad250c163c568c491ab29108e2c48501934d3654849ba00926aa925845284d02549) R57 7 10 1 11 (by decide) p58_10 u58 (by decide)
def r58_22 : Digits := (encodedSized 32 3 61 0x12410eb14e76508477300a41d924a4033506573dad181e863cd349a346bcef9c0cc22de643485)
theorem p58_22 : PowerClaim 23 F R57 22 r58_22 := by
  exact mulStep 23 F r58_11 r58_11 r58_22 (encodedSized 32 3 60 0x4ad35a3c10b4a820384b03050434a33915418d8258db008ad299c0d03a85025629d0e56802d) R57 7 11 11 22 (by decide) p58_11 p58_11 (by decide)
theorem p58_23 : PowerClaim 23 F R57 23 R58 := by
  exact mulStep 23 F r58_22 R57 R58 (encodedSized 32 3 60 0x61190001aa314e74880da526753431505ee126d4aa0ec931a878a352a2ac898333c2b67b04e) R57 7 22 1 23 (by decide) p58_22 u58 (by decide)
theorem frob58 : FrobClaim 23 F 58 R58 :=
  powerStepAt 23 F R57 R58 57 58 (by decide) frob57 p58_23
def R59 : Digits := (encodedSized 32 3 61 0x12659c02a927b30732cccba2deaa108f55572199d258e0b9c8cd9228cac068a5a6c39a64b04ea)
theorem u59 : PowerClaim 23 F R58 1 R58 := powOneStep 23 _ _
def r59_2 : Digits := (encodedSized 32 3 61 0xe692cfac0221418b096b31250c280cd4a06594db0a46c28a064908655226a60df295256b1e61)
theorem p59_2 : PowerClaim 23 F R58 2 r59_2 := by
  exact mulStep 23 F R58 R58 r59_2 (encodedSized 32 3 60 0x42e07451cc088c760c96595f23d22f03c33252afada566ae36acd211bc765353665868584f6) R58 7 1 1 2 (by decide) u59 u59 (by decide)
def r59_4 : Digits := (encodedSized 32 3 61 0xf2a08d0387314500990c338acfa29f2628a54c12d4c469aac88a44948027029da3aba4c246c9)
theorem p59_4 : PowerClaim 23 F R58 4 r59_4 := by
  exact mulStep 23 F r59_2 r59_2 r59_4 (encodedSized 32 3 60 0x61d6fa1c483917228e0501d8f6ae338a5e018c44231f08a1e474687414b6321e05898d63964) R58 7 2 2 4 (by decide) p59_2 p59_2 (by decide)
def r59_5 : Digits := (encodedSized 32 3 61 0x1602152990758bac05c2a51318070c564393670a2e745a71d6094a544408cc5024f7328a342d0)
theorem p59_5 : PowerClaim 23 F R58 5 r59_5 := by
  exact mulStep 23 F r59_4 R58 r59_5 (encodedSized 32 3 60 0x6314c7aa46a8cac10dd0184c4702238b433532d0ad1eb622810c8c5115c06866454dcd034eb) R58 7 4 1 5 (by decide) p59_4 u59 (by decide)
def r59_10 : Digits := (encodedSized 32 3 61 0xe3380b5096d88da200d046c2855251098e912380644d069c62b804ab1346249dc879852a14b5)
theorem p59_10 : PowerClaim 23 F R58 10 r59_10 := by
  exact mulStep 23 F r59_5 r59_5 r59_10 (encodedSized 32 3 60 0xd9685350f5d96e2886a1298a290cf92d8c25a3450c22481b370e4969e4658a8d7a940782a9) R58 7 5 5 10 (by decide) p59_5 p59_5 (by decide)
def r59_11 : Digits := (encodedSized 32 3 61 0x129c5eb135f541666281b679e6ab221412002298698546b4d414b29e15281580534308c188a74)
theorem p59_11 : PowerClaim 23 F R58 11 r59_11 := by
  exact mulStep 23 F r59_10 R58 r59_11 (encodedSized 32 3 60 0x10185aa4877b6d211ac61b54b43d2772db4380e81c24740ceb1d14e3990c8c8904c529a1d51) R58 7 10 1 11 (by decide) p59_10 u59 (by decide)
def r59_22 : Digits := (encodedSized 32 3 61 0x137091661aad604917c62371145794f2726b65bc4812461230e092d0c5804773d145208449604)
theorem p59_22 : PowerClaim 23 F R58 22 r59_22 := by
  exact mulStep 23 F r59_11 r59_11 r59_22 (encodedSized 32 3 60 0x13ea643eb33d8b05b068a8c82a1d707384c3da8a12cac134eb7ac5002435212d62b24b60549) R58 7 11 11 22 (by decide) p59_11 p59_11 (by decide)
theorem p59_23 : PowerClaim 23 F R58 23 R59 := by
  exact mulStep 23 F r59_22 R58 R59 (encodedSized 32 3 60 0x31916435f26bcc574628028d444c754d9a9781100d9235be946596238e31a4643911e5129ae) R58 7 22 1 23 (by decide) p59_22 u59 (by decide)
theorem frob59 : FrobClaim 23 F 59 R59 :=
  powerStepAt 23 F R58 R59 58 59 (by decide) frob58 p59_23
def R60 : Digits := (encodedSized 32 3 61 0xc4c15158c0173423ab28d20805021b160ac0b584c3ca4438004a942733cc65c8306c9b284646)
theorem u60 : PowerClaim 23 F R59 1 R59 := powOneStep 23 _ _
def r60_2 : Digits := (encodedSized 32 3 61 0x160be4b654ad488a68aa2629dd494c0b411b2685337c4460116c6c8ae208a00c2140597664d21)
theorem p60_2 : PowerClaim 23 F R59 2 r60_2 := by
  exact mulStep 23 F R59 R59 r60_2 (encodedSized 32 3 60 0x140c82c6d63ceaa2a17324ce54da8b8b29334c2eaace9b413392c49315e35558850caf420e8) R59 7 1 1 2 (by decide) u60 u60 (by decide)
def r60_4 : Digits := (encodedSized 32 3 61 0x11aa5a25c50d43cd6148d255653080d290dc71d1c0720f05b10c9acc53a293b3ec0841eb5d820)
theorem p60_4 : PowerClaim 23 F R59 4 r60_4 := by
  exact mulStep 23 F r60_2 r60_2 r60_4 (encodedSized 32 3 60 0xd004850558adaa82247848864b12520d6d658e8508cb7981343a3321c2b124d22ba9588deb) R59 7 2 2 4 (by decide) p60_2 p60_2 (by decide)
def r60_5 : Digits := (encodedSized 32 3 61 0x11b34a57dacca256f52a888926b23a4e72205149046810a7084268985abde8accd000c6ba4905)
theorem p60_5 : PowerClaim 23 F R59 5 r60_5 := by
  exact mulStep 23 F r60_4 R59 r60_5 (encodedSized 32 3 60 0x380950d5aa0028332a4273cb6839d1389b53c901931c343a717988e5bd1560400421551bd0e) R59 7 4 1 5 (by decide) p60_4 u60 (by decide)
def r60_10 : Digits := (encodedSized 32 3 61 0x10b02a2722a3422744d074b0d2a84e0a58ec762ce0328820b10648914a2409800ac72ccd25155)
theorem p60_10 : PowerClaim 23 F R59 10 r60_10 := by
  exact mulStep 23 F r60_5 r60_5 r60_10 (encodedSized 32 3 60 0x6d8140c9938cd0f3303492cebb1ad62a1f28d6736cc22025d2900c3b24a359d4c3286658db5) R59 7 5 5 10 (by decide) p60_5 p60_5 (by decide)
def r60_11 : Digits := (encodedSized 32 3 61 0x654025a858394c5601c9049ce034eb07290d09624a91f09d4414b8472b4658ac007d16f9988f)
theorem p60_11 : PowerClaim 23 F R59 11 r60_11 := by
  exact mulStep 23 F r60_10 R59 r60_11 (encodedSized 32 3 60 0x604f6219243d284122715b52d7d99360a02236961d0ca3ac519bcd5720f6a05e8718f2b3ec6) R59 7 10 1 11 (by decide) p60_10 u60 (by decide)
def r60_22 : Digits := (encodedSized 32 3 61 0x65561672e5232c0a604b1aa4914ae71735e5489887152b29dd64046c60d5219a66a1db560410)
theorem p60_22 : PowerClaim 23 F R59 22 r60_22 := by
  exact mulStep 23 F r60_11 r60_11 r60_22 (encodedSized 32 3 60 0x6be2934980130d2051955b1f09a0f174823339662c9f3828045061118d036d2a2181ef0b956) R59 7 11 11 22 (by decide) p60_11 p60_11 (by decide)
theorem p60_23 : PowerClaim 23 F R59 23 R60 := by
  exact mulStep 23 F r60_22 R59 R60 (encodedSized 32 3 60 0x818ab21d026b9a4a296931626a85c233c522c16c21064830d44a6ca151a473c2f02a0ea98ef) R59 7 22 1 23 (by decide) p60_22 u60 (by decide)
theorem frob60 : FrobClaim 23 F 60 R60 :=
  powerStepAt 23 F R59 R60 59 60 (by decide) frob59 p60_23
def R61 : Digits := (Digits.leaf [0, 1])
theorem u61 : PowerClaim 23 F R60 1 R60 := powOneStep 23 _ _
def r61_2 : Digits := (encodedSized 32 3 61 0xf8a80753202839ad74a418a2a3a080e39d54a96c480e2b8102352db5315b40b591598718c9e6)
theorem p61_2 : PowerClaim 23 F R60 2 r61_2 := by
  exact mulStep 23 F R60 R60 r61_2 (encodedSized 32 3 60 0x30e8a1292d3b92e8198a6a8721a8b59194e58ce1149e8044b5194348306758e05ab26d2d248) R60 7 1 1 2 (by decide) u61 u61 (by decide)
def r61_4 : Digits := (encodedSized 32 3 61 0xa1817058da47488a50e293d6b19b2920068638993815cc39c91b50e8b4d9370e8869d8720c25)
theorem p61_4 : PowerClaim 23 F R60 4 r61_4 := by
  exact mulStep 23 F r61_2 r61_2 r61_4 (encodedSized 32 3 60 0x925a66a1b1439f1b4825229c16a59182c330c26e2006d210d542e56285c7a910c52c6574e53) R60 7 2 2 4 (by decide) p61_2 p61_2 (by decide)
def r61_5 : Digits := (encodedSized 32 3 61 0x9082c711200ad4ee3adcbaade7a9c6dac4535a9a35ca2e2a60819913b54514952b3010f73183)
theorem p61_5 : PowerClaim 23 F R60 5 r61_5 := by
  exact mulStep 23 F r61_4 R60 r61_5 (encodedSized 32 3 60 0x2998d1300b12e88809d5525f4b390a61573a41880189244052720ce64a62a412a280d0228d5) R60 7 4 1 5 (by decide) p61_4 u61 (by decide)
def r61_10 : Digits := (encodedSized 32 3 61 0x532dd69204b4242362aa68344618a816b602344c3b0caf31273700ea2d555728a0a562da9055)
theorem p61_10 : PowerClaim 23 F R60 10 r61_10 := by
  exact mulStep 23 F r61_5 r61_5 r61_10 (encodedSized 32 3 60 0x6190d3911699581115052586e2012e1926305110b0474a888783cc624e488d8ae3a8aa6aca6) R60 7 5 5 10 (by decide) p61_5 p61_5 (by decide)
def r61_11 : Digits := (encodedSized 32 3 61 0x7740804ae2a3862fb2465542c878a2269827345b51be92392cf2200b3d1d5808201a6b4a8233)
theorem p61_11 : PowerClaim 23 F R60 11 r61_11 := by
  exact mulStep 23 F r61_10 R60 r61_11 (encodedSized 32 3 60 0x72ea1134e4595cc1882e8c085aa4f4ad8ef088b65c2568d60b1a934315490a86a8cab6008a4) R60 7 10 1 11 (by decide) p61_10 u61 (by decide)
def r61_22 : Digits := (encodedSized 32 3 61 0x10954ef7d9878a15464c10702a55a0c72d4005464214669040440a1f59b9ec942cf2d568234d0)
theorem p61_22 : PowerClaim 23 F R60 22 r61_22 := by
  exact mulStep 23 F r61_11 r61_11 r61_22 (encodedSized 32 3 60 0x1a4c791c30944ef3586244cf0024553d6133b64f182753cdb2712279a453018e10cea335440) R60 7 11 11 22 (by decide) p61_11 p61_11 (by decide)
theorem p61_23 : PowerClaim 23 F R60 23 R61 := by
  exact mulStep 23 F r61_22 R60 R61 (encodedSized 32 3 60 0x41e80a1047135c5ab5b4a4cec1a6280955532e518804721c15141643308c6be0e7a536805b5) R60 7 22 1 23 (by decide) p61_22 u61 (by decide)
theorem frob61 : FrobClaim 23 F 61 R61 :=
  powerStepAt 23 F R60 R61 60 61 (by decide) frob60 p61_23
theorem coprime1 : FrobCoprime 23 F 1 := by
  refine ⟨coprimeStep 23 1 F R1 (encodedSized 32 2 24 0x800000000000000000000000002c0) (encodedSized 32 3 60 0x8a20e9384f90a4152d536548c189a4b2a481ced473dae00489280a4816676ac696143041aa0) (encoded 32 2 0x22e39113884aa72e06742727096c) (encoded 256 4 0x10f0f090e19252a2736393b3c4542444e5555615b555e596d6652554e58573d565b59564f5e596e5969716f6f57697b7a776d5f728170767d8a989b8b8b917e81756b5b675b62624f4b49422e281600150b) (Digits.leaf [0, 0, 3]) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 23 F.flat).Monic ∧ Irreducible (asPoly 23 F.flat) ∧
    (asPoly 23 F.flat).natDegree = 61 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  apply certifyPackedFactor 23 F 61 (by decide) (by decide) (by decide) R61 frob61 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 30 at hle
  change d ∣ 61 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor186
