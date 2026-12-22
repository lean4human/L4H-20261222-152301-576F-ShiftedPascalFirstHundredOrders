import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP11Order46Line113
def F : Digits := (encodedSized 16 1 15 0x128a71234718321)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 11 F 0 R0 := rootStep 11 _
def R1 : Digits := (encodedSized 2 1 12 0x800)
theorem u1 : PowerClaim 11 F R0 1 R0 := powOneStep 11 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 11 F R0 2 r1_2 := by
  exact mulStep 11 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 11 F R0 4 r1_4 := by
  exact mulStep 11 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 4 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 11 F R0 5 r1_5 := by
  exact mulStep 11 F r1_4 R0 r1_5 (Digits.leaf []) R0 4 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 11 F R0 10 r1_10 := by
  exact mulStep 11 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 4 5 5 10 (by decide) p1_5 p1_5 (by decide)
theorem p1_11 : PowerClaim 11 F R0 11 R1 := by
  exact mulStep 11 F r1_10 R0 R1 (Digits.leaf []) R0 4 10 1 11 (by decide) p1_10 u1 (by decide)
theorem frob1 : FrobClaim 11 F 1 R1 :=
  powerStepAt 11 F R0 R1 0 1 (by decide) frob0 p1_11
def R2 : Digits := (encodedSized 16 1 14 0x165a258a268a22)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 16 1 14 0x803a5537a91316)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (encodedSized 16 1 9 0x197366405) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 1 14 0x8a172a20997a77)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 13 0x9413545540227) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 1 14 0x9683712188877a)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x85407156821) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 1 14 0x7487a943533676)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 1 13 0x4138524889006) R1 5 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x71577717329) R1 5 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 1 14 0x58063328636338)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 1 14 0x34a13486771884)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 1 13 0x1a791711aa300) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 1 14 0x34a9a028357750)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 1 13 0x963878a013855) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 1 14 0x82151293853619)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 1 13 0x3548844717252) R2 5 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 1 13 0x430853a589185)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 1 13 0x9389580139a1a) R2 5 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 1 12 0x481169418a82) R2 5 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 1 14 0x411874218a7423)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 1 14 0x9a099820330082)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 1 13 0x3826815391647) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 1 14 0x59372212027962)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 1 13 0x47a2603940502) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 1 14 0x7a80888301a404)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 1 13 0x3242374442781) R3 5 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 1 14 0x9a2a6669415976)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 1 13 0x590585423436a) R3 5 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 1 13 0x1a75269724841) R3 5 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 1 13 0x887876673aa6a)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 1 14 0x61a9640078a8a2)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 1 13 0x59693a67941a7) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 1 14 0x3254997a506a06)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 1 13 0x3681aa9969709) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 1 14 0x209992153173a4)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 1 13 0x19a0497425673) R4 5 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 1 14 0x517063988a0554)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 1 13 0x439921a374371) R4 5 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 1 13 0x9224044476a22) R4 5 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 1 14 0x939a4946864865)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 1 14 0x2247a8189a1650)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 1 11 0x90585053131) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 1 14 0x36208565314367)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 1 13 0x40a684a041584) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 1 14 0x8a5a1a901571a4)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 1 12 0x22a434973640) R5 5 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 1 14 0x23815903636927)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 1 13 0x9a02844952759) R5 5 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 1 12 0x58227648973a) R5 5 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 1 14 0x95307466259006)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 1 14 0x89117092077598)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 1 13 0x4237681400466) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 1 14 0x54958187646111)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 1 13 0x9546746009368) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 1 14 0x4a03a231782221)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 1 13 0x15a03a3825314) R6 5 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 1 14 0x9490a0045a0690)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 1 13 0x548361083a241) R6 5 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 1 13 0x40a5822910a25) R6 5 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 1 14 0x57a8151000a530)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 1 13 0x27a902a2681a0)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 1 13 0x4548932383063) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 1 14 0x89841477787105)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 1 11 0x496808506a6) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 1 14 0x59a70563092350)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 1 13 0x6a742a2709a18) R7 5 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 1 13 0x1372546a082aa)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 1 13 0x370a5459260a1) R7 5 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 1 12 0x933852158835) R7 5 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 1 14 0x717264a8025272)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 1 14 0x68678409022a82)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 1 13 0x3983850978279) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 1 14 0x50118946027119)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 1 13 0x32969a8736386) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 1 14 0x856a486a939536)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 1 13 0x3769478317035) R8 5 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 1 14 0x7585a18601a143)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 1 13 0x9724a430724a0) R8 5 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 1 13 0x2403931998869) R8 5 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 1 14 0x14077966543132)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 1 14 0x74aa6a1a7094a4)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 1 13 0x54714a1976670) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 1 14 0x188128918a6076)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 1 13 0x522731590379a) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 1 14 0x9620307a9a7271)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 1 13 0x7a6a8a4572550) R9 5 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 1 14 0x87467a04261272)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 1 13 0x415a48134539a) R9 5 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 1 13 0x10610066288a2) R9 5 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 1 14 0x51465308847441)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 1 14 0x77302681142751)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 1 13 0x167882574a613) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 1 14 0x34a47055748941)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 8 1 13 0x51c156a3f0) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 1 14 0xa7615067307863)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 1 13 0x3a4237029617a) R10 5 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 1 14 0x37234830017951)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 1 13 0x1661043372a48) R10 5 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 1 13 0x3224a33aa9271) R10 5 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 1 14 0x6615a622598813)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 1 14 0x4867a929837448)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 1 13 0x349a246469574) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 1 14 0xa0253452796006)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 1 13 0x5a86629858a33) R11 5 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 1 14 0x635419a17a4886)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 1 13 0x69691326a6650) R11 5 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 1 14 0x91475486307916)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 1 13 0x3873877067228) R11 5 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 8 1 13 0x12f896d5bb) R11 5 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 1 14 0x35686785430060)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 1 13 0x30133aa893079)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 1 13 0x30252355167a0) R12 5 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 1 14 0x41a077a68193aa)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 1 11 0x94302645675) R12 5 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 1 14 0x988207a2398434)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 1 13 0x2423a89032374) R12 5 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 1 14 0x601a241057a654)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 1 13 0x4439885271961) R12 5 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 1 13 0x3853848337801) R12 5 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (Digits.leaf [0, 1])
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 1 14 0x6865a595494938)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 1 13 0x91931028a4323) R13 5 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 1 14 0x8988a7073a8188)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 1 13 0x32945a8397751) R13 5 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 1 14 0x31916109783244)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 1 13 0x2885483824987) R13 5 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 1 14 0x18792297250174)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 1 13 0x9a7501412a411) R13 5 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 1 13 0x3189671050710) R13 5 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 1 14 0x469a7680865426) (encoded 16 1 0x4932465997a) (encoded 32 2 0x914d5a5d2c671993d6c92d8640c01) (Digits.leaf [0, 3]) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 1 14 0x165a258a268a12) (encodedSized 16 1 14 0x2603a8a3841635) (encoded 16 1 0x2325003230849) (encoded 4 0 0xc84) (encoded 32 2 0x220084aa4a32d49efad24f4180500800) frob2 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 11 F 7 := by
  refine ⟨coprimeStep 11 7 F R7 (encodedSized 16 1 14 0x953074662590a6) (encodedSized 16 1 14 0x41933a08850940) (encoded 16 1 0x316318357714a) (encoded 8 2 0x1000100000201) (encoded 16 2 0x326213465802d2280e722700500) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 14 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 14 (by decide) (by decide) (by decide) R14 frob14 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 7 at hle
  change d ∣ 14 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he7 : d = 7
  · subst d; exact coprime7
  all_goals interval_cases d <;> norm_num at *
end RepairP11Order46Line113
