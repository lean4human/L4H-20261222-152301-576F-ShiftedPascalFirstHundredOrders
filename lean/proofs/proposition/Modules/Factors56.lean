import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor166
def F : Digits := (encodedSized 4 3 58 0x498a845408a0898959a55581062a2)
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
def R4 : Digits := (encodedSized 4 3 57 0x20416829608925040214589821015)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 25 0x11a6a41001545) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 3 56 0x901824160815912142a2aa96a152)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 3 57 0x1284481405808546a8a6a85996991)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 56 0x44a2405101206000040441a02594) R4 7 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 3 56 0x80952405a6926201110804588259) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 56 0x89aa0824152048201089010a6520)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 3 56 0x4192a69419582420428a565059a8)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 3 54 0x58810a840895461aa41a10aaa2a) R5 7 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 3 54 0x99aa82a491194142889428a9958) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 56 0xa4296182529522a142aa24106aa5)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 3 57 0x100410195a21a69869426290a8160)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 3 54 0x404640556448a1986198a919160) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 3 55 0x21aaa6446080a0945a8824609515) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 57 0x2a621528409280540189504899428)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 57 0x2691892a205929812a50886a99a12)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 3 54 0x620001699986556550150622295) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 3 55 0x10860aa20a899588214164916521) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 57 0x24161a624464549688a8008862068)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 57 0x1011448a5112a804165082182198a)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 56 0x656699252822655896a65115868a) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 3 56 0xa594944514590880194a68065584) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 3 57 0x20a646994a19258456119984a4251)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 3 56 0x84660515188a420a419221960959)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 56 0x5826855502900a29121915a204a9) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 3 55 0x188a5050266888a5a225a9445845) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 57 0x2126519499294460814682a89915a)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 57 0x2985828609221080206a2291a6995)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 3 56 0x455a1982a581269a884a111246a4) R10 7 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 3 56 0x52908140a996204a86a08a401a55) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 56 0x900a24a2602124a1004182a99655)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 57 0x1260446648914a851699281119518)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 56 0x4a152165a1618696062959408a82) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 3 56 0x84960852491aaa66a85449182681) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 3 57 0x19528245184188494844952528900)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 57 0x2a286499106008226a80999611a41)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 54 0x58a624468016420894a12052084) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 55 0x114116410216426452068614610a) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 57 0x19892289a0661892999184884894a)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 57 0x164216a9216668520602a219a8445)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 3 56 0x548a9550418624962a21aa84aaa5) R13 7 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 3 56 0x40515a59a21a10422a01a0a5891a) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 57 0x202015550295586499842189424a8)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 56 0x92496620815461a6949a088aa966)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 56 0x5650a805a998a411128426026209) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 55 0x2859a2211985649592689094698a) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 57 0x26068981402606a0880918a6a29a0)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 3 55 0x10628a28612a021565a081889828)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 3 56 0x465495a59a259645a1859a092498) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 54 0x88521a6866055510045a8158110) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 56 0xa24955658602511860a949856266)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 3 57 0x28440644a646208468608096a22a4)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 56 0x55a546005aa62652254515062164) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 3 56 0x46165590a5161259a54191626286) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 57 0x26984aa66aa8002a444902484a556)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 3 56 0x45a6505481129a41060195629521)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 54 0x6855001668819480209486649a8) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 54 0xa4a520a59618606259820240150) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 56 0x86409544264052a98464a4950212)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 3 57 0x1a16989904981589aa9965595081a)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 3 56 0x544226118900921426a048008255) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 3 56 0xa62a05a8560951000a4665450201) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 3 56 0x860181a0901194644516820a8214)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 57 0x2a4092a4204a5aa64162899221840)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 54 0x4985115008a4245662841119182) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 3 55 0x15811800562a0122a81a00294814) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 3 57 0x1a9594aa021a526194aa50166a2a0)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 57 0x2029224110015a4001158aa650920)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 54 0x494648406a14226a09025165a50) R20 7 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 55 0x1025951894952a2aa11852629120) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 55 0x161a6052a116659608a0808229a8)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 57 0x228821824626400444618891a9566)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 56 0x50896482484926641a52155a1046) R21 7 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 56 0x98690062852a9262846426195018) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 57 0x294858221a49555a161a216a9096a)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 3 57 0x1221596465491251618151a626086)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 52 0x6294962969858580219a886806) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 3 54 0x5a25099a0a1646a125261558246) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 3 57 0x1168aa8248044a59118a54205a158)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 57 0x182a128255a686908586628995a26)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 56 0x6049089064114184929898540519) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 56 0x85150429851a5455862a1065285a) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 57 0x1192691546a05a52a24986052052a)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 57 0x281a0182aa09a2651668884081021)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 56 0x4118988924222909985028412841) R24 7 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 56 0xa58996952a6a65689566459864a2) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 57 0x19649664880a0a4859520094a6409)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 57 0x2a6414a64a040669928925194686a)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 56 0x40515a9aa59610909a1186951651) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 56 0xa16016a6801525124a010962a580) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 56 0xa62a682545886a9a4a8909819995)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 57 0x1421a5109289982565a96984a1224)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 3 56 0x5442851256050a528a2268686562) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 3 56 0x455158548092981aaa4a20148a21) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 3 55 0x124aa845249a5191461880629866)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 57 0x2598569aa26a821544128895a02a6)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 54 0x61850a6859a804a9904261a6099) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 3 55 0x1168689086661001605490000104) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 3 57 0x19a10a0290461aa9945a4a55429a4)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 55 0x1556592815655955499602a56662)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 52 0x495a2651864852956900044999) R28 7 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 52 0x55902aa225091458058089665a) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 57 0x1915184005502951896408858829a)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 55 0x25265416411129a81645a5946a95)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 3 56 0x56a10464a285a12116a285a51aa5) R29 7 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 3 54 0xa56684485156020848428a88626) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 3 56 0x460a1596a5909998446868292605)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 56 0x5450906162650911191919154050)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 56 0x555416846181455110a986044546) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 55 0x12899810054680605a66a6898005) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 3 55 0x246081a551806124a601a8840515)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 57 0x22516502aa2245154691866991025)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 3 54 0x4099aa81618645216a922a54a58) R31 7 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 3 55 0x20280aaaa68a22a5aa945521aa98) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 56 0x9621a58a486a1416244a164a04a9)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 56 0x954028044564a429290845491618)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 3 52 0x591188900a60459465605a69a2) R32 7 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 3 53 0x158092988812898149522699151) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 3 57 0x22612840a5a21680a881881106600)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 3 55 0x1684a61250260550560952a20124)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 54 0x51a6111a58819485460142aa152) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 53 0x225214520295a145a6906a46868) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 3 56 0x8009102208050099520624520aa8)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 3 49 0x1a14522485925996548546054)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 3 56 0x4052911589851964100a69284514) R34 7 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 3 48 0x99682a144000461229958928) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 3 56 0x58655a00815441161504a495608a)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 3 57 0x2800a56a54a15a95690861a402212)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 54 0x46945222a66842a205a158a6a92) R35 7 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 3 55 0x1511a42a524894a0681021821886) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 3 55 0x1546a1599821819a29a5aa019800)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 3 56 0x85a10a4646a405a9618066585aa0)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 3 54 0x62991a11069641455882a01a926) R36 7 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 3 54 0xa69085462245696266419425a60) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 3 57 0x228958a44212491a56201a9499655)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 3 57 0x265145a54109a6989809466861a21)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 3 52 0x66150605806284466982860891) R37 7 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 3 54 0x858022562288a22044846844885) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 3 57 0x1005056aaa4068802a60928a61a11)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 3 56 0x669822225a24506202260a0194a6)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 3 56 0x41a6241451901908696896214559) R38 7 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 3 55 0x2428a211292659906a9992420802) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 3 57 0x19505aa5026261a00654a5454459a)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 3 57 0x2615a089260815185444650910919)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 3 56 0x4685a0204455a26566190a91a968) R39 7 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 3 56 0x96289650644011a162081a402991) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 3 57 0x244588698a5a18680a1a080920062)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 3 57 0x199162a029125695161956a46269a)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 3 56 0x5485444445a58219455aa1916a51) R40 7 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 3 56 0x556624149a509896a640a4a26aa5) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 3 57 0x212a9456419208902050865498622)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 3 57 0x1296689244511994968119a445061)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 3 56 0x5955898818040661686589561a00) R41 7 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 3 56 0x909280a555244202a945908a2620) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 3 57 0x295a655a45014246529a828499898)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 3 56 0x4540154902282666456559018a20)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 3 56 0x4a26a18662a494516222024a9a52) R42 7 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 3 55 0x22041289a18a40a614242a124a08) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 3 56 0x95491556049289695602102a2155)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 3 56 0x861a24666a8501065089a9962195)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 3 56 0x6096a00a580400161901404980a5) R43 7 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 3 55 0x168695a1919865504a2602504089) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 3 57 0x120291895286926a558a5888a2689)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 3 57 0x26449195a46998685855685111166)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 3 54 0x5065124a1968098928682228919) R44 7 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 3 55 0x1660944a5961040958046054a16a) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 3 57 0x129a00554619255a6164505250884)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 3 57 0x194a2146240a99026051820068149)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 3 56 0x4a4082998a6904a9992226a211a4) R45 7 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 3 56 0x64a955a099080a06090a45988502) R45 7 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 3 56 0x419618514869281a226022014a90)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 3 57 0x1592a194028919441a4244a41a595)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 3 56 0x48126a900a585000289542289625) R46 7 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 3 56 0x54462696498668a56285a4908608) R46 7 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 3 57 0x222048a86245a228a640819011014)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 3 57 0x251a088589a94800a29a646290550)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 3 54 0x45246649818a0885a89a4948650) R47 7 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 3 55 0x24506514660008519a2655182894) R47 7 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 3 57 0x212a084154262aa56285195115862)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 3 57 0x2196a86a096a8844a989159909106)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 3 56 0x426a19458886150558644a689446) R48 7 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 3 56 0x446a401a2242414aa990a8652006) R48 7 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 3 57 0x19622952004064104880991082406)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 3 57 0x1a169162059119069156a24092815)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 3 56 0x4a2449465a099695646624a25664) R49 7 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 3 56 0x9584989a88469099965200126668) R49 7 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 3 55 0x1555909a2299298868482aa09656)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 3 57 0x1055808286449299151685060a21a)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 3 56 0x54520214a285608a109260456565) R50 7 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 3 56 0x681412104a22964a54058aa02865) R50 7 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 3 57 0x1146541a809aa09a1259400aa2544)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 3 57 0x1a820810094a02550942224060205)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 3 52 0x66819a51650805a66122609610) R51 7 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 3 54 0x40916960a25182925966661a505) R51 7 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 3 55 0x1a04021a689645a8246a6a981824)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 3 57 0x2908146a916145911461250252986)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 3 56 0x41a451948922241025485a192286) R52 7 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 3 56 0xa98842aa42169862815918214998) R52 7 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 3 56 0x821851805642a029092529815961)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 3 56 0xaa98682628641609648149255690)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 3 52 0x5264960140856a2228a1855140) R53 7 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 3 53 0x208541284404201190816294991) R53 7 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 3 57 0x1849568844a9a4148496929002021)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 3 57 0x296a8506655819615864124500468)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 3 54 0x459199a2a8a55a690861295806a) R54 7 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 3 55 0x14205514196686949a12924682a5) R54 7 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 3 57 0x18a22411982a8261a8549a8a54212)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 3 57 0x282181898000860a4855199602448)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 3 56 0x5a200851002802a66aa99002190a) R55 7 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 3 56 0x802291596890588096845851a866) R55 7 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (Digits.leaf [0, 1])
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 3 57 0x19522411981081a6a8554aa2a584a)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 3 56 0x59a112211898a24a0865a8685659) R56 7 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 3 56 0x52242889942a242a918115506522) R56 7 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 3 57 0x298412a120409108858a9418698a2) (Digits.leaf [1, 2, 2]) (encoded 4 3 0x8ae00101a8469889980590004a21) (encoded 2 3 0x880000001600) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 2 28 0x40000000000008) (encodedSized 4 3 55 0x125a81121658a00189018409119a) (encoded 4 2 0x102a015256159) (encoded 16 4 0x10224233544244746475988665857377868679a79677a778778978987865454555343434222001) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime19 : FrobCoprime 3 F 19 := by
  refine ⟨coprimeStep 3 19 F R19 (encodedSized 4 3 56 0x86409544264052a98464a495021a) (encodedSized 4 3 57 0x2981995981660922a4a620a514a20) (encoded 4 3 0x1640202941965245204556829951) (encoded 4 4 0x400040000c00000000000820c0000104042501010024a0fac001) (encoded 8 4 0x24200008c4c111a20128146548c36cb5468d68362b0c0aba8c8602600000088200242001008000000000) frob19 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 57 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 57 (by decide) (by decide) (by decide) R57 frob57 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 28 at hle
  change d ∣ 57 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he19 : d = 19
  · subst d; exact coprime19
  interval_cases d <;> norm_num at *
end Factor166

namespace Factor167
def F : Digits := (encodedSized 8 3 62 0xc6635224930d824420080a11c91b4c846024002241040c)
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
def R3 : Digits := (encodedSized 8 3 60 0x8a46dc20320191928c3182980e46031194248006026e1)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 2 3 51 0x4000000000000)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (Digits.leaf []) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 3 61 0x445c09909b6234d490c3206c02128c96416c3248644243)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 3 40 0x25c0d24634436ca90104c2e270131b) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x420b80b2446141186c1) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 3 61 0x24444c040b40472389b2a04e488169a898220511923099)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 3 60 0x49b09289b9123090d09240c45022990e345b01172241a)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 3 58 0xa0488db12121188050c06489c01b692623664240709) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 3 60 0x21b7100c84db0dc02245a2c050308c04148869a2242d0)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 3 58 0x2220049b65b24165269882165b52390c2948e06a1009) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 3 58 0x2100c41a66104908872480c88871a0c841800b9082d1) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 3 60 0x90820c0838220a18c98140e025c2812a362370c4d02c4)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 3 61 0x14590447184c48d209a21484b0d38194898ca0446c0308)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 3 60 0x89a48a0626508492a05124596401020a208805b2d0424) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 3 61 0x181c2d408c45b8548044980542014c900928924488c020)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 3 60 0x21a89148c10465405c01860201191c11082470289c0e0) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 3 60 0x4820544481008da8894e224a8a104c51b4d84a16c3444) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 3 61 0x36e00847106d40642012610888130a370a5206d06d38ca)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 3 61 0x40a26428591120ca2024e329c6c30c110b6982106d450b)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 3 58 0xb8900c08612402844992600244620ca4915044d22da) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 3 61 0x40e48498cb68049308944380371c2648a28982e20a2200)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 3 60 0x2620d05133116db28a24371b85b923520480402849601) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 3 59 0x5030981c4530d191a8c90d048280472300232130105a) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 3 61 0x445330c41470a25c2204146c04500c20498522e40938d9)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 3 61 0x36927044092c464c9108494e491c6432044c20d944c813)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 3 60 0x8946cc503649080860109649224883854909409013914) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 3 61 0x18cb0838a08c451c60920a6c250404131b70c31045a00b)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 3 60 0x88852148065a04a2999244914dc8592502c464841971c) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 3 60 0x6dc4206132588d082492264b68021c89c301494422058) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 3 61 0x10dc4d80dc8982e408812470940a81a81988a8e460c514)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 3 60 0x6124c921000b89b00a2902c825b2cb04a894103109859)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 3 60 0x28c6e348a4432636cc08b90a85a6042836a12400da2d0) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 3 61 0x46c16894596d44813206d96c811b8984a209a84a71a301)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 3 58 0x248236198993106210ca8404d870350246050c65a8a0) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 3 60 0x24360a6da81a80c0896c152048142025212281801b113) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 3 61 0x430a5104116d248328045244b5020808c2844403310860)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 3 61 0x48600c240948c2cc5204584c952381229b65865166071c)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 3 60 0x26131805848324151a89b89102250930405b0e42440c3) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 3 61 0x36c44608a32910098046022c80132592d10610dc04c489)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 3 60 0x2e460349124121a6988c48908128e16136916942114d0) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 3 60 0x66111a0426c842192260a4c241a65861a08a4e3803861) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 3 61 0x189c60308a28a10185c70c52411009c8da68c653400853)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 3 61 0x28802026da8a120b4d82d311924b21922102372281a68a)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 3 60 0x32221c2ca68842128965005a89c1092e161c00a20371a) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 3 61 0x46538a091305a69444820b8c211a8d35232a32da2a0049)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 3 60 0x8143226c12d20818d429a4c10db68b2c02022c224c862) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 3 60 0x2904634a40136010c46dc2890d421a6838c809362068b) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 3 60 0x85c09412146008084045a7118e36592242084a45102d3)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 3 60 0x6db48c60a52300390845c50131144b8c081c0c08430c2)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 3 60 0x30800a4436104ca0644229044c29136e340022168850b) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 3 61 0x47006219132d26e22e168109120951091909192001885b)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 3 58 0x224dc8218c16588980434c30628c20489104d46a1654) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 3 60 0x8c108964948468990308b8006d15214405104608c348c) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 3 61 0x164a2045008203120518dc0c28488996214108ca09000a)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 3 61 0x16d98a38a00987196d12820522418c169a50109204c2e2)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 3 58 0xc2540200904c84002532c29198880883200c2011043) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 3 61 0x28206ca68c25c6591198448494dc6ca28a808412090802)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 3 60 0x2a145c0980d260c09901b0222d24494601142d268a313) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 3 59 0xca4c029b88211a8118d149a60805469b7004c9623099) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 3 61 0x16596a06031112604d952312020231884a2106d801a89b)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 3 61 0x20434104d322251044244971c0db6220509146090c92d8)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 3 60 0x2812d14830609004cc48c0dc8807194518a0240041081) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 3 61 0x26a24c852220380b11484c6590510822216c912289c898)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 3 60 0x90810c5246230834530a26517038c829889b4e4702458) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 3 60 0x45b6e009291a25a5196606d031441c10a6d24c9460003) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 3 61 0x242224910809425069940885a7048998d40994616d960b)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 3 61 0x188a11125211a30c4536c88516086d18418c2509311608)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 3 60 0x28009051c4a27114241083098a04083032d309c5014e1) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 3 60 0x8016c36996944a04248014088137006190c3201454204)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 3 60 0x3092dc2e471c69108045c6a00118094c18d40000934e4) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 3 59 0x10b8d48918418cb29312271921309b8dc51c699259681) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 3 61 0x390869449424b6c48ca2834c125b20124b44b29288c89a)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 3 60 0x44420b08381124a9039035040836928190992002d1689)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 3 60 0x8a08a186040944344101b8a361381385a8a12612104d2) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 3 61 0x42140540926810496112806932db6c361920a65349c441)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 3 58 0x234134198c161926281b6248c02914ca819423114318) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 3 60 0x6cc0118c99242512d429a49b3096d124b0da81049b40c) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 3 61 0x209a0429242188d80cb0e38c365421a71089c5014da81b)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 3 61 0x12cb61a5096105202531140022144836a10486d4252284)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 3 60 0x8c965481a70302171101c81a2c36106228d80e10a02d8) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 3 61 0x16446836d20101012502cc2c161484a26462108b642619)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 3 60 0x2d082421468069045945c2890002d94e28a17220e0498) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 3 60 0x64a1228498e310284a46380a60b61145a0482640c2901) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 3 60 0x2c42a36ca62350131952010b28429828060344180a201)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 3 61 0x24d86c109928421869b30800269060a61949011171b802)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 3 60 0x9017048d28125189004622c320450468368821c844443) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 3 61 0x460b64931a6494180826895239094e14d94ca292863880)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 3 60 0x88812448a24c0e20502539142e101010b8ca8532c96c9) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 3 60 0x71b2d391b0db2e00928646628d3681909708611113009) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 3 61 0x102165301c6836820807046d300a04c6a34a46e40842d0)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 3 60 0x2e085b4d80634a00112a40cb00012169806210c851722)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 3 58 0xa70431c4d064300b60148c31a09272050460b6e4501) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 3 61 0x261912450028425391340890c7010c070166171a888453)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 3 58 0xa2db60151b3231001194db65c49b8588232d98d9104) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 3 59 0x8c0e22916604946d90180592524438540522004d4912) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 3 61 0x404b0990c40d840020150164c81c90432348385b85a850)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 3 61 0x430044c2c35180a38040991028e44e224330c8641104d1)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 3 60 0x25a0234624e24d044044088829849800928009305a899) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 3 60 0x4d12223235122105088e22c269405310c6238e168c684)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 3 60 0x3240623040e108121170a2624dc28b31b25b653214863) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 3 59 0x8169a64382461030441c8982238982521140898098e0) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 3 59 0x12060c1186988c166345908106400864a291220852010)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 3 61 0x462440365c6d490809282145b2812d0848418103840322)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 3 60 0x2484600634842d365825288a61826160b32264909244a) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 3 61 0x38d08e36820081108a16c040a51386185045a71281b2a3)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 3 60 0x20a25924800a90291104090941a4c180129c6cc503094) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 3 60 0x4d10116112d869885400c8c945825828024462211b008) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 3 60 0x22121088910c8d849a30a44240908b4016a331261851a)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 3 61 0x261a2599020e26a44cc6a02cc66180128308b701262320)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 3 56 0x2c885888481362289a69c0622816cb8a0082020120) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 3 60 0x65a04880928c81432271880080a2c0090124222100324)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 3 60 0x85b6408c868888c82346480010960a4944232008c865c) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 3 57 0x26ca9216c409c61966326024090a26484440a6d02d2) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 3 60 0x6da04030a6600dc8cc68265181870110a023462690508)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 3 61 0x16a30ca24a70a2217012d931930031b90070850a444853)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 3 58 0x932209170b2942538810d34e24d488a423651664024) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 3 61 0x40c36212820c82832e111284290268880311c852709051)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 3 60 0x2904c46a48e272368a10b4c07196c10596998224438d2) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 3 59 0x12180031905031a86230069151305108b1186c40a3913) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 3 61 0x188341a8918a26e18dc65841a4903146484ca71a688680)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 3 60 0x66129c4a38932da2442583133089122842c288b809288)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 3 58 0x224a47080805140c360a42131292291891c09c053088) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 3 61 0x350c6da51908a61201371b0996e18d824229b72306310a)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 3 58 0x206d04416942214ca8c31225032c305311145361c25a) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 3 59 0x1241132d21082429191189245235198d10e04608d8458) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 3 61 0x20d408b8225212a22e189330420c6db7008922932a30a2)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 3 61 0x16804c38830544540c404149a85411462348125825a624)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 3 60 0x30c70c6c92849204614ca4238098e400141030831b8dc) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 3 61 0x38d88244d36d169c25a8580404108d19041031038808c1)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 3 60 0x29291011b6d068245c8198239045001088608e22c9018) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 3 60 0x7038dc6e131469202188b6622800c84126114a309944a) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 3 60 0x2dc8930186c32e248b51830841820404321225a80044a)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 3 61 0x400c4ca1226995229024236a38911146092032836cb222)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 3 60 0x9218594c021a71a20b49c4425010e166261a10469a68b) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 3 61 0x38d368b0924882e280a25a6940088cb458409289261491)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 3 60 0x25a00c51b9104526542c82c02d08c425211320430b31a) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 3 60 0x3088d90c26c324100a8a270909422340a8e3682460218) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 3 61 0x184308868c4903236412c98e40a151b40851a2104cb69b)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 3 60 0x70468942444b8126240a201030269231929b622899018)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 3 58 0xa8cc09084491489170c20c4e36d350245a822463401) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 3 61 0x380a8c48cc52009b25b24801c2490806da508103224824)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 3 58 0x234dc0cc61c90a2d98a44607134e28da2200c140131c) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 3 59 0xcb4cb2944a026284b7189015190606d989a0592db608) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 3 59 0x8b6543012092c34196da90c4d209130a2008442c8863)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 3 61 0x37044510e04d09130d38882238a465841b6238508e084a)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 3 60 0x3242186dc6420638936a44d36e241151b92285946324b) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 3 61 0x36d449c68c0a044b0243218047080500d95204899240c2)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 3 60 0x89a0a046405c0c36236125140d86601099198dc91b0a3) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 3 60 0x6d20206e365b4d804b4da0c865845468881909805a2c2) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 3 61 0x270c4180a341a6428618c12606124896998a24dc90a218)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 3 60 0x8438016208a330041965c85465151220980932144881a)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 3 56 0x8e44106d188c0d248360b50a4036032d2650054613) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 3 61 0x21210610140040d42d364801a92305126310c8cc88030a)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 3 58 0xc4d06c105940989145b284601324121649450223693) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 3 58 0x217198418586448e32a17106580993131102a41118cc) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 3 61 0x168028b62304b44308a85901b01a41c00340a10c31170b)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 3 61 0x46814c39212e07036632836092526a370488c0dc80a6c4)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 3 60 0x86090010c2d40596412418026618a40420a12e120b8e4) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 3 61 0x24d884848011a4144215042cc49c304412811700640414)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 3 60 0x2130c04e38e41014e10125144e4610102823011690043) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 3 60 0x9112e005021332260989392070c4ca52489331b2a4013) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 3 61 0x17002d904c2904c00090d846264c45224289a7204a0409)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 3 60 0x2580d40c28a00596140c22c16a308848391c4516c2091)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 3 60 0x2928934800101210812d960b3214c80584594c032361a) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 3 61 0x48e461b21420b65110310852324b6906e32a464050a012)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 3 58 0xb4e405370b4047034938e44496c465a8cb8e28a2061) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 3 60 0x80b25124428189465a0c47121228c26036438d27132d8) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 3 61 0x22484200c046170829150c8523143222103202128ca30b)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 3 61 0x34222829200e06d30c288908b4c80c82a491a4ca68c852)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 3 60 0x28b05c04849029412226086431008828b4d0209050649) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 3 61 0x30e406468a41c2a325b8812584816c08032436c46a1624)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 3 60 0x85848450b91a2d06235088936526d12920482010d92c8) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 3 60 0x69a48c1182592e350364041450011b2244ca4dc68c094) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 3 60 0x48c2ca2936982020934d05185118cc01a89a8014a06a3)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 3 61 0x149190a0e03248436e191905090c90105160b3197010cb)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 3 60 0x8cc0db2cb80342225420131b1126d24236538898602a4) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 3 61 0x30416a04e088a05251045968b4620828c86538cc802921)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 3 60 0x20120842149945a2a01128d88c42cb30209464a00c402) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 3 60 0x30a89b4034090546546d46506448224028604d14136c8) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 3 61 0x362051c32360829184b49972448489085951240c008614)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 3 60 0x4dc4d92844991002c025c1244c04112a08d86d925c303)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 3 58 0x226d471a08960209c41b60804c66311b0d06c0122244) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 3 61 0x32e06cb4da25a2916904896e466280120b22229a1134d3)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 3 58 0x2108a8a38e30d465c6c000c0208418d12086612dc80c) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 3 59 0x6221a5240932c92c201b92006464c2202046d9012660) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (encodedSized 8 3 61 0x246400961c6216cb61111165a65a05c31380a282089293)
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 3 61 0x209c41969b0d14608cc5006912c43037090c16104d1613)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 3 60 0x8a34626891136232099214ca85169a71a60181b2da51a) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 3 61 0x46c40804c000050c20a2db80849384231081c518264800)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 3 60 0x9012092d06c44816c4618420809304641812613892621) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 3 60 0x4c45227112633118d88e000a72289c6db463013650683) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
def R35 : Digits := (encodedSized 8 3 61 0x371a91c8008882088598818da7214a38d28113014e349c)
theorem u35 : PowerClaim 5 F R34 1 R34 := powOneStep 5 _ _
def r35_2 : Digits := (encodedSized 8 3 60 0x84a5240c86194594c391290260c04b29131869128b8e2)
theorem p35_2 : PowerClaim 5 F R34 2 r35_2 := by
  exact mulStep 5 F R34 R34 r35_2 (encodedSized 8 3 60 0x89b86266420825b9049182c48201130a12a1100462683) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 8 3 61 0x16926482802d84e30e131b6c280949c61b4cb0508cb041)
theorem p35_4 : PowerClaim 5 F R34 4 r35_4 := by
  exact mulStep 5 F r35_2 r35_2 r35_4 (encodedSized 8 3 58 0xc01c8cc20420a25329288b6498180c849348968870a) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
theorem p35_5 : PowerClaim 5 F R34 5 R35 := by
  exact mulStep 5 F r35_4 R34 R35 (encodedSized 8 3 60 0x4032e38d16626e141342046040370085b813064618111) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
theorem frob35 : FrobClaim 5 F 35 R35 :=
  powerStepAt 5 F R34 R35 34 35 (by decide) frob34 p35_5
def R36 : Digits := (encodedSized 8 3 61 0x150849810c70040208a80a0c450188021b11961129a200)
theorem u36 : PowerClaim 5 F R35 1 R35 := powOneStep 5 _ _
def r36_2 : Digits := (encodedSized 8 3 59 0x12140b6cb21a21a04910860330141a6118014a024141a)
theorem p36_2 : PowerClaim 5 F R35 2 r36_2 := by
  exact mulStep 5 F R35 R35 r36_2 (encodedSized 8 3 60 0x8988496a269124b60365824031c29c2616e070c00a201) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 8 3 61 0x292048801409a0c361a7220d390a0018dc21188a488123)
theorem p36_4 : PowerClaim 5 F R35 4 r36_4 := by
  exact mulStep 5 F r36_2 r36_2 r36_4 (encodedSized 8 3 56 0x2e321b1142104ca7096d44226924cb3192db41224c) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
theorem p36_5 : PowerClaim 5 F R35 5 R36 := by
  exact mulStep 5 F r36_4 R35 R36 (encodedSized 8 3 60 0x3196dc0c46d889a2820c12c04d28d210980201312311b) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
theorem frob36 : FrobClaim 5 F 36 R36 :=
  powerStepAt 5 F R35 R36 35 36 (by decide) frob35 p36_5
def R37 : Digits := (encodedSized 8 3 61 0x461021329c6130520a06c13183200198d10a0060304900)
theorem u37 : PowerClaim 5 F R36 1 R36 := powOneStep 5 _ _
def r37_2 : Digits := (encodedSized 8 3 60 0x40b6ca7112d28044d84634488534896808188e0258908)
theorem p37_2 : PowerClaim 5 F R36 2 r37_2 := by
  exact mulStep 5 F R36 R36 r37_2 (encodedSized 8 3 60 0x2210884494c32d98507020da492119508613449721808) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 8 3 61 0x34c29014e370805a3224da68b69800442245a4404ca21c)
theorem p37_4 : PowerClaim 5 F R36 4 r37_4 := by
  exact mulStep 5 F r37_2 r37_2 r37_4 (encodedSized 8 3 58 0x242904a29110248d201209c4c09046e222021429c454) R36 7 2 2 4 (by decide) p37_2 p37_2 (by decide)
theorem p37_5 : PowerClaim 5 F R36 5 R37 := by
  exact mulStep 5 F r37_4 R36 R37 (encodedSized 8 3 60 0x64a51c4c228368a8928d870c61828a4128a080a052900) R36 7 4 1 5 (by decide) p37_4 u37 (by decide)
theorem frob37 : FrobClaim 5 F 37 R37 :=
  powerStepAt 5 F R36 R37 36 37 (by decide) frob36 p37_5
def R38 : Digits := (encodedSized 8 3 61 0x46a408a84950889b8d09141012586546402c068c254409)
theorem u38 : PowerClaim 5 F R37 1 R37 := powOneStep 5 _ _
def r38_2 : Digits := (encodedSized 8 3 61 0x15033030221128cb4829212e349b62228264c4516e091a)
theorem p38_2 : PowerClaim 5 F R37 2 r38_2 := by
  exact mulStep 5 F R37 R37 r38_2 (encodedSized 8 3 60 0x2092909124c18c050930a24965265141970b318901502) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 8 3 61 0x29198132d90ca06351221c90b6194212943119214846c4)
theorem p38_4 : PowerClaim 5 F R37 4 r38_4 := by
  exact mulStep 5 F r38_2 r38_2 r38_4 (encodedSized 8 3 60 0x2240214a070921a4d806409069241491185411049c858) R37 7 2 2 4 (by decide) p38_2 p38_2 (by decide)
theorem p38_5 : PowerClaim 5 F R37 5 R38 := by
  exact mulStep 5 F r38_4 R37 R38 (encodedSized 8 3 60 0x6242186ca3090dc4d24892482e13105230a18cb8cc851) R37 7 4 1 5 (by decide) p38_4 u38 (by decide)
theorem frob38 : FrobClaim 5 F 38 R38 :=
  powerStepAt 5 F R37 R38 37 38 (by decide) frob37 p38_5
def R39 : Digits := (encodedSized 8 3 60 0x81a71860c01869b8dc0996129088036d46e40c931c313)
theorem u39 : PowerClaim 5 F R38 1 R38 := powOneStep 5 _ _
def r39_2 : Digits := (encodedSized 8 3 61 0x12c04d30642540444214a149b01964488a4e3912521320)
theorem p39_2 : PowerClaim 5 F R38 2 r39_2 := by
  exact mulStep 5 F R38 R38 r39_2 (encodedSized 8 3 60 0x21001880046401c71c90c70a90888c4946e10a209890c) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 8 3 58 0x1c89b6906129130026dc64060971430c02030a6c2412)
theorem p39_4 : PowerClaim 5 F R38 4 r39_4 := by
  exact mulStep 5 F r39_2 r39_2 r39_4 (encodedSized 8 3 60 0x2d389a80b9094236e089432042280a51b0989148534e2) R38 7 2 2 4 (by decide) p39_2 p39_2 (by decide)
theorem p39_5 : PowerClaim 5 F R38 5 R39 := by
  exact mulStep 5 F r39_4 R38 R39 (encodedSized 8 3 57 0x24116222210c47088e089b81a6210620634e2694661) R38 7 4 1 5 (by decide) p39_4 u39 (by decide)
theorem frob39 : FrobClaim 5 F 39 R39 :=
  powerStepAt 5 F R38 R39 38 39 (by decide) frob38 p39_5
def R40 : Digits := (encodedSized 8 3 61 0x12d146210c2938da90c1026889008016c40dc0946c80a1)
theorem u40 : PowerClaim 5 F R39 1 R39 := powOneStep 5 _ _
def r40_2 : Digits := (encodedSized 8 3 61 0x171845a0c46823092140084a30590098536e401a509664)
theorem p40_2 : PowerClaim 5 F R39 2 r40_2 := by
  exact mulStep 5 F R39 R39 r40_2 (encodedSized 8 3 58 0x950c00061a09806451429a4a04610d432068088a210) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 8 3 61 0x309a80065260b2198914da2544102d39134e0691813282)
theorem p40_4 : PowerClaim 5 F R39 4 r40_4 := by
  exact mulStep 5 F r40_2 r40_2 r40_4 (encodedSized 8 3 60 0x28c8d99042884d405002388121485408c3108002116a1) R39 7 2 2 4 (by decide) p40_2 p40_2 (by decide)
theorem p40_5 : PowerClaim 5 F R39 5 R40 := by
  exact mulStep 5 F r40_4 R39 R40 (encodedSized 8 3 59 0x9369304300132428889b28a72326229c0620a02c28c0) R39 7 4 1 5 (by decide) p40_4 u40 (by decide)
theorem frob40 : FrobClaim 5 F 40 R40 :=
  powerStepAt 5 F R39 R40 39 40 (by decide) frob39 p40_5
def R41 : Digits := (encodedSized 8 3 61 0x38929042e04e20606d205249b84a68331369c08a013054)
theorem u41 : PowerClaim 5 F R40 1 R40 := powOneStep 5 _ _
def r41_2 : Digits := (encodedSized 8 3 61 0x40c22a40a271388001c10991c2836e28e02106948a1609)
theorem p41_2 : PowerClaim 5 F R40 2 r41_2 := by
  exact mulStep 5 F R40 R40 r41_2 (encodedSized 8 3 60 0x2d29137104c20832490d85231086c471950a45040b0d8) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 8 3 60 0x28826430c89284c8104cc29285105864220180921c604)
theorem p41_4 : PowerClaim 5 F R40 4 r41_4 := by
  exact mulStep 5 F r41_2 r41_2 r41_4 (encodedSized 8 3 60 0x25349c4642024184634434230ca28101349340a68160b) R40 7 2 2 4 (by decide) p41_2 p41_2 (by decide)
theorem p41_5 : PowerClaim 5 F R40 5 R41 := by
  exact mulStep 5 F r41_4 R40 R41 (encodedSized 8 3 59 0x626c92c12cb2d14cc61181c31a4d30c02103014c8308) R40 7 4 1 5 (by decide) p41_4 u41 (by decide)
theorem frob41 : FrobClaim 5 F 41 R41 :=
  powerStepAt 5 F R40 R41 40 41 (by decide) frob40 p41_5
def R42 : Digits := (encodedSized 8 3 61 0x201b32110a65124028964c4da42308166461030981c64b)
theorem u42 : PowerClaim 5 F R41 1 R41 := powOneStep 5 _ _
def r42_2 : Digits := (encodedSized 8 3 61 0x18c905069365c5242e26800e410a8d26dc05950884a004)
theorem p42_2 : PowerClaim 5 F R41 2 r42_2 := by
  exact mulStep 5 F R41 R41 r42_2 (encodedSized 8 3 60 0x8e40e16182482088484538e22dc52330c6d224a893413) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 8 3 61 0x36082534a006324c65a41c8930640c90dc4228590d20c9)
theorem p42_4 : PowerClaim 5 F R41 4 r42_4 := by
  exact mulStep 5 F r42_2 r42_2 r42_4 (encodedSized 8 3 60 0x3196800502c190342124145391205b512841294922908) R41 7 2 2 4 (by decide) p42_2 p42_2 (by decide)
theorem p42_5 : PowerClaim 5 F R41 5 R42 := by
  exact mulStep 5 F r42_4 R41 R42 (encodedSized 8 3 60 0x80a8c108b7142a326244a2146886092d94616820ca824) R41 7 4 1 5 (by decide) p42_4 u42 (by decide)
theorem frob42 : FrobClaim 5 F 42 R42 :=
  powerStepAt 5 F R41 R42 41 42 (by decide) frob41 p42_5
def R43 : Digits := (encodedSized 8 3 61 0x304981c26109c1000db5226a01022038c860b4505180d4)
theorem u43 : PowerClaim 5 F R42 1 R42 := powOneStep 5 _ _
def r43_2 : Digits := (encodedSized 8 3 60 0x89b8c00e205145282185a6198e484125b89352184b2d3)
theorem p43_2 : PowerClaim 5 F R42 2 r43_2 := by
  exact mulStep 5 F R42 R42 r43_2 (encodedSized 8 3 60 0x91390a6218617230e49182606a18d42816118c170a044) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 8 3 61 0x40db3092596839234032c30123014624045232d4292011)
theorem p43_4 : PowerClaim 5 F R42 4 r43_4 := by
  exact mulStep 5 F r43_2 r43_2 r43_4 (encodedSized 8 3 58 0xa45424b8913246cc2a25224d90a0411610040899212) R42 7 2 2 4 (by decide) p43_2 p43_2 (by decide)
theorem p43_5 : PowerClaim 5 F R42 5 R43 := by
  exact mulStep 5 F r43_4 R42 R43 (encodedSized 8 3 60 0x6c182208a0440d88a26903246126481001002090d4649) R42 7 4 1 5 (by decide) p43_4 u43 (by decide)
theorem frob43 : FrobClaim 5 F 43 R43 :=
  powerStepAt 5 F R42 R43 42 43 (by decide) frob42 p43_5
def R44 : Digits := (encodedSized 8 3 60 0x7196da11448a4d485131b0d30638c991369a80062290c)
theorem u44 : PowerClaim 5 F R43 1 R43 := powOneStep 5 _ _
def r44_2 : Digits := (encodedSized 8 3 61 0x424201284a8e36642190d32e08192d225831a7216088a3)
theorem p44_2 : PowerClaim 5 F R43 2 r44_2 := by
  exact mulStep 5 F R43 R43 r44_2 (encodedSized 8 3 60 0x91b2934e385c24124228b85b0914111200c2811641102) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 8 3 61 0x13141138a40828544d28db44145b51a28369010c50b459)
theorem p44_4 : PowerClaim 5 F R43 4 r44_4 := by
  exact mulStep 5 F r44_2 r44_2 r44_4 (encodedSized 8 3 60 0x3046580cc31b0232e49008086cb6c49008a264c48410a) R43 7 2 2 4 (by decide) p44_2 p44_2 (by decide)
theorem p44_5 : PowerClaim 5 F R43 5 R44 := by
  exact mulStep 5 F r44_4 R43 R44 (encodedSized 8 3 60 0x64251b40a29c7112048928486040032c905900b8486d0) R43 7 4 1 5 (by decide) p44_4 u44 (by decide)
theorem frob44 : FrobClaim 5 F 44 R44 :=
  powerStepAt 5 F R43 R44 43 44 (by decide) frob43 p44_5
def R45 : Digits := (encodedSized 8 3 61 0x20590e40009026d128821385a70a20029349c44948401a)
theorem u45 : PowerClaim 5 F R44 1 R44 := powOneStep 5 _ _
def r45_2 : Digits := (encodedSized 8 3 61 0x30a18215226d42144a431029a6526e02033221228c24e2)
theorem p45_2 : PowerClaim 5 F R44 2 r45_2 := by
  exact mulStep 5 F R44 R44 r45_2 (encodedSized 8 3 58 0x230998db85b0642148d40dc06105b211319694302291) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 8 3 60 0x85869c91361269930980811c6880612944480146110c0)
theorem p45_4 : PowerClaim 5 F R44 4 r45_4 := by
  exact mulStep 5 F r45_2 r45_2 r45_4 (encodedSized 8 3 60 0x9220a22204c34e34920436d29000d1061459011863001) R44 7 2 2 4 (by decide) p45_2 p45_2 (by decide)
theorem p45_5 : PowerClaim 5 F R44 5 R45 := by
  exact mulStep 5 F r45_4 R44 R45 (encodedSized 8 3 58 0x111082846116012da89b4030a27086042d18c890a8c2) R44 7 4 1 5 (by decide) p45_4 u45 (by decide)
theorem frob45 : FrobClaim 5 F 45 R45 :=
  powerStepAt 5 F R44 R45 44 45 (by decide) frob44 p45_5
def R46 : Digits := (encodedSized 8 3 60 0x8e30c372311a44266004049b4498a08d27108d0222204)
theorem u46 : PowerClaim 5 F R45 1 R45 := powOneStep 5 _ _
def r46_2 : Digits := (encodedSized 8 3 60 0x49a8126104c46520148020ca4e128c28c843044241490)
theorem p46_2 : PowerClaim 5 F R45 2 r46_2 := by
  exact mulStep 5 F R45 R45 r46_2 (encodedSized 8 3 60 0x90a8030d14220d829180a449008903808024242688709) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 8 3 61 0x30cb40a89c40b25420c20a6613140c24e46e2600408859)
theorem p46_4 : PowerClaim 5 F R45 4 r46_4 := by
  exact mulStep 5 F r46_2 r46_2 r46_4 (encodedSized 8 3 58 0x2225a04911c7230c989840c45341825109b50c858861) R45 7 2 2 4 (by decide) p46_2 p46_2 (by decide)
theorem p46_5 : PowerClaim 5 F R45 5 R46 := by
  exact mulStep 5 F r46_4 R45 R46 (encodedSized 8 3 60 0x2540e368a9114506d84a10594604e29000538e140b29a) R45 7 4 1 5 (by decide) p46_4 u46 (by decide)
theorem frob46 : FrobClaim 5 F 46 R46 :=
  powerStepAt 5 F R45 R46 45 46 (by decide) frob45 p46_5
def R47 : Digits := (encodedSized 8 3 61 0x20c231b9034db0a141a40a6588d28c181245385928268a)
theorem u47 : PowerClaim 5 F R46 1 R46 := powOneStep 5 _ _
def r47_2 : Digits := (encodedSized 8 3 61 0x31108024e16938100db8912a34584e02db2c94e260a508)
theorem p47_2 : PowerClaim 5 F R46 2 r47_2 := by
  exact mulStep 5 F R46 R46 r47_2 (encodedSized 8 3 58 0x860b6d02c120c8e04dc0c25202d389881c4a38d2304) R46 7 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 8 3 60 0x88b30a0020030600496946a011c30c51188420269b101)
theorem p47_4 : PowerClaim 5 F R46 4 r47_4 := by
  exact mulStep 5 F r47_2 r47_2 r47_4 (encodedSized 8 3 60 0x90a01886025b4e04496a16ca8504a022270461a50b709) R46 7 2 2 4 (by decide) p47_2 p47_2 (by decide)
theorem p47_5 : PowerClaim 5 F R46 5 R47 := by
  exact mulStep 5 F r47_4 R46 R47 (encodedSized 8 3 58 0x98094100584c951471181811228a6408da312604623) R46 7 4 1 5 (by decide) p47_4 u47 (by decide)
theorem frob47 : FrobClaim 5 F 47 R47 :=
  powerStepAt 5 F R46 R47 46 47 (by decide) frob46 p47_5
def R48 : Digits := (encodedSized 8 3 61 0x24018c14990c24930a331340b6824422e412320a30990b)
theorem u48 : PowerClaim 5 F R47 1 R47 := powOneStep 5 _ _
def r48_2 : Digits := (encodedSized 8 3 58 0x102d26504a021c6d33232030d91180d3040124502861)
theorem p48_2 : PowerClaim 5 F R47 2 r48_2 := by
  exact mulStep 5 F R47 R47 r48_2 (encodedSized 8 3 60 0x9236480d44a08632c424a21990a0d92134510c3404312) R47 7 1 1 2 (by decide) u48 u48 (by decide)
def r48_4 : Digits := (encodedSized 8 3 59 0x8b08191b3012d309c6628536da0845137082d441c2dc)
theorem p48_4 : PowerClaim 5 F R47 4 r48_4 := by
  exact mulStep 5 F r48_2 r48_2 r48_4 (encodedSized 8 3 54 0x2429a4d90191202a44c88c988c88925344c11a8db) R47 7 2 2 4 (by decide) p48_2 p48_2 (by decide)
theorem p48_5 : PowerClaim 5 F R47 5 R48 := by
  exact mulStep 5 F r48_4 R47 R48 (encodedSized 8 3 58 0x212a089011345c6d39240a25041121240218e18408c8) R47 7 4 1 5 (by decide) p48_4 u48 (by decide)
theorem frob48 : FrobClaim 5 F 48 R48 :=
  powerStepAt 5 F R47 R48 47 48 (by decide) frob47 p48_5
def R49 : Digits := (encodedSized 8 3 61 0x34e48424c00da8812d26a17030cb04325805460210c219)
theorem u49 : PowerClaim 5 F R48 1 R48 := powOneStep 5 _ _
def r49_2 : Digits := (encodedSized 8 3 61 0x121006181844a0044c191490491b85911825c0d428b693)
theorem p49_2 : PowerClaim 5 F R48 2 r49_2 := by
  exact mulStep 5 F R48 R48 r49_2 (encodedSized 8 3 60 0x8a46926ca6dc4845108416dc50251c00a8d9480454284) R48 7 1 1 2 (by decide) u49 u49 (by decide)
def r49_4 : Digits := (encodedSized 8 3 61 0x11240d241266042030160226261c21a4832d36484d1610)
theorem p49_4 : PowerClaim 5 F R48 4 r49_4 := by
  exact mulStep 5 F r49_2 r49_2 r49_4 (encodedSized 8 3 60 0x2c88d161245c88131429c6c20d94db08a70184a4d3809) R48 7 2 2 4 (by decide) p49_2 p49_2 (by decide)
theorem p49_5 : PowerClaim 5 F R48 5 R49 := by
  exact mulStep 5 F r49_4 R48 R49 (encodedSized 8 3 60 0x50b00406200491185b8d28c18e104052081a640093459) R48 7 4 1 5 (by decide) p49_4 u49 (by decide)
theorem frob49 : FrobClaim 5 F 49 R49 :=
  powerStepAt 5 F R48 R49 48 49 (by decide) frob48 p49_5
def R50 : Digits := (encodedSized 8 3 60 0x4cc4a15244c252304008a2440634d140851824a2932e1)
theorem u50 : PowerClaim 5 F R49 1 R49 := powOneStep 5 _ _
def r50_2 : Digits := (encodedSized 8 3 61 0x180b85865c09b5217226c12d01038026e27240e2600203)
theorem p50_2 : PowerClaim 5 F R49 2 r50_2 := by
  exact mulStep 5 F R49 R49 r50_2 (encodedSized 8 3 60 0x84884b4206594804935212912210809180d321b48308a) R49 7 1 1 2 (by decide) u50 u50 (by decide)
def r50_4 : Digits := (encodedSized 8 3 61 0x125c1208d200c60021080831170b06345189a4c1252089)
theorem p50_4 : PowerClaim 5 F R49 4 r50_4 := by
  exact mulStep 5 F r50_2 r50_2 r50_4 (encodedSized 8 3 60 0x31131b0c945b2426902d088022184c4c448851271161a) R49 7 2 2 4 (by decide) p50_2 p50_2 (by decide)
theorem p50_5 : PowerClaim 5 F R49 5 R50 := by
  exact mulStep 5 F r50_4 R49 R50 (encodedSized 8 3 60 0x6d32e121448271391a24901b9222a351b6c361a68b4c0) R49 7 4 1 5 (by decide) p50_4 u50 (by decide)
theorem frob50 : FrobClaim 5 F 50 R50 :=
  powerStepAt 5 F R49 R50 49 50 (by decide) frob49 p50_5
def R51 : Digits := (encodedSized 8 3 61 0x13144032e109285a72180a20a0d42c41110d04910a2491)
theorem u51 : PowerClaim 5 F R50 1 R50 := powOneStep 5 _ _
def r51_2 : Digits := (encodedSized 8 3 61 0x22d02122dc4c86082c98d88a311162088410409889a024)
theorem p51_2 : PowerClaim 5 F R50 2 r51_2 := by
  exact mulStep 5 F R50 R50 r51_2 (encodedSized 8 3 58 0x214914c06830da12006072052305301a6432918dc4a3) R50 7 1 1 2 (by decide) u51 u51 (by decide)
def r51_4 : Digits := (encodedSized 8 3 61 0x30014c96e311844c3102130484806d08d82e389c70448c)
theorem p51_4 : PowerClaim 5 F R50 4 r51_4 := by
  exact mulStep 5 F r51_2 r51_2 r51_4 (encodedSized 8 3 60 0x8e041029171421c4d304a82472249908071921b6032d3) R50 7 2 2 4 (by decide) p51_2 p51_2 (by decide)
theorem p51_5 : PowerClaim 5 F R50 5 R51 := by
  exact mulStep 5 F r51_4 R50 R51 (encodedSized 8 3 59 0x402140d160a0082a051348492082368a493921880052) R50 7 4 1 5 (by decide) p51_4 u51 (by decide)
theorem frob51 : FrobClaim 5 F 51 R51 :=
  powerStepAt 5 F R50 R51 50 51 (by decide) frob50 p51_5
def R52 : Digits := (encodedSized 8 3 61 0x144350a6596da7022e465c8822132c370b00889a319822)
theorem u52 : PowerClaim 5 F R51 1 R51 := powOneStep 5 _ _
def r52_2 : Digits := (encodedSized 8 3 61 0x48902944040e30999022612c16e210a30c89a51b05c889)
theorem p52_2 : PowerClaim 5 F R51 2 r52_2 := by
  exact mulStep 5 F R51 R51 r52_2 (encodedSized 8 3 60 0x2e105984b8880816e18c14e01204514916cc310008650) R51 7 1 1 2 (by decide) u52 u52 (by decide)
def r52_4 : Digits := (encodedSized 8 3 61 0x46192982810c20e24dc3214a46146020ca4232132a3009)
theorem p52_4 : PowerClaim 5 F R51 4 r52_4 := by
  exact mulStep 5 F r52_2 r52_2 r52_4 (encodedSized 8 3 60 0x2d42c408c8c868a8cc4636c870b88289a29988b703520) R51 7 2 2 4 (by decide) p52_2 p52_2 (by decide)
theorem p52_5 : PowerClaim 5 F R51 5 R52 := by
  exact mulStep 5 F r52_4 R51 R52 (encodedSized 8 3 60 0x85c8920582d26923232140600526da8015102d371b0d1) R51 7 4 1 5 (by decide) p52_4 u52 (by decide)
theorem frob52 : FrobClaim 5 F 52 R52 :=
  powerStepAt 5 F R51 R52 51 52 (by decide) frob51 p52_5
def R53 : Digits := (encodedSized 8 3 61 0x424b69c84c4d00e470b81461c8e24903130196e3642303)
theorem u53 : PowerClaim 5 F R52 1 R52 := powOneStep 5 _ _
def r53_2 : Digits := (encodedSized 8 3 60 0x61445951429c84a2d92ca8492dc60a5212102e221450b)
theorem p53_2 : PowerClaim 5 F R52 2 r53_2 := by
  exact mulStep 5 F R52 R52 r53_2 (encodedSized 8 3 60 0x2190a32938431126e38e19038c80c026164182460a2a4) R52 7 1 1 2 (by decide) u53 u53 (by decide)
def r53_4 : Digits := (encodedSized 8 3 61 0x30622cc0db6019122030d166248261c00970b50a4d1019)
theorem p53_4 : PowerClaim 5 F R52 4 r53_4 := by
  exact mulStep 5 F r53_2 r53_2 r53_4 (encodedSized 8 3 58 0x248882820ca0148e284c45a4e484a0db4c38240cb722) R52 7 2 2 4 (by decide) p53_2 p53_2 (by decide)
theorem p53_5 : PowerClaim 5 F R52 5 R53 := by
  exact mulStep 5 F r53_4 R52 R53 (encodedSized 8 3 60 0x7204c26e22401034c370884104088a68b4846100014c9) R52 7 4 1 5 (by decide) p53_4 u53 (by decide)
theorem frob53 : FrobClaim 5 F 53 R53 :=
  powerStepAt 5 F R52 R53 52 53 (by decide) frob52 p53_5
def R54 : Digits := (encodedSized 8 3 61 0x170c89b50a8020a090b9136998e172052481c803912892)
theorem u54 : PowerClaim 5 F R53 1 R53 := powOneStep 5 _ _
def r54_2 : Digits := (encodedSized 8 3 61 0x17048488d089a2020cb00b2d189a28991080266006101c)
theorem p54_2 : PowerClaim 5 F R53 2 r54_2 := by
  exact mulStep 5 F R53 R53 r54_2 (encodedSized 8 3 60 0x3022db68391160c4006007094620586080182e024a718) R53 7 1 1 2 (by decide) u54 u54 (by decide)
def r54_4 : Digits := (encodedSized 8 3 61 0x36d470441231a6488830e025c06004a4db68922469a489)
theorem p54_4 : PowerClaim 5 F R53 4 r54_4 := by
  exact mulStep 5 F r54_2 r54_2 r54_4 (encodedSized 8 3 60 0x28b7184998d960885281b1008e22492236a14810c0410) R53 7 2 2 4 (by decide) p54_2 p54_2 (by decide)
theorem p54_5 : PowerClaim 5 F R53 5 R54 := by
  exact mulStep 5 F r54_4 R53 R54 (encodedSized 8 3 60 0x4a38626892c048472480c0804644904da06488b48a21c) R53 7 4 1 5 (by decide) p54_4 u54 (by decide)
theorem frob54 : FrobClaim 5 F 54 R54 :=
  powerStepAt 5 F R53 R54 53 54 (by decide) frob53 p54_5
def R55 : Digits := (encodedSized 8 3 61 0x12542500991116148106d41224c264b1088990ca6d0509)
theorem u55 : PowerClaim 5 F R54 1 R54 := powOneStep 5 _ _
def r55_2 : Digits := (encodedSized 8 3 61 0x191222390a01368b00c06004b0500501114830248e08e4)
theorem p55_2 : PowerClaim 5 F R54 2 r55_2 := by
  exact mulStep 5 F R54 R54 r55_2 (encodedSized 8 3 60 0x2883042e104189a45390b85060840048c3040d24d1488) R54 7 1 1 2 (by decide) u55 u55 (by decide)
def r55_4 : Digits := (encodedSized 8 3 61 0x382260c0dc0136a22e33126136546049112512c188a901)
theorem p55_4 : PowerClaim 5 F R54 4 r55_4 := by
  exact mulStep 5 F r55_2 r55_2 r55_4 (encodedSized 8 3 60 0x3032838e30848c120870c6614116d10a00d300488a098) R54 7 2 2 4 (by decide) p55_2 p55_2 (by decide)
theorem p55_5 : PowerClaim 5 F R54 5 R55 := by
  exact mulStep 5 F r55_4 R54 R55 (encodedSized 8 3 60 0x64b49c6437102c21022d148a9206da0800502e06d949c) R54 7 4 1 5 (by decide) p55_4 u55 (by decide)
theorem frob55 : FrobClaim 5 F 55 R55 :=
  powerStepAt 5 F R54 R55 54 55 (by decide) frob54 p55_5
def R56 : Digits := (encodedSized 8 3 61 0x408241c71a4122a020a08984380168970348271c8a1081)
theorem u56 : PowerClaim 5 F R55 1 R55 := powOneStep 5 _ _
def r56_2 : Digits := (encodedSized 8 3 61 0x23210240c93186c34a16604a32146246e36880a04e02e3)
theorem p56_2 : PowerClaim 5 F R55 2 r56_2 := by
  exact mulStep 5 F R55 R55 r56_2 (encodedSized 8 3 60 0x2dc20c81c2936526584590220034234820088da89c2e2) R55 7 1 1 2 (by decide) u56 u56 (by decide)
def r56_4 : Digits := (encodedSized 8 3 61 0x12594540092ca9114ca50a08b86160188c2a26143102c0)
theorem p56_4 : PowerClaim 5 F R55 4 r56_4 := by
  exact mulStep 5 F r56_2 r56_2 r56_4 (encodedSized 8 3 60 0x8dc91c85044449c0dc8210100024844d8453244891851) R55 7 2 2 4 (by decide) p56_2 p56_2 (by decide)
theorem p56_5 : PowerClaim 5 F R55 5 R56 := by
  exact mulStep 5 F r56_4 R55 R56 (encodedSized 8 3 60 0x2d801a51420069169a81129941224329925a854513609) R55 7 4 1 5 (by decide) p56_4 u56 (by decide)
theorem frob56 : FrobClaim 5 F 56 R56 :=
  powerStepAt 5 F R55 R56 55 56 (by decide) frob55 p56_5
def R57 : Digits := (encodedSized 8 3 61 0x180b48301970406070902022450b70188b319852724410)
theorem u57 : PowerClaim 5 F R56 1 R56 := powOneStep 5 _ _
def r57_2 : Digits := (encodedSized 8 3 60 0x4980406014ca2808c80d04182832496990d20d10c4682)
theorem p57_2 : PowerClaim 5 F R56 2 r57_2 := by
  exact mulStep 5 F R56 R56 r57_2 (encodedSized 8 3 60 0x2606cb04908069970221b2c96c98c328b21062304c909) R56 7 1 1 2 (by decide) u57 u57 (by decide)
def r57_4 : Digits := (encodedSized 8 3 61 0x37190e26d024349081384164a8028020982e105a2c1413)
theorem p57_4 : PowerClaim 5 F R56 4 r57_4 := by
  exact mulStep 5 F r57_2 r57_2 r57_4 (encodedSized 8 3 58 0x222c80193096e46512e24d30e46920d84e460404c2cc) R56 7 2 2 4 (by decide) p57_2 p57_2 (by decide)
theorem p57_5 : PowerClaim 5 F R56 5 R57 := by
  exact mulStep 5 F r57_4 R56 R57 (encodedSized 8 3 60 0x50411289c71821365b8c028490401b6e00246626d0252) R56 7 4 1 5 (by decide) p57_4 u57 (by decide)
theorem frob57 : FrobClaim 5 F 57 R57 :=
  powerStepAt 5 F R56 R57 56 57 (by decide) frob56 p57_5
def R58 : Digits := (encodedSized 8 3 61 0x261a2886242e460a72468a44c2436e01214d9650252302)
theorem u58 : PowerClaim 5 F R57 1 R57 := powOneStep 5 _ _
def r58_2 : Digits := (encodedSized 8 3 61 0x42132009106108c426192062481c85269a89b612490314)
theorem p58_2 : PowerClaim 5 F R57 2 r58_2 := by
  exact mulStep 5 F R57 R57 r58_2 (encodedSized 8 3 60 0x31120450c1208a02484a21182106536444a391050404c) R57 7 1 1 2 (by decide) u58 u58 (by decide)
def r58_4 : Digits := (encodedSized 8 3 61 0x32dc66071a90c8948ca40c51480461b10825022401a281)
theorem p58_4 : PowerClaim 5 F R57 4 r58_4 := by
  exact mulStep 5 F r58_2 r58_2 r58_4 (encodedSized 8 3 60 0x3108a34414086cb6c869c6232c01017040d26e14ca420) R57 7 2 2 4 (by decide) p58_2 p58_2 (by decide)
theorem p58_5 : PowerClaim 5 F R57 5 R58 := by
  exact mulStep 5 F r58_4 R57 R58 (encodedSized 8 3 60 0x6614e28db66329246110800044408c24086468c0cc702) R57 7 4 1 5 (by decide) p58_4 u58 (by decide)
theorem frob58 : FrobClaim 5 F 58 R58 :=
  powerStepAt 5 F R57 R58 57 58 (by decide) frob57 p58_5
def R59 : Digits := (encodedSized 8 3 61 0x149a88c2c14012d220228852424325b71c6184894824c0)
theorem u59 : PowerClaim 5 F R58 1 R58 := powOneStep 5 _ _
def r59_2 : Digits := (encodedSized 8 3 61 0x428c9184985086800c48a284a48b8da4191124128c30a1)
theorem p59_2 : PowerClaim 5 F R58 2 r59_2 := by
  exact mulStep 5 F R58 R58 r59_2 (encodedSized 8 3 60 0x85b6626c90c131888c0828e321141b8622a26834c348a) R58 7 1 1 2 (by decide) u59 u59 (by decide)
def r59_4 : Digits := (encodedSized 8 3 60 0x2421194640547228424a111089290a6c831b8538c3852)
theorem p59_4 : PowerClaim 5 F R58 4 r59_4 := by
  exact mulStep 5 F r59_2 r59_2 r59_4 (encodedSized 8 3 60 0x31a7215102dc85925411089c0046902c224b243064241) R58 7 2 2 4 (by decide) p59_2 p59_2 (by decide)
theorem p59_5 : PowerClaim 5 F R58 5 R59 := by
  exact mulStep 5 F r59_4 R58 R59 (encodedSized 8 3 59 0x9468b04a8819016632133018118446800e2692459211) R58 7 4 1 5 (by decide) p59_4 u59 (by decide)
theorem frob59 : FrobClaim 5 F 59 R59 :=
  powerStepAt 5 F R58 R59 58 59 (by decide) frob58 p59_5
def R60 : Digits := (encodedSized 8 3 60 0x6802db48062051041904c6a01005212d400b8d9909210)
theorem u60 : PowerClaim 5 F R59 1 R59 := powOneStep 5 _ _
def r60_2 : Digits := (encodedSized 8 3 61 0x365a2e072361c6630a40032a10408440a34e168228a500)
theorem p60_2 : PowerClaim 5 F R59 2 r60_2 := by
  exact mulStep 5 F R59 R59 r60_2 (encodedSized 8 3 60 0x2038034d80822916619190532904616e384101370c300) R59 7 1 1 2 (by decide) u60 u60 (by decide)
def r60_4 : Digits := (encodedSized 8 3 61 0x42dc0025222618a33027138210e26e30e064c64b50c311)
theorem p60_4 : PowerClaim 5 F R59 4 r60_4 := by
  exact mulStep 5 F r60_2 r60_2 r60_4 (encodedSized 8 3 60 0x8845138127132985094840124606d221c9220c2004099) R59 7 2 2 4 (by decide) p60_2 p60_2 (by decide)
theorem p60_5 : PowerClaim 5 F R59 5 R60 := by
  exact mulStep 5 F r60_4 R59 R60 (encodedSized 8 3 60 0x8e406228269991a70888148321b20121a2db29a45c510) R59 7 4 1 5 (by decide) p60_4 u60 (by decide)
theorem frob60 : FrobClaim 5 F 60 R60 :=
  powerStepAt 5 F R59 R60 59 60 (by decide) frob59 p60_5
def R61 : Digits := (Digits.leaf [0, 1])
theorem u61 : PowerClaim 5 F R60 1 R60 := powOneStep 5 _ _
def r61_2 : Digits := (encodedSized 8 3 61 0x48dc61904330430a3136030036804905043028c908a28c)
theorem p61_2 : PowerClaim 5 F R60 2 r61_2 := by
  exact mulStep 5 F R60 R60 r61_2 (encodedSized 8 3 58 0x2164991861410372349300c0914480e35203146884c4) R60 7 1 1 2 (by decide) u61 u61 (by decide)
def r61_4 : Digits := (encodedSized 8 3 61 0x12c489a0018214d964989390b08290029c854600118411)
theorem p61_4 : PowerClaim 5 F R60 4 r61_4 := by
  exact mulStep 5 F r61_2 r61_2 r61_4 (encodedSized 8 3 60 0x2c32498d469344c0e00d86db10120861165c4042e34a0) R60 7 2 2 4 (by decide) p61_2 p61_2 (by decide)
theorem p61_5 : PowerClaim 5 F R60 5 R61 := by
  exact mulStep 5 F r61_4 R60 R61 (encodedSized 8 3 59 0xd889990345c7190da4936617098502983222a3510820) R60 7 4 1 5 (by decide) p61_4 u61 (by decide)
theorem frob61 : FrobClaim 5 F 61 R61 :=
  powerStepAt 5 F R60 R61 60 61 (by decide) frob60 p61_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 3 61 0x289b00386261b0e40219198820232902244998e4481294) (Digits.leaf [1, 0, 2, 1, 2]) (encoded 8 4 0x148844b680200202000208009514601010400000000001001) (encoded 4 3 0x110286c33800000103ab225000c) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 61 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 61 (by decide) (by decide) (by decide) R61 frob61 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 30 at hle
  change d ∣ 61 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor167

namespace Factor168
def F : Digits := (encodedSized 2 3 34 0x27380495d)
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
def R6 : Digits := (encodedSized 2 2 30 0x2ec2d4e9)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 32 0x9e218dc5) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 33 0x17011e1db)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 26 0x254baa2) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 28 0xe2a03f4)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 32 0x9525323d) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 33 0x1f0810030)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 22 0x2c10a0) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 31 0x54abe1c2)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 32 0xb2ad765a) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 33 0x1f68192c8)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 28 0x975fe9c) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 33 0x1eb6070f4)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 32 0xb2a6ecc4) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 32 0x8b67e54d)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 32 0xb2161501) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 31 0x7b4fd085)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 30 0x27ad0624) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 33 0x1cec3ab6d)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 28 0xb21d86c) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 31 0x4bafe720)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 32 0xb067cafd) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 33 0x19e68afb4)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 28 0x9c753c4) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 31 0x71cc7195)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 32 0xb91bd679) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 30 0x2841e1f6)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 28 0xb040f03) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 33 0x1b83c612a)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 26 0x25f07b6) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 2 31 0x6687ca4d)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 32 0xbb68c3a5) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 33 0x1e583a72f)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 28 0xb9123f6) 6 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 33 0x1e1b116a9)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 32 0xb23a2bec) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 33 0x1a2ef1e91)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 32 0xb233cb10) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 2 27 0x7fd827e)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 32 0xbbd33c3b) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 2 32 0xc3edee45)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 20 0xb281d) 6 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 33 0x12c09b4af)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 30 0x2e68b136) 6 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 33 0x100a88153)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 32 0x9c7761ae) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 2 32 0xa437de6f)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 2 32 0x9e21a812) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 2 25 0x194f642)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 2 30 0x25f905b3) 6 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 2 26 0x3091652)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 1 16 0xb93e) 6 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 33 0x16def1184)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 2 18 0x2e680) 6 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (Digits.leaf [0, 1])
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 32 0x9595cb4a) 7 32 33 (by decide) frob32 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 32 0xe8bfe39a) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x1807f8620) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 33 0x17a1e9159) (encoded 2 0 0xa7) (encoded 4 3 0x516405000044555551) (encoded 2 2 0x100000) frob3 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 2 F 11 := by
  refine ⟨coprimeStep 2 11 F R11 (encodedSized 2 3 33 0x1f68192ca) (encodedSized 2 2 31 0x4df6066a) (encoded 2 2 0x3f9520f9) (encoded 4 3 0x40000000000005640010010455441) (encoded 4 3 0x4114541051480004040001000000) frob11 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 33 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 33 (by decide) (by decide) (by decide) R33 frob33 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 16 at hle
  change d ∣ 33 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he11 : d = 11
  · subst d; exact coprime11
  interval_cases d <;> norm_num at *
end Factor168
