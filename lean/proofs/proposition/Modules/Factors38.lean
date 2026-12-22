import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor112
def F : Digits := (encodedSized 16 2 29 0x1103a0396a9300558983447118499)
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
def R2 : Digits := (encodedSized 16 2 28 0x2700912a74999690909116274462)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 2 27 0x7a94457a390213766826a8733a2)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 2 17 0x1a178a0a182053541) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 2 28 0x54559011520aa163994a26722a78)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 10 0x736a398854) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 2 28 0x4342515285a486002735554a1774)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 2 27 0x34786004a692276041721079a53) R1 6 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x4a575288221) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 2 28 0x6471753286422984068616804086)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 2 28 0x53475398a730a4138a0187841393)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 2 27 0x42375861294185a304a48254945) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 2 28 0xaa09a998935029654aa7aa3239a5)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 2 27 0x350800a8794907a283064352429) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 2 28 0x1a01243104632263437609368731)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 2 27 0x940232a53558686a68917046331) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 2 28 0x86338741713993429a9850592263)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 2 27 0x184665a0a4955204101692599a1) R2 6 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 2 27 0x587581548184566513055792700) R2 6 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 2 28 0x9058723a796a1315478198429137)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 2 26 0x88a37650042025543aa1048395)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 2 27 0x31045568308426990242a260551) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 2 28 0x3164443691380770a85779190672)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 2 23 0x996a15543321a655153a435) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 2 28 0x48903559004979a155927a353666)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 2 27 0x70693952a7a41a2906324a127a8) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 2 28 0x882a4a242814671788a287a1a822)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 2 27 0x5408221a979354a791011a71045) R3 6 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 2 27 0x4a28985408819516a95388a1113) R3 6 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 2 28 0x944a22974a601472400846164888)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 2 28 0x162004224a671771396325034353)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 2 27 0x47658941263914a6090765970aa) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 2 28 0x5528425416361129734458355658)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 2 27 0x1073277320181764883588119a5) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 2 28 0x6669418918288438987882973473)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 2 27 0x10a39397a7a9896585674579461) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 2 28 0x420138915408190a5943490a7487)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 2 27 0x3360a03a047726030306113676a) R4 6 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 2 27 0x345438886785861102131535887) R4 6 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 2 26 0x5891a2910803a97801a0941263)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 2 28 0x707a40a879294285301179377057)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 2 27 0x429453124a458641a114217710a) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 2 28 0x3636527880092a54a27821490623)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 2 27 0x564049168649849395205aa850a) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 2 28 0xa98194a21a2122255597901548a6)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 2 27 0x5624924771a091256a585251352) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 2 28 0x4356679247382025741901824152)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 2 27 0x137018608248419a74811095895) R5 6 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 2 27 0x37071519923350550a819a7729a) R5 6 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 2 28 0x6818249531a95a900a87a61022a1)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 2 28 0x154aa2367784827209a428840388)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 2 23 0x3002002740899725475a135) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 2 28 0x97371a318388509159568314a88a)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 2 27 0x192000767156239412035531406) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 2 28 0x27334a911625650246716905a54a)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 2 25 0x1725692307317218540aa2531) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 2 28 0x8259a05777a03252085a94a58672)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 2 27 0x424550a92aa50a5640001825576) R6 6 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 2 25 0x71200a11475a5614865a96623) R6 6 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 2 28 0x8503202977a6683864409084a644)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 2 28 0x8098872794756589027183838941)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 2 27 0x355aaa988465584152676760a30) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 2 28 0x55194866275a2008320304432766)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 2 27 0x92a3088a0789577868567579628) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 2 28 0x6709650753441264666354335a50)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 2 27 0x870676811359427a1693a155908) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 2 28 0xa2635098995a0838015090a313a4)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 2 27 0x341a3a476a9905a708779002132) R7 6 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 2 27 0x5a841aa962148313652354a39a0) R7 6 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 2 28 0x81131466837a961a9109744800a9)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 2 28 0x91401961589435a078850231495a)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 2 27 0x95910904554923a983908385a68) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 2 28 0x4743689493566aa323a3514a9297)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 2 27 0x434348a592a9265995967038813) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 2 28 0x4279838494557770146153076032)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 2 27 0xa0130745635412125872578a9a9) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 2 28 0x1a903a39a431808963a04a995118)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 2 27 0x50538535829563924a3465a9292) R8 6 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 2 27 0x80118a350225a81505558836045) R8 6 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 2 28 0xa69636186a282901537a20a95561)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 2 27 0x67263268a8aa95a031420071694)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 2 27 0x97a297899928906a29a12720080) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 2 28 0x2654968930a04490a725a2154318)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 2 25 0x343053794765a1298a1119a77) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 2 28 0x6057484480162640234355102153)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 2 27 0x51396a61585496809199189a394) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 2 28 0x7203373935489342248573752875)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 2 27 0x388170121379a676a5544952579) R9 6 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 2 27 0x109264111564a34a3777406a770) R9 6 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 2 28 0x8622498a06897732022195693002)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 2 28 0x3988a00505645a12075321585a50)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 2 27 0x199740299824068614027973685) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 2 28 0xa7a03298a54344178313788a7849)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 2 27 0x917467968a0117925175326233a) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 2 28 0x8a85a1a369968a6a4997794882a8)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 2 27 0x184046808a921a069125a989745) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 2 28 0x8565971044069372250a1026643a)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 2 27 0x98048a80318aa4426719a050596) R10 6 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 2 27 0x37148019301364819196a334007) R10 6 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 2 28 0x3a5039553a63210982a18310a462)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 2 28 0xa977aa733352a318154766310481)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 2 27 0x9a34129204344138338465a0a04) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 2 27 0x6a2871392058390277651037032)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 2 27 0x139130655063983684720a14546) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 2 28 0x5941a33061613673875056994996)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 2 26 0x429a8a90558332143442562661) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 2 28 0x436145a60220017303a714831933)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 2 27 0x3a1623442140a4a545566304180) R11 6 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 2 27 0xa53393aa1257782686209313929) R11 6 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 2 28 0x9855a7704202a6608a17577666a5)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 2 28 0x74146811388a43a7496067617166)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 2 27 0x97254110022118301222a181311) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 2 28 0xa089a201948312a1189014938863)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 2 27 0x571499532014368a74697639200) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 2 28 0x21305a026833a4587aa32303910a)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 2 27 0x8442853970557843364a9647652) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 2 28 0x62032126905094904583a6478796)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 2 27 0x4023836562a9311268070483228) R12 6 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 2 27 0x74279a2632a785198030a580792) R12 6 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 2 28 0x39a46a6345a10784280735424727)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 2 28 0x22051a047922a186942847a8aa9a)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 2 27 0x483105597a95328a0a060894369) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 2 28 0x8713913775997962a09053830219)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 2 27 0x44088706032816a20a00a037604) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 2 28 0x823755264840a78150052398782a)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 2 27 0x6069298a2a1234637147567154a) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 2 28 0x97598341837a65471a487009283a)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 2 27 0x91720157205989a243a5903a9aa) R13 6 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 2 27 0x4a4960800371777916179072296) R13 6 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 2 28 0x951644834099542286a8936021a7)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 2 28 0x524841673a3269024781645270aa)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 2 27 0x9184149706a20aa5a1853a95458) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 2 28 0x5212a41a87845950265612741835)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 2 27 0x365522730627539470507349942) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 2 28 0x648a3a30203421781a0064a24180)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 2 27 0x4328631232a764aa30770a61a6a) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 2 28 0x74a729872232a31238730189347a)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 2 27 0x31196aa8a17a716580670477945) R14 6 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 2 27 0xaa5185962315898988746151627) R14 6 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 2 28 0x8370a11804139123a958595175aa)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 2 28 0x23063876014111274094333a7237)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 2 27 0x491654801a678a8a06a17185a21) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 2 28 0xa930885a2660021a583437304941)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 2 27 0x481065856365a93a36a1a375a59) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 2 28 0x474093a7719619a2789670172331)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 2 27 0x288403a601897a41a0206576228) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 2 28 0x865154845588a5a6084058140455)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 2 27 0x5780665a0a5067271216a232132) R15 6 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 2 27 0x6069aa823386a08709785a43584) R15 6 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 2 28 0x5608295020aa676686127384540a)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 2 28 0x6988807948170502745002115231)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 2 27 0x965a3924093629346a12a735560) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 2 28 0x841407082a367a19a29099855217)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 2 27 0x366599721165a7996a467a63603) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 2 28 0x858770818758276a536171042491)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 2 27 0x9377402486855698997011326a4) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 2 28 0xaa16123838019443092493133905)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 2 27 0x955634341a748aaa16246732802) R16 6 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 2 27 0x38111a27446a419335808038362) R16 6 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 2 28 0x890484453615629a835727369699)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 2 28 0x2a567091905a735576a54274aa69)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 2 27 0x3214a400697081821a2817467a4) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 2 28 0x295a549150824a21079a3a98a561)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 2 27 0x4376890795363566266030a7704) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 2 28 0x9a5031a9274670a69893312319a0)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 2 27 0xa3a1743a52651943319538a4426) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 2 28 0x2914180008a92002508a65849666)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 2 27 0x4038955470178334997a8a86303) R17 6 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 2 27 0xa310766a087812a681413343902) R17 6 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 2 28 0x1478110321791026a3049415a707)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 2 27 0x17995a0421621762906822600a9)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 2 27 0x9313a07429144602a6220394048) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 2 28 0x4590946760120427a724251a84a4)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 2 25 0x12aa40260a692595451996430) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 2 28 0x27a8106a96609277243748882742)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 2 27 0xa07580039aa0872552102668a05) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 2 28 0x28299421811637a7929120227332)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 2 27 0x42a795391370294763a7155150a) R18 6 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 2 27 0x5006248a3447040940914283450) R18 6 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 2 28 0xa84981179690974039a097414516)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 2 28 0xa7234031485688715461635386a5)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 2 27 0x171250138605131427487386450) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 2 28 0x4a6574673760a82268991584a24a)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 2 27 0x175341033945821612515a87799) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 2 28 0x957164662062a5a1882405439342)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 2 27 0x40812463616531286933465a70a) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 2 28 0x770194562770386a401aa440159a)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 2 27 0x49a0138877251a82967256171a3) R19 6 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 2 27 0x765371790648417744351475611) R19 6 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 2 28 0x2a67a142025905a75130a3a19997)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 2 28 0x8a57498860443495484598400585)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 2 27 0x157360053837642a4334a853a81) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 2 28 0x530444445326a784117a74996a30)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 2 27 0x987233598351280045386980474) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 2 27 0xa89748835702696078551537193)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 2 27 0x6920824883618a5851255480057) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 2 28 0xa5176133644885a81aa297178385)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 2 25 0x1589849a11620580973114819) R20 6 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 2 27 0x18549893a617a5a7861543a9565) R20 6 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 2 28 0x745024645366a9666878a2726024)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 2 28 0x8021976a6974230a55168a777659)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 2 27 0x430497999921a429381a8772a92) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 2 27 0x58373821a6258186569707a2045)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 2 27 0x9283515387192a52279a905a066) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 2 28 0x4927a84758508268848093125510)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 2 26 0xa1545a864115004546884a769a) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 2 28 0x5555aa54151803656a2967285160)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 2 27 0x5183070204949a1200694781830) R21 6 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 2 27 0xa67014082a27945252553155102) R21 6 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 2 28 0x1a12848470409168a452229a5559)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 2 28 0x5a4220700783a3a865326727260a)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 2 27 0x57213469564784050047a07a068) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 2 28 0x7967474212483624596223894806)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 2 27 0x39a449452666592882321598138) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 2 28 0x18309a05246583a4706058951707)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 2 27 0x595a26a86358297aa59282a8188) R22 6 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 2 28 0x6689179224922130301952953944)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 2 27 0x14014a054a5996196657a417785) R22 6 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 2 27 0x929191796880603647105a83752) R22 6 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 2 28 0x38a6269455778952835143691aa8)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 2 28 0x60584124035855093285422489a7)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 2 27 0x18648084a966a41213482603887) R23 6 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 2 28 0x4634311100795533859532381534)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 2 27 0x388264745474541856943132695) R23 6 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 2 27 0xa685aa639351247022916958749)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 2 27 0x49301505785648261260419a533) R23 6 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 2 28 0x2a35a855766a1a21973041971131)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 2 25 0x19066712111327a2520591904) R23 6 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 2 27 0x260a7892682581981395475a065) R23 6 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 2 28 0x6713825242842528800238297741)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 2 28 0x83769740771095520814a3180360)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 2 27 0x968750a8615a7070a04566531a1) R24 6 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 2 28 0x8a133321313a1458799a22054309)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 2 27 0x965746a63a21584282a0645781a) R24 6 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 2 28 0x1974092684302293674532360a76)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 2 27 0x2450a672763444161a5525a2680) R24 6 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 2 28 0x362059aa8a849218180967468331)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 2 27 0x16197468586119262aa591214aa) R24 6 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 2 27 0x9075471a31542142607a0435952) R24 6 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 2 28 0xa779aa71647298a5153047586691)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 2 28 0x46945812a719666a3666a3a63440)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 2 27 0x3426356a370a69768999a857445) R25 6 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 2 28 0xa28546375633616953373545a659)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 2 27 0x5aa574a104607aa08a364a0869a) R25 6 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 2 28 0x31916826772a76738937624a3081)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 2 27 0x50696612a8931a351a719026447) R25 6 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 2 28 0x5320885792512928846684316156)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 2 27 0x983500a991a06600087207a7938) R25 6 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 2 27 0x814410aa069334960526647a793) R25 6 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 2 28 0x357153314322463463a92718a056)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 2 28 0x374017614a977269a546022a27a2)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 2 27 0x176596a2703953816241581a116) R26 6 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 2 28 0x38aa24386814a058470077507177)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 2 27 0x9070948818331a0a55551658747) R26 6 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 2 28 0x4697147243034157543352923279)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 2 27 0x857200a381752180471a42a7a61) R26 6 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 2 27 0x1755151191635361753349aa592)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 2 27 0x5aa7994a6643733a33637410a3a) R26 6 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 2 26 0xa1689474930a57681698518192) R26 6 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (Digits.leaf [0, 1])
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 2 28 0x1896387472344479a43113527a91)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 2 27 0x9a23aa9776355880a181a23243a) R27 6 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 2 28 0x49820813285909117902076321a7)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 2 27 0x14199a62a1042aaa31104015743) R27 6 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 2 28 0x3a72824a78304a61858489643298)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 2 27 0x127499815806247224594035975) R27 6 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 2 28 0x68171297225a0899338708590a44)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 2 27 0x9731382034869396a472aa50043) R27 6 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 2 27 0x7357806a457022a61497991367a) R27 6 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 2 28 0x9a0166200736a29a971030343565) (encoded 16 1 0x91a846a1226) (encoded 32 3 0x12248f8bb7776f758637bbfab3b4a0dc7a97bb98918045) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 2 28 0x2700912a74999690909116274452) (encodedSized 16 2 28 0x4551980a33687576985180a4310a) (encoded 16 2 0x884930199833465127a67127317) (encoded 16 3 0x500b00e000000300000000020400000d320230c0f8a74119224) (encoded 32 3 0x430006201800120d181406431e59a50601404724040000d00000180000000000000) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 11 F 4 := by
  refine ⟨coprimeStep 11 4 F R4 (encodedSized 16 2 28 0x9058723a796a1315478198429127) (encodedSized 16 2 28 0xa02109994423227a96a806440a66) (encoded 16 2 0x2942904959098745677040144a7) (encoded 16 3 0x100000000020000000300000000030202630000530040000048692) (encoded 32 3 0x20053882760a220046c398c7004665b2ce8080600400030ca08002180862050000000) frob4 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 11 F 7 := by
  refine ⟨coprimeStep 11 7 F R7 (encodedSized 16 2 28 0x6818249531a95a900a87a6102291) (encodedSized 16 2 28 0x54920720a9526866332595420277) (encoded 16 2 0x81233473222a694376659978318) (encoded 32 3 0x80000000000000002000000010000951048cc153d515a2169b9444520d58026) (encoded 32 3 0x8a848169030c27464f8340cd2d0d5803000000000000000000000000000000000400) frob7 (by decide) (by decide)⟩
theorem coprime14 : FrobCoprime 11 F 14 := by
  refine ⟨coprimeStep 11 14 F R14 (encodedSized 16 2 28 0x39a46a6345a10784280735424717) (encodedSized 16 2 28 0x6404831959269110916287a02188) (encoded 16 2 0x744719141117194945148a99210) (encoded 32 3 0x800000000200f131900000986bcef094201b10b00000) (encoded 32 3 0x4a8209aa0a90c427142220a0010b19432010000000641400000000000100000010a5) frob14 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 28 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 28 (by decide) (by decide) (by decide) R28 frob28 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 14 at hle
  change d ∣ 28 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he7 : d = 7
  · subst d; exact coprime7
  by_cases he14 : d = 14
  · subst d; exact coprime14
  interval_cases d <;> norm_num at *
end Factor112

namespace Factor113
def F : Digits := (encodedSized 16 3 38 0x14a2715208482539812076662669938405270a)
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
def R2 : Digits := (encodedSized 16 3 37 0x99778398300913409789784a1556281348406)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 3 37 0x50067767153555073a084a83a337836538335)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (Digits.leaf [5, 3, 5, 6, 3, 6, 7, 1]) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 3 37 0x352594595234544767854a050440388079117)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x528a2798617) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 3 37 0x132301229935691686a031317877680a1a351)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 3 36 0x954aa8049316171972592691781720469427) R1 7 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x1a754449206) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 3 37 0x5754a4973845901a4a45834357561a6312645)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 3 37 0x1aa88674873491810781059875a7061777a89)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 3 36 0x431170087a597a74773068aa6a5a53661486) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 3 37 0x4332a9763723012a5603678928930090604a7)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 3 36 0x152208159a79585975258193216461953193) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 3 37 0x603434723046a38835a098019626a82a25704)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 3 36 0x372aa2110064441473869168720782167866) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 3 37 0x66145472241877744190216a7619527a58212)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 3 36 0x3aa1a6712368a32969224216038880472218) R2 7 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 3 36 0xa28253253600423458633242a63775465394) R2 7 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 3 37 0x9a65887473073123a37774693065999119389)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 3 37 0x9721074557a61585448221082122064777a63)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 3 36 0x3320282385705630556358676515873990a0) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 3 37 0x2317911425aa2676904387396394698675950)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 3 36 0x401191448182679428323a191570246a4422) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 3 37 0x332338a5a23397a07213181262a857a213877)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 3 36 0xa024324301083a17aa141631863964219347) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 3 37 0x2211454660a70551186213151176671166a28)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 3 36 0x943406522066605778a657978296a3790233) R3 7 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 3 36 0xa64043151147899098487799553655987aa2) R3 7 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 3 37 0x85956227768675494785a90a8436815637191)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 3 37 0x249216553294746526084977182a633425538)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 3 36 0x4a7896022086547128a00390a69989484324) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 3 36 0x4a85605808855829034a45450224a5392a14)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 3 36 0x4012091001004099a4447887788768364786) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 3 37 0x3791961529295369892768578169861823908)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 3 35 0x3821857634796192a383684887a45437035) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 3 37 0x86859488507a0854997224962a4a098108516)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 3 36 0x960a136747282a8257042815382154185518) R4 7 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 3 36 0x60a6831a90312683023693447700a6531a72) R4 7 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 3 37 0x4701772aa059aa456a8695609050996116069)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 3 37 0x8a450a9011a682453815058a04a549247a0a2)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 3 36 0x9021869124746847935a4450667318321131) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 3 37 0x2438238468a29aa45645a5334329a86a6a994)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 3 36 0x93774448aa61453378192795765651a36820) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 3 37 0x38351a6224887a4477675102a944765848175)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 3 36 0x50110019387a3366aa78078861a379491261) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 3 37 0x537903299105aa704168857891a5371465046)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 3 36 0x91aa03240771735140233393526a43995603) R5 7 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 3 36 0x7a6a6a451270281081918264998696194133) R5 7 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 3 37 0x7a55835187a7743aa5339145193389270546a)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 3 37 0x75a7597a5370196182a881504270396291471)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 3 36 0x5399214607792104a4243936627794125298) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 3 37 0x3a07aaa2aa36a61a9053250806059a8916830)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 3 36 0x56367a95709403a332939990502773871a0a) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 3 37 0xa745936523a7030610828587769752685896a)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 3 36 0x128a0460428928a88305114a53023505a01a) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 3 37 0x5382314957344804a06a332a3145275227554)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 3 36 0x144a6a3136a75a2016918903a01a97867863) R6 7 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 3 36 0x90714735a2a08184390876a1a9819a820037) R6 7 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 3 37 0x79118422408a140803481950039477675a856)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 3 37 0x6026a78415158208844975a61aa4905824427)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 3 36 0x5a344515463a6714984441767174a140a736) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 3 37 0xa606918aa23a8275114503472864746128146)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 3 36 0x3a979a660787a881666676a7558604681391) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 3 37 0x987a457266a378325304a17542a6260349647)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 3 36 0x4567885774575518949a7503751157074652) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 3 37 0x78290489a0227429957334a28597460431595)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 3 36 0x471150126329140374a27467a59a72844480) R7 7 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 3 36 0x57769462628469932470597aa6a954066560) R7 7 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 3 37 0x3023a877317922a6a2676480a569300200162)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 3 37 0x4a7a450272705972964aa53a2184480621051)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 3 36 0x576521977866565595115999054338106809) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 3 37 0x270a32a01753a702912253a59202635560457)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 3 36 0x55932a95a46a620593386a52536393258a66) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 3 37 0x46036588a1063471567996074903133319694)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 3 36 0x302a9578926aa224151382635460559559a6) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 3 37 0x8069a696155054557a9148928622104a5441a)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 3 36 0x56674063561871122a47211a50612a898965) R8 7 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 3 36 0x12a81500360636285007aa51597449769358) R8 7 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 3 37 0x3942a04571760a567748a6121366754849844)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 3 37 0x6a50023581841a72127668420959a07141192)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 3 36 0x980884374749640600306a692120926a1279) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 3 37 0x398766a48790323831624804124a810247408)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 3 36 0x3962618437334933024a3a68284624385284) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 3 37 0x376a0151852a84657266a9a09500022076632)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 3 36 0x9297565741448a3391054a747a315675a2a8) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 3 37 0xa1118057a9862a780556190434421487512a0)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 3 36 0x9646425171339a736a08085a368646177797) R9 7 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 3 36 0x8447846488177901a7408a31a77397692564) R9 7 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 3 37 0x8549459151688820903507262a083a0226a23)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 3 37 0x6aa08997a0703847591284687957462713337)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 3 36 0x979461953798643a159746567983a6a49342) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 3 37 0x77267778949668199614183695728a1368928)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 3 36 0x39055013609a37a73356744102a955864143) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 3 37 0x620605a849061436a2a55239718658054a4a0)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 3 36 0xa08412731aa8787296578859119401a59231) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 3 37 0x14a710a0a06388a17a3a22834860515499011)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 3 36 0x3130469790a3475985254a43663087a74611) R10 7 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 3 36 0x3946a0a45a8a751a8222a81207243062825a) R10 7 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 3 37 0xa8a19925918889a3154948aa513a207020453)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 3 36 0x4694078393791890549896520065107548a6)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 3 36 0x90a590400a3aa43637325877242801547098) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 3 37 0x8a5924a2247399895272a7847253259275455)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 3 34 0x5610600651930a47045557504614198962) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 3 37 0x14700014691281a1673a3537478296a967708)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 3 36 0x974675661504896889016573207645021784) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 3 37 0x27a3101a20786a16248853a686a528a5aa90a)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 3 36 0x1449285a0380880620009a743914a541a301) R11 7 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 3 36 0x52a648645437352037772142144803618776) R11 7 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 3 37 0x31a079694aa12708038895605742841690883)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 3 36 0x6a927637867221496694841345896a809616)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 3 36 0x124a767a780204a861075085767515412248) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 3 37 0x5a318585827594aa9155519a93a6490530800)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 3 34 0x39a239160855531986481425a32621a2a8) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 3 37 0x6aaa553994a6221952666a25922966a917a30)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 3 36 0x66a5a543142706050613810035729630a830) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 3 37 0x6727830471404512738a28342842434392719)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 3 36 0x39048275495a4398515663a54a11a2600619) R12 7 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 3 36 0x5a20aa45aa14393843439249645a57991949) R12 7 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 3 37 0x8596a223380a8105201199aa747864390730a)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 3 37 0x42387649046208848a46211a71897360762a3)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 3 36 0x933455301674a20666139319a80230267265) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 3 37 0xa83159653824011137a391380aa2987886204)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 3 36 0x5759612570424288306562341a9422026966) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 3 37 0x3519650903260490930421659a42030968535)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 3 36 0x82708a8386207882aa63420296468a67a644) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 3 37 0x32a8599749073652178a7a64547673839a482)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 3 36 0x9594355515621a120486aa91635a8249840a) R13 7 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 3 36 0x96387a59606964775122492a61a754555544) R13 7 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 3 37 0x46a57148146253053351305628a3673949294)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 3 37 0x9328741393814234063229602280a67200081)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 3 36 0x9026770111978a392883302a88a3a4354680) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 3 37 0x8a6341230172589266211a72363002495511a)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 3 36 0x4574a2a72473309a97602029006a63596079) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 3 37 0x7a8982628612939119643467a031272416875)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 3 36 0x978659926126368575876a66299920242784) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 3 37 0x9937202130a626366144685827a9376837178)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 3 36 0x5a17a244a728564a78417582a1567a369635) R14 7 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 3 36 0x65473254279178a81a080aa3824439a49851) R14 7 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 3 37 0x3808083675303a504546617447a7162781473)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 3 37 0x167037860aa005735a0a08a46819964009452)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 3 36 0x569a6314339148a9240071922048482a97a8) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 3 37 0x829124507848a2020aa93270a10581a232723)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 3 36 0x1883607758a708758766969824650159734a) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 3 37 0x5463613503581a591805a9087436014052987)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 3 36 0xa585119a1a387270409aa5713226079a9a66) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 3 37 0x471850a13144a12044665936444a276191aa1)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 3 36 0x360164921475475276661aa76a6648159187) R15 7 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 3 36 0x5a711a20119106a29982423626114953082a) R15 7 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 3 37 0x8165239808740867116118892489820a52059)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 3 37 0x35705158a4095867157764624849a17520545)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 3 36 0x913818893794529417187750a77515235367) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 3 36 0xa03822455941542836781141112396322574)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 3 36 0x951943529368a79366791310065393628101) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 3 36 0xa454408336888a4a67651036805393992680)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 3 35 0x8412a69289417070112041951425752373a) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 3 37 0x62287a2441637a40235113238a18367673404)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 3 34 0x1a075a98983518859083671713824a3104) R16 7 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 3 36 0x742486830073878426982a075588994636a8) R16 7 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 3 37 0x542253127962a6734a586191189a57077479a)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 3 37 0x87a1785638563191306992422097056845878)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 3 36 0x92a39371239598750a623648a27494811054) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 3 37 0x7114a717505814972535217957193829928aa)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 3 36 0x9a283504380320965a220980642454070381) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 3 37 0x55928222579a42380997986634aa475878674)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 3 36 0x10875054053a8969a95892878311258948a2) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 3 37 0x22a49444a2939a26a30726554369a51201398)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 3 36 0x35a356738335771992923792993820093483) R17 7 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 3 36 0x5989357088429226aa28651387aa33892794) R17 7 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 3 37 0x2587996a27374263a0148944175970321446a)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 3 36 0x4943249a04898689a70a097a34a147787026)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 3 36 0x364953636875735a6338488aa53a60566195) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 3 37 0x59039219933684a1295941938a65691988136)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 3 34 0x5893a9891333a1033a80750697a5a53713) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 3 37 0x3242782752a78553143731771498a59016012)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 3 36 0x3925a733283119a25134465941085a270a58) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 3 37 0x71a4a58066604311246a8964776204065a794)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 3 36 0x99143a97201a04891438126711673118a650) R18 7 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 3 36 0x2338807543685595a064a262629300876013) R18 7 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 3 37 0x27763101a586528999a01668a88673746782a)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 3 37 0x37772843640807a58843980422014a79a924a)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 3 36 0x4411a093579035273552a262415487290459) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 3 37 0x244384a95506789a00737a3a6227a90481a98)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 3 36 0x96a06226a09a733398497a97729761394367) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 3 36 0xa18981369931304838479a21183684a10608)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 3 36 0x42759347687a94a079508121003170466955) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 3 37 0x2147761953547aa81373895218aa982038081)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 3 34 0x15a5669780014258019775950445074283) R19 7 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 3 36 0x4752677783164245121265aa814727227040) R19 7 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 3 37 0x8387156275610a3a589960918364326190264)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 3 37 0x9035175554126780681a651048218a811a280)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 3 36 0x4105783aa27214515932646331647730871a) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 3 37 0x42452981927772157762064a2190923034995)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 3 36 0x4617401953557475581320123a3591061295) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 3 37 0xa88a215795084432131909332946894871a97)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 3 36 0x803403197833603209427962018322284181) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 3 37 0x3722a398418370999060956a021a1a7169170)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 3 36 0x128a10141948432912508347109741086926) R20 7 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 3 36 0x603639592a46430a1593431398544aa66624) R20 7 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 3 37 0x308694a922a326083528122084631385a3592)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 3 37 0x6a27581a30198789412233779541425479009)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 3 36 0x91a476633006a24431a7a656179508469974) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 3 37 0x299680850345448004399a233a835a82108a4)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 3 36 0x39355563254499218342700253948a1678a0) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 3 37 0x54aa812941a42826449aa43485509a7800940)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 3 36 0x539814447765221376948483034670968666) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 3 37 0xa888246308785644861382aa31841856700a6)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 3 36 0x3679048912723813092a6286a72a1024a4a6) R21 7 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 3 36 0x3582748aa7169a6492388734865889979aa0) R21 7 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 3 37 0x2861a2a7404a87259925985734882308a9328)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 3 37 0x922aa79a22484620510429a23262660190978)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 3 36 0x9833890583774060285479385354a1490244) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 3 36 0x8a188a65439343657a9957041434227a9942)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 3 36 0x498392925707321827aaa305383a80944924) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 3 37 0x64316306757aa227033045239261587a61180)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 3 35 0x20345057a05a24510a3a30590913a546847) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 3 37 0x9442a2294873a94526a210552132344a74473)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 3 36 0x33a412229584896a16a722179348625aa573) R22 7 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 3 36 0x53086a80a3112922064254178739a7994852) R22 7 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 3 37 0x6aa5789a310a02919a70784982807569aa078)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 3 37 0x922aa10229003a46349607010a114a59812a2)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 3 36 0x4567a82307709425023589a51708491a7004) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 3 37 0x2961022a70376103a097412625a32518999a5)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 3 36 0x4983942474a945667599241925016662a731) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 3 36 0x407116621281135447891853477919997761)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 3 36 0x4764a950025027065a0aa96aa85565511145) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 3 37 0x82527225295268100699a2086545446183033)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 3 34 0x529869490103a337007512646a01140822) R23 7 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 3 36 0x548431556472865161321a486630a181a5a6) R23 7 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 3 37 0x32103693923968436565193277957a5715402)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 3 37 0x6255597113971592540047269174391044472)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 3 36 0x390a7a4475789582646587a1496830508554) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 3 37 0x9653a7a3551a8025694038739651097761656)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 3 36 0x318a668916887a7946046370554052a73aa2) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 3 37 0x6a20673922736aa3a874012303239725a2181)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 3 36 0xa9083369855198519109276872333a166738) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 3 37 0x7590773917a1995965125262228365209a361)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 3 36 0x3939444488936373864a6880257099318310) R24 7 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 3 36 0x994722285753883a9300654a6a2a82aa3605) R24 7 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 3 35 0xa614a45978aa52272929399765432147963)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 3 37 0x298104a37682268790923aa051a604820a967)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 3 36 0x9958a00a9910774244991838427a71565363) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 3 37 0x936023981450011a0601418043a59a4a79213)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 3 36 0x494131980a5253aa39948516019498371259) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 3 36 0x28388576357a94433698a373943677a18781)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 3 36 0x57a52a2a457a6857a569823475a591623066) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 3 37 0x67649a26942331831a9307003855078337056)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 3 34 0x45527095a849383484887506a1634aa105) R25 7 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 3 36 0x753a7a244072455a4524339624388a267a72) R25 7 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 3 37 0x450521a85878511a909949a68652794067a61)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 3 37 0x86173583a854a0473806939396638952a7997)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 2 32 0x160808412a2aa8091a98115a45555469) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 3 37 0x21437228815297aa7a3175818a40717716014)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 3 36 0x9582587205481a5a0615926581a83292267a) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 3 37 0x7667112183978603400a513145666118503a1)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 3 34 0x983884719426129a160a5580194a1a2550) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 3 37 0x409a1404a03455940aa92605a227616466703)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 3 36 0x591059712551718254263482a19117408322) R26 7 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 3 34 0x7773720a80a48147379100a383888225a3) R26 7 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (encodedSized 16 3 37 0x71202a690253aa3a4862069026a7750492271)
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 3 36 0x3464929581827811a5860525243725097293)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 3 36 0x595883461531aa8544954970979a515aa482) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 3 37 0x6582783017204551a45943521a12474a2264a)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 3 34 0x9aa28363a3237622a828107559426a5851) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 3 37 0x46790212a17a74a0295572060511193116362)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 3 36 0x29123291017598245a51341018662a888483) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 3 37 0xa79a9a92a35aa2aa80a6975407a84a55a2678)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 3 36 0x567365268178509a4989274a001609a07854) R27 7 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 3 36 0x76aa65614999922730126a00704790635174) R27 7 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
def R29 : Digits := (encodedSized 16 3 37 0x1395016553671a97496aa94920a291a187175)
theorem u29 : PowerClaim 11 F R28 1 R28 := powOneStep 11 _ _
def r29_2 : Digits := (encodedSized 16 3 36 0x659917137a0a99899a46a594486533aa626a)
theorem p29_2 : PowerClaim 11 F R28 2 r29_2 := by
  exact mulStep 11 F R28 R28 r29_2 (encodedSized 16 3 36 0x553995a27036657730996475532521972139) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 16 3 37 0x5971a862a728555a77802a849206505063265)
theorem p29_4 : PowerClaim 11 F R28 4 r29_4 := by
  exact mulStep 11 F r29_2 r29_2 r29_4 (encodedSized 16 3 34 0x34a22192804951441987a4583624134974) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 16 3 37 0x547533a74764532274301533098619a9a1324)
theorem p29_5 : PowerClaim 11 F R28 5 r29_5 := by
  exact mulStep 11 F r29_4 R28 r29_5 (encodedSized 16 3 36 0x256989264150011aa2215a35673026a5685a) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 16 3 37 0x951274132608468a147a2552248318489262a)
theorem p29_10 : PowerClaim 11 F R28 10 r29_10 := by
  exact mulStep 11 F r29_5 r29_5 r29_10 (encodedSized 16 3 36 0x36a0850046a795a04a034313890783644285) R28 7 5 5 10 (by decide) p29_5 p29_5 (by decide)
theorem p29_11 : PowerClaim 11 F R28 11 R29 := by
  exact mulStep 11 F r29_10 R28 R29 (encodedSized 16 3 36 0x811613564736617410049a77a022a5292316) R28 7 10 1 11 (by decide) p29_10 u29 (by decide)
theorem frob29 : FrobClaim 11 F 29 R29 :=
  powerStepAt 11 F R28 R29 28 29 (by decide) frob28 p29_11
def R30 : Digits := (encodedSized 16 3 37 0x4373241094294a7143348723a20a480383084)
theorem u30 : PowerClaim 11 F R29 1 R29 := powOneStep 11 _ _
def r30_2 : Digits := (encodedSized 16 3 37 0x880967067aa087802833570730694a0594550)
theorem p30_2 : PowerClaim 11 F R29 2 r30_2 := by
  exact mulStep 11 F R29 R29 r30_2 (encodedSized 16 3 36 0x1296802a9438602a1115a5636266a7779218) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 16 3 37 0x1a439986a6577889762a311012476a80a3293)
theorem p30_4 : PowerClaim 11 F R29 4 r30_4 := by
  exact mulStep 11 F r30_2 r30_2 r30_4 (encodedSized 16 3 36 0x9421267a6504a11913a40150140319a80993) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 16 3 37 0x13064887406296440840397a88372337165a9)
theorem p30_5 : PowerClaim 11 F R29 5 r30_5 := by
  exact mulStep 11 F r30_4 R29 r30_5 (encodedSized 16 3 36 0x198801288a138397127079164500131858a5) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 16 3 37 0x97220a3481626943a59963017064764a43382)
theorem p30_10 : PowerClaim 11 F R29 10 r30_10 := by
  exact mulStep 11 F r30_5 r30_5 r30_10 (encodedSized 16 3 36 0x1224848232a6386883846784652738356849) R29 7 5 5 10 (by decide) p30_5 p30_5 (by decide)
theorem p30_11 : PowerClaim 11 F R29 11 R30 := by
  exact mulStep 11 F r30_10 R29 R30 (encodedSized 16 3 36 0x99081193a70720a4333686894593507a7695) R29 7 10 1 11 (by decide) p30_10 u30 (by decide)
theorem frob30 : FrobClaim 11 F 30 R30 :=
  powerStepAt 11 F R29 R30 29 30 (by decide) frob29 p30_11
def R31 : Digits := (encodedSized 16 3 37 0x6780a09674895916372977659370934644836)
theorem u31 : PowerClaim 11 F R30 1 R30 := powOneStep 11 _ _
def r31_2 : Digits := (encodedSized 16 3 37 0x2271742276816277a5698a0305a476790597a)
theorem p31_2 : PowerClaim 11 F R30 2 r31_2 := by
  exact mulStep 11 F R30 R30 r31_2 (encodedSized 16 3 36 0x54a9380686a5942208941a107a5a6090a295) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 16 3 37 0x898058a8270583488065a7781161559894690)
theorem p31_4 : PowerClaim 11 F R30 4 r31_4 := by
  exact mulStep 11 F r31_2 r31_2 r31_4 (encodedSized 16 3 36 0x4328622963a41366897271310a43a285311a) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_5 : Digits := (encodedSized 16 3 37 0x4848501246465319221a5860049648982a670)
theorem p31_5 : PowerClaim 11 F R30 5 r31_5 := by
  exact mulStep 11 F r31_4 R30 r31_5 (encodedSized 16 3 36 0xa9180a427a45166909057087438002007940) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
def r31_10 : Digits := (encodedSized 16 3 37 0x895993318132a3a0549839157857603208815)
theorem p31_10 : PowerClaim 11 F R30 10 r31_10 := by
  exact mulStep 11 F r31_5 r31_5 r31_10 (encodedSized 16 3 36 0x502084a462341a9664971873083357677515) R30 7 5 5 10 (by decide) p31_5 p31_5 (by decide)
theorem p31_11 : PowerClaim 11 F R30 11 R31 := by
  exact mulStep 11 F r31_10 R30 R31 (encodedSized 16 3 36 0xa9067604739a353018185713434393817238) R30 7 10 1 11 (by decide) p31_10 u31 (by decide)
theorem frob31 : FrobClaim 11 F 31 R31 :=
  powerStepAt 11 F R30 R31 30 31 (by decide) frob30 p31_11
def R32 : Digits := (encodedSized 16 3 37 0x2aa2a29633594651521658aa8982029493237)
theorem u32 : PowerClaim 11 F R31 1 R31 := powOneStep 11 _ _
def r32_2 : Digits := (encodedSized 16 3 37 0x2508a6999229aa595a7738153101388885a61)
theorem p32_2 : PowerClaim 11 F R31 2 r32_2 := by
  exact mulStep 11 F R31 R31 r32_2 (encodedSized 16 3 36 0x3631775425448a4033a8747a944546773139) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 16 3 37 0x46738907218492a7242297914960499612149)
theorem p32_4 : PowerClaim 11 F R31 4 r32_4 := by
  exact mulStep 11 F r32_2 r32_2 r32_4 (encodedSized 16 3 36 0x44296753161a3760407a21946a5660aa8138) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_5 : Digits := (encodedSized 16 3 37 0x6913946733a168a585697838a2605a00850a7)
theorem p32_5 : PowerClaim 11 F R31 5 r32_5 := by
  exact mulStep 11 F r32_4 R31 r32_5 (encodedSized 16 3 36 0x214809a16280a947311010126861a3483a38) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
def r32_10 : Digits := (encodedSized 16 3 37 0x2637191a058453839a291a505030960722550)
theorem p32_10 : PowerClaim 11 F R31 10 r32_10 := by
  exact mulStep 11 F r32_5 r32_5 r32_10 (encodedSized 16 3 36 0x389905385644405170a3451395a224140286) R31 7 5 5 10 (by decide) p32_5 p32_5 (by decide)
theorem p32_11 : PowerClaim 11 F R31 11 R32 := by
  exact mulStep 11 F r32_10 R31 R32 (encodedSized 16 3 36 0x123031839581a0504a973024349968793667) R31 7 10 1 11 (by decide) p32_10 u32 (by decide)
theorem frob32 : FrobClaim 11 F 32 R32 :=
  powerStepAt 11 F R31 R32 31 32 (by decide) frob31 p32_11
def R33 : Digits := (encodedSized 16 3 37 0x8974a674518a110618193351a4079491a0893)
theorem u33 : PowerClaim 11 F R32 1 R32 := powOneStep 11 _ _
def r33_2 : Digits := (encodedSized 16 3 37 0xaa7903a61a024184503343a6881287114a206)
theorem p33_2 : PowerClaim 11 F R32 2 r33_2 := by
  exact mulStep 11 F R32 R32 r33_2 (encodedSized 16 3 36 0x424a24922377418a637516953549430a5521) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 16 3 37 0x755956721573002a950635433786271454494)
theorem p33_4 : PowerClaim 11 F R32 4 r33_4 := by
  exact mulStep 11 F r33_2 r33_2 r33_4 (encodedSized 16 3 36 0x19725275707a5236381351674a5775a64991) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_5 : Digits := (encodedSized 16 3 37 0x2999075660669517549aa51a72422386a0395)
theorem p33_5 : PowerClaim 11 F R32 5 r33_5 := by
  exact mulStep 11 F r33_4 R32 r33_5 (encodedSized 16 3 36 0x324234509920a090a829688921154a015a0a) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
def r33_10 : Digits := (encodedSized 16 3 37 0x95990035332662a365205a32002a513560406)
theorem p33_10 : PowerClaim 11 F R32 10 r33_10 := by
  exact mulStep 11 F r33_5 r33_5 r33_10 (encodedSized 16 3 36 0x4982a3407544479587536218698a697a4293) R32 7 5 5 10 (by decide) p33_5 p33_5 (by decide)
theorem p33_11 : PowerClaim 11 F R32 11 R33 := by
  exact mulStep 11 F r33_10 R32 R33 (encodedSized 16 3 36 0x769080a65a152488468345083180a4705325) R32 7 10 1 11 (by decide) p33_10 u33 (by decide)
theorem frob33 : FrobClaim 11 F 33 R33 :=
  powerStepAt 11 F R32 R33 32 33 (by decide) frob32 p33_11
def R34 : Digits := (encodedSized 16 3 37 0x70679133940540105648277996279a4763474)
theorem u34 : PowerClaim 11 F R33 1 R33 := powOneStep 11 _ _
def r34_2 : Digits := (encodedSized 16 3 37 0x60787283721642a5421206a73299948324810)
theorem p34_2 : PowerClaim 11 F R33 2 r34_2 := by
  exact mulStep 11 F R33 R33 r34_2 (encodedSized 16 3 36 0x9911aa8aa189a17408539a8924242221a322) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 16 3 37 0xa4a581777a196708a80227877046779337a1a)
theorem p34_4 : PowerClaim 11 F R33 4 r34_4 := by
  exact mulStep 11 F r34_2 r34_2 r34_4 (encodedSized 16 3 36 0x3a3077465415247a3164498950402948721a) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_5 : Digits := (encodedSized 16 3 37 0x3054817061602592547183a73356260168779)
theorem p34_5 : PowerClaim 11 F R33 5 r34_5 := by
  exact mulStep 11 F r34_4 R33 r34_5 (encodedSized 16 3 36 0x30282645623aaa8a268448090a9894374521) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
def r34_10 : Digits := (encodedSized 16 3 37 0xa4a33152541a6572232531988655932655a11)
theorem p34_10 : PowerClaim 11 F R33 10 r34_10 := by
  exact mulStep 11 F r34_5 r34_5 r34_10 (encodedSized 16 3 36 0x987820041510916663a47179199184064178) R33 7 5 5 10 (by decide) p34_5 p34_5 (by decide)
theorem p34_11 : PowerClaim 11 F R33 11 R34 := by
  exact mulStep 11 F r34_10 R33 R34 (encodedSized 16 3 36 0x3023865367795813290a47a4739a71560861) R33 7 10 1 11 (by decide) p34_10 u34 (by decide)
theorem frob34 : FrobClaim 11 F 34 R34 :=
  powerStepAt 11 F R33 R34 33 34 (by decide) frob33 p34_11
def R35 : Digits := (encodedSized 16 3 37 0x9684270a84135076498314681639448735633)
theorem u35 : PowerClaim 11 F R34 1 R34 := powOneStep 11 _ _
def r35_2 : Digits := (encodedSized 16 3 36 0x3295083762033aa7090588303694132384a7)
theorem p35_2 : PowerClaim 11 F R34 2 r35_2 := by
  exact mulStep 11 F R34 R34 r35_2 (encodedSized 16 3 36 0x524877863835303800640736331911816392) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 16 3 37 0x84344788023a7761528371414720564a49670)
theorem p35_4 : PowerClaim 11 F R34 4 r35_4 := by
  exact mulStep 11 F r35_2 r35_2 r35_4 (encodedSized 16 3 34 0x999a033306272a7a16a3262a99a28492a6) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
def r35_5 : Digits := (encodedSized 16 3 37 0xa65435070678639855a2702570058a2469480)
theorem p35_5 : PowerClaim 11 F R34 5 r35_5 := by
  exact mulStep 11 F r35_4 R34 r35_5 (encodedSized 16 3 36 0x12739a451875a73a741316a328a074085820) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
def r35_10 : Digits := (encodedSized 16 3 37 0xa9962331a4630583a73a34670817a55545729)
theorem p35_10 : PowerClaim 11 F R34 10 r35_10 := by
  exact mulStep 11 F r35_5 r35_5 r35_10 (encodedSized 16 3 36 0x163070464571653488a2a345429107016629) R34 7 5 5 10 (by decide) p35_5 p35_5 (by decide)
theorem p35_11 : PowerClaim 11 F R34 11 R35 := by
  exact mulStep 11 F r35_10 R34 R35 (encodedSized 16 3 36 0x4359217430342501364770420538a5958590) R34 7 10 1 11 (by decide) p35_10 u35 (by decide)
theorem frob35 : FrobClaim 11 F 35 R35 :=
  powerStepAt 11 F R34 R35 34 35 (by decide) frob34 p35_11
def R36 : Digits := (encodedSized 16 3 37 0x944604486790729001917a80869a933761525)
theorem u36 : PowerClaim 11 F R35 1 R35 := powOneStep 11 _ _
def r36_2 : Digits := (encodedSized 16 3 37 0x96947a9254226774773338417567817590579)
theorem p36_2 : PowerClaim 11 F R35 2 r36_2 := by
  exact mulStep 11 F R35 R35 r36_2 (encodedSized 16 3 36 0x44392119a0033870a8a65476019969380400) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 16 3 37 0x5844337380a11679aa53454a20395590a3a40)
theorem p36_4 : PowerClaim 11 F R35 4 r36_4 := by
  exact mulStep 11 F r36_2 r36_2 r36_4 (encodedSized 16 3 36 0x44a4488743165775288414560935112068a7) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
def r36_5 : Digits := (encodedSized 16 3 37 0x5aa2a3341a65869491269690629976084a486)
theorem p36_5 : PowerClaim 11 F R35 5 r36_5 := by
  exact mulStep 11 F r36_4 R35 r36_5 (encodedSized 16 3 36 0x1a8a012a468134330a9969338136a6818476) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
def r36_10 : Digits := (encodedSized 16 3 37 0x5371707203599aa51874664231754a8879008)
theorem p36_10 : PowerClaim 11 F R35 10 r36_10 := by
  exact mulStep 11 F r36_5 r36_5 r36_10 (encodedSized 16 3 36 0x305798964063120245995446a0092471a035) R35 7 5 5 10 (by decide) p36_5 p36_5 (by decide)
theorem p36_11 : PowerClaim 11 F R35 11 R36 := by
  exact mulStep 11 F r36_10 R35 R36 (encodedSized 16 3 36 0x1990a846141047326070572184427a446003) R35 7 10 1 11 (by decide) p36_10 u36 (by decide)
theorem frob36 : FrobClaim 11 F 36 R36 :=
  powerStepAt 11 F R35 R36 35 36 (by decide) frob35 p36_11
def R37 : Digits := (Digits.leaf [0, 1])
theorem u37 : PowerClaim 11 F R36 1 R36 := powOneStep 11 _ _
def r37_2 : Digits := (encodedSized 16 3 37 0x23350074a0863675822132799331467069a74)
theorem p37_2 : PowerClaim 11 F R36 2 r37_2 := by
  exact mulStep 11 F R36 R36 r37_2 (encodedSized 16 3 36 0x41018108526a2a747a1981a470a674a00791) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 16 3 37 0x357907399a41665092a280194914874a75143)
theorem p37_4 : PowerClaim 11 F R36 4 r37_4 := by
  exact mulStep 11 F r37_2 r37_2 r37_4 (encodedSized 16 3 36 0x4785746428875981745414a7696672608139) R36 7 2 2 4 (by decide) p37_2 p37_2 (by decide)
def r37_5 : Digits := (encodedSized 16 3 36 0x35a527462564557747414463882659158056)
theorem p37_5 : PowerClaim 11 F R36 5 r37_5 := by
  exact mulStep 11 F r37_4 R36 r37_5 (encodedSized 16 3 36 0x547322763984129269677619113800012812) R36 7 4 1 5 (by decide) p37_4 u37 (by decide)
def r37_10 : Digits := (encodedSized 16 3 37 0x732496a40722735840388301337a58a8819a3)
theorem p37_10 : PowerClaim 11 F R36 10 r37_10 := by
  exact mulStep 11 F r37_5 r37_5 r37_10 (encodedSized 16 3 34 0x9588a4900a248943a32015a22683386650) R36 7 5 5 10 (by decide) p37_5 p37_5 (by decide)
theorem p37_11 : PowerClaim 11 F R36 11 R37 := by
  exact mulStep 11 F r37_10 R36 R37 (encodedSized 16 3 36 0x81706508672375a4604000a9360a64204207) R36 7 10 1 11 (by decide) p37_10 u37 (by decide)
theorem frob37 : FrobClaim 11 F 37 R37 :=
  powerStepAt 11 F R36 R37 36 37 (by decide) frob36 p37_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 3 37 0x251627652aa8305063377150800022870a520) (encoded 16 1 0x28450117901) (encoded 32 3 0x4a9428a9439e9919a3641e5021d862cecac1d2541539ba66100e011c01) (encoded 4 2 0x40000000000200) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 37 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 37 (by decide) (by decide) (by decide) R37 frob37 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 18 at hle
  change d ∣ 37 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor113

namespace Factor114
def F : Digits := (encodedSized 2 3 37 0x13280b8b01)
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
def R6 : Digits := (encodedSized 2 3 36 0xb4e59e0dd)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 29 0x1376efdd) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 34 0x3b7c29843)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 35 0x482246f12) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 36 0xe2115fd20)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 31 0x5a2f2a25) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 35 0x4b53c361d)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 35 0x5a7437d1d) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 34 0x31afd7c6f)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 33 0x133eccf3e) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 33 0x1487f30c0)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 31 0x5ebab395) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 36 0xe0d162cf7)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 29 0x12455df7) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 35 0x6adf6b862)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 35 0x5a70b4c77) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 36 0xe770b4cf6)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 33 0x17e20def2) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 36 0xc1ea9deb8)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 35 0x5a6661fac) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 36 0xf188c7d85)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 35 0x5eac3dfc5) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 35 0x57e463486)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 35 0x5b46ff597) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 36 0xcd0af1186)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 33 0x125747792) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 36 0x83015add4)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 35 0x5ef2cadc0) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 35 0x74ea73338)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 35 0x4dde55a28) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 36 0xd1df04853)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 33 0x168f16013) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 36 0xdeee4e990)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 35 0x5f9b56f95) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 36 0xd15781870)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 35 0x5fc014970) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 35 0x5484782f7)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 35 0x5f9b1b6f7) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 34 0x22fd65462)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 33 0x1252ba077) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 35 0x52161d24d)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 31 0x4d93d549) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 34 0x35946b7e5)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 33 0x12455dbb4) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 2 32 0xc05c0553)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 31 0x5f8d8742) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 35 0x4e316602e)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 2 27 0x5ead42b) 6 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 34 0x3ff495984)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 33 0x132c9add0) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 36 0xf1ed5c3aa)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 2 31 0x5b1c9dba) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 36 0xdd69edc46)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 35 0x5b46e8e02) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 36 0xdfb5482e2)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 35 0x5fc5b38f6) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 33 0x1e7606700)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 35 0x5fc131f04) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 35 0x7cf02f2d1)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 2 29 0x16d089d1) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (Digits.leaf [0, 1])
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 33 0x16c2ccc03) 7 35 36 (by decide) frob35 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 35 0x773fcbc80) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0xcc7f07000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 36 0xbb5200ded) (Digits.leaf [1, 1, 0, 1]) (encoded 2 2 0x1f0001) (encoded 2 2 0x20000d0) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 35 0x58a4ef52b) (encoded 2 0 0x57) (encoded 4 3 0x15144400044841100001) (encoded 2 2 0x4000000) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 36 0xeddc3cf8c) (encoded 2 1 0xfc19) (encoded 4 3 0x15555450569506a8055400001) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 3 36 0xb4e59e0df) (encodedSized 2 3 36 0xd23ca1b18) (encoded 2 3 0x746f1b109) (encoded 2 4 0x48020010100000001) (encoded 8 4 0x20100100928024024220051344824a2da440288249288249000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 3 35 0x4b53c361f) (encodedSized 2 3 35 0x7a1bdf8dd) (encoded 2 3 0x1ff08312a) (encoded 2 4 0x12900000000000000) (encoded 8 3 0x2532d040a4c9293734a925248da49389124948a240) frob9 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 2 F 12 := by
  refine ⟨coprimeStep 2 12 F R12 (encodedSized 2 3 36 0xe0d162cf5) (encodedSized 2 3 35 0x59813027d) (encoded 2 3 0x341faf638) (encoded 4 3 0x45041a601840025104040000000000) (encoded 4 4 0x4004101000010014540090100644aaa510) frob12 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 2 F 18 := by
  refine ⟨coprimeStep 2 18 F R18 (encodedSized 2 3 36 0xcd0af1184) (encodedSized 2 3 36 0xaaf3a4c60) (encoded 2 3 0x717456a81) (encoded 2 3 0x80043118a01) (encoded 4 3 0x40426212551169404540440005000000) frob18 (by decide) (by decide)⟩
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
end Factor114
