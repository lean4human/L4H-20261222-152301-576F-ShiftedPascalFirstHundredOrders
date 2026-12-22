import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor31
def F : Digits := (encodedSized 8 2 22 0xb0804617006d36d1)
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
def R2 : Digits := (encodedSized 8 2 21 0x33085139032c961a)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf [3, 1, 4, 2, 1]) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 2 21 0x38c99102936d42e4)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 2 21 0x19027006914202cc)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 2 20 0x91a88b8cc4d2108) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 2 21 0x470a60c89020b6a0)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 20 0x2232522034e1051) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 20 0x48408904b609051) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 2 20 0x48366440a4d9311)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 2 21 0x351c293842663210)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 2 20 0x89b09b4400ca459) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 2 21 0x44183198096a1821)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 2 20 0x81a2a422341b65c) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 2 20 0x45492381b08b893) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 2 21 0x22d431b5216090da)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 2 21 0x270c31084272109a)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 2 18 0x2126268110b69c) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 2 20 0x90a3024c22d02d8)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 2 20 0x8006884634e120c) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 2 18 0x1a80b453883123) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 2 19 0xe41128ca64b643)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 2 21 0x28d964429c4d4901)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 2 20 0x89001805a49c04b) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 2 21 0x45006d16134d941a)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 2 20 0x90891b4136032e4) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 2 20 0x702692502891041) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 2 21 0x469b08949c511601)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 2 21 0x40c228864081b614)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 1 16 0x8a20430d0218) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 2 21 0x485089c81210a60b)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 2 20 0x29c81a7116182a3) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 2 18 0x12824204480213) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 2 21 0x33128d980c402901)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 2 21 0x104b8c440b710242)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 2 20 0x25304a8598432d4) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 2 21 0x161c6487204214c8)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 2 20 0x28a48a70c66368c) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 2 20 0x8d20018e481b05c) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 2 21 0x48d352108048c0db)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 2 21 0x285491a06404248c)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 2 20 0x91b0db0c4862002) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 2 21 0x36a348c610280092)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 2 20 0x91c6998414c209c) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 2 20 0x80901845a6520cc) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 2 21 0x248c61128971871b)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 2 21 0x18924e4718881200)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 2 20 0x31c91a682110004) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 2 21 0x3708058300714312)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 2 20 0x2030d12142496d3) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 2 20 0x4da8e325b32201b) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 2 21 0x131810150469384a)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 2 21 0x448b903882400084)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 2 20 0x8622636a248c618) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 2 21 0x265291b2d2314494)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 2 20 0x2c968a70b41a022) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 2 20 0x8da89051a2c22d0) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 2 21 0x185a08304b299840)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 2 21 0x28986d00190110d2)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 2 20 0x31129100324461a) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 2 20 0x89389410c920210)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 2 20 0x91464b25b4408dc) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 2 19 0x12370b0902e34e0) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 2 21 0x35230940dc4cb413)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 2 21 0x284002461980330b)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 2 20 0x21b04c11b119602) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 2 21 0x20424518c22518e0)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 2 20 0x91911890c4d94a4) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 2 20 0x49061b114511462) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 2 20 0x7134922e004b4c0)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 2 20 0x49241c258463510)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 2 20 0x81b21c60b4c8914) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 2 21 0x38624a344130330b)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 2 18 0x21843002491302) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 2 20 0x8448130ca41128c) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 2 21 0x469009048b64320c)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 2 21 0x38d16814e2662280)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 2 18 0x2240b70920a6c0) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 2 21 0x36e12a029a0d8648)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 2 20 0x89c0a386100b660) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 2 19 0x1203202a36084d1) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 2 21 0x30182da80b81c49c)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 2 21 0x14890644da0c1044)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 2 20 0x250891912893662) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 2 21 0x14c369c5214d2620)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 2 20 0x24384851c1206a1) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 2 20 0x91b058489504089) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 2 21 0x46da408221052224)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 2 21 0x14e270a70965a6ca)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 2 20 0x8ca6022e3683604) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 2 21 0x28241104202414da)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 2 20 0x2522608c245a812) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 2 20 0x31a0426836a284c) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 2 21 0x368c8db4dc848299)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 2 20 0x8096c42901138d4)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 2 20 0x2402d170c52200a) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 2 21 0x3114244482614502)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 2 18 0xa40c6ca6d385c) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 2 20 0x4ca71865c25b84a) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 2 21 0x231165489a8c330c)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 2 21 0x484420b690524924)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 2 20 0x8599102218a329a) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 2 21 0x421410b521813842)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 2 20 0x31004b08190b4a4) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 2 20 0x5218623120a3923) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 2 21 0x34098108d1651808)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 2 20 0x2542d452431b64a)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 2 20 0x8880c00992d40a4) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 2 21 0x430901165a2902db)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 2 18 0xc65c8190e4261) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 2 20 0x6a020901a900042) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (Digits.leaf [0, 1])
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 2 21 0x205028c8514a481a)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 2 20 0x82150144a02480b) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 2 21 0x28a32594c8824204)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 2 20 0x8c00c12a12e2810) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 2 20 0x2c1840608211918) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 2 21 0x371b89348a4996a1) (Digits.leaf [4, 1, 2, 4, 3]) (encoded 8 2 0x248004996979bd74609) (encoded 4 2 0x8000000000) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 5 F 3 := by
  refine ⟨coprimeStep 5 3 F R3 (encodedSized 8 2 21 0x38c99102936d42dc) (encodedSized 8 2 21 0x269c12040b6522d9) (encoded 8 2 0x3104da9008dc6a3) (encoded 8 2 0x800001a36c8c18d2200) (encoded 8 3 0x14a5bfe69bf809a4840000008000048) frob3 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 5 F 7 := by
  refine ⟨coprimeStep 5 7 F R7 (encodedSized 8 2 21 0x469b08949c511621) (encodedSized 8 2 21 0x429c20b018911288) (encoded 8 2 0x2c068a40c4dc4dc) (encoded 16 2 0x34245633845567664321) (encoded 16 3 0x32267453423426954911000000000000000000000) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 21 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 21 (by decide) (by decide) (by decide) R21 frob21 (by rfl)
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
end Factor31

namespace Factor32
def F : Digits := (encodedSized 8 3 37 0x14cd39204a49c562274cf1d4bb6c)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 7 F 0 R0 := rootStep 7 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 7 F R0 1 R0 := powOneStep 7 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 7 F R0 2 r1_2 := by
  exact mulStep 7 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 7 F R0 3 r1_3 := by
  exact mulStep 7 F r1_2 R0 r1_3 (Digits.leaf []) R0 6 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 7 F R0 6 r1_6 := by
  exact mulStep 7 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 6 3 3 6 (by decide) p1_3 p1_3 (by decide)
theorem p1_7 : PowerClaim 7 F R0 7 R1 := by
  exact mulStep 7 F r1_6 R0 R1 (Digits.leaf []) R0 6 6 1 7 (by decide) p1_6 u1 (by decide)
theorem frob1 : FrobClaim 7 F 1 R1 :=
  powerStepAt 7 F R0 R1 0 1 (by decide) frob0 p1_7
def R2 : Digits := (encodedSized 8 3 36 0xb3111bd1035b601b950f08a402b)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 2 22 0x200000)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf []) R1 6 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 8 3 36 0x54b31c6e1b1d32e99242ed0e264)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (Digits.leaf [6, 2, 2, 3, 1, 5, 1]) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [1, 1, 1, 5, 0, 1, 2]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 36 0xc61474ceb4c58704c0ace84c628)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 36 0x7649a5c3596896005aa5a89029c)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 35 0x12019694ca7410e06b41d50c21b) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 36 0x22102402c96c702a442ac74b61c)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 35 0x46015d18cd071c2c2a043730e2) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 36 0x480a0902ca541aa768560b1e4e8)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 35 0x6a662a592592db361c88454dac) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 35 0xe92b241b0014b332ac4b4d3270) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 36 0x6ebb63b1ac524544c32b6d8d2b4)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 36 0xd8b7932a842d2e4ae282c61414b)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 35 0x5d14005e99ba8d44c9013316d1) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 35 0x6c326d02cda5135486e6aeb71c)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 35 0x6a31a56ea0e43380898524b476) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 36 0x76e6a992c54c8cecc365d8d96e4)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 33 0x1219861c6681318e62070a69b) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 35 0x126311b2d74d0923196b3173a9e) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 36 0x819b0ab759933a945c2a8a41cea)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 36 0x602d280998d0c4d42202531c712)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 35 0x853133465b67864d42de2d4088) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 35 0x5393006e6d1bb23aeb081a0875)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 35 0xae19c41c3a98ac01bac120801e) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 35 0x1161222f020122aaca414755545)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 33 0x14c38d31566d8370814372705) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 34 0x29da8ae3c5b8219523180c5869) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 36 0x30c2f32a980c56b72bada094648)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 36 0xa05ca810e0608e58920eea35a6a)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 35 0x9d35d21347198c31001410d1a4) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 36 0xca5ca89410adb36575934cec271)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 35 0x190d7558b749c686107b14ec09e) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 36 0x4ad78ba80425563c9e4e5b1a12d)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 35 0x4dd44a723546eb72170266599e) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 35 0x742181853b59690d0898b926ce) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 36 0xd36136d886d3a4b0ccd708c90a2)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 36 0x6c68e8105888d32444358563c5b)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 35 0x73b6c45c036932cf316229e0e9) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 36 0x3266ab4acc1a146b0885296b525)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 35 0xd2320775b0301e631ce134cd84) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 36 0xa1cb9275826ead2c6c1980db0eb)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 35 0x72103d82bb67090410e3d9918a) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 35 0x159c200c1b438517b4444af3c5b) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 36 0xa20b5476b02c49171cd28a621b6)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 35 0x185dad6f68c561c20d4f6492258)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 35 0x60446091a9c72000123275d291) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 36 0xc1036c88ed665255a57194ae84d)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 34 0x9a635b6b3386ec1ad926a3dac) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 36 0x72a928aceb71d84ca1cde6cac2e)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 35 0x6c8201084332999538236704cb) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 35 0x10339532b94b9b34a8254c6e775) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 36 0x6b499d0639902305898e5db4c8e)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 36 0xaee6c28a1d2cd2e494784ae645d)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 35 0x1324a441225600accd99c99a50e) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 36 0x4aa0e04b3cad8d208e90b32e744)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 35 0x105133cccaf0b4202ba21a058db) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 36 0x2b0ad685515eb2c09486c36ec54)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 35 0x105175115d864c098404b6332cb) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 35 0x145035518cc8245a48541276aa1) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 36 0x8daa3579062d333c0e78c0349a1)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 36 0x66b80c69d1b0c11b13c90a297a6)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 35 0x8c1247932d1ad8a5b7269ac624) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 36 0x8f1b4c08c4e42056cb58b49d795)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 35 0xad633b69d7284219ab15433c9e) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 36 0x92ec8ea13366035c228aa480232)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 35 0xb445911b8730593acd7289a754) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 35 0x15d4c556e919af114d925b6d991) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 36 0x99042c50da99d8e780091c1c171)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 36 0xc72ab1d8a08084c31d556b9146a)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 35 0xb1b00aa2c19d9b390b86029ced) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 35 0x12a2f0cdaa0acf5354c8c0a4d74)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 35 0xd478b99a1190b28022336e4b2b) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 35 0x1b5a5055b8ca8daa6e1452c5428)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 33 0x23706b065bc622ad38d2d30a4) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 34 0x1970ed82525a8e55426dbb00e5) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 36 0xdb33aa56cd456e68098f4cee6a8)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 35 0x9baa3aaa280a441b0308523b4b)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 35 0x9052bd2e4015aab06375a305b3) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 36 0x6d414dd9926895490925aa400a0)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 34 0x92ec8822184e87148b1da346e) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 36 0xc09164d465342ae373762c130a5)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 35 0x8181c12a50417162e71ec5ad8c) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 35 0xd3533682b0aac9208a91693d43) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 36 0x25c06ab6276946b09d8f30217b5)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 35 0xa1ac05896f6773c534997b145e)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 35 0x405695a994215412c4eebb3052) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 36 0x37322b0db382a4088a1a229dce5)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 34 0x2d76a2e9ab3ba3b84706391a2c) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 36 0x2e1402116b621356f2129610c28)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 35 0x4cb640e25452cd29b8e9c74221) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 35 0x1ae94e1413ab423c62014c5d824) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 36 0xd5606e7700f0b633b26496643b5)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 36 0xb0021ac5ad16cebb89aaba46071)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 35 0x44b2bcf38cea70a9b8b6690036) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 36 0x916543a56cc414ac44462261083)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 35 0x1768ad648176da12a11850f42e4) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 36 0x49c474cb68d5b28054686b2558b)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 35 0x856a2b580aab36c9645072e1a5) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 35 0x85446c4b35eb559406824a0c96) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 36 0x9286508ee00626a042c51831532)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 36 0x66cdb0b0c5600f195c6b3476a45)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 35 0x5039b56c20e0532608c34ccc05) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 36 0xd5982248ec34198642b33a0d448)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 35 0x133d123a07656084d17016d6971) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 34 0x34b4c3137b3498991591d3065c)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 35 0x55882c86895131aa3a58b1c566) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 33 0x17228ed799903c22a85b03b81) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 36 0xc48a1ec81a5a24208d66d8e5258)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 35 0x1092ae4a00d230e901b2d8452ea)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 35 0x8138451232bd53b70d1a2ce66c) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 36 0x453aa5d3050592560b906b69942)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 34 0x1292436c2c5cde3997b586ad64) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 35 0xd6061610988d75635985643491)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 35 0x11d18d428b646b560ea16151c36) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 34 0x2bac82a36b28ca549b480e4194) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 36 0x41d9a339494301bc546306057ad)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 35 0x19c6260c34750422a196435a635)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 35 0x5cae27514e815c59186506e064) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 36 0xaec06097095e81b269d680ab340)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 34 0x901a40615d6eb836ad164b290) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 36 0xd5b2c0088a105a285ab1a85b410)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 35 0x10b2cb1b6b759767564d856e158) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 35 0x700dbda8a1b598aceb6e94e574) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 36 0x97431015939c8526a1b4915b38a)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 36 0x25915c2256c12ad46b8d5801a55)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 35 0x13236eb99c8b0ada50a82483065) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 36 0x81519ddb1cdac95bb5d91ca049b)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 35 0xa80ecc013655a13a2b32028512) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 36 0xd3088ccd6d1290d21eb98830ad5)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 35 0x9c02c311429d813764ded5aa89) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 35 0x16da7661d01224acb1169759484) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 36 0xc538d3800c4c71aa727802d025a)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 35 0x5ec95656aaec9651d2c6292512)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 35 0x8ad95b35c48003b34a50316974) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 36 0xd017a452aa061366ed2846e429e)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 34 0x222632d50f202d34cc5d05dd63) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 34 0x13b2d51182522a645764741568)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 35 0x6562880119045b93106bb11042) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 33 0x1d2a8254a82dab703822ccb2b) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 36 0xc6618e61085d0b44d3aca8206f5)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 34 0x2e448b0b51d61a6d50c3cde000)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 35 0x5aba53ae52b744a5274a466881) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 36 0x35eaa53802f1033b057894b1362)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 33 0x252938e3450a42836a4629123) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 36 0x99c3061702ab09adacacc64e855)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 35 0x4d0ac06c2506c4204506204cb5) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 35 0xf424e3560c684576064d1abc9b) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 36 0x472ae914e8e90cc7a508429b62e)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 36 0xb10c30c6e2a649b8a9d6544970e)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 35 0x5d916da02a0a84481d6a0a4d63) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 36 0x91343547078282a4ceab605280e)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 35 0xa1864840ae20d399031d9348f6) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 36 0x201630163b1865c770b4318926c)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 35 0x8516530c4d0b66b2bd11c64ba1) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 35 0x199434a102911b58d215c4c9360) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 36 0x7a85046f3ad83a972560e08d65d)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 36 0x2a1c69049b26166a21c5495b293)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 35 0x118094149a9161479e48252c8d3) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 36 0x42ca866954032547622e2cb40ed)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 35 0x89da2848a5425ad0c7aa96318d) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 36 0x66a9b52ce50e7144dbcf4904b86)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 35 0x133581b6d18d3b4251356318b43) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 35 0x18406e052310c88203275b1660e) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 36 0x8eda1ba468c6aa4328923d6b2f2)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 36 0x2eab947aa05bd8d2f2912549a96)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 35 0xa3b06dad7146c9c4a71ed402eb) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 35 0x140d9b5747504a9db0c2039c733)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 35 0xd4d845369156c3d13d410ad70d) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 36 0x4b279437352142992504c00e2d6)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 33 0x4d14d2290680b2996ceb23a8e) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 35 0x1b32422a3c54a23a262150e9810) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 36 0xae04722a891c2a2464848ac9705)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 36 0x99538a394806012cc9a8aa2a735)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 35 0xb34eb329a930081760eeba62c5) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 36 0xc890db318a1a7ad4064840b3628)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 35 0xa4a429adaed8e5dac35caa2c86) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 36 0x30c12ec92aa9373c84435953bb5)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 35 0x4c81056490853500160a9a1224) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 35 0x121b661447014244d6d755152eb) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 36 0xaa62dc2eab5841810a24295c188)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 36 0xaee44d5b13697623950ed29bd1c)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 35 0x10868614dc587214839494b0d88) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 33 0x10c36ad846a9d692734649348)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 35 0x10db433a86e3bacb8b95e610075) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 36 0xd9cb5265c31db5594b1aadb4774)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 2 29 0x1a2a6454dbb02a68872c6e) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 35 0x9519ad0eda360a158c8cd13acd) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 36 0x8a6413356815b583338d835e620)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 36 0x95535a63001919d83138d6e3498)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 35 0x129cc2b504ed015042b7669b888) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 36 0x39e191856a2b6252d002293220a)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 35 0x1846a154ace818e3282ed2a509b) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 36 0x99696494bcb538001c6a87a42ed)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 35 0x5d095a55a9a1a6c9260bd01525) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 35 0x1abcce8030108d88483b638a450) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 36 0x7a4318d9bb6139c34502d0f6da9)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 36 0xa61176b5b0c06683164e6992c72)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 35 0xae0ad6d296579095e9b058d003) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 36 0x902940a09d4576d44b26cb518cb)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 35 0x19258486c2848f4dad4de0501a1) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 36 0x69b2d3161ce9ac46118e3b05018)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 35 0x8339eb81a71842a0164258d88c) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 35 0x165708c2a516749adc8b554309d) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 36 0x57505d74c58b393c338881a0050)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 36 0x62daf53aa592c8a6aa9159454b5)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 35 0xa42230530315ab5254924c5966) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 36 0xa6b06a374d0c256b5435414a735)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 35 0x80d04cc4d58b484a8660813848) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 36 0x32b06b59c95892a96d99ba14781)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 35 0x11055d18240d193b75c0d89b166) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 35 0xeb15019b4098e4771b4dc74682) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 36 0xca9d1509b9264c67a2513395564)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 35 0xc6413403564868acc3a1086d4b)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 35 0x12e07191a5308a14e1529cc8cd1) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 36 0xd41cc3a16a64498001a1ab30d2b)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 34 0x33c458aa8950d321501dd968b1) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 35 0x8b89a529d5d7a81605add8d7b0)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 3 35 0x549882a561ec0262e8500c144c) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 34 0x246cdc5271a44661ed32268716) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 36 0xd06aee6ca0486a2d4e84307059a)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 35 0xa529d49105d1948589a898b023)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 35 0x4b201875c04888a468647726b5) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 36 0xd75b83444a8880d08d76142318a)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 34 0x2c996bb42a92547b080929904e) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 36 0x32410a06b00166a0038f3b21186)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 35 0x566dd78d6f61189598707b0d33) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 35 0x1854e12d537660675645a4db2ca) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 36 0xa0d746d24ba812e0658a284098c)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 36 0x241b8365600314b8da634333d4b)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 35 0x6500e0ac8ec3a58601ab594492) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 36 0xab32186b24cc210cee119419af4)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 35 0x1ac916963c40a6827017320366c) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 36 0x20379440e4701095224ab919142)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 35 0x12814d836d00798088123622d28) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 35 0x1b592398949a71638511da94298) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 36 0x966c76b20ac22920d9c04c002c1)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 36 0x6ca9225a44d34542169457508b0)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 35 0x130153981962186d99a54850a74) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 36 0x65b1558026b4c42a1d644223a4e)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 35 0x7049d3068ec1186754b5b28d6a) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 36 0x435b6e7a965d354d324aeceba02)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 35 0x92a5882db665a8512951d26355) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 35 0xc8343aab620b2b680162d827a0) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 36 0x32b2708d96e0186095d9c358a2e)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 36 0x8ce9850468abb0cd61c85aa2ca6)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 35 0x88cc84d6896ba988e184498a0c) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 36 0x594cb5c70a0d404a4da2e44c515)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 35 0x81b9ec53736a0a9b4c2ccd092a) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 36 0x55a0761831a10b031945512d498)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 35 0x110460125d0cb1b78d92580b299) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 35 0x40a2183388319c536ba8d41222) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 36 0x3b24b5ad8ab0771d8009eb62b0d)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 36 0x78c48a38002b1aac31d19823ac3)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 35 0x74b1d51121b8a62c04325928f3) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 35 0xf51a31315b1cd92c49295b0684)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 35 0xe8254056c44cb2709d09313550) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 36 0x8ce094db20ae1ad7b4774735a86)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 33 0x28e818855226b88451a24325e) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 35 0x1264c13a314ec1b6d525354532e) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 35 0x1517aa99c723ca1634621b65b4c)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 36 0xcb4813c506f02b181468e6c1ba9)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 35 0x5c550d0360296003684531a7b6) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 36 0x49e29469dd1aa581b08ab132c99)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 35 0x1adbb6a00905b7555995c8c4549) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 36 0xacd816086c4881ed9c4f34880b6)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 35 0x1047acd9160b4d3b70addda6914) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 35 0x1526eb91b01bad4d74a601b172b) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (Digits.leaf [0, 1])
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 36 0x64c3544aaad83162b259010ac4c)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 3 33 0x4b9b42eb9501bc4b91d59522b) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 35 0x149006ac2316c1359a406005ae5)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 34 0xa75101d17074421590cb74369) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 36 0x39bb68a2b8b411172a52cc6c35a)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 33 0x4494a2085256badb66ea484f4) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 3 34 0x2983699212e8023089150d8432) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 36 0x79886d8f6876c0db5d2c389b798) (encoded 8 0 0xc14f5) (encoded 16 3 0x113341474630000046233a94247ac8b87b7586773) (encoded 2 2 0x14000000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 7 F 2 := by
  refine ⟨coprimeStep 7 2 F R2 (encodedSized 8 3 36 0xb3111bd1035b601b950f08a4023) (encodedSized 8 3 36 0x21168b28885b432774b0c5a2466) (encoded 8 3 0x14e39d02d7a2d4d78994466b16e) (encoded 32 4 0x2108c080a00618c622290a598c7018c541d6549df05d114c456c21aae82d665a96701d0670ccb3906652041) (encoded 4 3 0x40000000000000000000000c0000000) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 7 F 3 := by
  refine ⟨coprimeStep 7 3 F R3 (encodedSized 8 3 36 0xc61474ceb4c58704c0ace84c620) (encodedSized 8 3 35 0x16903459c528d0db90ccaab4682) (encoded 8 3 0x13b5428e9555826b2d2c6022cd) (encoded 32 4 0x600000000000000000000000000000200000000c46790872a4ed51dd44292b321c651d001844429863) (encoded 16 4 0x442001137275a778c3e5b86c5630050808000000000000000000000000000100000000) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 7 F 4 := by
  refine ⟨coprimeStep 7 4 F R4 (encodedSized 8 3 36 0x6ebb63b1ac524544c32b6d8d2ac) (encodedSized 8 3 36 0x401b0ad08d55ba39a88f290626d) (encoded 8 3 0x18cc46993753cccdad77396b663) (encoded 16 4 0x12240320000000000000000024203513508295215909c64dc8caad7b9c723034104000) (encoded 16 4 0x100032436356c45975560003000000000000001000000000000000000100000021) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 7 F 6 := by
  refine ⟨coprimeStep 7 6 F R6 (encodedSized 8 3 36 0x30c2f32a980c56b72bada094640) (encodedSized 8 3 36 0x8f5a00d8e891010824415aa522b) (encoded 8 3 0x1220e2cca9412101b60c2aa6c75) (encoded 32 3 0x11000653dea6a4e5319ac8a54b4952f75e8e5bd6d9396b520e3) (encoded 16 4 0x10424121671619726898c3422411700530000000000000000000000000000000000000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 7 F 9 := by
  refine ⟨coprimeStep 7 9 F R9 (encodedSized 8 3 36 0x6b499d0639902305898e5db4c86) (encodedSized 8 3 36 0x9480cc7b28c95739718a9543496) (encoded 8 3 0x173bb446ad70d1678570d810d18) (encoded 16 4 0x225554000001482600007165748076b986a31508193306060020204020000111100) (encoded 16 4 0x11120000001395a00000015300000002000000000020000000001800020304057000005) frob9 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 7 F 12 := by
  refine ⟨coprimeStep 7 12 F R12 (encodedSized 8 3 36 0xdb33aa56cd456e68098f4cee6a0) (encodedSized 8 3 36 0x2589497b19647ac0ee258d96b06) (encoded 8 3 0x18582e30a39d4cc8b1a9d4d306d) (encoded 8 4 0x410400000000000000000000000000000000a004100000079b) (encoded 32 4 0x1080c01008c6198fa2a8ca3e13a512b3e1cd8c2f87c5b02c24e93965614620800200000210a52048100000) frob12 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 7 F 18 := by
  refine ⟨coprimeStep 7 18 F R18 (encodedSized 8 3 36 0x97431015939c8526a1b4915b382) (encodedSized 8 3 36 0x46c78ac1114638151b60481d088) (encoded 8 3 0x6bb282e8508c60042953c9335d) (encoded 32 3 0x200000000000080000000019c033040b3a81362ced21d8069dee8a96943650a2dac519074a0a3) (encoded 16 4 0x113455414041245558b0509583500000010000000000000000000000000000000000000) frob18 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 36 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 36 (by decide) (by decide) (by decide) R36 frob36 (by rfl)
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
end Factor32

namespace Factor33
def F : Digits := (encodedSized 2 3 42 0x33b0338033b)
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
def R6 : Digits := (encodedSized 2 3 41 0x1d3fca100c4)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 24 0xf2abdc) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 41 0x13b6b672f66)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 40 0xc1da350f02) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 40 0xf1ac87e16c)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 40 0xf1ac463b68) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 37 0x185c41d9d8)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 38 0x30b883b3b8) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 33 0x152000202)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 32 0xce0ec00e) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 34 0x391011004)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 24 0xfd7000) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 36 0xce0044410)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 26 0x3045c00) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 40 0xc044400100)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 30 0x33b00000) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 41 0x19d819d8117)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 38 0x338045c045) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 41 0x15201524117)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 40 0xcec0ce00ce) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 35 0x782a38111)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 40 0xfd7000019c) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 39 0x7220b81100)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 28 0xc2e1067) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 40 0x9062317254)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 36 0xc1170002c) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 40 0xe58a64e844)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 38 0x3c5850112c) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 41 0x180e71d8a97)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 38 0x30450114b5) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 41 0x1bb71031795)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 40 0xce011bd180) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 40 0x9b263e5e0a)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 40 0xcd06b1d8e1) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 37 0x17b449a901)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 38 0x3c67cdc73b) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 41 0x1755ff557af)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 32 0xfe86f80a) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 41 0x1c2ed82db07)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 40 0xfeb6b2227e) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 41 0x17da6cb6cca)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 40 0xc1286c8a3d) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 41 0x13c3dceda53)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 40 0xfe8a285145) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 41 0x1571eb7a4a9)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 40 0xf1a05b56c4) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 41 0x116ef968079)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 40 0xfd7fd8d5a8) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 41 0x117e817fee9)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 40 0xf255a70d58) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 40 0xf255a7ff0f)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 40 0xf25555aaaa) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 41 0x185dc599818)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 38 0x30bb8b3303) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 41 0x14142035202)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 40 0xce0ec0c00e) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 40 0x98933f933f)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 40 0xfd819cf001) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 41 0x1584ad4ed47)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 38 0x3c64ca5ebe) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 39 0x5e109a81a8)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 40 0xfd4f6f4cd3) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 39 0x7e28f53c8e)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 36 0xfe85c002a) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 40 0xc1b87076c0)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 36 0xc22f0766c) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 2 32 0xf161819c)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 38 0x338087e054) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 33 0x19d800000)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 2 22 0x30b8b0) 6 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (Digits.leaf [0, 1])
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 2 24 0xcec0ce) 7 40 41 (by decide) frob40 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 40 0x8b7f74008b) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x4fcc00004) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 41 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 41 (by decide) (by decide) (by decide) R41 frob41 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 20 at hle
  change d ∣ 41 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor33
