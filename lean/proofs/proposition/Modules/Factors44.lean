import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor130
def F : Digits := (encodedSized 8 3 35 0x494438532dc24985b6a2424104)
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
def R3 : Digits := (encodedSized 8 3 34 0x207124db41a2146510582c329a)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 3 34 0x1a4096540606c23048834d429a)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 2 17 0x18220a08e261a) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 3 34 0x240882508d230b4c801c209063)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 3 33 0x471b6d2801422658521651414) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x405b4944ca42211161a) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 3 34 0x130e34537214116c80c16c8313)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 3 34 0x228488030488c38638c02cc002)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 3 33 0x191028a0424e186092425421b) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 3 34 0x246930029214d14988086ca11c)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 3 33 0x10101186512da451914292518) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 3 33 0x10c971972109b05870430c120) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 3 34 0x240522d84c28a30022d0802864)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 3 34 0x1b2db0c21220582242a34e3661)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 3 33 0x46a34c109c0c1091849290852) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 3 33 0x34445122098cc81172086370c)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 3 33 0x48832122590c321a7136612db) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 2 32 0x2836c172126290870200c31a) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 3 34 0x1c48c1200d24002118ca6e0280)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 3 34 0x205182000118d985a908209822)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 3 33 0x13093092530c4849288291411) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 3 34 0x89018e208c8d981a6c225070c)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 3 33 0x18434996cc7236a44042d94c0) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 3 33 0x409c80906301a11800a8c4304) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 3 33 0x14cb24b1232e385051a08c4cb)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 3 34 0xc2a265084b0838a220c8d8709)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 3 33 0x410a85b41c66208c09b0424c9) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 3 33 0x22002c46e28d870b40009c918)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 3 33 0x141a60c0da44c25b81c2a284c) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 2 32 0x21289430940c05845c28000b) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 3 34 0x184102c94cc4040d80da45a31b)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 3 34 0xc8a450340b91481009b698819)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 2 31 0x596e38cc8618044448a2912) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 3 34 0x1300c20301b4c185b2c30584d2)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 3 33 0x144b6121132600890122926c9) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 2 32 0x40231289871a31186125a402) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 3 34 0x228210c065c442209619203640)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 3 34 0x2465490c80b2894d19198d04a0)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 3 33 0x42a44628628808208d404a2c9) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 3 33 0x200485905948290c06341c80a)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 3 33 0x12c90e432348424331308048a) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 2 32 0x32068b0912526e10cc60c84c) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 3 34 0x116a06136102a230a71a404401)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 3 34 0x1a2180d966411090831111c60c)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 3 33 0x102340c20c04280808350344c) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 3 33 0x26482540132da448502644212)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 3 33 0x46c14c84a00e12d88984026e1) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 2 32 0x6d22830092d001441269c881) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 3 34 0x1a51a8d30d952406300901a45c)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 3 34 0x127102dc4c409184209800b31c)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 3 33 0x411420044966264b64104985b) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 3 34 0x2105c4018049118ca0d805a81a)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 3 33 0x48d88806002a14c96d324a6e1) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 3 33 0x369248c08a488898508090902) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 3 33 0x19196d304b24431a4231038c9)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 3 34 0xb7110a04834e44527228c950c)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 3 33 0x47120d02dc68c72449c258713) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 3 34 0x2348c0238989142514d2644093)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 3 33 0x110269929241c8db90240a4a2) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 3 33 0x20c040c09070430c04c8542a4) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 3 34 0x2000b41871280c3246c32a1463)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 3 34 0x1808332251905c10385c4c16d8)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 2 31 0x516d90e131412266425268c) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 3 34 0x1c0d360245192089131a68b063)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 3 33 0x42196e429c28a910003214723) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 2 32 0x6d224c06149208291c2d3090) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 3 34 0x102098d081c50a4e29182a46a3)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 3 34 0x1c7245208da68189b8a3119018)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 3 33 0x182030248944c12369a8c82a1) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 3 34 0x1020862290884b10144c40a122)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 3 33 0x400189441b8e45092e40da2e2) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 3 33 0x351a2118596e48a28da252022) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 3 34 0x1420112161b6c846464144349b)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 3 34 0x116d16a02d37000d040190a0e1)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 3 33 0x431301260864b6980c94802c2) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 3 34 0x2225b0a024369968829b2c3823)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 3 33 0x410c62302084292285884284a) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 3 33 0x32848e346150189b3108c4864) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 3 34 0x1b20c41412148321808a6d08e0)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 3 34 0x1091b60a10b25c04b8928cc64a)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 3 33 0x452011a6cb4146d00a185829b) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 3 34 0xb91121388408984c300503311)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 3 33 0x424808a4dc4a20c24e489989a) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 3 33 0x26610020a48d85206ca110642) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 3 34 0x108900da01409a0100202a2252)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 3 34 0x1161a0895210604c210429a250)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 3 33 0x489182348b4206982c2691010) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 3 33 0x26dc25889c4484d106244a893)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 3 33 0x412465a8db68b2d91048dc613) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 2 32 0x3004c80436998100d22db082) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 3 34 0x2311024929b4238da00091c118)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 3 34 0x210e44cc8827238a22427048a4)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 3 33 0x425c25884800a0110444da108) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 3 34 0x1051c49a20b6a06da44b84a25c)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 3 33 0x14d34e24e349085305a41044b) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 3 33 0x428c6212c861451c40a494022) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 3 34 0x114c231242045a5193246518c2)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 3 34 0x929a4d82510092e480b902682)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 3 33 0x161121070b8526e1013003842) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 3 34 0x1b6e368c8012887136d2301318)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 3 33 0x125085446444a0d180c21b219) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 3 33 0x28030cc04989924168488b082) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 3 34 0xb6920c44a46a00546838e38d0)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 3 33 0x28c95014086cb6cc108060412)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 3 33 0x401b88092444965221451c813) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 3 33 0x420112065031a8122614d42c9)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 2 31 0x1122030a36c480065188a09a) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 2 32 0x6da2930a18832116886a2043) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 3 34 0x96a322100a4142101246c3501)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 3 34 0x1170352160312070a0c9094460)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 3 33 0x110c01801941951350230a2a0) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 3 34 0x1c08b62388a20b1082a1014014)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 3 33 0x41048623198d04a4850483014) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 3 33 0x30cc11c0e34c10cc7044e0691) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 3 34 0x145140c06630d82d411a8a0490)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 3 34 0xa8614201114d489a0e42408d0)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 3 33 0x12114549244c02c92d3443654) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 3 34 0x1344321a4524e069151091a0cc)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 3 33 0x16c38db0446906c380991340c) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 3 33 0x265c29389945a0da08088c889) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 3 33 0x42088d069964b70b111240089)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 2 32 0x50829b6095100a44d2901443)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 3 33 0x44e448b91b0184dc2446c2903) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 3 33 0x10132e229430b2e02d25004da)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 2 29 0x452472111810851425951b) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 2 32 0x49c69368c4632d3900852451) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 3 34 0x1a24b8c89112d11180944c4714)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 3 34 0x909c8126e088a0933100128a2)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 2 31 0x532c265a20a613050709651) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 3 34 0x1024b51a71480b40c28905221b)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 3 33 0x13114487034d9612294222494) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 2 32 0x71049c60228c102621491109) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 3 34 0x101229190c8063600060324849)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 3 33 0x246231b8a469c2c9002042212)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 3 33 0x46ca4d22da4834dc10c91b0c9) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 3 34 0xa2192c94936212c96e4040202)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 2 31 0x12061c6640d42014a17120d3) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 3 33 0x30210408184a44d28414d9413) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 3 34 0x2029b24b2c84996d164c20b70c)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 3 34 0xa06021011a5226c18d26a3304)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 3 33 0x421345802368165c0e24486db) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 3 33 0x14988412506c290b8d9453689)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 3 33 0x16136186c02d00d4299853808) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 2 32 0x4844ca49821a4ca40c6ca8a3) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 3 34 0xc25c91021188964a05921c6cb)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 3 34 0x143188d180b8832900d1811054)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 3 33 0x18d10a36c105389a85991a823) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 3 34 0x117037184808493192639204d8)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 3 33 0x450380b8d260a31b91c210294) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 3 33 0x322284149184a12240261b223) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 3 34 0x2340844860188071c4da69124b)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 3 34 0x2486468c04081c88930c4040a0)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 3 33 0x140c4514e25090a2251522699) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 3 34 0x1a88966306211011989c00a6d2)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 3 33 0x124941964a908721843841012) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 3 33 0x32436518986c208201c6c889a) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 3 34 0x140d86d800021c1202c848b51a)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 3 34 0x129212584804930cb8db85a918)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 3 33 0x164b5224cc4a191991c6c1851) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 3 34 0x109106a16637238216406d8443)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 3 33 0x489900120468b31044c65b703) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 3 33 0x37022e289831c6e130a09c403) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 3 34 0x246190892448d30a36c46cb844)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 3 34 0x1129b41a2932cb84450b40240a)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 3 33 0x44118206d889804b4632222a3) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 3 34 0x1305391a04a81b04b00288b65b)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 3 33 0x40496038c06e301a6cc299264) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 3 33 0x40d420a8dc4e2508051421403) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 3 34 0x103116a351848b11489a254611)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 3 34 0x184db2938c11080914e26d8451)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 3 33 0x12dc6a329b21b11b8210126d0) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 3 33 0x14c025871a2100e4023509490)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 3 33 0x429224412046041241005929c) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 2 32 0x8c90246020194d98c361b861) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 3 34 0x124096043106c12d2823814924)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 3 34 0x122c469891a00a703809319500)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 3 33 0x431981a2d94c26102ca09904c) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 3 34 0x2101a40c64a44a88a04264150c)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 3 33 0x48224d425b8423118c389920c) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 3 33 0x388049302128a9182242624c0) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 3 34 0x1881288431c64b203801821612)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 3 34 0x1201c20b6d30a36532938d3698)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 3 33 0x491084920365851945c12460c) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 2 32 0x70300290130b6d16da299100)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 3 33 0x48526e00086804c464b804600) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 2 31 0x588d941410024821251a092) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (Digits.leaf [0, 1])
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 3 33 0x18e12a22e10200616d960c804)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 3 33 0x43111086d290a494843222050) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 3 33 0x46026e28e004090b8823112e2)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 2 31 0x5480409a64c52089b2610a1) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 2 32 0x4944415084414222d1049421) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 3 34 0x1c2c43216a42cc0c231a05021c) (Digits.leaf [1, 4, 2, 1, 3]) (encoded 8 3 0x140329506368a28e56d4a5564801) (encoded 4 3 0x80000000000000000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 26 0x8000000000000000020) (encodedSized 8 3 34 0x1382085b8dc2d450b888423518) (encoded 8 2 0x226065011405b6dc881) (encoded 32 3 0x1044320ca62a1294a9ac7b5f38da73acef4ad694b428e9ca3264dad5a98a5108400001) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime17 : FrobCoprime 5 F 17 := by
  refine ⟨coprimeStep 5 17 F R17 (encodedSized 8 3 34 0x108900da01409a0100202a224a) (encodedSized 8 3 33 0x14426a42996cb2d9000808611) (encoded 8 2 0x49281844b6a36626c84912c4) (encoded 32 3 0x8000004200842118c233a12d5ad897a94d635cd7b1ad4416d525c692145514c12086501403) (encoded 4 3 0xa0000000000000000000000000044) frob17 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 34 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 34 (by decide) (by decide) (by decide) R34 frob34 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 17 at hle
  change d ∣ 34 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he17 : d = 17
  · subst d; exact coprime17
  interval_cases d <;> norm_num at *
end Factor130

namespace Factor131
def F : Digits := (encodedSized 16 3 35 0x174714392086701035664969789317440a9)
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
def R2 : Digits := (encodedSized 16 3 34 0x10772112a52416429a66533968a1751473)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 3 34 0x6492a453924522177a82496499a0018120)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 11 0x14131a64010) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 3 34 0x322229a05a021a98a3152a14647359a638)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x6695151a654) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 3 34 0x990274a5772778a70a0502045362700589)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 3 33 0x94720620a00050957413710831140a420) R1 7 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x91157178207) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 3 34 0x76352429051a428a885a82375978297a39)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 3 33 0x62a5a49aa605517a25a5a73a7829997a1)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 3 33 0x1447340919903a1a74203615492176787) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 3 34 0x2877846676284798a02a88a38144308553)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 2 31 0x333232a0a3a67151a310a051796aa31) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 3 34 0x50764932036626813581129681788961a7)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 3 33 0x250aa893897a182996727365812a6164a) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 3 34 0x193963958a1225581a9624aa5a81728778)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 3 33 0x3178659306262372050370819692a0977) R2 7 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 3 33 0x123a68a71a4330647aa76192660073589) R2 7 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 3 33 0x434099432a20276530381a8aa32033934)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 3 33 0x2a458845938281239a663424912333964)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 3 33 0x551094240554a82323a26630782118a90) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 3 34 0x1682924022975930959052a115601a8151)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 2 31 0x41507a3970282712a283413772a1979) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 3 34 0x5983939511327320a494106288292553a7)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 3 33 0x7a862937814139352812702862609529a) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 3 34 0x7911a553985232324643803a788395242a)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 3 33 0x3374718556680389a7947370963614648) R3 7 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 3 33 0x5416407479256796103773692399140a1) R3 7 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 3 34 0x4371a608229008a8a193673564188a1872)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 3 34 0x22233706234854205a9578186237a217a7)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 2 31 0x50a7560277304225802023a3a7a9891) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 3 34 0x40224315826192a60010291808a85a8115)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 3 33 0x424054a196a0563718332578430717520) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 3 34 0x4a387918150082727759a3679377560499)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 2 32 0x5a05071171924a1511194232a9456660) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 3 34 0x37672730981a0475382918790771337289)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 3 33 0x5190143195619968344a6893575021978) R4 7 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 2 32 0x1881656a99361952297490101a2a33a5) R4 7 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 3 34 0x31863485744a2637349230768468a9a483)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 3 34 0x7544a55708585867408a62820341071309)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 3 33 0x501842914431575996892483022811348) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 3 34 0x4425971500810a56061880742a1313198a)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 3 33 0x523a7491704744139505090330a678183) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 3 34 0x4488a9625a5071487838a8072220945621)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 3 33 0x540753579324816549582941808a17147) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 3 34 0x4827938a8456a878838517128901693518)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 3 33 0x5840a0040119176a820252a478a901359) R5 7 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 3 33 0x59a8a45043064386a510a7291a790043a) R5 7 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 3 34 0x743936a76411038971576044093aa00581)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 3 34 0x5926584678273114646468351486175210)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 3 33 0x995645115238840241604135682a12291) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 3 34 0xa0a16257655a172a418053754015848a84)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 3 33 0x332578a272093741a31a303897460a332) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 3 33 0x4029708610312a8416860288a328a6861)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 3 33 0x894887258601369648742999677983080) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 3 34 0x16611059261545a7092371786700030248)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 2 31 0x59a8661360650810a4434111a946489) R6 7 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 3 33 0x391a61977a4924a604656697227441525) R6 7 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 3 34 0x27256606507576242258a2829a107254a9)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 3 34 0x8398903123871717690547394857484779)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 3 33 0x5a1286081830a557307a97a58936730a4) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 3 34 0x23a8091250342739190166729352278287)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 3 33 0x97209194624786aaa3868054027276897) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 3 34 0x521aa3a091083002498800963877312772)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 3 33 0x38976193605016260497194a008042133) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 3 34 0x19a5009548523358455110a4254a341420)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 3 33 0x3a927316a143a906911466a37351508a9) R7 7 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 3 33 0x77a8467a25172059685562156806229aa) R7 7 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 3 34 0x4100095259067486287790635847157251)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 3 34 0x276217a6522156018174928912a63295a6)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 3 33 0x408864553a0444215437052214a031681) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 3 34 0x665429407aa02724691297540aa4513281)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 3 33 0x4026326a5425346369a317a432a77515a) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 3 34 0x2175768a70a2777003aa180069a0021144)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 3 33 0x136248a5161a088505774803386013093) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 3 34 0x529443460335757a6a252a3583a7036463)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 3 33 0x495145156803830058a7178048341aa4a) R8 7 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 3 33 0xa2a731719a6789493288a534887179209) R8 7 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 3 34 0x3669a957609464302802791a85019a3847)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 3 34 0x7350443659326407625318056542829018)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 3 33 0x565581619042942401a27a90609465129) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 3 34 0x39a4823a87416989a282362710a6104077)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 3 33 0x57a74441a1a97624801a32685a030777a) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 3 33 0x29080a197629702780364819963772a45)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 3 33 0x1a80a25010644907705118a182a69599a) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 3 34 0x4848590402097852137084a43717148818)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 2 31 0x48983a274801141a79335038a109a48) R9 7 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 3 33 0x518719200010036326478014375598015) R9 7 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 3 33 0x414136446450172a841a319a66474648a)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 3 34 0x303754972a7763701a12499757a6959089)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 3 33 0x965464592246864287275a806487a6982) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 3 34 0x5861440009517010629378990742174009)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 3 33 0x935931795200917511574157280590618) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 3 34 0x4928371468a834420a0662929429a50850)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 3 33 0x448a99924a26982385240895501686537) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 3 34 0x522619037991962750332a8718aa415600)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 3 33 0x5453a1706849752448a61aa9840203700) R10 7 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 3 33 0x489800203941445a57a7169a264193575) R10 7 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 3 34 0x6029aa681a2a4994a42265493852265734)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 3 34 0x8122302733474640840061a04371a98857)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 2 31 0x564637046a298401376153128091a93) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 3 34 0xa69919a812a7760313300a252545174552)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 3 33 0x9872469a631279253667aa4a474843944) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 3 34 0x79995772716779209974a612118aa86235)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 2 32 0x7750957a44663a376483397577712389) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 3 34 0x69442568454826797971145589665923a4)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 3 33 0x5313933439488410774a22a6150655a96) R11 7 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 2 32 0x26a972822603230a99619225238a4454) R11 7 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 3 34 0x1a5851a355120a05217a390772694a5885)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 3 34 0x6a0849459a347601a31420773448950429)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 3 33 0x315404973a14299409a492602226703a2) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 3 33 0x965492807051937205461254999355410)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 3 33 0x3009a49899403aa9824207578958a3809) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 3 33 0x31a5820302274a42306209796a2827709)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 2 32 0xaa416383a8652959927289710082834a) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 3 34 0x1a575aa04840018617a608418381635875)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 2 31 0x996860768975708881934582700a466) R12 7 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 3 33 0x6732494650817a9489088573522359409) R12 7 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 3 34 0x9147511330a16a9a905a08348a22031772)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 3 34 0x973107692441055592365482485602a992)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 3 33 0x12475835a094660a49150492878978165) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 3 34 0x7214709726a06a1421964004930088202a)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 3 33 0x4a65004053740328369001309968a9393) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 3 34 0x3631834921260a5a085565045aa478aa08)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 3 33 0x71a19438106534272773a408077948a41) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 3 34 0x48a11a159376a491572946646355293500)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 3 33 0x969210966728a768931805479a6962851) R13 7 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 3 33 0x4992607a0494252462082aa7836a25631) R13 7 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 3 34 0x364171390640176580091059526aa91284)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 3 34 0x7959006383579a432313504091a7531540)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 3 33 0x41656710454326579a816084056432809) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 3 34 0xaa9a830233211871777583198668088981)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 3 33 0x5304107327609070259aa4a63aa589716) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 3 34 0x55830a758a8a09099900a815a298a24798)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 3 33 0x2953020a653a4a81238a124349690a383) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 3 34 0x99586780a9076996057961833338441333)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 3 33 0x37060635aa1438a377737037260054088) R14 7 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 3 33 0x473048a45825a699185469a553070992a) R14 7 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 3 34 0x27631956a5837907863335664471519504)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 3 33 0x72a25465809104748409931338389299a)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 3 33 0x96451182381a16a188a140066a6050578) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 3 34 0x9a451a771385a088701462955813175016)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 2 31 0x548519811aaa2a4315691a539022708) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 3 34 0x84837a674854150201072a873a62708706)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 3 33 0x559337729935939757795308029867762) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 3 34 0x28814556296753922573653994138aa437)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 3 33 0x912932a80a3a817831a2182a47708a162) R15 7 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 3 33 0x65a81476762687110056889aa124a165a) R15 7 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 3 34 0x737a770a29218a3678543a538017207a40)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 3 34 0xa884964300061725617083a219645638aa)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 3 33 0x402a05478563090437773472568609018) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 3 34 0x93a192a418967986a83192327492aa5a25)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 3 33 0x1a7283a86899a30aa57772268949602a2) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 3 34 0x1534a879393432952a4264a151a5864069)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 3 33 0x79440724927a75449a22a4602556181a0) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 3 34 0x455a2872592a16106a13492650438a7971)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 3 33 0x136a86550362918894966392010379a84) R16 7 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 3 33 0x84969454128742312051916984a167109) R16 7 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 3 34 0x204a46068977809a78a910a83269998332)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 3 34 0x87aa36a650544a2355a1170a3367665992)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 3 33 0x5757798180a5646774646768a04853041) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 3 34 0x241945a2684a4463286236742645805729)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 3 33 0x956a71477068a70399a870aa6a6922518) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 3 34 0x538176805a34424258229221730a517264)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 3 33 0x3273618aa966464036a32562945165462) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 3 34 0xa3209411739750a78a9614562354245263)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 3 33 0x393247321a781272a1134979640725a7a) R17 7 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 3 33 0x4141078307760463aa463944612726a61) R17 7 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 3 34 0x8033253188312411423161926596737505)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 3 34 0x3465366181932309834216007460816740)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 3 33 0x45963837a599424291164050681417089) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 3 34 0x24aa79551a8023433558a79a6860389341)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 3 33 0x95370812121124669043758a1a11085a6) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 3 34 0x84163a894a6609410465653476581a7747)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 3 33 0x42918163217054466372515708a84a598) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 3 34 0xa7068a4209613a2787aa60881972681575)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 3 33 0x9104932a991aa412549a0546998681a30) R18 7 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 3 33 0x96607a9a05782897694aa392169297463) R18 7 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 3 34 0x2848431522564887258463280759073905)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 3 34 0x5814a54647446013a51972a84348472aa7)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 3 33 0x932345080962949571249a76052633042) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 3 34 0x772420422a4814a5004730577207aa3a86)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 3 33 0x341121917183414324a03317672263286) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 3 33 0xa072958980721285a2507a27600385702)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 3 33 0x159697610384109665650388a00487398) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 3 34 0x57285780589367636a82260294a1181255)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 2 31 0x149927a98a90076a048311831312156) R19 7 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 3 33 0x7794146977609a59217a67700a917aa91) R19 7 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 3 34 0x50a07a6781602016746a4a2a907a6550aa)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 3 34 0xa42497680802660477009a0569070809a7)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 3 33 0x443990794894060223523a32740202742) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 3 34 0x65868361956a7a936309443a7375098085)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 3 33 0x17376592a2541876634a081237a989800) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 3 34 0xa210a87723a50062521729485225a65043)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 3 33 0x17581108427a47483213a362074849340) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 3 34 0x8496659201901744550334568314930a29)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 3 33 0x1090a87a02a8927aa81246250a5263800) R20 7 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 3 33 0x541782426197339a0468aa7179536436a) R20 7 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 3 34 0x7624875613599546a0a3658a28947a6a25)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 3 34 0x568176238857602273a778956977386260)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 3 33 0x31429a88333351222a665842381a88955) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 3 34 0x78803a5191213248a47277360166329717)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 3 33 0x36710188782280221087364663a1a3479) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 3 34 0x571869538a576517252158a80084855523)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 3 33 0x24853165239794594461042585959a885) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 3 34 0x10986915a60602373593a2411629210941)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 3 33 0x35127a0081948236108149909296a3597) R21 7 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 3 33 0x5950675563a063396146a197a00773523) R21 7 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 3 34 0x74a561471a2550974467276887a7379884)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 3 34 0x69621a034810619053398783375a201059)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 3 33 0x559627491216214159316565403905223) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 3 34 0x942a0a891a9a729980955413830a511681)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 3 33 0x3a5336166469999487702a2577156a114) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 3 34 0x2900156335695a66104294a246a9916442)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 3 33 0x84759373348743426a171961700573114) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 3 34 0x5430847a1aa66007188787a70198405555)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 3 33 0x4899aa971a52138428152a5a753a69a86) R22 7 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 3 33 0x2030536584a65475a5335a181482a3006) R22 7 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 3 34 0x63709113741812116a48167063980655a8)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 3 34 0x712130339707669a9854626133a5a4525a)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 3 33 0x5a0990086733431a41a18a21742579658) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 3 34 0x5294416156214a2a318502895a92135286)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 3 33 0x51299804a1288a7908270064543433a58) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 3 34 0x33567a882a29343769405558a191528344)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 3 33 0x2966a56784a3507121749922544035201) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 3 34 0x15123209668487a3367998182979aa3911)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 3 33 0x9aa37767895346011696aa98065933029) R23 7 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 3 33 0x7126665199a2315945027947150783592) R23 7 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 3 34 0x25308093256a9559a86396449932a59a17)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 3 34 0x499696a18972941904977a586770755239)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 3 33 0x3498137474a7a588486a45a2378492840) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 3 34 0x44a3a29aa6427692a66732996a83462546)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 3 33 0x546718958803a751528304449a4871121) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 3 34 0x292998069196a7917591a7202305305358)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 3 33 0x2041738242a2759a88a1529a479894a52) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 3 34 0x31799a327446a1969a6778036321982847)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 3 33 0x4863914381841614a471a58023948a01a) R24 7 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 3 33 0x7a18902775956647a258a01a453391033) R24 7 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 3 34 0xa781996294aaa758691962a3688828aa85)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 3 34 0x688019aa56a9895a16303200143545803a)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 3 33 0x430195402a5406a966537509602876378) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 3 34 0x166a90259941734a074951133764a09308)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 3 33 0x3984579a61315aa885065609a70970649) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 3 34 0x727175a2634524518456548aa311852458)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 3 33 0x235722525aa4177403557273373563459) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 3 34 0x987a62311683a3855272901025a3190aa5)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 3 33 0x54a949a06a65907aa81619167952375a9) R25 7 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 3 33 0x7121524161aa6071039825a5777049877) R25 7 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 3 34 0x74092a4727a036a99230a55396580444a6)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 3 34 0x9623300608289a747178a05a3134075650)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 3 33 0x110088a6461a5aa63001799a289a254a4) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 3 34 0x1440011157117477076693918281853231)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 3 33 0x432238102916539184824397185a54346) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 3 34 0x2625a12583286963a1454401421290a745)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 3 33 0xaaa2a4a02437050169417a24888968070) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 3 34 0xa884216108748768701129259734542475)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 3 33 0x47134864133551723854510449945a651) R26 7 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 3 33 0x103a6973778529976a55385772a526187) R26 7 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (encodedSized 16 3 34 0x6a292526a4174351109a3297a73a94a024)
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 3 34 0x5952409058a72a52476721701971873311)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 3 33 0x5a38100984732102485350596a609117a) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 3 34 0x4748275116988715733546281477106774)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 3 33 0x33a7a82163073542065104659456a86a7) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 3 34 0x7a422a86965a3883813454016a22491aa2)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 3 33 0x613834920a59019849960a485a0491380) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 3 34 0x516a84133960a8a3643511148a95962461)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 3 33 0x566780854760626614509a39185a85234) R27 7 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 3 33 0x222484742aa198250390536150a9a386a) R27 7 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
def R29 : Digits := (encodedSized 16 3 34 0x68709511329a31274a4a40a01483792907)
theorem u29 : PowerClaim 11 F R28 1 R28 := powOneStep 11 _ _
def r29_2 : Digits := (encodedSized 16 3 33 0x140a22644598293235326849493676813)
theorem p29_2 : PowerClaim 11 F R28 2 r29_2 := by
  exact mulStep 11 F R28 R28 r29_2 (encodedSized 16 3 33 0x30230a164123938aa9a2a31589504504a) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 16 3 34 0x950187a7285044938987487029146341a1)
theorem p29_4 : PowerClaim 11 F R28 4 r29_4 := by
  exact mulStep 11 F r29_2 r29_2 r29_4 (encodedSized 16 2 31 0x11577231174234a7937a30758673747) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 16 3 34 0x102497108984023573061149a189125709)
theorem p29_5 : PowerClaim 11 F R28 5 r29_5 := by
  exact mulStep 11 F r29_4 R28 r29_5 (encodedSized 16 3 33 0xa68217385491a55029123aa64a9808488) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 16 3 34 0x26786594780308918793087a5057665006)
theorem p29_10 : PowerClaim 11 F R28 10 r29_10 := by
  exact mulStep 11 F r29_5 r29_5 r29_10 (encodedSized 16 3 33 0x145545a2244083a612375516350886651) R28 7 5 5 10 (by decide) p29_5 p29_5 (by decide)
theorem p29_11 : PowerClaim 11 F R28 11 R29 := by
  exact mulStep 11 F r29_10 R28 R29 (encodedSized 16 3 33 0x1514a1527041892536317432358a68418) R28 7 10 1 11 (by decide) p29_10 u29 (by decide)
theorem frob29 : FrobClaim 11 F 29 R29 :=
  powerStepAt 11 F R28 R29 28 29 (by decide) frob28 p29_11
def R30 : Digits := (encodedSized 16 3 33 0x24639248a586366537767418472858470)
theorem u30 : PowerClaim 11 F R29 1 R29 := powOneStep 11 _ _
def r30_2 : Digits := (encodedSized 16 3 34 0x793501451666012929846624374a955752)
theorem p30_2 : PowerClaim 11 F R29 2 r30_2 := by
  exact mulStep 11 F R29 R29 r30_2 (encodedSized 16 3 33 0x3976a72823a6881442001918234903964) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 16 3 34 0xa5513a9849860a517912713142332a3521)
theorem p30_4 : PowerClaim 11 F R29 4 r30_4 := by
  exact mulStep 11 F r30_2 r30_2 r30_4 (encodedSized 16 3 33 0x535919310176852958253276463414904) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 16 3 34 0x2643a31106370873378576614986758588)
theorem p30_5 : PowerClaim 11 F R29 5 r30_5 := by
  exact mulStep 11 F r30_4 R29 r30_5 (encodedSized 16 3 33 0x59274a38097a7242453213a0412041056) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 16 3 34 0x1624069569665152557334860a61859645)
theorem p30_10 : PowerClaim 11 F R29 10 r30_10 := by
  exact mulStep 11 F r30_5 r30_5 r30_10 (encodedSized 16 3 33 0x479791a62202865421a16021004571059) R29 7 5 5 10 (by decide) p30_5 p30_5 (by decide)
theorem p30_11 : PowerClaim 11 F R29 11 R30 := by
  exact mulStep 11 F r30_10 R29 R30 (encodedSized 16 3 33 0x627554265503114a17753306a1845721a) R29 7 10 1 11 (by decide) p30_10 u30 (by decide)
theorem frob30 : FrobClaim 11 F 30 R30 :=
  powerStepAt 11 F R29 R30 29 30 (by decide) frob29 p30_11
def R31 : Digits := (encodedSized 16 3 34 0x498a470596589342627240a4a95aa3a140)
theorem u31 : PowerClaim 11 F R30 1 R30 := powOneStep 11 _ _
def r31_2 : Digits := (encodedSized 16 3 34 0x6102200a91954796921016a28857837213)
theorem p31_2 : PowerClaim 11 F R30 2 r31_2 := by
  exact mulStep 11 F R30 R30 r31_2 (encodedSized 16 2 31 0x4a96aa290459235a51a291816936087) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 16 3 34 0x38337a62334644767396a899984a7804a9)
theorem p31_4 : PowerClaim 11 F R30 4 r31_4 := by
  exact mulStep 11 F r31_2 r31_2 r31_4 (encodedSized 16 3 33 0x3285a96930671797a39828510a277a020) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_5 : Digits := (encodedSized 16 3 34 0x2442889822566743364878823008254190)
theorem p31_5 : PowerClaim 11 F R30 5 r31_5 := by
  exact mulStep 11 F r31_4 R30 r31_5 (encodedSized 16 2 32 0x689426a5972390317a6a6a9047441560) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
def r31_10 : Digits := (encodedSized 16 3 34 0x2979424a6494a68409836030a002569207)
theorem p31_10 : PowerClaim 11 F R30 10 r31_10 := by
  exact mulStep 11 F r31_5 r31_5 r31_10 (encodedSized 16 3 33 0x4a190a499467620162651279096606419) R30 7 5 5 10 (by decide) p31_5 p31_5 (by decide)
theorem p31_11 : PowerClaim 11 F R30 11 R31 := by
  exact mulStep 11 F r31_10 R30 R31 (encodedSized 16 2 32 0x495766a34a7317a28227959a45380650) R30 7 10 1 11 (by decide) p31_10 u31 (by decide)
theorem frob31 : FrobClaim 11 F 31 R31 :=
  powerStepAt 11 F R30 R31 30 31 (by decide) frob30 p31_11
def R32 : Digits := (encodedSized 16 3 34 0x750104a232980a354096360186aa377960)
theorem u32 : PowerClaim 11 F R31 1 R31 := powOneStep 11 _ _
def r32_2 : Digits := (encodedSized 16 3 34 0x8826308709565a466a554747710a31a20a)
theorem p32_2 : PowerClaim 11 F R31 2 r32_2 := by
  exact mulStep 11 F R31 R31 r32_2 (encodedSized 16 3 33 0x549096732894259730290857316807835) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 16 3 34 0x780896034728519927a788105743051773)
theorem p32_4 : PowerClaim 11 F R31 4 r32_4 := by
  exact mulStep 11 F r32_2 r32_2 r32_4 (encodedSized 16 3 33 0x9a17506078457622054238a72a1875431) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_5 : Digits := (encodedSized 16 3 34 0xa530a56377400695149021a6a418807664)
theorem p32_5 : PowerClaim 11 F R31 5 r32_5 := by
  exact mulStep 11 F r32_4 R31 r32_5 (encodedSized 16 3 33 0x698a14a1a644834274556497a10095672) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
def r32_10 : Digits := (encodedSized 16 3 33 0x42468626a773298264721798239058939)
theorem p32_10 : PowerClaim 11 F R31 10 r32_10 := by
  exact mulStep 11 F r32_5 r32_5 r32_10 (encodedSized 16 3 33 0x152001049043745633097640532775a42) R31 7 5 5 10 (by decide) p32_5 p32_5 (by decide)
theorem p32_11 : PowerClaim 11 F R31 11 R32 := by
  exact mulStep 11 F r32_10 R31 R32 (encodedSized 16 2 32 0x595a710a5aa9616aaa9732a868a97770) R31 7 10 1 11 (by decide) p32_10 u32 (by decide)
theorem frob32 : FrobClaim 11 F 32 R32 :=
  powerStepAt 11 F R31 R32 31 32 (by decide) frob31 p32_11
def R33 : Digits := (encodedSized 16 3 34 0x5930587745744050040068a61341092300)
theorem u33 : PowerClaim 11 F R32 1 R32 := powOneStep 11 _ _
def r33_2 : Digits := (encodedSized 16 3 34 0x482039394461418176030412a490097a24)
theorem p33_2 : PowerClaim 11 F R32 2 r33_2 := by
  exact mulStep 11 F R32 R32 r33_2 (encodedSized 16 3 33 0x522198234a0136809336aa98853214902) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 16 3 34 0x8124197627403a55379157090a7205225a)
theorem p33_4 : PowerClaim 11 F R32 4 r33_4 := by
  exact mulStep 11 F r33_2 r33_2 r33_4 (encodedSized 16 3 33 0x5702425632a47039169127a1827a75578) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_5 : Digits := (encodedSized 16 3 34 0x76154a4478398863685171040a41607197)
theorem p33_5 : PowerClaim 11 F R32 5 r33_5 := by
  exact mulStep 11 F r33_4 R32 r33_5 (encodedSized 16 3 33 0x17a7a0884640929140145683158a95539) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
def r33_10 : Digits := (encodedSized 16 3 34 0x852011998399997018a130612a7770671a)
theorem p33_10 : PowerClaim 11 F R32 10 r33_10 := by
  exact mulStep 11 F r33_5 r33_5 r33_10 (encodedSized 16 3 33 0x55674974239406a0355646a69a6329358) R32 7 5 5 10 (by decide) p33_5 p33_5 (by decide)
theorem p33_11 : PowerClaim 11 F R32 11 R33 := by
  exact mulStep 11 F r33_10 R32 R33 (encodedSized 16 3 33 0x12aa863663a3a16488807885329693730) R32 7 10 1 11 (by decide) p33_10 u33 (by decide)
theorem frob33 : FrobClaim 11 F 33 R33 :=
  powerStepAt 11 F R32 R33 32 33 (by decide) frob32 p33_11
def R34 : Digits := (Digits.leaf [0, 1])
theorem u34 : PowerClaim 11 F R33 1 R33 := powOneStep 11 _ _
def r34_2 : Digits := (encodedSized 16 3 34 0x9aa37757433295a6a4a18751279233a235)
theorem p34_2 : PowerClaim 11 F R33 2 r34_2 := by
  exact mulStep 11 F R33 R33 r34_2 (encodedSized 16 3 33 0x3313a075291785300693627313a372538) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 16 3 34 0x36539745a359015a7167a47a176a316279)
theorem p34_4 : PowerClaim 11 F R33 4 r34_4 := by
  exact mulStep 11 F r34_2 r34_2 r34_4 (encodedSized 16 3 33 0x493431695aa35a65a1a6a404233426493) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_5 : Digits := (encodedSized 16 3 34 0x3482098900280559319a28478007108670)
theorem p34_5 : PowerClaim 11 F R33 5 r34_5 := by
  exact mulStep 11 F r34_4 R33 r34_5 (encodedSized 16 3 33 0x4714632114765a70a15935998537a3790) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
def r34_10 : Digits := (encodedSized 16 3 34 0x82072866483964a2205072a8859a836597)
theorem p34_10 : PowerClaim 11 F R33 10 r34_10 := by
  exact mulStep 11 F r34_5 r34_5 r34_10 (encodedSized 16 3 33 0x9549171056651601557519185a9401009) R33 7 5 5 10 (by decide) p34_5 p34_5 (by decide)
theorem p34_11 : PowerClaim 11 F R33 11 R34 := by
  exact mulStep 11 F r34_10 R33 R34 (encodedSized 16 3 33 0x70340078402315065a93a084098980360) R33 7 10 1 11 (by decide) p34_10 u34 (by decide)
theorem frob34 : FrobClaim 11 F 34 R34 :=
  powerStepAt 11 F R33 R34 33 34 (by decide) frob33 p34_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 3 34 0x3769438738236444508838a911361a7844) (encoded 16 1 0x384546218a6) (encoded 64 3 0x861ca24c3103d251334c4cc28c3985103d45dd89759d6134e27512d22020cc285) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 3 34 0x10772112a52416429a66533968a1751463) (encodedSized 16 3 34 0x792710320876a236481738380849370173) (encoded 16 3 0x7461447927a12a7131205858133a345a7) (encoded 32 4 0x810004271c2b3a90322800000e10a0000040b52a690000180000100005080509d2f44920129683a165) (encoded 32 3 0x880000000000000000741c0000044201a00000028c00020e4006000004000000000000000000000) frob2 (by decide) (by decide)⟩
theorem coprime17 : FrobCoprime 11 F 17 := by
  refine ⟨coprimeStep 11 17 F R17 (encodedSized 16 3 34 0x737a770a29218a3678543a538017207a30) (encodedSized 16 3 34 0x748715398617248738a739049635236212) (encoded 16 3 0x53aa46a05046386979117600972234856) (encoded 32 2 0x43540194a239c0a68dd850e916193058ca652525) (encoded 32 4 0x102620ce23192d62c0e8c253c5f6e6dc8c1b97e321c60000500000001200000000000000000000000000) frob17 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 34 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 34 (by decide) (by decide) (by decide) R34 frob34 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 17 at hle
  change d ∣ 34 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he17 : d = 17
  · subst d; exact coprime17
  interval_cases d <;> norm_num at *
end Factor131

namespace Factor132
def F : Digits := (encodedSized 16 3 36 0x179948943a040a38a8664692959804728803)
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
def R2 : Digits := (encodedSized 16 3 35 0xa711173626679992688711648140273572a)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 3 34 0xaa4916546a820025092420814660993677)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 10 0x1475599355) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 3 35 0x90505298693026928a68606843923352920)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 10 0xa642026830) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 3 35 0x707351396a6075356265176a18529257932)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 3 34 0x4586638aa5594378492906138213a885a3) R1 7 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x76102819934) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 3 35 0x8a9579503a1420306a7573905385023a2a4)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 3 35 0x5106560499a990529346037167546706111)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 3 34 0x11986497194806a5441204684a15316020) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 3 35 0x906a18627a6433480946773845720a23971)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 3 34 0x307606747529a656272a38a22281402920) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 3 35 0x9a2942279a3067363714360266311189352)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 3 34 0x2559046366652265253a1621588366124a) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 3 35 0x90a3827284241462a3136945579598336a6)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 3 34 0x4942a41944066337819349a47536a69673) R2 7 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 3 34 0x251657a94347463322748a081253925014) R2 7 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 3 35 0x443803260738232a5893711847234004724)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 3 35 0x17a641685328056a6443451708779339072)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 3 34 0x99133020876314808269836a69805a0361) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 3 35 0x8418900147877064a779944992720010556)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 3 34 0x1703536834041a7a637408907801138343) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 3 34 0x849408064a23388a700795a11596a7a62a)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 3 34 0x95475829416198aa199222372a43875841) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 3 35 0x634a898207a201920048625963495235052)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 2 32 0x9164802129546a18a185829928a90887) R3 7 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 3 34 0x41766a1533081782a5a671805062770695) R3 7 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 3 35 0x1835495a39a256878a590a204075540a469)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 3 34 0x89227174694945aa33111a28a23a287240)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 3 34 0x5852aa66526147a90706a1984122255a49) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 3 35 0x6890573670494328430654a19989210aa51)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 2 32 0x9440045322482a06400a188705780927) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 3 34 0x707717a3293129813251786a32a6541771)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 3 34 0x295759827170931129505a5988a9a62351) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 3 34 0x5578321537302a93204311866700772a57)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 2 32 0x5919080395aa756042a770239a318139) R4 7 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 3 33 0x9a0a80743235a203779528a724268652a) R4 7 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 3 34 0x317184870a34a94a5911a8157949794323)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 3 35 0xa27aaa1a035a056869487a1a097970a2058)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 3 34 0x199423098741700063810281164a482956) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 3 35 0x1100026121a6281715231a663731a876135)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 3 34 0x10305202811699110a81208242a295a205) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 3 34 0x84a6a12340200949591379477341519636)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 3 34 0x12aa37344123138085117a59651013a172) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 3 35 0x34313012319864a51a52130626972603389)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 2 32 0x9109214243453531533700314a2a3229) R5 7 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 3 34 0x371a8a11813a4441673873066a21a68714) R5 7 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 3 35 0xa433278a8190a46074217092803a9412aa5)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 3 35 0xa093774017144921a493271767523541633)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 2 32 0x999453a377263127898402360a212032) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 3 35 0x3a69841107667992924218824958893872a)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 3 34 0x1404a97207668663488152772a16719597) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 3 35 0x836822a7461a93a778a6a5034288a063100)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 3 33 0x9326828aa3415a62088408165a42a965a) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 3 35 0x58204887926a8820363057120447a919989)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 3 34 0x9788a2339796498745a271155665986518) R6 7 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 3 33 0x416991a47449942730a426213a0a71970) R6 7 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 3 35 0x38508223a3913687a426992aa1548168877)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 3 35 0x9a3a57191704778542a0078883193081a03)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 3 34 0x177746313706170527844124aa47610140) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 3 35 0x40833a753a920891513a829508405503812)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 3 34 0x490216169341673023952330898a963576) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 3 35 0x4818a401801a450428795376786973a4124)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 3 34 0x7076763671144520065316112013008342) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 3 35 0x1a97a89210322489a2451169819a0300287)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 3 34 0x570538720190819027626922861a4a3aa3) R7 7 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 3 34 0xa138013aa526a2a6869188a116216a2552) R7 7 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 3 35 0x9aa69013098648263455802a1113a112714)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 3 35 0x60981256322032a5a848971881016970686)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 3 34 0x978151482aa0a10746a135703808179087) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 3 35 0xa656822567716406415465427a63071a102)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 3 34 0x3184584a986585667785880071650865a4) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 3 35 0x709396400754811446042708a8245038a59)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 3 34 0x89012108a9718a370216898053a4650639) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 3 35 0xa7a894a0384a359a0122306897384861299)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 3 34 0x597a6a0810a697054847276982075a0052) R8 7 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 3 34 0x81208371365909761027072426a6902155) R8 7 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 3 35 0x407324aa256810346729422947271a41717)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 3 35 0x815112063767906301316a226a079998aaa)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 3 34 0x495266378a1a22526659a19a2849005332) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 3 35 0x110199aa3395283a29a9166745654248202)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 3 34 0x98a13794a0691332144303666312124087) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 3 35 0x4642378744410234817119562764173432a)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 3 34 0x90582911328078219320992503a5657203) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 3 35 0x77120872633785055514558980aa07a3519)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 3 34 0x5294574235a3153524454990a569737621) R9 7 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 3 34 0x800216800a74509875967a008168359646) R9 7 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 3 35 0x68a58a379a966621a4aa110512754329805)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 3 35 0x901916478aa17836790956446035aa47814)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 3 34 0x59396248a69830a964647a9a0941588584) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 3 35 0x5097a7194027443a568732238045720a676)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 3 34 0x4521aa191093126a762181874518a46147) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 3 35 0x6a67a295332562290149956570a18457736)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 3 34 0x932924025a1a531613527336a75a2217a1) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 3 35 0x95239178038423783114391269873332312)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 3 34 0x30295780871a9a1540a643910149282184) R10 7 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 3 34 0x3a7711059552479a679342452226a18533) R10 7 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 3 34 0x45005500789a9232253834a53a946307a1)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 3 34 0x872378112910a851996a8824a054821887)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 3 34 0x39642859404074649339262a2054130816) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 3 35 0x527693241512a29372353a5189a047a3a55)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 2 32 0x9598665731509031803a50a9552a54a0) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 3 35 0xa954a375a8a1761623639790a369a16853a)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 3 34 0x87950058059a53603831589a071159a405) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 3 35 0x434a7236a52113658954810096059972723)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 3 34 0x1863367458884503110684179946aa8413) R11 7 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 3 34 0x23573750284384410197998455a4504001) R11 7 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 3 35 0xa66871504188871aa60168a236910826902)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 3 35 0x66461416043214917a645561aa024005087)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 2 32 0x550904a2a9217a944494380793a13349) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 3 35 0x733721a2161916a2110a75329975a389729)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 3 34 0x37873a57a343511776123959a6a8718306) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 3 35 0x8622762a257a18a58678163211373571422)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 3 33 0x654401a0274836342096a07329a6a8986) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 3 35 0x84377a6714a1955370a12836632667a4215)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 3 34 0x909016134321a59862a056393758950267) R12 7 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 3 33 0xa87843750924307438028562072a88a61) R12 7 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 3 35 0x931125959079803926387a1899928825a81)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 3 35 0x12273210370994a1737a608124460a27321)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 3 34 0x13574098246780a4063723794662236131) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 3 35 0x3892a480899a6803837751432739a567515)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 3 34 0x189a914150866424a821100a0753696416) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 3 35 0x2a9a450a4667765737aa46707864881444a)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 3 34 0x89a0433488339040051261a500aa301630) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 3 35 0x917a877028676758808375a82531a579185)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 3 34 0x41586843a9494696820a26091193512126) R13 7 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 3 34 0x264a8651491755074541a88283856208a3) R13 7 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 3 35 0x60189a82a063aa1a9214497932255534766)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 3 35 0x812749506067958995650a7039804410a7a)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 3 34 0x44722580372884519872225a2577379738) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 3 35 0x604619673435992412320a158126404407a)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 3 34 0x9869077780936a248a982a814629806348) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 3 35 0x439a24a836525a5a88a9970196a12733137)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 3 34 0xa389629566749a865363917a0906037561) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 3 35 0xa2979814848346748434401532a7a635269)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 3 34 0x5032867904633100690a54253a59703216) R14 7 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 3 34 0x2160727a7557858455970a318060627521) R14 7 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 3 35 0x5403a9350645273a1731233158221379349)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 3 33 0x475771149548537782771514019905766)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 3 34 0x310590620233134301251457725171100a) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 3 35 0x19315a22852a5478881a722152579a58430)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 2 30 0x5a78534a90866888605894a3857311) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 3 35 0x1131295a840388505102387534a22069802)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 3 34 0x6121124139632342167a3186a393284763) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 3 35 0x62a709531a134aa989556043a3817592827)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 3 34 0x16001089a354040196162a52548414673a) R15 7 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 3 34 0x3234659842833715119621217984210620) R15 7 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 3 35 0x8aaa3227751a7339456a930742447287727)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 3 35 0x92850a9aa1526462262629106749491360a)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 3 34 0x38a4a6a46a4375888493a4643669776129) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 3 35 0xa535a30a78376a38905814329004a755077)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 3 34 0x481748153507a43988757a5a42492a3559) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 3 35 0x8259166a5133136a08596a840794064a979)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 3 34 0x617a89404a2573266151a2793800465267) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 3 34 0x1a2780a7645523a56aa480917656973991)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 3 34 0x920a8864a1a38594238737724490349661) R16 7 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 3 33 0x5840239173049935a1838903952044928) R16 7 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 3 35 0x518882928a80982a5176215771aaa893a42)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 3 35 0x240532346549a5727330a12513937837481)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 3 34 0x99629590200a2962703172333163840135) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 3 35 0x9540652a444270371065839704475739188)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 3 34 0x4a9734308550512a553902aa88119253a5) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 3 35 0x5665a9156a6752071276814284264034117)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 3 34 0x60848535a6590903007811a98779986299) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 3 35 0x8a021892482134888399632622027187856)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 3 34 0x3656a95086861320590686790180405237) R17 7 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 3 34 0x99325775269a4635532621555032128276) R17 7 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 3 35 0x93245946aa623042aa79847996523873357)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 3 35 0x9547904812725a04790349545303a1089a2)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 3 34 0x30aaa060738747869894387a6505845928) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 3 35 0x24786922339080824612615263029243711)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 3 34 0x471544a64170631147057324a092473021) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 3 35 0x8a6758922a47a591048400536852750aa40)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 3 34 0xa742014473497863842a244a979223a388) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 3 35 0x14915756830368751273644718092664a29)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 3 34 0x9983238720209301274a3453598a677a38) R18 7 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 3 34 0x580331a76a41021478aa62045700622980) R18 7 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 3 35 0x9a7507299a89a969040774625373a777048)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 3 35 0x26377566a6a9a4554101973840459718a82)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 3 34 0x44323661a295142aa0275535132401a961) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 3 35 0x42770827424861707291a2a463228273893)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 3 34 0x47746090516aaa41348378495023165344) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 3 35 0x49a539526914863a1632073059a0a719933)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 3 34 0x399a682214081811933684432677639336) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 3 35 0x570aa19973979aa19611475a19013048516)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 3 34 0x5407a472a7200980565184638541257221) R19 7 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 3 34 0x1597594aa575292729288197083316a504) R19 7 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 3 34 0x6620997186a2208a231636389664276050)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 3 35 0xaa2010569857694142348a47077a0592414)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 3 34 0x49657227987a88a74850325445550482a9) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 3 35 0x266a03034838534898a4689631a70412431)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 3 34 0x161324317124823434645a040577533095) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 3 35 0x74a76872222a38853a83172830604844615)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 3 34 0x7302455795151527818463672115067a91) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 3 35 0x13922972a335925042499457a73306a8a66)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 3 34 0x5a89637a49331627a2237795000706455a) R20 7 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 3 34 0x97a835a7a97318332a19202a2830788345) R20 7 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 3 35 0x483aa0076656a9920873148453506686959)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 3 35 0x3530051823a18227a881a42680155434041)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 2 32 0x376221107930892a763a99366a3a8867) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 3 35 0x273771053325112a752235093a584a7694a)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 3 34 0x906697943aa92618272a0543122222a358) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 3 35 0x5196262100810481378541894a47450aaa6)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 3 33 0x13195984985aa3179507a64124716a569) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 3 35 0x332898178540447935a9370168561748548)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 3 34 0x309a584969a8843360399535a865789422) R21 7 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 3 33 0x79926531784967907a463204107449888) R21 7 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 3 35 0x5aa46833a7305a907652034527212419819)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 3 35 0x4473340675645054258171962a604a85555)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 3 34 0x575762762a3575471893588040605489a7) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 3 35 0x41110aa65208089a5755596a6573a587781)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 3 34 0x5841653676902128a2a714975428649538) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 3 35 0x543a256aa06140aaa63502409034530a28a)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 3 34 0x515a53a96741334a6188258091a6791717) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 3 34 0xa2196026a4887490596490126159774585)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 3 34 0x387996a25a785367052669260055768636) R22 7 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 3 33 0x7600517965537611662791340130905a1) R22 7 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 3 35 0x27086392a97410573763370118108aa6281)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 3 35 0x60a9994132827416a545539a28819048308)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 3 34 0x32562353a51060157928176a264883a266) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 3 35 0x7331835a17a755a3103a81a9884a229a5a4)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 3 34 0x3199a63541540543503983203024561549) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 3 35 0xa634478430360a968a699480633293a871a)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 3 34 0x25738996641021826033146526570a1695) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 3 35 0x985024a850062518359328896380761a395)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 3 34 0x13038a5a70a9904976388aa30543342806) R23 7 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 3 34 0x1272377a952779003842014a73a3466a40) R23 7 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 3 35 0x865a72681a64044a5380823953a9673988a)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 3 35 0xa1891680932a53541367a8a396650059348)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 3 34 0x4024894106472239072082a28707276145) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 3 35 0x42003aa70596206a3583307344124576079)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 3 34 0x126661687177800081783a02a520507380) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 3 35 0x3351692743a49a2970935712a2163430484)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 3 34 0x8900a569679286a67961a1a53a36756399) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 3 35 0x7457135120889038a499379681175129295)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 3 34 0x9a90378a6a1617828648465a5a95a00200) R24 7 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 3 34 0x3310098165850a222524a42679403449a2) R24 7 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 3 35 0x839162698960a3086004300587369543933)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 3 35 0x193a8069931829552a7529133245a031144)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 3 34 0x9024a914405990053386114a6a7989308a) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 3 35 0x585689617742299a458a46776a115636780)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 3 34 0x101368a030a327a2036193826827812089) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 3 34 0x80a0492727760984382783464598973415)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 3 34 0x71a48260a93905512205a6075286213582) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 3 35 0x403663268a779324654689a78799912217a)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 2 32 0x93339909569433383858024880427015) R25 7 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 3 34 0xa91564881816a60381516776741368a153) R25 7 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 3 35 0xaa886424048723345340766934a8aa9834a)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 3 35 0x8328368718397439aa33233617701605aa3)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 3 34 0x97174753aaa84a57a575876422687755a2) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 3 34 0x41037731a71471573279a4602483a34593)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 3 34 0x97a30657a10428355338a103709593a662) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 3 35 0x3496757a921229006523152a7841a83a381)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 3 33 0xa529108012a3a09634860503a524a0a2a) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 3 35 0x18446825933905665a143a3489257012194)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 3 34 0x95974758522a249921319085323486506a) R26 7 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 3 34 0x80460786918433140400a5534374657788) R26 7 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (encodedSized 16 3 35 0x66a53685025a05447a7767227460240a979)
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 3 35 0x135809629a1025518178489969123a91616)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 3 34 0x1604558536407977676459154624a75782) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 3 35 0x45386567071082902650202841972291123)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 3 34 0x1a647a2335125480693823440a97a70270) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 3 35 0x5171780964335a18257a26096788a7a1878)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 3 34 0x7848352a9710032974590211955a238a10) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 3 35 0x638a0800a664476a19862a269955a97a713)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 3 34 0x3008946271226957210331687a807a5042) R27 7 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 3 34 0x503a895247505237637595462358939657) R27 7 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
def R29 : Digits := (encodedSized 16 3 35 0x96784a1880a590a384a5aa14a89716a6a57)
theorem u29 : PowerClaim 11 F R28 1 R28 := powOneStep 11 _ _
def r29_2 : Digits := (encodedSized 16 3 35 0x6905354248658a0373027823a2287347284)
theorem p29_2 : PowerClaim 11 F R28 2 r29_2 := by
  exact mulStep 11 F R28 R28 r29_2 (encodedSized 16 3 34 0x3733795515402a64a2057373a663a970a0) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 16 3 35 0x21a442658a3732179356616628a108a1040)
theorem p29_4 : PowerClaim 11 F R28 4 r29_4 := by
  exact mulStep 11 F r29_2 r29_2 r29_4 (encodedSized 16 3 34 0x3a60384395597a13717526a62609043a99) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 16 3 35 0x548667416a0632853194537a49276016385)
theorem p29_5 : PowerClaim 11 F R28 5 r29_5 := by
  exact mulStep 11 F r29_4 R28 r29_5 (encodedSized 16 3 34 0x10077aa783978059855593a154a2256322) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 16 3 35 0x37a71637295329240048531a993765a226a)
theorem p29_10 : PowerClaim 11 F R28 10 r29_10 := by
  exact mulStep 11 F r29_5 r29_5 r29_10 (encodedSized 16 3 34 0x38204223a2830204326769555022a4aaa5) R28 7 5 5 10 (by decide) p29_5 p29_5 (by decide)
theorem p29_11 : PowerClaim 11 F R28 11 R29 := by
  exact mulStep 11 F r29_10 R28 R29 (encodedSized 16 3 34 0x7034a193a64567042281a199a97185a132) R28 7 10 1 11 (by decide) p29_10 u29 (by decide)
theorem frob29 : FrobClaim 11 F 29 R29 :=
  powerStepAt 11 F R28 R29 28 29 (by decide) frob28 p29_11
def R30 : Digits := (encodedSized 16 3 35 0xa714835a431792a4a035746000912525370)
theorem u30 : PowerClaim 11 F R29 1 R29 := powOneStep 11 _ _
def r30_2 : Digits := (encodedSized 16 3 35 0x2253343476456aa683064a7815736075684)
theorem p30_2 : PowerClaim 11 F R29 2 r30_2 := by
  exact mulStep 11 F R29 R29 r30_2 (encodedSized 16 3 34 0x43627a1281835518679a6503a724240264) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 16 3 35 0x4332324397859875a131010918a0877a115)
theorem p30_4 : PowerClaim 11 F R29 4 r30_4 := by
  exact mulStep 11 F r30_2 r30_2 r30_4 (encodedSized 16 3 34 0x427693721a5890080800810695799384a0) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 16 3 35 0x88379a136138a2071a6a62aa02215167419)
theorem p30_5 : PowerClaim 11 F R29 5 r30_5 := by
  exact mulStep 11 F r30_4 R29 r30_5 (encodedSized 16 3 34 0x3815532816601324819a30a1429aa00635) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 16 3 35 0x555469156570aa9273a74317a59a1218902)
theorem p30_10 : PowerClaim 11 F R29 10 r30_10 := by
  exact mulStep 11 F r30_5 r30_5 r30_10 (encodedSized 16 3 34 0x9a599164517412735a97069aa101a61068) R29 7 5 5 10 (by decide) p30_5 p30_5 (by decide)
theorem p30_11 : PowerClaim 11 F R29 11 R30 := by
  exact mulStep 11 F r30_10 R29 R30 (encodedSized 16 3 34 0x12a068464640432003459314945a6a5211) R29 7 10 1 11 (by decide) p30_10 u30 (by decide)
theorem frob30 : FrobClaim 11 F 30 R30 :=
  powerStepAt 11 F R29 R30 29 30 (by decide) frob29 p30_11
def R31 : Digits := (encodedSized 16 3 35 0x195374967451a1293595640422552852118)
theorem u31 : PowerClaim 11 F R30 1 R30 := powOneStep 11 _ _
def r31_2 : Digits := (encodedSized 16 3 35 0x7813872570a7859427335461245a9419887)
theorem p31_2 : PowerClaim 11 F R30 2 r31_2 := by
  exact mulStep 11 F R30 R30 r31_2 (encodedSized 16 3 34 0x1192aa9487714807568598aaaa07126415) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 16 3 35 0x52243109a574160065a812385a82a438579)
theorem p31_4 : PowerClaim 11 F R30 4 r31_4 := by
  exact mulStep 11 F r31_2 r31_2 r31_4 (encodedSized 16 3 34 0x5002604a66164082763070758815322826) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_5 : Digits := (encodedSized 16 3 35 0x591122991849473370a7149816669057779)
theorem p31_5 : PowerClaim 11 F R30 5 r31_5 := by
  exact mulStep 11 F r31_4 R30 r31_5 (encodedSized 16 3 34 0x6249005117708258952423187392873948) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
def r31_10 : Digits := (encodedSized 16 3 35 0xa488a41a074759528433990a38249425134)
theorem p31_10 : PowerClaim 11 F R30 10 r31_10 := by
  exact mulStep 11 F r31_5 r31_5 r31_10 (encodedSized 16 3 34 0x33a3a00632937877427a34189592554380) R30 7 5 5 10 (by decide) p31_5 p31_5 (by decide)
theorem p31_11 : PowerClaim 11 F R30 11 R31 := by
  exact mulStep 11 F r31_10 R30 R31 (encodedSized 16 3 34 0x1448796386430675076615117261923891) R30 7 10 1 11 (by decide) p31_10 u31 (by decide)
theorem frob31 : FrobClaim 11 F 31 R31 :=
  powerStepAt 11 F R30 R31 30 31 (by decide) frob30 p31_11
def R32 : Digits := (encodedSized 16 3 35 0x8a40102a32204880344690517a491380485)
theorem u32 : PowerClaim 11 F R31 1 R31 := powOneStep 11 _ _
def r32_2 : Digits := (encodedSized 16 3 35 0x44a1947a24718044137271435236a069aa3)
theorem p32_2 : PowerClaim 11 F R31 2 r32_2 := by
  exact mulStep 11 F R31 R31 r32_2 (encodedSized 16 3 34 0x1058a28587119192317569810208325822) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 16 3 35 0x1011016582624726a974347590390168407)
theorem p32_4 : PowerClaim 11 F R31 4 r32_4 := by
  exact mulStep 11 F r32_2 r32_2 r32_4 (encodedSized 16 3 34 0x5866300a6429811588879921015a320598) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_5 : Digits := (encodedSized 16 3 35 0x3128585a125606584617096a359a5577382)
theorem p32_5 : PowerClaim 11 F R31 5 r32_5 := by
  exact mulStep 11 F r32_4 R31 r32_5 (encodedSized 16 3 34 0x1256080075a224161412a9a4164a936877) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
def r32_10 : Digits := (encodedSized 16 3 35 0x110951778a13a496118a07aa479733a2563)
theorem p32_10 : PowerClaim 11 F R31 10 r32_10 := by
  exact mulStep 11 F r32_5 r32_5 r32_10 (encodedSized 16 3 34 0x99146525650a374a071667551804338254) R31 7 5 5 10 (by decide) p32_5 p32_5 (by decide)
theorem p32_11 : PowerClaim 11 F R31 11 R32 := by
  exact mulStep 11 F r32_10 R31 R32 (encodedSized 16 3 34 0x1365987a8a508847a3a05886241562637a) R31 7 10 1 11 (by decide) p32_10 u32 (by decide)
theorem frob32 : FrobClaim 11 F 32 R32 :=
  powerStepAt 11 F R31 R32 31 32 (by decide) frob31 p32_11
def R33 : Digits := (encodedSized 16 3 35 0x75823094415669705781243002a15932266)
theorem u33 : PowerClaim 11 F R32 1 R32 := powOneStep 11 _ _
def r33_2 : Digits := (encodedSized 16 3 35 0x96190a29317011048026061772433513376)
theorem p33_2 : PowerClaim 11 F R32 2 r33_2 := by
  exact mulStep 11 F R32 R32 r33_2 (encodedSized 16 3 34 0x9999205a380023a376620848351515776a) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 16 3 35 0x831849740aa9757822040370775046444a1)
theorem p33_4 : PowerClaim 11 F R32 4 r33_4 := by
  exact mulStep 11 F r33_2 r33_2 r33_4 (encodedSized 16 3 34 0x438053226706a5574901191391634862a8) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_5 : Digits := (encodedSized 16 3 35 0x97464088613a242911a2915200619509243)
theorem p33_5 : PowerClaim 11 F R32 5 r33_5 := by
  exact mulStep 11 F r33_4 R32 r33_5 (encodedSized 16 3 34 0x98a65700296560864445a4162240736978) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
def r33_10 : Digits := (encodedSized 16 3 35 0x29827251363a43363458012a8a29488547a)
theorem p33_10 : PowerClaim 11 F R32 10 r33_10 := by
  exact mulStep 11 F r33_5 r33_5 r33_10 (encodedSized 16 3 34 0x4a4a4a5960767a56264a44021057725427) R32 7 5 5 10 (by decide) p33_5 p33_5 (by decide)
theorem p33_11 : PowerClaim 11 F R32 11 R33 := by
  exact mulStep 11 F r33_10 R32 R33 (encodedSized 16 3 34 0x52482a6870324713465436841437309570) R32 7 10 1 11 (by decide) p33_10 u33 (by decide)
theorem frob33 : FrobClaim 11 F 33 R33 :=
  powerStepAt 11 F R32 R33 32 33 (by decide) frob32 p33_11
def R34 : Digits := (encodedSized 16 3 35 0x428a1565222564641a07a74277167375012)
theorem u34 : PowerClaim 11 F R33 1 R33 := powOneStep 11 _ _
def r34_2 : Digits := (encodedSized 16 3 35 0x6a7213716a1771696035095277025161492)
theorem p34_2 : PowerClaim 11 F R33 2 r34_2 := by
  exact mulStep 11 F R33 R33 r34_2 (encodedSized 16 3 34 0x52150477710834772544550364526948a4) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 16 3 35 0x910160910178327a0a34a93449789a37537)
theorem p34_4 : PowerClaim 11 F R33 4 r34_4 := by
  exact mulStep 11 F r34_2 r34_2 r34_4 (encodedSized 16 3 34 0x3036944458212447a4387a350290a1040a) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_5 : Digits := (encodedSized 16 3 35 0x31542348825a2156532a23a89266a5847a7)
theorem p34_5 : PowerClaim 11 F R33 5 r34_5 := by
  exact mulStep 11 F r34_4 R33 r34_5 (encodedSized 16 3 34 0x870826015748849626619873946a35a828) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
def r34_10 : Digits := (encodedSized 16 3 35 0x404954878461a359879363137973905420a)
theorem p34_10 : PowerClaim 11 F R33 10 r34_10 := by
  exact mulStep 11 F r34_5 r34_5 r34_10 (encodedSized 16 3 34 0x998309047988aaa37a164724021208a5a2) R33 7 5 5 10 (by decide) p34_5 p34_5 (by decide)
theorem p34_11 : PowerClaim 11 F R33 11 R34 := by
  exact mulStep 11 F r34_10 R33 R34 (encodedSized 16 3 34 0x60664485672006aa5a726260a8306a1851) R33 7 10 1 11 (by decide) p34_10 u34 (by decide)
theorem frob34 : FrobClaim 11 F 34 R34 :=
  powerStepAt 11 F R33 R34 33 34 (by decide) frob33 p34_11
def R35 : Digits := (Digits.leaf [0, 1])
theorem u35 : PowerClaim 11 F R34 1 R34 := powOneStep 11 _ _
def r35_2 : Digits := (encodedSized 16 3 35 0x46391a32497648856909726570121530a14)
theorem p35_2 : PowerClaim 11 F R34 2 r35_2 := by
  exact mulStep 11 F R34 R34 r35_2 (encodedSized 16 3 34 0x5324892651426317254335617747064810) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 16 3 35 0x3830a02786375250a77027081735a056095)
theorem p35_4 : PowerClaim 11 F R34 4 r35_4 := by
  exact mulStep 11 F r35_2 r35_2 r35_4 (encodedSized 16 3 34 0x5215a74457693a33502936059564948570) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
def r35_5 : Digits := (encodedSized 16 3 35 0x8a05aa1549312781a8774490117a7278235)
theorem p35_5 : PowerClaim 11 F R34 5 r35_5 := by
  exact mulStep 11 F r35_4 R34 r35_5 (encodedSized 16 3 34 0x1927657a8536091a961254034807457439) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
def r35_10 : Digits := (encodedSized 16 3 35 0x169a0864264269673898462724255377772)
theorem p35_10 : PowerClaim 11 F R34 10 r35_10 := by
  exact mulStep 11 F r35_5 r35_5 r35_10 (encodedSized 16 3 34 0x99062847064414a4203a80950709077444) R34 7 5 5 10 (by decide) p35_5 p35_5 (by decide)
theorem p35_11 : PowerClaim 11 F R34 11 R35 := by
  exact mulStep 11 F r35_10 R34 R35 (encodedSized 16 3 34 0x491344446923862226774191a239442155) R34 7 10 1 11 (by decide) p35_10 u35 (by decide)
theorem frob35 : FrobClaim 11 F 35 R35 :=
  powerStepAt 11 F R34 R35 34 35 (by decide) frob34 p35_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 3 34 0x6352054a24288454765474337632a96503) (encoded 16 1 0x65470387a7) (encoded 64 3 0x10830e3d24da89a75961d5d94995d75dd76181875761955d8135912cb249287002) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 11 F 5 := by
  refine ⟨coprimeStep 11 5 F R5 (encodedSized 16 3 35 0x1835495a39a256878a590a204075540a459) (encodedSized 16 3 35 0x1a16488025160aa397118a835900361aa22) (encoded 16 3 0x109a92565102109918071a287254755522) (encoded 16 4 0x35c256d000000000000004000a0000000700000010001001031a14400050000000) (encoded 32 4 0x9800000000104324dc7040633c120391a0000aa01a206c0ea14800000080804000000008610150459c41) frob5 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 11 F 7 := by
  refine ⟨coprimeStep 11 7 F R7 (encodedSized 16 3 35 0xa433278a8190a46074217092803a9412a95) (encodedSized 16 3 35 0x40077413123807a337551402098a5997337) (encoded 16 3 0x7042697151771017218a048092a8053144) (encoded 32 4 0x1942022d8b680e658081108ab6c53b4b5b973c13009600000700823000110012000000000000000000000) (encoded 32 4 0x3000020000000000004000000000000000000000018004391205000000dc010401415034d910a39e819cc2) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 35 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 35 (by decide) (by decide) (by decide) R35 frob35 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 17 at hle
  change d ∣ 35 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he7 : d = 7
  · subst d; exact coprime7
  interval_cases d <;> norm_num at *
end Factor132
