import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor220
def F : Digits := (encodedSized 8 3 46 0xc20800384c10169c8980238e22c870c88a)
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
def R3 : Digits := (encodedSized 8 3 45 0x27026d14620e18982c911424a9216c3090)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 3 44 0x6a304152371a5030635148914c28496cc)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (Digits.leaf [3, 3, 4, 0, 1, 1]) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 3 45 0x22d80620538896914d3858851901522451)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 3 42 0x210d38996180482030028806d33234d8) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x27232234da2c27010a0) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 3 44 0x2518d880a2cb4424434dc6934a1610259)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 3 45 0x244c09991111b65b2138520e38dc26051c)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 3 44 0x8506510d37100db70401a659660310453) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 3 45 0x150365b4e140c21249425c7034e42c04c2)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 3 44 0x88a68450944c8e491a50a8a160965350a) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 3 44 0x5016128c08910806599100808d9201252) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 3 44 0x4d268385888c84406288285248364c804)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 3 45 0x310031a28c91c8806806024097190100a3)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 3 42 0xb40948b64a0c988421265271b082864) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 3 45 0x344390a32284369b69331c29131c48a710)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 3 44 0x9206134a42988120185238e284c2ca002) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 3 43 0xdc8628d90240202a289b81151a4e4653) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 3 45 0x265c0cb4a32d891a12050960c2c125464c)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 3 45 0x11096c20012c124106070908188b401442)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 3 42 0x218db8219233231132c24dc6c00e46e2) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 3 45 0x34580e36da52051b2098c32802a02c9663)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 3 44 0x25c6894e32586032244a0254514508723) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 3 43 0x624d18d48e32929040594436546c285c) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 3 45 0x16c450c8182492e20c444c9118586614e4)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 3 45 0x448a89409191c0926115090034008e2459)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 3 44 0x8426082006c308471c04152364a862100) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 3 45 0x365a9181116092518d812132305c8c3022)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 3 44 0x2885126da9121006d104a91b062513642) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 3 44 0x26485430a7032997043142842a189a50a) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 3 45 0x430c2012db81164082341084211285820c)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 3 45 0x16098984139224242602440da8480cb689)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 3 44 0x28a4524000016018cb321098722520618) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 3 44 0x6812a08c34428222a14614548538240d9)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 3 44 0x28050a2e17006ca88262120a011253610) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 3 43 0xe184231a6cc120020050019661659640) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 3 44 0x7035220a422209226446308a400702509)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 3 45 0x16889220216c04930a001b4244226cb21b)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 3 44 0x30b2c906281b62230b64a0d269361301c) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 3 45 0x44d241a00460820489a4c93086648206d3)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 3 44 0x2a121865421928b8998a15205096100e3) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 3 44 0x2d28914608d368864b60941c6dc8c890b) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 3 45 0x28dc0803237214a04d461201a6d3124311)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 3 45 0x369c8c82c36894d405449289a0cc483911)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 3 42 0x2301452190a88b28b05b89a523419800) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 3 45 0x46c424164349a8d409c52304c6d331a851)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 3 44 0x8a20608480a010484c21b081644404808) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 3 43 0x9172030a80b81b248604403201003818) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 3 45 0x150924185961c69121a9198418208da009)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 3 44 0x2486580a250c09941188c8e40148e460b)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 3 44 0x8202512e33128e12a490c882620303454) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 3 45 0x34a029c8c15212128082d230c6a090461c)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 3 42 0xb1010d924c0e16ca05880a6c8718660) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 3 44 0x2916d064a2088612018da30250b1034dc) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 3 45 0x28d12193190622a308322432451a713849)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 3 45 0x32011096d862270964912141a0a32092a4)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 3 44 0x20c92010380a84130a4c38198e22c20c9) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 3 45 0x20904e14430215044c16a1041623842408)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 3 44 0x8124924594192400c969200b68a058663) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 3 44 0x4618490925122588d320420a8c14e1662) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 3 45 0x39222c08c990a6802632839046922c0243)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 3 45 0x17020046125122db08a7188046016a2082)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 3 44 0x8214135143232a061c8c31090d4248642) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 3 45 0x34498042088a149b62289411c2924c1861)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 3 44 0x29825a1083032991192e00ca91b8c350c) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 3 44 0x28121a04c8497118e360368866091289c) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 3 45 0x29186996198087206892a40582a2059683)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 3 45 0x38818216d084881184820a2443004ca691)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 3 44 0x8e28d904c6044128d440a50b0d825c694) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 3 45 0x18230c92924d885441c88b4c84494d909a)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 3 44 0x8d08d84a14888cc6c340820b2e0219212) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 3 44 0x70c69342485b840841414118522641304) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 3 45 0x24a40998da0132d040146102228a6214d1)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 3 44 0x82288c0217224cb4640d18a0114860923)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 3 44 0x81a1136193105186a284810c68c812123) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 3 45 0x18c04c804844c653659909021903694521)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 3 42 0x949128a68400004a7036518144d821c) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 3 44 0x51885369a91b6d96d409090365a458651) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 3 45 0x14887136880db09080448c4148226d06a3)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 3 45 0x48d99026438824938cb32160250968a2c3)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 3 44 0x8828998824dc11001830372312045b284) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 3 45 0x368485c6d38c261b2920e12d489241c220)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 3 44 0x2d20c2462218510303458609261654252) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 3 44 0x2da8000d231c69a7222c22518100d9651) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 3 44 0x8d305344280429a06300201b8438a1049)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 3 45 0x345c04b66030b60451b90b2498d35028cb)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 3 44 0x2124128e449908a0148c4108063459683) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 3 45 0x288280049990c693492400502701302059)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 3 44 0x8538a304b2238848004228c06634e1714) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 3 44 0x41148346411b01449b81c26085208a0d9) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 3 45 0x46536140602517196d2608412312802711)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 3 45 0x444229a81909064400b0802440c11120e3)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 3 42 0x881242326470824a05950010069b214) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 3 45 0x24db88a6814626881024916624c32d30dc)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 3 44 0x2986820d268c2db8e24546e36c331b518) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 3 43 0xd11202e410349408810321b06001961c) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 3 45 0x18d070b0918a05248a44d04c28d925480b)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 3 45 0x121941b28301052345c81850c89b891414)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 3 44 0x20b64050c90405828a65190468041b459) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 3 45 0x30806914c08416944c40627217210e301b)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 3 44 0x2d909182444231889c8d02e24118a4494) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 3 44 0x4410c901265b8412196122184e32d42a0) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 3 44 0x64311090c3096db3032080844236646c3)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 3 44 0x49b90191929064a2094a12a44242da814)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 3 44 0x3046c945410a6993030d320c253453490) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 3 45 0x46a344c68910304c4128930e152009301b)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 3 42 0x228424640e16d33010230d384044b094) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 3 44 0x8c166180889a68b21011c4588538a3253) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 3 44 0x70820929a2c151c20a21464a9046db488)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 3 45 0x325931a05290452062084c6c86d801a211)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 3 42 0x204042580136036d44e22d284c820914) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 3 45 0x22927104c188364382409104250c0a0702)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 3 44 0x81b8010e241182120351968a6402e240a) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 3 43 0x4a0d10a128b85b20b20004350422245b) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 3 45 0x22024518dc0c042340310b7034e14da221)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 3 45 0x451c8008498134022c02dc2088646da852)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 3 42 0x2325a2816d18992420e088c4a2021014) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 3 45 0x324906104c0436a12a301070270b30a019)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 3 44 0x2904844838a244c7015241042db69125c) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 3 43 0x1208618c24834a08828813018186986c2) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 3 45 0x28e26426232a46498832a225161c0cb68a)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 3 45 0x20c349171009b8c852001206224282091b)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 3 44 0x8c22c02a16a250a4243144992c12028dc) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 3 45 0x32a14915139226d211a88a6124c26094c4)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 3 44 0x91370309248128368c66368b6d32990e0) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 3 44 0x2440d99119144809139086d329c811651) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 3 45 0x121148460248460b69940109b49181a2a1)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 3 45 0x161931412231905061a68310b2c928181b)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 3 44 0x8240c04096a28a132472030b45a6e20a3) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 3 45 0x200c6024824a144a6c80c264045b721442)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 3 44 0x28460084c0595182984d268125830c609) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 3 44 0x8a209985a2c802051244b0c10a4224894) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 3 45 0x268444b32368949a71429c09225a88860c)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 3 45 0x26d23226d344944906340150944084c65c)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 3 44 0x2dc21a0638490d460a00a65c0e344a211) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 3 45 0x20846ca8e369a45b0098a011c91c819120)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 3 44 0x85b12129c0126216984916904c111a8cb) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 3 44 0x52125a6c940a6120a13090492e12cb283) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 3 45 0x305832102024b8d88e204b094663110601)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 3 45 0x32ca0c44a481466429970b4996a251c20a)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 3 44 0x8604e430c41808b0980dc058802100442) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 3 45 0x30202588c42c141064148101050b0a20cc)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 3 44 0x80232386480a85b7180e16c005a29a4a0) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 3 44 0x20330c12140b88c61190a88c45b8602a0) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 3 45 0x102280390431b40b0040dc1204c22a240c)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 3 45 0x440090c62225445290c01b48c44a8e0219)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 3 44 0x90830221988a0db09465c81a2cb882688) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 3 45 0x20e34d289828905c0d449932051c00c8e3)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 3 44 0x2835022a092221344c71b8916537082a4) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 3 44 0x24b61b0c090b2e04c16194518900d34da) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 3 45 0x40080d440822420410249c20070b66451a)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 3 45 0x408b8a10612c16984c98622e01212426d1)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 3 44 0x2420082940180580d22c288a8a1488218) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 3 45 0x26a44038191231112618984da092712813)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 3 44 0x24b84090b4113146514d950a841408724) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 3 44 0x4020a28196e361050830a2c44188540a0) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 3 45 0x20986498590db0828d445461968205c663)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 3 45 0x40e050300c22060970c6034232d948c85c)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 3 44 0x2422d341930984486004929080c70b850) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 3 45 0x390068140144c8e3244858912009111619)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 3 44 0x2608da8ca49331b4c46c90415184d2298) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 3 44 0x4d24cc09b69931871142349b0505194a2) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 3 45 0x10d26c46032140cc3024418cb51991b291)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 3 45 0x304480150b4920a331c8914a16516ca4c4)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 3 44 0x9196a224c6d261a8908840612ca110450) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 3 45 0x14026244822c941811480c8488a125a301)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 3 44 0x90a40128484b70325c68b65411c264000) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 3 44 0x44a80a4d81236c18d82604ca2924828d9) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 3 45 0x11110e221c0e380a49a0e2712010909094)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 3 45 0x43046200118608927182e484871c8248a0)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 3 44 0x24c0e32846d422305821185929972008b) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 3 44 0x29a48a9092e09140940d121382090871b)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 3 44 0x3083020842e468c0e04c0649408249259) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 3 43 0x5b0c924448950c01a5210d124165b202) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 3 45 0x210824c49b8420632d250250c46101c4d3)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 3 44 0x69070b7030884d12c06dc10365b41a458)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 3 44 0x25912130164921b49a923662412640103) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 3 45 0x32029190530192806612920c124a8e040b)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 3 42 0x2160030a2e2263651852688619323921) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 3 44 0x71c08282022481c08071290824271811a) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 3 44 0x80828a8ca7084c460106368a2d8914518)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 3 45 0x10404528602184a16dc7090848205224a2)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 3 44 0x90950b21832252085802132411101a049) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 3 42 0x1141046365070a85b2db04224131b203)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 3 44 0x2518536cc6214006d22518216e27106a3) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 3 41 0x43246104904141204a14d904c29251a) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (encodedSized 8 3 45 0x380088926361c29a85231091361c85b842)
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 3 45 0x10d92c041401029944a1030d10e1853004)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 3 42 0x96900ca29c61c21c04b4d850192044b) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 3 45 0x12590d305048825408921b29104b02250b)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 3 44 0x2490d962210388b05871290c4d100a904) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 3 43 0x11c88a6db10021171a8cc2d251b44a4c4) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
def R35 : Digits := (encodedSized 8 3 43 0x8464a81802191171a09a6c34cb6c4911)
theorem u35 : PowerClaim 5 F R34 1 R34 := powOneStep 5 _ _
def r35_2 : Digits := (encodedSized 8 3 45 0x389469184892171c51040b44b2c009c060)
theorem p35_2 : PowerClaim 5 F R34 2 r35_2 := by
  exact mulStep 5 F R34 R34 r35_2 (encodedSized 8 3 44 0x8c26998cc7010122934ca69b44a211852) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 8 3 44 0x4484dc51861c8240148200ca70a22089a)
theorem p35_4 : PowerClaim 5 F R34 4 r35_4 := by
  exact mulStep 5 F r35_2 r35_2 r35_4 (encodedSized 8 3 44 0x8d20d38d125b2a02886a485a904400464) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
theorem p35_5 : PowerClaim 5 F R34 5 R35 := by
  exact mulStep 5 F r35_4 R34 R35 (encodedSized 8 3 43 0x530842844c14016942cb120004698284) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
theorem frob35 : FrobClaim 5 F 35 R35 :=
  powerStepAt 5 F R34 R35 34 35 (by decide) frob34 p35_5
def R36 : Digits := (encodedSized 8 3 45 0x485290021260b0198098ca30b0d922291b)
theorem u36 : PowerClaim 5 F R35 1 R35 := powOneStep 5 _ _
def r36_2 : Digits := (encodedSized 8 3 45 0x48984104146c85130ca51910460b2902da)
theorem p36_2 : PowerClaim 5 F R35 2 r36_2 := by
  exact mulStep 5 F R35 R35 r36_2 (encodedSized 8 3 40 0x90c92129b11806449949984c120312) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 8 3 45 0x321424b8846c42c88085094586e1893509)
theorem p36_4 : PowerClaim 5 F R35 4 r36_4 := by
  exact mulStep 5 F r36_2 r36_2 r36_4 (encodedSized 8 3 44 0x2e18c089470321870c4c112400380090c) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
theorem p36_5 : PowerClaim 5 F R35 5 R36 := by
  exact mulStep 5 F r36_4 R35 R36 (encodedSized 8 3 42 0xb8d005130909281c8cb2d480241021c) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
theorem frob36 : FrobClaim 5 F 36 R36 :=
  powerStepAt 5 F R35 R36 35 36 (by decide) frob35 p36_5
def R37 : Digits := (encodedSized 8 3 45 0x26996595082e180a45202488c4800106da)
theorem u37 : PowerClaim 5 F R36 1 R36 := powOneStep 5 _ _
def r37_2 : Digits := (encodedSized 8 3 45 0x38d24206446d821a8ca6928036002d1124)
theorem p37_2 : PowerClaim 5 F R36 2 r37_2 := by
  exact mulStep 5 F R36 R36 r37_2 (encodedSized 8 3 44 0x2ca61c3137085028c94040410a0281850) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 8 3 45 0x3008821110108109323053299300881292)
theorem p37_4 : PowerClaim 5 F R36 4 r37_4 := by
  exact mulStep 5 F r37_2 r37_2 r37_4 (encodedSized 8 3 44 0x8d928190281b70485a2da912300704722) R36 7 2 2 4 (by decide) p37_2 p37_2 (by decide)
theorem p37_5 : PowerClaim 5 F R36 5 R37 := by
  exact mulStep 5 F r37_4 R36 R37 (encodedSized 8 3 44 0x5018e22e205b4c30db6044618dc8ca64a) R36 7 4 1 5 (by decide) p37_4 u37 (by decide)
theorem frob37 : FrobClaim 5 F 37 R37 :=
  powerStepAt 5 F R36 R37 36 37 (by decide) frob36 p37_5
def R38 : Digits := (encodedSized 8 3 45 0x36114544d46939228643206d968128989c)
theorem u38 : PowerClaim 5 F R37 1 R37 := powOneStep 5 _ _
def r38_2 : Digits := (encodedSized 8 3 45 0x23218924a411028320c4542632804a1418)
theorem p38_2 : PowerClaim 5 F R37 2 r38_2 := by
  exact mulStep 5 F R37 R37 r38_2 (encodedSized 8 3 44 0x86209845985c85b6045036010446040ca) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 8 3 44 0x4140e18d410c8d405b81a08c2e0024294)
theorem p38_4 : PowerClaim 5 F R37 4 r38_4 := by
  exact mulStep 5 F r38_2 r38_2 r38_4 (encodedSized 8 3 44 0x8ca02428b81309050372200164b8d44c3) R37 7 2 2 4 (by decide) p38_2 p38_2 (by decide)
theorem p38_5 : PowerClaim 5 F R37 5 R38 := by
  exact mulStep 5 F r38_4 R37 R38 (encodedSized 8 3 43 0x1049094412d002429061c2a20c309951a) R37 7 4 1 5 (by decide) p38_4 u38 (by decide)
theorem frob38 : FrobClaim 5 F 38 R38 :=
  powerStepAt 5 F R37 R38 37 38 (by decide) frob37 p38_5
def R39 : Digits := (encodedSized 8 3 45 0x20a148b64a30b9242818142db093411201)
theorem u39 : PowerClaim 5 F R38 1 R38 := powOneStep 5 _ _
def r39_2 : Digits := (encodedSized 8 3 45 0x280b0a08c93230e465261b0c841b488241)
theorem p39_2 : PowerClaim 5 F R38 2 r39_2 := by
  exact mulStep 5 F R38 R38 r39_2 (encodedSized 8 3 44 0x8928e16485194c40a4483648443261850) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 8 3 44 0x91c90945241c489201023241701803848)
theorem p39_4 : PowerClaim 5 F R38 4 r39_4 := by
  exact mulStep 5 F r39_2 r39_2 r39_4 (encodedSized 8 3 44 0x8110c406121a0d328b0441046d361845b) R38 7 2 2 4 (by decide) p39_2 p39_2 (by decide)
theorem p39_5 : PowerClaim 5 F R38 5 R39 := by
  exact mulStep 5 F r39_4 R38 R39 (encodedSized 8 3 43 0x886818a471824208105b90068448c44a) R38 7 4 1 5 (by decide) p39_4 u39 (by decide)
theorem frob39 : FrobClaim 5 F 39 R39 :=
  powerStepAt 5 F R38 R39 38 39 (by decide) frob38 p39_5
def R40 : Digits := (encodedSized 8 3 45 0x328102069a0cc0d16d969a2d12922232d9)
theorem u40 : PowerClaim 5 F R39 1 R39 := powOneStep 5 _ _
def r40_2 : Digits := (encodedSized 8 3 44 0x25b71c10b2002546142e20cb299814861)
theorem p40_2 : PowerClaim 5 F R39 2 r40_2 := by
  exact mulStep 5 F R39 R39 r40_2 (encodedSized 8 3 44 0x91824411961189b8d12cb8d84418044d8) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 8 3 44 0x6d971c8a40e28cb81a2e131144051c103)
theorem p40_4 : PowerClaim 5 F R39 4 r40_4 := by
  exact mulStep 5 F r40_2 r40_2 r40_4 (encodedSized 8 3 42 0xb8e065b4d98038618108a0102659494) R39 7 2 2 4 (by decide) p40_2 p40_2 (by decide)
theorem p40_5 : PowerClaim 5 F R39 5 R40 := by
  exact mulStep 5 F r40_4 R39 R40 (encodedSized 8 3 43 0x5331140046490a4c28984c92880c04d9) R39 7 4 1 5 (by decide) p40_4 u40 (by decide)
theorem frob40 : FrobClaim 5 F 40 R40 :=
  powerStepAt 5 F R39 R40 39 40 (by decide) frob39 p40_5
def R41 : Digits := (encodedSized 8 3 45 0x30cb88c8d48428022a12d3019288112849)
theorem u41 : PowerClaim 5 F R40 1 R40 := powOneStep 5 _ _
def r41_2 : Digits := (encodedSized 8 3 44 0x2646982412da49345801b00280048b484)
theorem p41_2 : PowerClaim 5 F R40 2 r41_2 := by
  exact mulStep 5 F R40 R40 r41_2 (encodedSized 8 3 44 0x8231212c26d264c0e320491b6424486c1) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 8 3 45 0x120a6001246d166472091008b692719653)
theorem p41_4 : PowerClaim 5 F R40 4 r41_4 := by
  exact mulStep 5 F r41_2 r41_2 r41_4 (encodedSized 8 3 42 0xb31292025b28172041045228485a814) R40 7 2 2 4 (by decide) p41_2 p41_2 (by decide)
theorem p41_5 : PowerClaim 5 F R40 5 R41 := by
  exact mulStep 5 F r41_4 R40 R41 (encodedSized 8 3 44 0x6906138c161884005285a2db8634520d1) R40 7 4 1 5 (by decide) p41_4 u41 (by decide)
theorem frob41 : FrobClaim 5 F 41 R41 :=
  powerStepAt 5 F R40 R41 40 41 (by decide) frob40 p41_5
def R42 : Digits := (encodedSized 8 3 45 0x190b80984b90361b21401b2a38db2488d9)
theorem u42 : PowerClaim 5 F R41 1 R41 := powOneStep 5 _ _
def r42_2 : Digits := (encodedSized 8 3 45 0x22616988e428305a01988070c4928e2283)
theorem p42_2 : PowerClaim 5 F R41 2 r42_2 := by
  exact mulStep 5 F R41 R41 r42_2 (encodedSized 8 3 44 0x91806470849c2888ca48b9113088238a4) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 8 3 45 0x369065401050865a41a8d311220c20b85a)
theorem p42_4 : PowerClaim 5 F R41 4 r42_4 := by
  exact mulStep 5 F r42_2 r42_2 r42_4 (encodedSized 8 3 44 0x8e49186510434d19204c871b20251a4d9) R41 7 2 2 4 (by decide) p42_2 p42_2 (by decide)
theorem p42_5 : PowerClaim 5 F R41 5 R42 := by
  exact mulStep 5 F r42_4 R41 R42 (encodedSized 8 3 44 0x8e480811b4e466285c50b64128181b613) R41 7 4 1 5 (by decide) p42_4 u42 (by decide)
theorem frob42 : FrobClaim 5 F 42 R42 :=
  powerStepAt 5 F R41 R42 41 42 (by decide) frob41 p42_5
def R43 : Digits := (encodedSized 8 3 45 0x184446110a10049a0e29238096c991a28a)
theorem u43 : PowerClaim 5 F R42 1 R42 := powOneStep 5 _ _
def r43_2 : Digits := (encodedSized 8 3 45 0x144b64405410b90b4186010e480a24c681)
theorem p43_2 : PowerClaim 5 F R42 2 r43_2 := by
  exact mulStep 5 F R42 R42 r43_2 (encodedSized 8 3 44 0x3128e46588820236132d220b4944e3218) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 8 3 45 0x246388a21a7230c468a220699423318499)
theorem p43_4 : PowerClaim 5 F R42 4 r43_4 := by
  exact mulStep 5 F r43_2 r43_2 r43_4 (encodedSized 8 3 44 0x2012008a39018218d464c6c82436984c8) R42 7 2 2 4 (by decide) p43_2 p43_2 (by decide)
theorem p43_5 : PowerClaim 5 F R42 5 R43 := by
  exact mulStep 5 F r43_4 R42 R43 (encodedSized 8 3 44 0x4930817115101026494442dc2a02242a2) R42 7 4 1 5 (by decide) p43_4 u43 (by decide)
theorem frob43 : FrobClaim 5 F 43 R43 :=
  powerStepAt 5 F R42 R43 42 43 (by decide) frob42 p43_5
def R44 : Digits := (encodedSized 8 3 44 0x8088882e24018e40090012598db6646cb)
theorem u44 : PowerClaim 5 F R43 1 R43 := powOneStep 5 _ _
def r44_2 : Digits := (encodedSized 8 3 45 0x32488d048c24966461169082148c652522)
theorem p44_2 : PowerClaim 5 F R43 2 r44_2 := by
  exact mulStep 5 F R43 R43 r44_2 (encodedSized 8 3 44 0x3085132c884a12388c00b0dc7197020d1) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 8 3 45 0x220909a40a40c66444b6130932927042a1)
theorem p44_4 : PowerClaim 5 F R43 4 r44_4 := by
  exact mulStep 5 F r44_2 r44_2 r44_4 (encodedSized 8 3 44 0x8194a281088c8d90a22a01020e3914724) R43 7 2 2 4 (by decide) p44_2 p44_2 (by decide)
theorem p44_5 : PowerClaim 5 F R43 5 R44 := by
  exact mulStep 5 F r44_4 R43 R44 (encodedSized 8 3 44 0x4414db2523114c02d064305b22449161a) R43 7 4 1 5 (by decide) p44_4 u44 (by decide)
theorem frob44 : FrobClaim 5 F 44 R44 :=
  powerStepAt 5 F R43 R44 43 44 (by decide) frob43 p44_5
def R45 : Digits := (Digits.leaf [0, 1])
theorem u45 : PowerClaim 5 F R44 1 R44 := powOneStep 5 _ _
def r45_2 : Digits := (encodedSized 8 3 44 0x2e28c464964a9186610d151c093841019)
theorem p45_2 : PowerClaim 5 F R44 2 r45_2 := by
  exact mulStep 5 F R44 R44 r45_2 (encodedSized 8 3 42 0x968c31a4cc29308c12329811129a294) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 8 3 44 0x8db0a20044806244831240c8663104491)
theorem p45_4 : PowerClaim 5 F R44 4 r45_4 := by
  exact mulStep 5 F r45_2 r45_2 r45_4 (encodedSized 8 3 42 0xa70930390364311421b6d86c4204410) R44 7 2 2 4 (by decide) p45_2 p45_2 (by decide)
theorem p45_5 : PowerClaim 5 F R44 5 R45 := by
  exact mulStep 5 F r45_4 R44 R45 (encodedSized 8 3 42 0xb6036416112dc40c9236e165271a84c) R44 7 4 1 5 (by decide) p45_4 u45 (by decide)
theorem frob45 : FrobClaim 5 F 45 R45 :=
  powerStepAt 5 F R44 R45 44 45 (by decide) frob44 p45_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 3 45 0x189200472325285921168121988a8a320a) (Digits.leaf [2, 3, 1, 0, 1]) (encoded 8 3 0x500000020014006636480e389024060c641) (encoded 4 3 0x15804500000020002040000) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 5 F 3 := by
  refine ⟨coprimeStep 5 3 F R3 (encodedSized 8 3 45 0x27026d14620e18982c911424a9216c3088) (encodedSized 8 3 45 0x42036606cc6a244964390444a8098538a4) (encoded 8 3 0x6986118126e262329312280448820a44a) (encoded 8 4 0x100000000000000080000020060002000c0408e03a03205000000000000000201) (encoded 16 4 0x101013653437526695a6355030972063050305492064570870506010003800010440413321477966320100100) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 5 F 5 := by
  refine ⟨coprimeStep 5 5 F R5 (encodedSized 8 3 44 0x4d268385888c84406288285248364c824) (encodedSized 8 3 45 0x10114d38648038c98220e29226da2c9061) (encoded 8 3 0x802100c92488db12008c49490125849c) (encoded 8 4 0x400000000000000000000000000000000000000000019592000096000006ca801) (encoded 32 4 0x10884530cc84ad495a4ed6314c8392b7a8ef73e518394c699ce5c9e87940c21c861884000000005241000000021084600000000440) frob5 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 5 F 9 := by
  refine ⟨coprimeStep 5 9 F R9 (encodedSized 8 3 44 0x7035220a422209226446308a400702501) (encodedSized 8 3 45 0x340b5046cc70a9232547226cc8092a211c) (encoded 8 3 0x1112533108d20002882a28a060864c014) (encoded 8 4 0x800000000000000000000000000000000000000000000000002a890380000009) (encoded 32 4 0x8001194c5218cb3198b4b5b1709516b993831f48c5ef849ab7350f6494b44965325c7384e1118811982000c0000003000230040000800) frob9 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 5 F 15 := by
  refine ⟨coprimeStep 5 15 F R15 (encodedSized 8 3 45 0x24a40998da0132d040146102228a6214c9) (encodedSized 8 3 45 0x370288c28421244c8228e0624508651712) (encoded 8 3 0x2d06184a232321131a41c3198d20d011b) (encoded 16 4 0x11000000110030000000941723248b9dbee8354b898a360358a4432301203121111) (encoded 16 4 0x11136565aa57a62477937500206b1700220724301500000000000000000000000000100000000010010000000) frob15 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 45 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 45 (by decide) (by decide) (by decide) R45 frob45 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 22 at hle
  change d ∣ 45 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he9 : d = 9
  · subst d; exact coprime9
  by_cases he15 : d = 15
  · subst d; exact coprime15
  interval_cases d <;> norm_num at *
end Factor220

namespace Factor221
def F : Digits := (encodedSized 2 4 96 0x8000808b800000008000808b)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 7 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 7 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 7 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 2 17 0x10000)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf []) 7 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 3 33 0x100000000)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (Digits.leaf []) 7 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 4 65 0x10000000000000000)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (Digits.leaf []) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 4 66 0x30000000100010114)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 34 0x20002022c) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 68 0xe0000000400040454)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 36 0xa000a0a9c) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 72 0xec0000004400444100)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 40 0xa800a8a170) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 80 0xece00000444044014440)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 48 0xa8a0a801d9c0) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 95 0x6ce06c8bc44000018000808b)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 64 0xa8a0000171617001) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 65 0x1a8a0a80000000000)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 94 0x28a0808a59c1d8008000808b) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 93 0x1d81819fc44044011d808089)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 34 0x28882022f) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 94 0x34e484da13a39006b6408087)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 90 0x2a282a28767000f27c88832) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 95 0x4e4b4e9c8a31b864c40f0f0a)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 92 0xa20a20a966170e39c8803ad) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 95 0x4000dc6bb0b864ca04010e8f)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 94 0x20a800006170e3b602290fc1) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 95 0x5ce05cb8e4400001ca440000)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 94 0x2000202262a08a81876091fb) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 65 0x172e4b81000000000)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 94 0x22a08a80cfc1d80000000000) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 94 0x3b58d603150454116b1d9714)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 34 0x22a0a802c) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 95 0x41adf685de9b72c5a81adadf)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 92 0xa8a28009d14c589dbc6709d) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 95 0x728b0c8675079cf2e9e56563)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 94 0x2002a882e02531453476f9e2) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 95 0x542e959bbe5c94cb2a97be0c)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 94 0x2a08aaaad41101147d58ffaf) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 94 0x399b17fdf2215cb9dccdae8f)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 94 0x22202aa84442115162277aed) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 95 0x65cbae664b97979e3972dc83)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 92 0xa828802950505161bd2cd42) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 95 0x70cfb3873d26f49b80005239)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 94 0x282288827867e19f619f6174) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 93 0x12fbc6826b55e0bfb7a5dd7f)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 94 0x2a008a82760969fd629eb55a) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 91 0x522248e470cfecff3531d13)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 90 0x208a8802eb1fd154460fbb2) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 93 0x11916c1d55670d4958c2b5df)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 86 0x22082a20cc303032af99a6) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 94 0x3522ce2dc35387121a914888)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 90 0x202800284070404ff450dc3) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 94 0x2f390110de725c09c1f20a87)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 92 0xa22022014441013d7b69f25) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 94 0x3390110189eb4ed67b6c0070)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 92 0x8aa022019d6172ebb78a26b) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 93 0x18ce594bdb0a961454c78009)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 92 0xa0a880016172e02b0b3b2af) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 95 0x419cc2e0d3d4b1a920ce0044)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 90 0x280a22a25836358e08f054b) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 95 0x67008b81350286a4b30a9110)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 4 94 0x2002a280e00d8d61a21c9700) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 94 0x3ece3ee8b86a0041d22f97ff)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 4 94 0x282a2800d8d600037349700d) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 95 0x46b05d855afca1ec07b14a5f)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 92 0xaa8aa0a97d9c3520028a796) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 95 0x55b65be7206cca01426c208b)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 94 0x2028aa0a42533ea085b456fa) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 95 0x5bb8808a3772db6c5a10808b)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 4 94 0x2222a82a64cf3cf0ab70808a) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 95 0x5b6dede836dadac5edb6805f)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 4 94 0x228aa82a679d1703edb65be6) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 95 0x51454541b6db6db68a28f398)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 94 0x228a0a08edb6db6f1e7b4db3) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 93 0x167171706356356340441222)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 94 0x22020200ee0ee0ee2ce2ec0e) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 94 0x2d3b3b39063d3b0610003d14)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 90 0x228282806585e065a762e70) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 91 0x76d0fdc08b60edb0100066a)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 92 0x8a202201be61d9e0eda19c6) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 88 0xd4dbb9006b6db6000000d4)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 86 0x2a2888007e79e601a9b6f0) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 79 0x6ddc0000b664b6db006a)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 80 0xa2200001e663e79edbc6) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 95 0x79e7e7e05145145114511404)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 62 0x28a28a2879e745c0) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 95 0x4c0c8c8aef96f96edbe4f21b)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 94 0x2a828280d58d58d7ad78f581) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 95 0x70cf4f4761a041e5d0ceeef9)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 94 0x20a02022e9c0a963e089c9f4) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 95 0x4aab54b1be55f5fe0100eb4c)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 94 0x2a008a82dca963fe1557d7f3) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 95 0x57b9209c21dd999b000013aa)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 94 0x2088a820e999999eaf72ce46) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 94 0x3d368bb9363bdbd2464df0d4)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 94 0x222aa888465f9f845c54d6f0) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 95 0x698a80a0cef34e79a7f34fb7)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 92 0xaa20080bd44bcf31e511405) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 95 0x6441c48a7c9785d998d7a5fb)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 94 0x2882a820f92f8b3b51ac426a) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 95 0x54104441a96071178c119d80)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 94 0x28200808d2c0e22d3003330b) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 93 0x160101166370020155504114)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 94 0x22202000ece22c002c02022c) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 94 0x2c02022d073804022a280228)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 90 0x2280228067000062e740228) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 84 0xb0b8c0ce1010908a30b9a)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 92 0x8a008a019c0001a19d008a6) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 88 0xb0b8ce0010109a003a39a0)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 72 0x8a000001b6011700fc) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 79 0x7eb800009a109a811010)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 80 0x8a000001b6a9b700fd70) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 95 0x7eb8cec05410100110100000)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 3 62 0x2aa8a00077711700) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 95 0x4e00808aeea8cec0c400808b)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 94 0x2aa8a000d7d917019c000001) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 95 0x7d71e08864a8444199d8419f)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 4 94 0x20a8208ae17000034953c2a6) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 94 0x2705e2aa7ae33b07b5a366f3)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 4 94 0x2aa2008875c6760da7cd2a12) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 93 0x1290aa224c7b1077b2f66bfb)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 4 92 0x82a0800307600cdc24da91a) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 93 0x185c599d4308d750c6ddc49f)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 90 0x208800a2eb1ac031d0932a6) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 95 0x41d8c22c92d032a1309a20a8)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 90 0x2802022a702e5c0c08dc723) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 95 0x7600b8b13402a684a60a22a0)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 94 0x200282a0c00fcf012217bea0) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 92 0xcec0cffaa680041e845ade9)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 94 0x2a282a00fcf00003e9dbea0f) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 92 0xc0cfffe90e4e9e40d0de900)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 88 0xa0a800016173ca8aa0a7d7) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 93 0x147e408bc0e400a1aa20aa23)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 4 88 0xa0000003caa961d6b7d7d9) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 94 0x3330b80197746ba815545440)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 90 0x220288a04405dd8e661f08b) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 93 0x1b776c1fce0a0a019bfc6d09)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 4 92 0xa0a0000161616038b36aaaf) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 95 0x495c6cda47cb6f3f76735287)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 4 90 0x28a28a2af3e5e7c7c5e5632) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 95 0x42a14a4e34c633f15ec6abd3)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 4 94 0x20820200430ccfc23a4fe932) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 95 0x4ac4c08a341c9d160f45194b)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 94 0x2008a82860b9b22e0903330a) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 4 95 0x6d811c8b349da021f8080889)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 94 0x2088808a4339c2e12bba0aa4) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 94 0x3b03b88a68e3c1125141908f)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 4 94 0x28a2a88a59c580047606f08a) 8 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (encodedSized 2 4 94 0x200ccc2bcb8f440ba106463c)
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 4 92 0xa8a0a8a97160015a01d1c8f) 8 77 78 (by decide) frob77 (by decide)
def R79 : Digits := (encodedSized 2 4 95 0x6cceacfd984440b0d47ead8f)
theorem frob79 : FrobClaim 2 F 79 R79 :=
  squareStep F R78 R79 (encodedSized 2 4 92 0x80008a810000143d9c808ed) 8 78 79 (by decide) frob78 (by decide)
def R80 : Digits := (encodedSized 2 4 95 0x4e00d8677cb0f4e8ee01aaa3)
theorem frob80 : FrobClaim 2 F 80 R80 :=
  squareStep F R79 R80 (encodedSized 2 4 94 0x28a08822f16143f148a0cda2) 8 79 80 (by decide) frob79 (by decide)
def R81 : Digits := (encodedSized 2 4 95 0x58ec58b0b0a800018a800000)
theorem frob81 : FrobClaim 2 F 81 R81 :=
  squareStep F R80 R81 (encodedSized 2 4 94 0x20a8208ac3f08a010458994b) 8 80 81 (by decide) frob80 (by decide)
def R82 : Digits := (encodedSized 2 4 65 0x162c4e8a000000000)
theorem frob82 : FrobClaim 2 F 82 R82 :=
  squareStep F R81 R82 (encodedSized 2 4 94 0x22808a00ed81716000000000) 8 81 82 (by decide) frob81 (by decide)
def R83 : Digits := (encodedSized 2 4 94 0x385cd914140450117819d802)
theorem frob83 : FrobClaim 2 F 83 R83 :=
  squareStep F R82 R83 (encodedSized 2 3 34 0x2280a8a2e) 8 82 83 (by decide) frob82 (by decide)
def R84 : Digits := (encodedSized 2 4 95 0x4fb3c8f5da9162e5e6a5e6ab)
theorem frob84 : FrobClaim 2 F 84 R84 :=
  squareStep F R83 R84 (encodedSized 2 4 92 0xa80282a9702e5c97aae74bd) 8 83 84 (by decide) frob83 (by decide)
def R85 : Digits := (encodedSized 2 4 93 0x1f30dfe1b1ae8e5e8e4e9e40)
theorem frob85 : FrobClaim 2 F 85 R85 :=
  squareStep F R84 R85 (encodedSized 2 4 94 0x20aaaa8249579c9722f6a34b) 8 84 85 (by decide) frob84 (by decide)
def R86 : Digits := (encodedSized 2 4 95 0x7e007f8797fe1a019a019a79)
theorem frob86 : FrobClaim 2 F 86 R86 :=
  squareStep F R85 R86 (encodedSized 2 4 90 0x2aa08a827fc96036a0369ff) 8 85 86 (by decide) frob85 (by decide)
def R87 : Digits := (encodedSized 2 4 95 0x7f0c7f757ee800017e1a808b)
theorem frob87 : FrobClaim 2 F 87 R87 :=
  squareStep F R86 R87 (encodedSized 2 4 94 0x2aa82a80d7daaaa8822f7fd6) 8 86 87 (by decide) frob86 (by decide)
def R88 : Digits := (encodedSized 2 4 65 0x1fffe01e400000000)
theorem frob88 : FrobClaim 2 F 88 R88 :=
  squareStep F R87 R88 (encodedSized 2 4 94 0x2aaa2a22d556a9608000808b) 8 87 88 (by decide) frob87 (by decide)
def R89 : Digits := (encodedSized 2 4 94 0x2aaa8028d55555557fffd57f)
theorem frob89 : FrobClaim 2 F 89 R89 :=
  squareStep F R88 R89 (encodedSized 2 3 34 0x2aaa8028d) 8 88 89 (by decide) frob88 (by decide)
def R90 : Digits := (encodedSized 2 4 95 0x44440041dddddddd9999dd98)
theorem frob90 : FrobClaim 2 F 90 R90 :=
  squareStep F R89 R90 (encodedSized 2 4 92 0x88880083bbbbbbbb3333bb3) 8 89 90 (by decide) frob89 (by decide)
def R91 : Digits := (encodedSized 2 4 93 0x101000116161616171716160)
theorem frob91 : FrobClaim 2 F 91 R91 :=
  squareStep F R90 R91 (encodedSized 2 4 94 0x20200022c2c2c2c2e2e2c2e0) 8 90 91 (by decide) frob90 (by decide)
def R92 : Digits := (encodedSized 2 4 89 0x10000011701170116011600)
theorem frob92 : FrobClaim 2 F 92 R92 :=
  squareStep F R91 R92 (encodedSized 2 4 90 0x20000022e022e022c022e00) 8 91 92 (by decide) frob91 (by decide)
def R93 : Digits := (encodedSized 2 4 81 0x100010116000101160000)
theorem frob93 : FrobClaim 2 F 93 R93 :=
  squareStep F R92 R93 (encodedSized 2 4 82 0x20002022c0002022e0000) 8 92 93 (by decide) frob92 (by decide)
def R94 : Digits := (encodedSized 2 4 65 0x10001011600000000)
theorem frob94 : FrobClaim 2 F 94 R94 :=
  squareStep F R93 R94 (encodedSized 2 4 66 0x20002022e00000000) 8 93 94 (by decide) frob93 (by decide)
def R95 : Digits := (Digits.leaf [0, 1])
theorem frob95 : FrobClaim 2 F 95 R95 :=
  squareStep F R94 R95 (encodedSized 2 3 34 0x20002022e) 8 94 95 (by decide) frob94 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 94 0x3fffc03cbfffffffc0003fc3) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x7fff00707fffffff00007f04) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 4 95 0x621f29f41f531729dcb907a7) (encoded 2 2 0xc43e971d) (encoded 4 4 0x10040059544555a5849441540000000010000054505555a585544541) (encoded 2 3 0x1ca0040000000000) frob5 (by decide) (by decide)⟩
theorem coprime19 : FrobCoprime 2 F 19 := by
  refine ⟨coprimeStep 2 19 F R19 (encodedSized 2 4 94 0x3b58d603150454116b1d9716) (encodedSized 2 4 95 0x6aaac06d155555553fff9532) (encoded 2 4 0x10145054247c91f257dd4f73) (encoded 2 1 0x8993) (encoded 16 5 0x11112121222222323324222132234322334332222346333444444324454645545474547487a7b6b5a777a696b6c5c6858494838383857464736373737565757474736374657574746443455554435353223121311110110000000000000) frob19 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 95 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 95 (by decide) (by decide) (by decide) R95 frob95 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 47 at hle
  change d ∣ 95 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he19 : d = 19
  · subst d; exact coprime19
  interval_cases d <;> norm_num at *
end Factor221

namespace Factor222
def F : Digits := (encodedSized 2 3 49 0x1b442c9f2c877)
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
def R6 : Digits := (encodedSized 2 3 48 0xdec864ed2970)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 17 0x1c210) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 48 0xd71b64c4b2f2)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 47 0x6d0cf8a8e546) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 46 0x3d3a00dfc1b5)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 47 0x6d7dd3f87a3b) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 48 0x8fcd9eeed088)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 43 0x6a7331ddf03) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 43 0x5a71735f948)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 47 0x70ee2258a058) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 48 0xdaa175d677b4)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 37 0x1d948e743c) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 48 0xd92eb51d3b2b)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 47 0x6d10c2f89235) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 47 0x4ae50e2cd570)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 47 0x6d1678442917) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 47 0x5ed8a569b6f4)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 45 0x1c56efa9983c) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 47 0x79533d44d433)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 45 0x1d88d8810edd) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 47 0x6147efdbef83)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 45 0x1a9a01374afa) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 48 0xdf26a40daa51)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 45 0x1b28944f53dc) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 48 0xaccce4a257ae)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 47 0x6d0d517ec8a9) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 48 0x81fc5690bdfc)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 47 0x77e0aa1558b8) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 44 0xbe2bc5ce0ed)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 47 0x708589f8d3cf) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 48 0xd8457234188c)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 39 0x7625d9676f) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 48 0xba06a3287d57)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 47 0x6d17a10bc611) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 48 0xd9d2b4c21cdc)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 47 0x7639ff0a2b73) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 46 0x33df58aa3485)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 47 0x6d161247f737) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 47 0x447eeb26ef35)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 43 0x6ccf5c6c5cc) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 48 0xd7d2d93b4519)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 45 0x1c3d33f20358) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 47 0x66957a5949e9)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 47 0x6d7dbf2c63b8) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 46 0x3ce9a7be42d6)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 45 0x1b321275f021) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 47 0x5801bd0eabb9)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 43 0x6a69c6cdc7f) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 48 0x9b2984274fed)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 45 0x1d939cdd1414) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 47 0x63bcb6fc5016)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 47 0x713078663fd1) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 48 0xf561166fd3f0)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 45 0x1b2ff614658c) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 48 0x953cd413075b)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 47 0x6a7283381195) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 46 0x38760d668957)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 47 0x715bd4d25e66) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 46 0x24b07dd14977)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 43 0x6bacc488f76) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 48 0xf7a8c237e363)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 43 0x7141558aa6a) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 48 0xcef4803ad190)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 47 0x6a75e7ae0df7) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 48 0xb94bf4de38bf)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 47 0x6cceee89d719) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 48 0xbdbcbb8856ef)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 47 0x763f2914c0de) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 48 0xa5fcb17f685b)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 3 47 0x762362693622) 7 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 3 48 0xded77144f9d7)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 47 0x7791eaee7be6) 7 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 3 48 0xe2812f347a9e)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 47 0x6d0cf9009b65) 7 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 3 45 0x1aea84d20c47)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 3 47 0x6baa1348310d) 7 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 3 47 0x424242c515c9)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 41 0x1b5f73ecc04) 7 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 3 48 0xab92c96c234e)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 3 45 0x1c261c1ee749) 7 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 3 48 0xe9e735fee68b)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 47 0x77fa5cc709b9) 7 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 3 47 0x6b9dad1fe107)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 47 0x6bdc46092116) 7 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (Digits.leaf [0, 1])
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 3 45 0x1b5f753c0fa1) 7 47 48 (by decide) frob47 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 47 0x49e0dc5723e9) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x381300c0780) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 45 0x184d9f710d23) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x9936001200) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 48 0x9118cd1f3261) (encoded 2 0 0xfd) (encoded 4 3 0x15a99511155869a6a555419aaa51) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 47 0x403cf8cd7757) (encoded 2 1 0x70a9) (encoded 4 3 0x55551554955166855d5556565455501) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 3 48 0xdec864ed2972) (encodedSized 2 3 47 0x6b8db2625979) (encoded 2 3 0x34eef55d6fbd) (encoded 8 4 0x800000108808944a41101a05129269a6d2a8b25424b248488249249241) (encoded 4 4 0x145041010140040000000800000000000000000000000) frob6 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 2 F 8 := by
  refine ⟨coprimeStep 2 8 F R8 (encodedSized 2 3 46 0x3d3a00dfc1b7) (encodedSized 2 3 47 0x4270a606b282) (encoded 2 3 0xb71420d7269) (encoded 4 4 0x1490000001085c5150000c06593041041421010505501) (encoded 2 4 0x202a000a1400180000000) frob8 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 2 F 12 := by
  refine ⟨coprimeStep 2 12 F R12 (encodedSized 2 3 48 0xd92eb51d3b29) (encodedSized 2 3 48 0xeac15ee758bc) (encoded 2 3 0x748bd983516f) (encoded 4 4 0x840011000000410410000010500001400056555) (encoded 8 4 0x100480410892486114093122828100402d3049200280040008000200000000000) frob12 (by decide) (by decide)⟩
theorem coprime16 : FrobCoprime 2 F 16 := by
  refine ⟨coprimeStep 2 16 F R16 (encodedSized 2 3 47 0x6147efdbef81) (encodedSized 2 3 48 0x8a6b2313be1a) (encoded 2 3 0x267827a34a55) (encoded 4 4 0x1415510000020000800000000000000000000040016511) (encoded 4 4 0x414402051962cf1ae19e986ff1556425001000000) frob16 (by decide) (by decide)⟩
theorem coprime24 : FrobCoprime 2 F 24 := by
  refine ⟨coprimeStep 2 24 F R24 (encodedSized 2 3 46 0x33df58aa3487) (encodedSized 2 3 47 0x760ef26f8eca) (encoded 2 3 0xfc095eedf01) (encoded 4 4 0x1400000000000004000000000400600598400a1000001) (encoded 8 4 0x4a4914c9011408409089282891480000009240000000000040000001200200) frob24 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 48 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 48 (by decide) (by decide) (by decide) R48 frob48 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 24 at hle
  change d ∣ 48 at hdiv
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
  by_cases he8 : d = 8
  · subst d; exact coprime8
  by_cases he12 : d = 12
  · subst d; exact coprime12
  by_cases he16 : d = 16
  · subst d; exact coprime16
  by_cases he24 : d = 24
  · subst d; exact coprime24
  interval_cases d <;> norm_num at *
end Factor222
