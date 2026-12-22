import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor19
def F : Digits := (encodedSized 8 2 32 0x2e384a72085b0d14c244209c)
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
def R2 : Digits := (encodedSized 2 2 26 0x2000000)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf []) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 2 31 0x11c4831234c905045332284a)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 2 31 0xe124b0e12234916ca8834c2)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 2 20 0x2846426920d480a) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 2 31 0xcb093294054692482521709)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 30 0x221084cb70a40b518643092) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x34188a420481b519252) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 2 31 0x1128104e42ca30a6588480da)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 2 31 0x11b82121a321842614459702)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 2 30 0x985b4d30cc30870b400003) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 2 31 0x10a04a28a2112646c82e36a2)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 2 30 0x921266409051b2a021105b) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 2 30 0xb8442a40208c149b6ca813) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 2 31 0xd84da6c909082410b683460)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 2 31 0x440d905992282144a723710)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 2 30 0xb51192066266370188b719) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 2 31 0x1020c90c34d801924269b290)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 2 30 0xa6035049040a2090249310) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 2 30 0x844a1118c441222321b240) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 2 31 0x8b6e48e191b84b0520d8264)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 2 31 0xc02e44590a0511722920703)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 2 30 0x210588c330389208145c263) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 2 31 0x8c2d405b65449b0c350110a)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 2 30 0x230944543204d30d080b043) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 2 30 0x96d06ca8644d849870949c) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 2 31 0x444e449321224105984a493)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 2 31 0x1206926a308c90c240459911)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 2 30 0x2220a2580488da2d1289600) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 2 31 0x9b31405c0c000b24a8d04d0)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 2 30 0xc02332050964331330a104) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 2 30 0x2125120321149806411849b) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 2 31 0xa28182c90c192189a302849)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 2 31 0x10348105209869326261c418)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 2 30 0xa71980b6c18c08588508e1) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 2 30 0x1886164a09892109229a68a)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 2 30 0xa8c480b6611012a28632d2) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 2 29 0x324a052498051241458260) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 2 31 0x11b0882c20c22ca0241108e0)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 2 31 0xca25921846108961b6da91c)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 2 30 0x2424b4d46cc51189231c083) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 2 31 0xd07112216110e04d2700444)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 2 30 0x2409a0182007200a4314843) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 2 30 0xb32141b043608821013719) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 2 29 0x23202a101a8c800b40150c)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 2 31 0xe410a9200528208e2812684)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 2 30 0x92c070b283052254513614) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 2 31 0x11089248b44b0830a4320101)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 2 30 0x226d405c8002226986a10c0) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 2 30 0xa68350b6c18db323083664) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 2 31 0x5150a69050a85a8040c9650)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 2 30 0x210e451c6642a40c9709208)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 2 26 0x221038d242105971a404) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 2 31 0x1189230d465c05c21a4042a0)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 2 28 0x21020390044820325a6e0) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 2 28 0x66111a6d380445b854888) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 2 29 0x30c18148042e28088138a2)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 2 31 0x8331c25272000051929c312)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 2 30 0x99136936916818196624da) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 2 30 0x1a0dc1094634a351150308c)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 2 30 0x235009194835200200c9858) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 2 29 0x38d384421329021091a852) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 2 31 0x6442389c20071272130c260)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 2 31 0xd38485083144da62340a244)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 2 26 0x2369070424144060c920) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 2 31 0xc13048cc0cc2d165311a31a)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 2 30 0x2025c22369b5118432c3649) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 2 28 0x8d32dc2990148810008d9) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 2 31 0xa32888212204dc49981c911)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 2 31 0x11185145a3240500092608a0)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 2 30 0x80e480c0628d928a4d16e0) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 2 31 0x8468a4048e38c95034614e4)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 2 30 0xb9202930d945a29c8204cc) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 2 30 0x1262131862425121a08c2e1) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 2 31 0xe261c6634598544d928909c)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 2 31 0x6471242010c04b4580e22c3)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 2 30 0x240100cc2cc6cc4016d0852) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 2 31 0x4c21b0d34e481341a081911)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 2 30 0x802270b45c1094e241831a) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 2 30 0x1041c8ca0606d221142141b) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 2 31 0xe00048c809a2129103040c4)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 2 31 0x12471104a40391081c25b21c)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 2 30 0x2226424b8dc88072160a01b) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 2 31 0xc98c80014630d248411b258)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 2 30 0xc44091328c48400011c8cc) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 2 30 0x237098db2612e24a085c2c4) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 2 31 0x10c49a8cc30c30228a4ca402)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 2 31 0xc381b4196e06a09218da650)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 2 30 0x228d82d366130411c7144a4) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 2 29 0x38644194902e01115232db)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 2 30 0x2366169b6a12612c4410853) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 2 28 0x89062421a0e28433028d8) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 2 31 0x907209112cc04b41b6e1124)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 2 30 0x1960a6412d1494263922823)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 2 30 0x89236d205c5248ca6c224c) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 2 31 0x1186844e330b0232598e229c)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 2 28 0x90869805965b2d18d98e0) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 2 30 0xb30a4018e28996a3089409) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 2 31 0x614535206494d16d128c261)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 2 31 0xd97228a44db654690908918)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 2 30 0x2104a42420b1146019214dc) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 2 31 0x5b2a26998524426d3502092)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 2 30 0x2120305a31906351125b05a) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 2 30 0x126e43044da2a48924db313) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 2 30 0x106092a08dc0622036246cb)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 2 31 0xd001149a8cb29c70b100914)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 2 30 0x889911c6922122da44865b) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 2 31 0xe088830a31829c6dc112313)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 2 30 0x207034485087047214032d2) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 2 30 0x1a3032c221270411b65c510) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 2 31 0xa381271c7032d940351929a)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 2 30 0x234414e08d00122a1520059)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 2 28 0x8d00a16810010800d141a) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 2 31 0x439021144d20da0940c30e4)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 2 28 0x25c80b88b481814661113) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 2 29 0x292041a0a042161b89a4d0) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 2 31 0x4386082322228c4024e031b)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 2 31 0xd21136122846810a161488a)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 2 30 0x2409381b86431a61151b81b) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 2 31 0x41040691642322713201653)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 2 30 0x2006308910a4880c2220604) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 2 30 0x1365c2e48c202321249c68a) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 2 31 0xe271c69b28100288368b411)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 2 31 0x1147144014206c36502c9920)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 2 30 0xa30420066225a65b252421) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 2 31 0x984510a38826016c9890521)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 2 30 0xb6544895002e046380a451) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 2 30 0x1250c80b01911985181944b) R22 6 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 2 30 0x1901c0040d42930222d04d4)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 2 31 0xe201b20340009049949140c)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 2 30 0x2225c2ca0cc8dc42386300b) R23 6 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 2 31 0x8c49b0999194e48db4234c3)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 2 30 0x222e40619192c04da6a141a) R23 6 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 2 30 0xb50311240431944a30b721) R23 6 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 2 31 0xd890164469261129c69c8c9)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 2 31 0xa06e32c421b7148a4021921)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 2 28 0x91b8925132d849a688418) R24 6 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 2 31 0x6230005c6e47192588d465c)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 2 30 0x2460b06370b0db6e041b223) R24 6 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 2 29 0x38528044cb2a08e1682508) R24 6 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 2 30 0x1191b6894a02a2042623300)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 2 31 0xc440045c2534498a304409c)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 2 30 0x210c4262459081089614843) R25 6 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 2 31 0x4892048b724320303863883)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 2 30 0x2385328a6897095148c9492) R25 6 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 2 30 0x1a11081352024910951845a) R25 6 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 2 28 0x61130a8a28414138d3721)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 2 31 0xc184b2e304a71250b9234d4)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 2 28 0x88446424b70420b4cb8e4) R26 6 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 2 31 0xc22448938a425131c91c61c)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 2 30 0x2329169961a8e052149104b) R26 6 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 2 29 0x10922244618096c4424851) R26 6 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 2 31 0x10c91085430c0da28b9090a3)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 2 31 0xe350391190426469c694084)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 2 24 0x8d18105235030cb08b) R27 6 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 2 31 0x6070810b5108104d07024e2)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 2 30 0x224248938904600c8119211) R27 6 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 2 27 0xd981a2632802c020a081) R27 6 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 2 31 0x10c11280265484b3180d2012)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 2 31 0x886ca20940c8ca6cb8cc208)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 2 30 0x88082e12824c0462908501) R28 6 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 2 31 0x12341c49c4094419234dc302)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 2 30 0x2280184262209a41c65860a) R28 6 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 2 30 0xa44241951b102643920291) R28 6 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 2 31 0x646586a01136d4464658863)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 2 31 0x9289c68a052860299662892)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 2 30 0x88e288b6832c350a50b8db) R29 6 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 2 31 0x980614834dc0e24e0699523)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 2 30 0x2170390992340084a41231c) R29 6 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 2 30 0x1884970206464b20048908a) R29 6 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (Digits.leaf [0, 1])
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 2 31 0x910548590e465a00870421b)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 2 30 0x801b8628600e38e248170c) R30 6 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 2 31 0x1236090d482261920b4a1458)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 2 30 0x2185264c2438522104222d9) R30 6 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 2 30 0x2311a48271c702512680850) R30 6 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 2 31 0xe31034584928a071a848840) (Digits.leaf [1, 3, 1, 0, 3]) (encoded 8 3 0x5344c0d1a5a0902080000582d9) (encoded 4 2 0x200110000) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 31 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 31 (by decide) (by decide) (by decide) R31 frob31 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 15 at hle
  change d ∣ 31 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor19

namespace Factor20
def F : Digits := (encodedSized 32 3 35 0x5b01a60194181521eb9000182ce81bd068b08f111e1)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 19 F 0 R0 := rootStep 19 _
def R1 : Digits := (encodedSized 2 2 20 0x80000)
theorem u1 : PowerClaim 19 F R0 1 R0 := powOneStep 19 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 19 F R0 2 r1_2 := by
  exact mulStep 19 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 19 F R0 4 r1_4 := by
  exact mulStep 19 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 6 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_8 : Digits := (encodedSized 2 1 9 0x100)
theorem p1_8 : PowerClaim 19 F R0 8 r1_8 := by
  exact mulStep 19 F r1_4 r1_4 r1_8 (Digits.leaf []) R0 6 4 4 8 (by decide) p1_4 p1_4 (by decide)
def r1_9 : Digits := (encodedSized 2 1 10 0x200)
theorem p1_9 : PowerClaim 19 F R0 9 r1_9 := by
  exact mulStep 19 F r1_8 R0 r1_9 (Digits.leaf []) R0 6 8 1 9 (by decide) p1_8 u1 (by decide)
def r1_18 : Digits := (encodedSized 2 2 19 0x40000)
theorem p1_18 : PowerClaim 19 F R0 18 r1_18 := by
  exact mulStep 19 F r1_9 r1_9 r1_18 (Digits.leaf []) R0 6 9 9 18 (by decide) p1_9 p1_9 (by decide)
theorem p1_19 : PowerClaim 19 F R0 19 R1 := by
  exact mulStep 19 F r1_18 R0 R1 (Digits.leaf []) R0 6 18 1 19 (by decide) p1_18 u1 (by decide)
theorem frob1 : FrobClaim 19 F 1 R1 :=
  powerStepAt 19 F R0 R1 0 1 (by decide) frob0 p1_19
def R2 : Digits := (encodedSized 32 3 34 0xb194a2b9346f5110a79e0a39831049ce6a5cd00624)
theorem u2 : PowerClaim 19 F R1 1 R1 := powOneStep 19 _ _
def r2_2 : Digits := (encodedSized 32 3 34 0x1a4820e121190290e02188e884a211946429e5744ec)
theorem p2_2 : PowerClaim 19 F R1 2 r2_2 := by
  exact mulStep 19 F R1 R1 r2_2 (Digits.leaf [7, 2, 1, 6, 1]) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 32 3 34 0x22948a477850b689f2546033bca23000303dac588c1)
theorem p2_4 : PowerClaim 19 F R1 4 r2_4 := by
  exact mulStep 19 F r2_2 r2_2 r2_4 (encodedSized 32 3 33 0x11824e9414cb941ea104e649d0a21002214cd51d8a) R1 7 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_8 : Digits := (encodedSized 32 3 34 0x838b0a32821274844304098c5283b5a491d9190a24)
theorem p2_8 : PowerClaim 19 F R1 8 r2_8 := by
  exact mulStep 19 F r2_4 r2_4 r2_8 (encodedSized 32 3 33 0x43920101ce36a10c7c884791684004a89d0f58450) R1 7 4 4 8 (by decide) p2_4 p2_4 (by decide)
def r2_9 : Digits := (encodedSized 32 3 34 0x2262a0c83a962815a6334ca6bdcd645e234082805b0)
theorem p2_9 : PowerClaim 19 F R1 9 r2_9 := by
  exact mulStep 19 F r2_8 R1 r2_9 (encodedSized 32 2 19 0x11015b806420911aca248a43) R1 6 8 1 9 (by decide) p2_8 u2 (by decide)
def r2_18 : Digits := (encodedSized 32 3 34 0x1054a8c38810d82da81a9b29242113c8f89987349ad)
theorem p2_18 : PowerClaim 19 F R1 18 r2_18 := by
  exact mulStep 19 F r2_9 r2_9 r2_18 (encodedSized 32 3 33 0x4025ae03d6e0202412c2a3a4a48b44c6244a748ef) R1 7 9 9 18 (by decide) p2_9 p2_9 (by decide)
theorem p2_19 : PowerClaim 19 F R1 19 R2 := by
  exact mulStep 19 F r2_18 R1 R2 (encodedSized 32 2 19 0x21e94a2098c4cb0198a740af) R1 6 18 1 19 (by decide) p2_18 u2 (by decide)
theorem frob2 : FrobClaim 19 F 2 R2 :=
  powerStepAt 19 F R1 R2 1 2 (by decide) frob1 p2_19
def R3 : Digits := (encodedSized 32 3 34 0x201605076a5ca8ae1223862139ab539ef7064523547)
theorem u3 : PowerClaim 19 F R2 1 R2 := powOneStep 19 _ _
def r3_2 : Digits := (encodedSized 32 3 34 0x1a6035c35a184900b292d8a1a44f30645795694010c)
theorem p3_2 : PowerClaim 19 F R2 2 r3_2 := by
  exact mulStep 19 F R2 R2 r3_2 (encodedSized 32 3 33 0x6834e23c52d584a439d70715323a061595ca08964) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 32 3 34 0x1ee19c833a229801c8126042116a19d80121ee33968)
theorem p3_4 : PowerClaim 19 F R2 4 r3_4 := by
  exact mulStep 19 F r3_2 r3_2 r3_4 (encodedSized 32 3 33 0x115846d84184521517000a605b22c0ac48d2c3b063) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_8 : Digits := (encodedSized 32 3 34 0x18e2c5c27220a0c4cd540a65b5419320623cae81dee)
theorem p3_8 : PowerClaim 19 F R2 8 r3_8 := by
  exact mulStep 19 F r3_4 r3_4 r3_8 (encodedSized 32 3 33 0x101a9627102b23630034ef894a9120e45ac2c2140c) R2 7 4 4 8 (by decide) p3_4 p3_4 (by decide)
def r3_9 : Digits := (encodedSized 32 3 33 0xd62dee621102b62030ded7a0101384d524e31a5d2)
theorem p3_9 : PowerClaim 19 F R2 9 r3_9 := by
  exact mulStep 19 F r3_8 R2 r3_9 (encodedSized 32 3 33 0x33c5651b50a1b5ae1382424150945c73bc682ca40) R2 7 8 1 9 (by decide) p3_8 u3 (by decide)
def r3_18 : Digits := (encodedSized 32 3 34 0xa03946038a2b9140e604052c50f9316363c5029891)
theorem p3_18 : PowerClaim 19 F R2 18 r3_18 := by
  exact mulStep 19 F r3_9 r3_9 r3_18 (encodedSized 32 2 31 0x45e14396b5386424472944ad6357061e2241243) R2 7 9 9 18 (by decide) p3_9 p3_9 (by decide)
theorem p3_19 : PowerClaim 19 F R2 19 R3 := by
  exact mulStep 19 F r3_18 R2 R3 (encodedSized 32 3 33 0x63ba20090457b6004116d3c57129d43928d22b4e4) R2 7 18 1 19 (by decide) p3_18 u3 (by decide)
theorem frob3 : FrobClaim 19 F 3 R3 :=
  powerStepAt 19 F R2 R3 2 3 (by decide) frob2 p3_19
def R4 : Digits := (encodedSized 32 3 34 0x21200828630ab6adb14a0ed889e78bdc72999143567)
theorem u4 : PowerClaim 19 F R3 1 R3 := powOneStep 19 _ _
def r4_2 : Digits := (encodedSized 32 3 34 0xaa1182c130b2111843a4ef32807001e3348cf23a2c)
theorem p4_2 : PowerClaim 19 F R3 2 r4_2 := by
  exact mulStep 19 F R3 R3 r4_2 (encodedSized 32 3 33 0x95406f2bd0c229ac79c4a52d5241170591cb91cb2) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 32 3 34 0x1ab025f03044023a2f88d28908b28a124008c88b151)
theorem p4_4 : PowerClaim 19 F R3 4 r4_4 := by
  exact mulStep 19 F r4_2 r4_2 r4_4 (encodedSized 32 3 33 0x61902d7b4cf208aa0b6323093282de764192195ad) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_8 : Digits := (encodedSized 32 3 34 0x1526002d421462a80178010040066bde121c86948e8)
theorem p4_8 : PowerClaim 19 F R3 8 r4_8 := by
  exact mulStep 19 F r4_4 r4_4 r4_8 (encodedSized 32 3 33 0x1142ceb03d048ae054190a915c14a0c78297029daf) R3 7 4 4 8 (by decide) p4_4 p4_4 (by decide)
def r4_9 : Digits := (encodedSized 32 3 34 0x24a390ef024ef49c6d2804c586112a8451394613006)
theorem p4_9 : PowerClaim 19 F R3 9 r4_9 := by
  exact mulStep 19 F r4_8 R3 r4_9 (encodedSized 32 3 33 0x8244a88accc529e31b01203430511f05a08d544cc) R3 7 8 1 9 (by decide) p4_8 u4 (by decide)
def r4_18 : Digits := (encodedSized 32 3 34 0x205948321984b1054b12ccc20e10705ec91c4a5ca2e)
theorem p4_18 : PowerClaim 19 F R3 18 r4_18 := by
  exact mulStep 19 F r4_9 r4_9 r4_18 (encodedSized 32 3 33 0x12946a3a56620e2e518ad734f0039002b541249c3) R3 7 9 9 18 (by decide) p4_9 p4_9 (by decide)
theorem p4_19 : PowerClaim 19 F R3 19 R4 := by
  exact mulStep 19 F r4_18 R3 R4 (encodedSized 32 3 33 0x9898ae18c8f944ab438c881c907244f7a97088c8f) R3 7 18 1 19 (by decide) p4_18 u4 (by decide)
theorem frob4 : FrobClaim 19 F 4 R4 :=
  powerStepAt 19 F R3 R4 3 4 (by decide) frob3 p4_19
def R5 : Digits := (encodedSized 32 3 34 0x201501647c48f28e2744526321b091a40384e661020)
theorem u5 : PowerClaim 19 F R4 1 R4 := powOneStep 19 _ _
def r5_2 : Digits := (encodedSized 32 3 34 0xce4b9ed4c02708d8853e311194981d0a7ade92ca50)
theorem p5_2 : PowerClaim 19 F R4 2 r5_2 := by
  exact mulStep 19 F R4 R4 r5_2 (encodedSized 32 3 33 0x91a24d0988f6442a3986b3c072938465018f6a44e) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 32 3 34 0x1a8509b0830ce1ba2648d10009eb2bc054a9088c98c)
theorem p5_4 : PowerClaim 19 F R4 4 r5_4 := by
  exact mulStep 19 F r5_2 r5_2 r5_4 (encodedSized 32 3 33 0x11249d243949228478c1c47c4657adec0302c79430) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_8 : Digits := (encodedSized 32 3 34 0x1e97c5c681e4140c070bca730944489e0539414042a)
theorem p5_8 : PowerClaim 19 F R4 8 r5_8 := by
  exact mulStep 19 F r5_4 r5_4 r5_8 (encodedSized 32 3 33 0x1133091884e163541804ae62d032b90f1144c698c1) R4 7 4 4 8 (by decide) p5_4 p5_4 (by decide)
def r5_9 : Digits := (encodedSized 32 3 34 0x1895a1f15140c0c8608302948cec89c4879e0e8b22d)
theorem p5_9 : PowerClaim 19 F R4 9 r5_9 := by
  exact mulStep 19 F r5_8 R4 r5_9 (encodedSized 32 3 33 0xc5a84860a0763e2411011298619450022dc4310a0) R4 7 8 1 9 (by decide) p5_8 u5 (by decide)
def r5_18 : Digits := (encodedSized 32 3 34 0x24102d6a6156c94444781cb3388a890ab8ad64220e5)
theorem p5_18 : PowerClaim 19 F R4 18 r5_18 := by
  exact mulStep 19 F r5_9 r5_9 r5_18 (encodedSized 32 3 33 0xb848002a4cc6acd2440467a5c0301625954709d0c) R4 7 9 9 18 (by decide) p5_9 p5_9 (by decide)
theorem p5_19 : PowerClaim 19 F R4 19 R5 := by
  exact mulStep 19 F r5_18 R4 R5 (encodedSized 32 3 33 0x38242a2b1695186031c528344a528e78b0a5501f0) R4 7 18 1 19 (by decide) p5_18 u5 (by decide)
theorem frob5 : FrobClaim 19 F 5 R5 :=
  powerStepAt 19 F R4 R5 4 5 (by decide) frob4 p5_19
def R6 : Digits := (encodedSized 32 3 34 0x5223ccb8940a024f15c1c0121d201c0f0486d93a0e)
theorem u6 : PowerClaim 19 F R5 1 R5 := powOneStep 19 _ _
def r6_2 : Digits := (encodedSized 32 3 34 0x14b824291b86568c858a8c2230c9592422a4a22c869)
theorem p6_2 : PowerClaim 19 F R5 2 r6_2 := by
  exact mulStep 19 F R5 R5 r6_2 (encodedSized 32 3 33 0x95242d429ab7042e9392361c2a39d6769d124be4a) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 32 3 34 0x6414529609662058b9404f1362f6a4c86ad90695f2)
theorem p6_4 : PowerClaim 19 F R5 4 r6_4 := by
  exact mulStep 19 F r6_2 r6_2 r6_4 (encodedSized 32 3 33 0x51c8e33bcd07ace63ac2253cad3a56c69d30894c6) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_8 : Digits := (encodedSized 32 3 34 0x24d735469191171971495127444e5914b93da32a04c)
theorem p6_8 : PowerClaim 19 F R5 8 r6_8 := by
  exact mulStep 19 F r6_4 r6_4 r6_8 (encodedSized 32 3 33 0x9128af60dd161cb22b9477212a9118e4997129008) R5 7 4 4 8 (by decide) p6_4 p6_4 (by decide)
def r6_9 : Digits := (encodedSized 32 3 34 0x8b5b5c0304c9744aa1bdad3208d8b14e6c1e24324f)
theorem p6_9 : PowerClaim 19 F R5 9 r6_9 := by
  exact mulStep 19 F r6_8 R5 r6_9 (encodedSized 32 3 33 0x38251181c038264e12d833c545129e851c4e51544) R5 7 8 1 9 (by decide) p6_8 u6 (by decide)
def r6_18 : Digits := (encodedSized 32 3 34 0x1cc72a2f2b10b13a2b718482910a93d50248cd4c4e4)
theorem p6_18 : PowerClaim 19 F R5 18 r6_18 := by
  exact mulStep 19 F r6_9 r6_9 r6_18 (encodedSized 32 3 33 0x106b14e7104a58c6a799726bdc6595aa2900b8c56c) R5 7 9 9 18 (by decide) p6_9 p6_9 (by decide)
theorem p6_19 : PowerClaim 19 F R5 19 R6 := by
  exact mulStep 19 F r6_18 R5 R6 (encodedSized 32 3 33 0xf5b183791642ad510490c4280f548836a14918905) R5 7 18 1 19 (by decide) p6_18 u6 (by decide)
theorem frob6 : FrobClaim 19 F 6 R6 :=
  powerStepAt 19 F R5 R6 5 6 (by decide) frob5 p6_19
def R7 : Digits := (encodedSized 32 3 34 0x488c1e86c00d51145122016ad0a7986d1a14c111e5)
theorem u7 : PowerClaim 19 F R6 1 R6 := powOneStep 19 _ _
def r7_2 : Digits := (encodedSized 32 3 34 0x4d50649629c1580660c40b2954218e3032c200ad10)
theorem p7_2 : PowerClaim 19 F R6 2 r7_2 := by
  exact mulStep 19 F R6 R6 r7_2 (encodedSized 32 3 33 0x40c0d192e0b59e510c5666bce948c6a03d052c029) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 32 3 34 0x1623a56d3a8a533572398a5895ce121a67a6106b56a)
theorem p7_4 : PowerClaim 19 F R6 4 r7_4 := by
  exact mulStep 19 F r7_2 r7_2 r7_4 (encodedSized 32 3 33 0x40302e89c8979d6533dc96090f40d0d8bd0428db2) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_8 : Digits := (encodedSized 32 3 34 0x1e6194ac2002c3b4522024789e2f419097ac6493e0f)
theorem p7_8 : PowerClaim 19 F R6 8 r7_8 := by
  exact mulStep 19 F r7_4 r7_4 r7_8 (encodedSized 32 3 33 0x752e027b9475b5e940241808d173d2021c448c589) R6 7 4 4 8 (by decide) p7_4 p7_4 (by decide)
def r7_9 : Digits := (encodedSized 32 3 33 0xe8bc681bde55acc759c444c10b7350a8462063145)
theorem p7_9 : PowerClaim 19 F R6 9 r7_9 := by
  exact mulStep 19 F r7_8 R6 r7_9 (encodedSized 32 3 33 0xb33d02425415c0273a44a13d2643d08949ca4802f) R6 7 8 1 9 (by decide) p7_8 u7 (by decide)
def r7_18 : Digits := (encodedSized 32 3 34 0x612901251c2e196222c86a7b1804152f930b1884cd)
theorem p7_18 : PowerClaim 19 F R6 18 r7_18 := by
  exact mulStep 19 F r7_9 r7_9 r7_18 (encodedSized 32 2 31 0x1a528120e1a04e5092c1b4e58c6041ace44c52c) R6 7 9 9 18 (by decide) p7_9 p7_9 (by decide)
theorem p7_19 : PowerClaim 19 F R6 19 R7 := by
  exact mulStep 19 F r7_18 R6 R7 (encodedSized 32 3 33 0x680a448a8ca91ce42908730c414386f7054509606) R6 7 18 1 19 (by decide) p7_18 u7 (by decide)
theorem frob7 : FrobClaim 19 F 7 R7 :=
  powerStepAt 19 F R6 R7 6 7 (by decide) frob6 p7_19
def R8 : Digits := (encodedSized 32 3 34 0x717162d11969905af3a46f7c60a9424d1a90118d72)
theorem u8 : PowerClaim 19 F R7 1 R7 := powOneStep 19 _ _
def r8_2 : Digits := (encodedSized 32 3 34 0x1f210e0c844a291c0438d4b2bd4258a51730d158607)
theorem p8_2 : PowerClaim 19 F R7 2 r8_2 := by
  exact mulStep 19 F R7 R7 r8_2 (encodedSized 32 3 33 0x49152e125810a46010dcb8aa01248512a64642612) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 32 3 34 0x8a18d076042381d47499c492d682aa20330eb8b9ec)
theorem p8_4 : PowerClaim 19 F R7 4 r8_4 := by
  exact mulStep 19 F r8_2 r8_2 r8_4 (encodedSized 32 3 33 0x104ae256a16350d4d3a1ef3c8225a1ce50d44241f2) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_8 : Digits := (encodedSized 32 3 34 0x12111a4212d9109dad0c5d23894629e06630c470a29)
theorem p8_8 : PowerClaim 19 F R7 8 r8_8 := by
  exact mulStep 19 F r8_4 r8_4 r8_8 (encodedSized 32 3 33 0x102b127230c5000c42c1c32a4af13960694e034522) R7 7 4 4 8 (by decide) p8_4 p8_4 (by decide)
def r8_9 : Digits := (encodedSized 32 3 34 0xd2381ed23572585806bded718c10b89260d0c39989)
theorem p8_9 : PowerClaim 19 F R7 9 r8_9 := by
  exact mulStep 19 F r8_8 R7 r8_9 (encodedSized 32 3 33 0x1258212286037a5e529088388f1514c71924c70551) R7 7 8 1 9 (by decide) p8_8 u8 (by decide)
def r8_18 : Digits := (encodedSized 32 3 34 0xe12b5c820025346201b90910023098d2714a07c9c0)
theorem p8_18 : PowerClaim 19 F R7 18 r8_18 := by
  exact mulStep 19 F r8_9 r8_9 r8_18 (encodedSized 32 3 33 0x1172ca2384025ca29718c5930e5631897a588181a5) R7 7 9 9 18 (by decide) p8_9 p8_9 (by decide)
theorem p8_19 : PowerClaim 19 F R7 19 R8 := by
  exact mulStep 19 F r8_18 R7 R8 (encodedSized 32 3 33 0xe494306924960e118246b049497c46550203334c1) R7 7 18 1 19 (by decide) p8_18 u8 (by decide)
theorem frob8 : FrobClaim 19 F 8 R8 :=
  powerStepAt 19 F R7 R8 7 8 (by decide) frob7 p8_19
def R9 : Digits := (encodedSized 32 3 34 0x1ec494c92b0466340f3146b0948c7154d4ca525b44a)
theorem u9 : PowerClaim 19 F R8 1 R8 := powOneStep 19 _ _
def r9_2 : Digits := (encodedSized 32 3 34 0x184800c42080b7480c2082160461439c811cef12801)
theorem p9_2 : PowerClaim 19 F R8 2 r9_2 := by
  exact mulStep 19 F R8 R8 r9_2 (encodedSized 32 3 33 0x9219c232ca36b9b1226255ca0231189909f02c600) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 32 3 34 0x24a925304816f1342e749291b84f70a005140970d45)
theorem p9_4 : PowerClaim 19 F R8 4 r9_4 := by
  exact mulStep 19 F r9_2 r9_2 r9_4 (encodedSized 32 3 33 0xb548ad61d4f6b50350e2f245652c8ec421714158f) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_8 : Digits := (encodedSized 32 3 34 0x2127c488634275c027205a492151282200a86d03d83)
theorem p9_8 : PowerClaim 19 F R8 8 r9_8 := by
  exact mulStep 19 F r9_4 r9_4 r9_8 (encodedSized 32 3 33 0x1288a43860c1a98c029c51adc31048d199cd0a4a3) R8 7 4 4 8 (by decide) p9_4 p9_4 (by decide)
def r9_9 : Digits := (encodedSized 32 3 34 0x1ed008ce635d2439cb8a0cf08ca251230208c68886b)
theorem p9_9 : PowerClaim 19 F R8 9 r9_9 := by
  exact mulStep 19 F r9_8 R8 r9_9 (encodedSized 32 3 33 0xa338ed1144d88ca77ca0c7c0e15102a01a4d52405) R8 7 8 1 9 (by decide) p9_8 u9 (by decide)
def r9_18 : Digits := (encodedSized 32 3 34 0x20562d127212193ca49252a924071498b2180b318ae)
theorem p9_18 : PowerClaim 19 F R8 18 r9_18 := by
  exact mulStep 19 F r9_9 r9_9 r9_18 (encodedSized 32 3 33 0x105c5c01c4eb2414b0b05148de9549cc8b8713c5cc) R8 7 9 9 18 (by decide) p9_9 p9_9 (by decide)
theorem p9_19 : PowerClaim 19 F R8 19 R9 := by
  exact mulStep 19 F r9_18 R8 R9 (encodedSized 32 3 33 0xa29930401274bda271d48605431c9484ad44945ae) R8 7 18 1 19 (by decide) p9_18 u9 (by decide)
theorem frob9 : FrobClaim 19 F 9 R9 :=
  powerStepAt 19 F R8 R9 8 9 (by decide) frob8 p9_19
def R10 : Digits := (encodedSized 32 3 34 0xec5824372e0833872391a319c06288a63b1713c0a3)
theorem u10 : PowerClaim 19 F R9 1 R9 := powOneStep 19 _ _
def r10_2 : Digits := (encodedSized 32 3 34 0x515310084940189000b0253b5e958c4e6c46b50e0f)
theorem p10_2 : PowerClaim 19 F R9 2 r10_2 := by
  exact mulStep 19 F R9 R9 r10_2 (encodedSized 32 3 33 0x10019842c5651a02e19c0c501a34c006021cd12469) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 32 3 34 0x2083118b598247b48c798067487151e0640d6621807)
theorem p10_4 : PowerClaim 19 F R9 4 r10_4 := by
  exact mulStep 19 F r10_2 r10_2 r10_4 (encodedSized 32 3 33 0x4800d1318832352b0c5729482259de031e4e5b069) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_8 : Digits := (encodedSized 32 3 34 0xf1414a569052791a523831744e919cad7b08a841c0)
theorem p10_8 : PowerClaim 19 F R9 8 r10_8 := by
  exact mulStep 19 F r10_4 r10_4 r10_8 (encodedSized 32 3 33 0x933c32228ec1c4e853df06458928ca80986892d6b) R9 7 4 4 8 (by decide) p10_4 p10_4 (by decide)
def r10_9 : Digits := (encodedSized 32 3 34 0x6d392045c00090c0b232038244164a2c2b84a6c645)
theorem p10_9 : PowerClaim 19 F R9 9 r10_9 := by
  exact mulStep 19 F r10_8 R9 r10_9 (encodedSized 32 3 33 0xa0480d10e226856d0423152c4e0ba0f300841a8ee) R9 7 8 1 9 (by decide) p10_8 u10 (by decide)
def r10_18 : Digits := (encodedSized 32 3 34 0x250748202a24818200815e10b00408e41308a962046)
theorem p10_18 : PowerClaim 19 F R9 18 r10_18 := by
  exact mulStep 19 F r10_9 r10_9 r10_18 (encodedSized 32 3 33 0x99114f6c96143c4f4a046132275992848006184e0) R9 7 9 9 18 (by decide) p10_9 p10_9 (by decide)
theorem p10_19 : PowerClaim 19 F R9 19 R10 := by
  exact mulStep 19 F r10_18 R9 R10 (encodedSized 32 3 33 0x42c6210450b6c1702a46d02d840a18701e0f41d00) R9 7 18 1 19 (by decide) p10_18 u10 (by decide)
theorem frob10 : FrobClaim 19 F 10 R10 :=
  powerStepAt 19 F R9 R10 9 10 (by decide) frob9 p10_19
def R11 : Digits := (encodedSized 32 3 34 0x14a739503b42779a525848842c4f88c4b5242c010cc)
theorem u11 : PowerClaim 19 F R10 1 R10 := powOneStep 19 _ _
def r11_2 : Digits := (encodedSized 32 3 34 0x1a9281c49306011dc41c164099094c1b15c4498018f)
theorem p11_2 : PowerClaim 19 F R10 2 r11_2 := by
  exact mulStep 19 F R10 R10 r11_2 (encodedSized 32 3 33 0xb318084142e13db23a1c88bc603c1089002b19dad) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 32 3 34 0xaa49863945b194930499af5348b1800c59cd060e10)
theorem p11_4 : PowerClaim 19 F R10 4 r11_4 := by
  exact mulStep 19 F r11_2 r11_2 r11_4 (encodedSized 32 3 33 0x116c53139e03538e818120030439202a22e265c040) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_8 : Digits := (encodedSized 32 3 34 0x1228b026821694b17252827498ea4c62f0200e91965)
theorem p11_8 : PowerClaim 19 F R10 8 r11_8 := by
  exact mulStep 19 F r11_4 r11_4 r11_8 (encodedSized 32 3 33 0x61c54d930ce14a2519c61628e49212f8bc2189084) R10 7 4 4 8 (by decide) p11_4 p11_4 (by decide)
def r11_9 : Digits := (encodedSized 32 3 34 0x232215e45216d618eb62109800aa31d870006932472)
theorem p11_9 : PowerClaim 19 F R10 9 r11_9 := by
  exact mulStep 19 F r11_8 R10 r11_9 (encodedSized 32 3 33 0x632de082252524e0549488aa328c22352932514b0) R10 7 8 1 9 (by decide) p11_8 u11 (by decide)
def r11_18 : Digits := (encodedSized 32 3 34 0x228520ee44409036486262811529548c22894d585c6)
theorem p11_18 : PowerClaim 19 F R10 18 r11_18 := by
  exact mulStep 19 F r11_9 r11_9 r11_18 (encodedSized 32 3 33 0x44b5087c4c228000024432b4e559e527c06500a2e) R10 7 9 9 18 (by decide) p11_9 p11_9 (by decide)
theorem p11_19 : PowerClaim 19 F R10 19 R11 := by
  exact mulStep 19 F r11_18 R10 R11 (encodedSized 32 3 33 0x52c96d8bcd07184f38c311adf15b049948ab89dc6) R10 7 18 1 19 (by decide) p11_18 u11 (by decide)
theorem frob11 : FrobClaim 19 F 11 R11 :=
  powerStepAt 19 F R10 R11 10 11 (by decide) frob10 p11_19
def R12 : Digits := (encodedSized 32 3 34 0xec8840b638a51a442131302310689c911a9b0028b0)
theorem u12 : PowerClaim 19 F R11 1 R11 := powOneStep 19 _ _
def r12_2 : Digits := (encodedSized 32 3 34 0x817880e30e244c54d881ed134852ad070952614460)
theorem p12_2 : PowerClaim 19 F R11 2 r12_2 := by
  exact mulStep 19 F R11 R11 r12_2 (encodedSized 32 3 33 0x5121460914e61568029eb394d22912c611000b5cb) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 32 3 34 0x4642d9011d8e801222c62f6bc4670527411a121592)
theorem p12_4 : PowerClaim 19 F R11 4 r12_4 := by
  exact mulStep 19 F r12_2 r12_2 r12_4 (encodedSized 32 3 33 0x104b9cd428c891524594d070021485e85456b01961) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_8 : Digits := (encodedSized 32 3 34 0x1ac8b12b11c25588605ad0e33e4b5396a7945070a0c)
theorem p12_8 : PowerClaim 19 F R11 8 r12_8 := by
  exact mulStep 19 F r12_4 r12_4 r12_8 (encodedSized 32 3 33 0x451d4c3ae02832488a1c40c88d2982132db132d68) R11 7 4 4 8 (by decide) p12_4 p12_4 (by decide)
def r12_9 : Digits := (encodedSized 32 3 34 0x18f1a1aa414642a428190ab82d093a82b511471912d)
theorem p12_9 : PowerClaim 19 F R11 9 r12_9 := by
  exact mulStep 19 F r12_8 R11 r12_9 (encodedSized 32 3 33 0x10231681b8ef6b129191c5034c9429116407210411) R11 7 8 1 9 (by decide) p12_8 u12 (by decide)
def r12_18 : Digits := (encodedSized 32 3 34 0x14a728c769224918451c8ed3395172c2622c4340e0a)
theorem p12_18 : PowerClaim 19 F R11 18 r12_18 := by
  exact mulStep 19 F r12_9 r12_9 r12_18 (encodedSized 32 3 33 0xb445c31452f2a001728cb320e8701c4091c454647) R11 7 9 9 18 (by decide) p12_9 p12_9 (by decide)
theorem p12_19 : PowerClaim 19 F R11 19 R12 := by
  exact mulStep 19 F r12_18 R11 R12 (encodedSized 32 3 33 0x5121098ad2558c1119625485657816110d2a69229) R11 7 18 1 19 (by decide) p12_18 u12 (by decide)
theorem frob12 : FrobClaim 19 F 12 R12 :=
  powerStepAt 19 F R11 R12 11 12 (by decide) frob11 p12_19
def R13 : Digits := (encodedSized 32 3 34 0x2219d43644c7249af2c02e626232c8917102d83021)
theorem u13 : PowerClaim 19 F R12 1 R12 := powOneStep 19 _ _
def r13_2 : Digits := (encodedSized 32 3 34 0x1c04a4416284f6802358880819d2881671a57219646)
theorem p13_2 : PowerClaim 19 F R12 2 r13_2 := by
  exact mulStep 19 F R12 R12 r13_2 (encodedSized 32 3 33 0xb33a0b590c8586454acaf4344211de25308713443) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 32 3 34 0x16a680c6088cb890e638610430e8521e92010b28dc7)
theorem p13_4 : PowerClaim 19 F R12 4 r13_4 := by
  exact mulStep 19 F r13_2 r13_2 r13_4 (encodedSized 32 3 33 0x68ad251982b22492891ca31185118059260b6c5ca) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_8 : Digits := (encodedSized 32 3 33 0x8481892be483294963e245c80d5a9ac09240310ee)
theorem p13_8 : PowerClaim 19 F R12 8 r13_8 := by
  exact mulStep 19 F r13_4 r13_4 r13_8 (encodedSized 32 3 33 0x778e204a14e29d816b0914b941314e1919eb690d0) R12 7 4 4 8 (by decide) p13_4 p13_4 (by decide)
def r13_9 : Digits := (encodedSized 32 3 34 0x2a12145491075c0003898b4058720c292120a8bd41)
theorem p13_9 : PowerClaim 19 F R12 9 r13_9 := by
  exact mulStep 19 F r13_8 R12 r13_9 (encodedSized 32 2 32 0x9040492d4d645494c4e65ae2e0a1450122d7c00e) R12 7 8 1 9 (by decide) p13_8 u13 (by decide)
def r13_18 : Digits := (encodedSized 32 3 34 0x10f831ea2b960839a862c87711e92ae4b3464b2bcd0)
theorem p13_18 : PowerClaim 19 F R12 18 r13_18 := by
  exact mulStep 19 F r13_9 r13_9 r13_18 (encodedSized 32 3 33 0x13c2467812b920704b1843b84f3b4eb8ba2a6a964) R12 7 9 9 18 (by decide) p13_9 p13_9 (by decide)
theorem p13_19 : PowerClaim 19 F R12 19 R13 := by
  exact mulStep 19 F r13_18 R12 R13 (encodedSized 32 3 33 0x122c80e400b21498448da80b650425ef0ad8264628) R12 7 18 1 19 (by decide) p13_18 u13 (by decide)
theorem frob13 : FrobClaim 19 F 13 R13 :=
  powerStepAt 19 F R12 R13 12 13 (by decide) frob12 p13_19
def R14 : Digits := (encodedSized 32 3 34 0x16a0c1038c9ce1c623688a25c0c131d6f79e21420c4)
theorem u14 : PowerClaim 19 F R13 1 R13 := powOneStep 19 _ _
def r14_2 : Digits := (encodedSized 32 3 34 0xd0335885a98d62de85384b6a93151d69615e630166)
theorem p14_2 : PowerClaim 19 F R13 2 r14_2 := by
  exact mulStep 19 F R13 R13 r14_2 (encodedSized 32 3 33 0x15420a245467ad6d0960989e456a84d21c6a3152e) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 32 3 34 0x20f33944304ce811663350e18927039ca8810b31191)
theorem p14_4 : PowerClaim 19 F R13 4 r14_4 := by
  exact mulStep 19 F r14_2 r14_2 r14_4 (encodedSized 32 3 33 0x114bde08996754867534ee39e45230e8325488a0c0) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_8 : Digits := (encodedSized 32 3 34 0x1a622552299cb8a1720be10215f10194c83e465282d)
theorem p14_8 : PowerClaim 19 F R13 8 r14_8 := by
  exact mulStep 19 F r14_4 r14_4 r14_8 (encodedSized 32 3 33 0x9102523886c8b5812ac42639047a04a68dcf9114a) R13 7 4 4 8 (by decide) p14_4 p14_4 (by decide)
def r14_9 : Digits := (encodedSized 32 3 34 0xaa2a9a17a1a171cd089d4122067526443b5901b9ae)
theorem p14_9 : PowerClaim 19 F R13 9 r14_9 := by
  exact mulStep 19 F r14_8 R13 r14_9 (encodedSized 32 3 33 0xd7b4201b22b48e279191181ce30154e52d0b73212) R13 7 8 1 9 (by decide) p14_8 u14 (by decide)
def r14_18 : Digits := (encodedSized 32 3 34 0xab7184e6498d7986b23a4658cf271921644804aa41)
theorem p14_18 : PowerClaim 19 F R13 18 r14_18 := by
  exact mulStep 19 F r14_9 r14_9 r14_18 (encodedSized 32 3 33 0x61bde98100c2c2507a4ac22d4438cab73c8c500a5) R13 7 9 9 18 (by decide) p14_9 p14_9 (by decide)
theorem p14_19 : PowerClaim 19 F R13 19 R14 := by
  exact mulStep 19 F r14_18 R13 R14 (encodedSized 32 3 33 0x56ac4b33cb029a4780d217418f881f18954e02830) R13 7 18 1 19 (by decide) p14_18 u14 (by decide)
theorem frob14 : FrobClaim 19 F 14 R14 :=
  powerStepAt 19 F R13 R14 13 14 (by decide) frob13 p14_19
def R15 : Digits := (encodedSized 32 3 34 0x16b5980f7994b8ba2912466901a40c9cc734d1785a1)
theorem u15 : PowerClaim 19 F R14 1 R14 := powOneStep 19 _ _
def r15_2 : Digits := (encodedSized 32 3 33 0x91b96c2acb02412a22a4422e00700ec0c087221ad)
theorem p15_2 : PowerClaim 19 F R14 2 r15_2 := by
  exact mulStep 19 F R14 R14 r15_2 (encodedSized 32 3 33 0x77950f7b2211a420804a8409c66416d930e840923) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 32 3 34 0x8c4a8e76014709c0c49980741ae738f1624e313c84)
theorem p15_4 : PowerClaim 19 F R14 4 r15_4 := by
  exact mulStep 19 F r15_2 r15_2 r15_4 (encodedSized 32 2 31 0x1501624c030592096036b2430ad5273d8102ccd) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_8 : Digits := (encodedSized 32 3 34 0x1ab141e948d450462f514865888b515492a6035894e)
theorem p15_8 : PowerClaim 19 F R14 8 r15_8 := by
  exact mulStep 19 F r15_4 r15_4 r15_8 (encodedSized 32 3 33 0x101294d93581281aa6a9c750c8f93cec8c9ac84962) R14 7 4 4 8 (by decide) p15_4 p15_4 (by decide)
def r15_9 : Digits := (encodedSized 32 3 33 0x1438420c14020148130a3101e07c8251c486095c3)
theorem p15_9 : PowerClaim 19 F R14 9 r15_9 := by
  exact mulStep 19 F r15_8 R14 r15_9 (encodedSized 32 3 33 0xa3a22e415f162de25454a209e2548d2895290424f) R14 7 8 1 9 (by decide) p15_8 u15 (by decide)
def r15_18 : Digits := (encodedSized 32 3 34 0x1708996b2b60600e0e8b448815f05c46d518ec6b047)
theorem p15_18 : PowerClaim 19 F R14 18 r15_18 := by
  exact mulStep 19 F r15_9 r15_9 r15_18 (encodedSized 32 2 31 0x472008a9498f2514c081c84402496057003dc2) R14 7 9 9 18 (by decide) p15_9 p15_9 (by decide)
theorem p15_19 : PowerClaim 19 F R14 19 R15 := by
  exact mulStep 19 F r15_18 R14 R15 (encodedSized 32 3 33 0x72a8e47bde9420ae6a100494241ac020084f74588) R14 7 18 1 19 (by decide) p15_18 u15 (by decide)
theorem frob15 : FrobClaim 19 F 15 R15 :=
  powerStepAt 19 F R14 R15 14 15 (by decide) frob14 p15_19
def R16 : Digits := (encodedSized 32 3 34 0x241649e6399d21a84629c23785eb1a230939815a881)
theorem u16 : PowerClaim 19 F R15 1 R15 := powOneStep 19 _ _
def r16_2 : Digits := (encodedSized 32 3 34 0x140728446412c7a6483a4ac01d825996551d6b0c0aa)
theorem p16_2 : PowerClaim 19 F R15 2 r16_2 := by
  exact mulStep 19 F R15 R15 r16_2 (encodedSized 32 3 33 0x7945eb0b951281c5001c6789e43248d538e45c48a) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 32 3 34 0x145932492b5237c64163d416bc4094222801e7080ec)
theorem p16_4 : PowerClaim 19 F R15 4 r16_4 := by
  exact mulStep 19 F r16_2 r16_2 r16_4 (encodedSized 32 3 33 0x5581238ba307352e2c4273ad723b98c4ac6b7190c) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_8 : Digits := (encodedSized 32 3 34 0x630ae2c21c3048c243064c03590414ed549e940c6b)
theorem p16_8 : PowerClaim 19 F R15 8 r16_8 := by
  exact mulStep 19 F r16_4 r16_4 r16_8 (encodedSized 32 3 33 0x58092b48c85110e61c54e62cc442c0c89c0170da0) R15 7 4 4 8 (by decide) p16_4 p16_4 (by decide)
def r16_9 : Digits := (encodedSized 32 3 34 0xf01a624740e8508ab91a4f5a5910a986830aa534ef)
theorem p16_9 : PowerClaim 19 F R15 9 r16_9 := by
  exact mulStep 19 F r16_8 R15 r16_9 (encodedSized 32 3 33 0xe8b22d8980051091884ce53c0c7802449d076c12f) R15 7 8 1 9 (by decide) p16_8 u16 (by decide)
def r16_18 : Digits := (encodedSized 32 3 34 0x18761c2d21446400a039c4e5acc854920218404c982)
theorem p16_18 : PowerClaim 19 F R15 18 r16_18 := by
  exact mulStep 19 F r16_9 r16_9 r16_18 (encodedSized 32 3 33 0xb281cb495a00282352d06524406c428628c56b4ee) R15 7 9 9 18 (by decide) p16_9 p16_9 (by decide)
theorem p16_19 : PowerClaim 19 F R15 19 R16 := by
  exact mulStep 19 F r16_18 R15 R16 (encodedSized 32 3 33 0x126c5082482c1aa323916859c0e439f24a80242801) R15 7 18 1 19 (by decide) p16_18 u16 (by decide)
theorem frob16 : FrobClaim 19 F 16 R16 :=
  powerStepAt 19 F R15 R16 15 16 (by decide) frob15 p16_19
def R17 : Digits := (encodedSized 32 3 34 0x4003df278e0a8c86e135b0304c84214b645d0194c0)
theorem u17 : PowerClaim 19 F R16 1 R16 := powOneStep 19 _ _
def r17_2 : Digits := (encodedSized 32 3 34 0x16d71e0d3a4eb8aa4e829036ae473c82410c045a8af)
theorem p17_2 : PowerClaim 19 F R16 2 r17_2 := by
  exact mulStep 19 F R16 R16 r17_2 (encodedSized 32 3 33 0x12104190a47385b1304e900a2012c056214008c85) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 32 3 34 0x1f01c1a27356c7918c900ab5ae0d549c82a04458849)
theorem p17_4 : PowerClaim 19 F R16 4 r17_4 := by
  exact mulStep 19 F r17_2 r17_2 r17_4 (encodedSized 32 3 33 0x72bdaf41104599ed1840d5c44b424273ac425aca7) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_8 : Digits := (encodedSized 32 3 34 0xaf634ce9263022d410a07150de11bc077b00168d06)
theorem p17_8 : PowerClaim 19 F R16 8 r17_8 := by
  exact mulStep 19 F r17_4 r17_4 r17_8 (encodedSized 32 3 33 0x10331493104f8094b49624645473a5a941cb1090b2) R16 7 4 4 8 (by decide) p17_4 p17_4 (by decide)
def r17_9 : Digits := (encodedSized 32 3 34 0xb21a0226310e51c88220cd02a4a3910b18d0541d91)
theorem p17_9 : PowerClaim 19 F R16 9 r17_9 := by
  exact mulStep 19 F r17_8 R16 r17_9 (encodedSized 32 3 33 0xe8c4098b1c93c08d7b0a18864e43407490833c5c8) R16 7 8 1 9 (by decide) p17_8 u17 (by decide)
def r17_18 : Digits := (encodedSized 32 3 34 0x407b84982d6e50c6a4886c699a0030722b62f945a9)
theorem p17_18 : PowerClaim 19 F R16 18 r17_18 := by
  exact mulStep 19 F r17_9 r17_9 r17_18 (encodedSized 32 3 33 0x63bde6004469410788180225227064309da0611ce) R16 7 9 9 18 (by decide) p17_9 p17_9 (by decide)
theorem p17_19 : PowerClaim 19 F R16 19 R17 := by
  exact mulStep 19 F r17_18 R16 R17 (encodedSized 32 3 33 0x11481a669480105ac0a2320a0e91910a1b86e24069) R16 7 18 1 19 (by decide) p17_18 u17 (by decide)
theorem frob17 : FrobClaim 19 F 17 R17 :=
  powerStepAt 19 F R16 R17 16 17 (by decide) frob16 p17_19
def R18 : Digits := (encodedSized 32 3 34 0xc462e4c200a71a184330ee23c80480325060622d81)
theorem u18 : PowerClaim 19 F R17 1 R17 := powOneStep 19 _ _
def r18_2 : Digits := (encodedSized 32 3 34 0x1f11c06d030cd8b4cb0a4a56356919a4b421835056c)
theorem p18_2 : PowerClaim 19 F R17 2 r18_2 := by
  exact mulStep 19 F R17 R17 r18_2 (encodedSized 32 3 33 0x42916b625a9608e12b40c1200532083134c714a27) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 32 3 34 0x2400a9c7324ea7020d29d6d13e0831a117950b698f2)
theorem p18_4 : PowerClaim 19 F R17 4 r18_4 := by
  exact mulStep 19 F r18_2 r18_2 r18_4 (encodedSized 32 3 33 0x108c203388af108e62ca40809a7725a29216f6002c) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_8 : Digits := (encodedSized 32 3 34 0x14152cab132037acc33382b08db161dc46054e300e3)
theorem p18_8 : PowerClaim 19 F R17 8 r18_8 := by
  exact mulStep 19 F r18_4 r18_4 r18_8 (encodedSized 32 3 33 0x13490a205a550a2249c032bcc418ca06ad8b11531) R17 7 4 4 8 (by decide) p18_4 p18_4 (by decide)
def r18_9 : Digits := (encodedSized 32 3 34 0x14e70c249086548c238118504507298d153224888cb)
theorem p18_9 : PowerClaim 19 F R17 9 r18_9 := by
  exact mulStep 19 F r18_8 R17 r18_9 (encodedSized 32 3 33 0x1439631c5c00b5e10402b499410a248948a6224c8) R17 7 8 1 9 (by decide) p18_8 u18 (by decide)
def r18_18 : Digits := (encodedSized 32 3 34 0x18c1ae0b701a553111230d17b12b6494e32a0e94221)
theorem p18_18 : PowerClaim 19 F R17 18 r18_18 := by
  exact mulStep 19 F r18_9 r18_9 r18_18 (encodedSized 32 3 33 0x5338f131a0880c09031012bc82200c91bc6659cc6) R17 7 9 9 18 (by decide) p18_9 p18_9 (by decide)
theorem p18_19 : PowerClaim 19 F R17 19 R18 := by
  exact mulStep 19 F r18_18 R17 R18 (encodedSized 32 3 33 0x580cc26b50941ca6911b292d021388a73dcb30d32) R17 7 18 1 19 (by decide) p18_18 u18 (by decide)
theorem frob18 : FrobClaim 19 F 18 R18 :=
  powerStepAt 19 F R17 R18 17 18 (by decide) frob17 p18_19
def R19 : Digits := (encodedSized 32 3 34 0x4b185cb91ca32c49131469635e1385525062d43964)
theorem u19 : PowerClaim 19 F R18 1 R18 := powOneStep 19 _ _
def r19_2 : Digits := (encodedSized 32 3 34 0x14a100622b8072346f33cea3454e9190e711220a104)
theorem p19_2 : PowerClaim 19 F R18 2 r19_2 := by
  exact mulStep 19 F R18 R18 r19_2 (encodedSized 32 3 33 0x118a6066b82872de07b9c99240d918a2784068bc90) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 32 2 32 0x83146300d1745232944e40188731ac9356231c8b)
theorem p19_4 : PowerClaim 19 F R18 4 r19_4 := by
  exact mulStep 19 F r19_2 r19_2 r19_4 (encodedSized 32 3 33 0x513ce540c2c04422428e15c1e12bde5398a710c85) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_8 : Digits := (encodedSized 32 3 34 0x4811d203b520500ed8bccc024638292639d4651569)
theorem p19_8 : PowerClaim 19 F R18 8 r19_8 := by
  exact mulStep 19 F r19_4 r19_4 r19_8 (encodedSized 32 2 29 0x908d0a7b1ae2ac0e084b1891648b5a45b191) R18 6 4 4 8 (by decide) p19_4 p19_4 (by decide)
def r19_9 : Digits := (encodedSized 32 3 34 0x1692b4682412642a244124c4a88f7c8ec49cc762431)
theorem p19_9 : PowerClaim 19 F R18 9 r19_9 := by
  exact mulStep 19 F r19_8 R18 r19_9 (encodedSized 32 3 33 0xc7454178ce11987051de32c18179884829cc0394b) R18 7 8 1 9 (by decide) p19_8 u19 (by decide)
def r19_18 : Digits := (encodedSized 32 3 34 0x1005c962830e721c0162a25921078260d7298c511ca)
theorem p19_18 : PowerClaim 19 F R18 18 r19_18 := by
  exact mulStep 19 F r19_9 r19_9 r19_18 (encodedSized 32 3 33 0x7648a62086911a526a8a289de5200210050981ded) R18 7 9 9 18 (by decide) p19_9 p19_9 (by decide)
theorem p19_19 : PowerClaim 19 F R18 19 R19 := by
  exact mulStep 19 F r19_18 R18 R19 (encodedSized 32 3 33 0xa80d4378c213058c08da07a9eb414a84088043dc6) R18 7 18 1 19 (by decide) p19_18 u19 (by decide)
theorem frob19 : FrobClaim 19 F 19 R19 :=
  powerStepAt 19 F R18 R19 18 19 (by decide) frob18 p19_19
def R20 : Digits := (encodedSized 32 3 34 0xd2339c2894b2446317452c22d4358d694a62379460)
theorem u20 : PowerClaim 19 F R19 1 R19 := powOneStep 19 _ _
def r20_2 : Digits := (encodedSized 32 3 34 0x2523905092183020ea9292018cc8600cb4851038204)
theorem p20_2 : PowerClaim 19 F R19 2 r20_2 := by
  exact mulStep 19 F R19 R19 r20_2 (encodedSized 32 3 33 0x45890f91c49518f11b50329127289307be50680cc) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 32 3 34 0x1a36297091dc493d066004f6ac823862c220114840e)
theorem p20_4 : PowerClaim 19 F R19 4 r20_4 := by
  exact mulStep 19 F r20_2 r20_2 r20_4 (encodedSized 32 3 33 0x14025162da87b9ad1aded215707394a780101b062) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_8 : Digits := (encodedSized 32 3 34 0x110311a483de4025e701932748ac30e50009271a024)
theorem p20_8 : PowerClaim 19 F R19 8 r20_8 := by
  exact mulStep 19 F r20_4 r20_4 r20_8 (encodedSized 32 3 33 0x114a1c03ada05804561104331a52256c14907808e2) R19 7 4 4 8 (by decide) p20_4 p20_4 (by decide)
def r20_9 : Digits := (encodedSized 32 3 34 0x10763550445e00b40f712432a8ab490286284a8a84b)
theorem p20_9 : PowerClaim 19 F R19 9 r20_9 := by
  exact mulStep 19 F r20_8 R19 r20_9 (encodedSized 32 3 33 0x103c5e2838f139ca55bcea820837c5f08084c4a925) R19 7 8 1 9 (by decide) p20_8 u20 (by decide)
def r20_18 : Digits := (encodedSized 32 3 34 0x8b60ca14199109181232522a0a6845ee424e460d6f)
theorem p20_18 : PowerClaim 19 F R19 18 r20_18 := by
  exact mulStep 19 F r20_9 r20_9 r20_18 (encodedSized 32 3 33 0x7121479207092829025c864a2982e0d601f18a82b) R19 7 9 9 18 (by decide) p20_9 p20_9 (by decide)
theorem p20_19 : PowerClaim 19 F R19 19 R20 := by
  exact mulStep 19 F r20_18 R19 R20 (encodedSized 32 3 33 0x80284218e2851c021b9c0625698494b79daf88523) R19 7 18 1 19 (by decide) p20_18 u20 (by decide)
theorem frob20 : FrobClaim 19 F 20 R20 :=
  powerStepAt 19 F R19 R20 19 20 (by decide) frob19 p20_19
def R21 : Digits := (encodedSized 32 3 34 0x13088ce15b0ad8298c184b11b969838106804411850)
theorem u21 : PowerClaim 19 F R20 1 R20 := powOneStep 19 _ _
def r21_2 : Digits := (encodedSized 32 3 34 0x712494a72542021af11cd14a4087c4e94b0425288d)
theorem p21_2 : PowerClaim 19 F R20 2 r21_2 := by
  exact mulStep 19 F R20 R20 r21_2 (encodedSized 32 3 33 0x1174907311646416f840652a5b13850f6192d7c426) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 32 3 34 0x828a4c15822931d4e13cc7344c010d8719807541c5)
theorem p21_4 : PowerClaim 19 F R20 4 r21_4 := by
  exact mulStep 19 F r21_2 r21_2 r21_4 (encodedSized 32 3 33 0x920c0f4124f020d26b8824850d0ba0a1924b890ac) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_8 : Digits := (encodedSized 32 3 34 0xe2101440a6522a4422ca066c48d1360502e4a0a941)
theorem p21_8 : PowerClaim 19 F R20 8 r21_8 := by
  exact mulStep 19 F r21_4 r21_4 r21_8 (encodedSized 32 3 33 0x108944f52a4e4a1225ac8d52de4346276056463a25) R20 7 4 4 8 (by decide) p21_4 p21_4 (by decide)
def r21_9 : Digits := (encodedSized 32 3 34 0xeb9298254926105251b8a0041c3444e683da1390c9)
theorem p21_9 : PowerClaim 19 F R20 9 r21_9 := by
  exact mulStep 19 F r21_8 R20 r21_9 (encodedSized 32 3 33 0x4529e569e2130a42318927ad694212c41c7209a4a) R20 7 8 1 9 (by decide) p21_8 u21 (by decide)
def r21_18 : Digits := (encodedSized 32 3 34 0x3282c6a72491944a4124ea61163380f231960715e7)
theorem p21_18 : PowerClaim 19 F R20 18 r21_18 := by
  exact mulStep 19 F r21_9 r21_9 r21_18 (encodedSized 32 3 33 0xb5c0ac8b9808a14b49d8a538cf110cd61a4c6b931) R20 7 9 9 18 (by decide) p21_9 p21_9 (by decide)
theorem p21_19 : PowerClaim 19 F R20 19 R21 := by
  exact mulStep 19 F r21_18 R20 R21 (encodedSized 32 3 33 0x652a0c5c58f8364102c618a904184e51c0274bd83) R20 7 18 1 19 (by decide) p21_18 u21 (by decide)
theorem frob21 : FrobClaim 19 F 21 R21 :=
  powerStepAt 19 F R20 R21 20 21 (by decide) frob20 p21_19
def R22 : Digits := (encodedSized 32 3 34 0x24d238a77355291a056886d39543121c441e4832628)
theorem u22 : PowerClaim 19 F R21 1 R21 := powOneStep 19 _ _
def r22_2 : Digits := (encodedSized 32 3 34 0x4d7352783547800a57498473c0d801c08c9cc39872)
theorem p22_2 : PowerClaim 19 F R21 2 r22_2 := by
  exact mulStep 19 F R21 R21 r22_2 (encodedSized 32 3 33 0x573d896146e4a56a88d0b1be48245520096b58cca) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 32 3 34 0x171605638984a71c63349447122b1b5a93816e33c23)
theorem p22_4 : PowerClaim 19 F R21 4 r22_4 := by
  exact mulStep 19 F r22_2 r22_2 r22_4 (encodedSized 32 3 33 0x402443419903b2279093250e283b86d3b93149891) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_8 : Digits := (encodedSized 32 3 33 0x1143ca143d431c9c64360b5a501885e54204713ccd)
theorem p22_8 : PowerClaim 19 F R21 8 r22_8 := by
  exact mulStep 19 F r22_4 r22_4 r22_8 (encodedSized 32 3 33 0x78adb24b8e35a0059498f410ee1bc0f78ced0a46f) R21 7 4 4 8 (by decide) p22_4 p22_4 (by decide)
def r22_9 : Digits := (encodedSized 32 3 34 0x1c82c4c0849eb8442e6942a1a8c77c249100494ac27)
theorem p22_9 : PowerClaim 19 F R21 9 r22_9 := by
  exact mulStep 19 F r22_8 R21 r22_9 (encodedSized 32 2 32 0xa1c732563710492ad92614870b98b28550011ab) R21 7 8 1 9 (by decide) p22_8 u22 (by decide)
def r22_18 : Digits := (encodedSized 32 3 34 0x1eb5c9a6021661a0c6146086c9d002d038c48c820c1)
theorem p22_18 : PowerClaim 19 F R21 18 r22_18 := by
  exact mulStep 19 F r22_9 r22_9 r22_18 (encodedSized 32 3 33 0x66bc4b214a532e40841857bc2608d0b919a77394a) R21 7 9 9 18 (by decide) p22_9 p22_9 (by decide)
theorem p22_19 : PowerClaim 19 F R21 19 R22 := by
  exact mulStep 19 F r22_18 R21 R22 (encodedSized 32 3 33 0x24850e0ca26925ea3a1eb5bc526bd2f51c2f61a48) R21 7 18 1 19 (by decide) p22_18 u22 (by decide)
theorem frob22 : FrobClaim 19 F 22 R22 :=
  powerStepAt 19 F R21 R22 21 22 (by decide) frob21 p22_19
def R23 : Digits := (encodedSized 32 3 34 0x16c1aca54bc0b1920b38c5094a2371c500c1877bcef)
theorem u23 : PowerClaim 19 F R22 1 R22 := powOneStep 19 _ _
def r23_2 : Digits := (encodedSized 32 3 34 0x1cf79ce483a45580492ae105b5e8208a10486f69830)
theorem p23_2 : PowerClaim 19 F R22 2 r23_2 := by
  exact mulStep 19 F R22 R22 r23_2 (encodedSized 32 3 33 0x19196b8c2421890d88585520e689ced5bca4340ea) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 32 3 33 0xf2a0ce684425362131da789c8579d8b519ed50824)
theorem p23_4 : PowerClaim 19 F R22 4 r23_4 := by
  exact mulStep 19 F r23_2 r23_2 r23_4 (encodedSized 32 3 33 0x60450b031843320534461949ec01991195e66b9a5) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_8 : Digits := (encodedSized 32 3 34 0x4a215c55a2509116a11e43381842a0e9385a9695cf)
theorem p23_8 : PowerClaim 19 F R22 8 r23_8 := by
  exact mulStep 19 F r23_4 r23_4 r23_8 (encodedSized 32 2 31 0x424391d42435a94b0095a9249042b82a1108221) R22 7 4 4 8 (by decide) p23_4 p23_4 (by decide)
def r23_9 : Digits := (encodedSized 32 3 34 0x7219a097a8928192f1c20a8b5e9549439042f1b143)
theorem p23_9 : PowerClaim 19 F R22 9 r23_9 := by
  exact mulStep 19 F r23_8 R22 r23_9 (encodedSized 32 3 33 0x112000e8806838dc04b4c3930616b8216484178d03) R22 7 8 1 9 (by decide) p23_8 u23 (by decide)
def r23_18 : Digits := (encodedSized 32 2 32 0x69005509061b644931c98b5b001cee92d6a24840)
theorem p23_18 : PowerClaim 19 F R22 18 r23_18 := by
  exact mulStep 19 F r23_9 r23_9 r23_18 (encodedSized 32 3 33 0x952c819402c3adc633c2241d24711c22456960249) R22 7 9 9 18 (by decide) p23_9 p23_9 (by decide)
theorem p23_19 : PowerClaim 19 F R22 19 R23 := by
  exact mulStep 19 F r23_18 R22 R23 (encodedSized 32 2 31 0x19713148510dc1814326a4cc030611c050280c4) R22 7 18 1 19 (by decide) p23_18 u23 (by decide)
theorem frob23 : FrobClaim 19 F 23 R23 :=
  powerStepAt 19 F R22 R23 22 23 (by decide) frob22 p23_19
def R24 : Digits := (encodedSized 32 3 34 0x2258012f78da52050a4c1b18141051d03931843b1e9)
theorem u24 : PowerClaim 19 F R23 1 R23 := powOneStep 19 _ _
def r24_2 : Digits := (encodedSized 32 3 34 0x161634442c5651188c7896492024412490448b21ce8)
theorem p24_2 : PowerClaim 19 F R23 2 r24_2 := by
  exact mulStep 19 F R23 R23 r24_2 (encodedSized 32 3 33 0x713d2e22ce8928e1549045812b5aa06135a7934e8) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 32 3 34 0x14b929d268120310035c5e7304b281143234e672049)
theorem p24_4 : PowerClaim 19 F R23 4 r24_4 := by
  exact mulStep 19 F r24_2 r24_2 r24_4 (encodedSized 32 3 33 0x7396209016168cec905ca62c6003c0e78a4f348f1) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_8 : Digits := (encodedSized 32 3 34 0x1475b62a1ca50818ac8097229511029666b2250c141)
theorem p24_8 : PowerClaim 19 F R23 8 r24_8 := by
  exact mulStep 19 F r24_4 r24_4 r24_8 (encodedSized 32 3 33 0x5184f179dc919466835ea01445934658ad0144884) R23 7 4 4 8 (by decide) p24_4 p24_4 (by decide)
def r24_9 : Digits := (encodedSized 32 3 34 0x2256b62e50567090ac8018c61c6a3c48e445e829c88)
theorem p24_9 : PowerClaim 19 F R23 9 r24_9 := by
  exact mulStep 19 F r24_8 R23 r24_9 (encodedSized 32 3 33 0xf11d4622d29249101452209a005885134a2d71d47) R23 7 8 1 9 (by decide) p24_8 u24 (by decide)
def r24_18 : Digits := (encodedSized 32 3 34 0x205029466b11109c0f1210a6910b62123629a56c1ae)
theorem p24_18 : PowerClaim 19 F R23 18 r24_18 := by
  exact mulStep 19 F r24_9 r24_9 r24_18 (encodedSized 32 3 33 0x42264e38c8990c04101ce8262e914470b4452108c) R23 7 9 9 18 (by decide) p24_9 p24_9 (by decide)
theorem p24_19 : PowerClaim 19 F R23 19 R24 := by
  exact mulStep 19 F r24_18 R23 R24 (encodedSized 32 3 33 0x55c92f7902593582000c5118d13c00112a0841a4b) R23 7 18 1 19 (by decide) p24_18 u24 (by decide)
theorem frob24 : FrobClaim 19 F 24 R24 :=
  powerStepAt 19 F R23 R24 23 24 (by decide) frob23 p24_19
def R25 : Digits := (encodedSized 32 3 34 0x897b9e81be0763c057aa063320d20cee43dd131990)
theorem u25 : PowerClaim 19 F R24 1 R24 := powOneStep 19 _ _
def r25_2 : Digits := (encodedSized 32 3 34 0x22168ce21052e728d082cea209c97b8e4701ce53164)
theorem p25_2 : PowerClaim 19 F R24 2 r25_2 := by
  exact mulStep 19 F R24 R24 r25_2 (encodedSized 32 3 33 0x424128701c46006a08e2e6304550dcc3ba0753a01) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 32 3 34 0xad11124440501a8a46b00c4188a431e5680d043541)
theorem p25_4 : PowerClaim 19 F R24 4 r25_4 := by
  exact mulStep 19 F r25_2 r25_2 r25_4 (encodedSized 32 3 33 0x40960a498243062892c03298a558120628ac5b0af) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_8 : Digits := (encodedSized 32 3 33 0xf4a5ab2c9cd71cd25494900243740d012211794e8)
theorem p25_8 : PowerClaim 19 F R24 8 r25_8 := by
  exact mulStep 19 F r25_4 r25_4 r25_8 (encodedSized 32 3 33 0x67180652d8113c6f7bc0c03c038b9e741a123b48c) R24 7 4 4 8 (by decide) p25_4 p25_4 (by decide)
def r25_9 : Digits := (encodedSized 32 3 34 0x4539890928d26912d89d8f31cd284980625af59d30)
theorem p25_9 : PowerClaim 19 F R24 9 r25_9 := by
  exact mulStep 19 F r25_8 R24 r25_9 (encodedSized 32 2 32 0x4292e41512609283ca308842d1940f49c404ae52) R24 7 8 1 9 (by decide) p25_8 u25 (by decide)
def r25_18 : Digits := (encodedSized 32 3 34 0x12f5c543088044c21129906535656221180a014824d)
theorem p25_18 : PowerClaim 19 F R24 18 r25_18 := by
  exact mulStep 19 F r25_9 r25_9 r25_18 (encodedSized 32 3 33 0x43186c01d81022444214501d220304708e0b11cef) R24 7 9 9 18 (by decide) p25_9 p25_9 (by decide)
theorem p25_19 : PowerClaim 19 F R24 19 R25 := by
  exact mulStep 19 F r25_18 R24 R25 (encodedSized 32 3 33 0x110e0d244e97c1c45b20d21a48880001ca328a906) R24 7 18 1 19 (by decide) p25_18 u25 (by decide)
theorem frob25 : FrobClaim 19 F 25 R25 :=
  powerStepAt 19 F R24 R25 24 25 (by decide) frob24 p25_19
def R26 : Digits := (encodedSized 32 3 34 0x20f619e30146f5a98129c4341db2009843ad6412211)
theorem u26 : PowerClaim 19 F R25 1 R25 := powOneStep 19 _ _
def r26_2 : Digits := (encodedSized 32 3 33 0x38810b01d4442c684184d0388d3150b4395028951)
theorem p26_2 : PowerClaim 19 F R25 2 r26_2 := by
  exact mulStep 19 F R25 R25 r26_2 (encodedSized 32 3 33 0x1080c229484783dc938c8e601f1380e6430ef3140b) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 32 3 34 0x4224529598703912c60d3100e2579cc8124c3525c7)
theorem p26_4 : PowerClaim 19 F R25 4 r26_4 := by
  exact mulStep 19 F r26_2 r26_2 r26_4 (encodedSized 32 2 31 0x24911104c43c459118d3c960730c3440a918950) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_8 : Digits := (encodedSized 32 3 34 0x220811e793d0f1a62d42166342513245239d302b08b)
theorem p26_8 : PowerClaim 19 F R25 8 r26_8 := by
  exact mulStep 19 F r26_4 r26_4 r26_8 (encodedSized 32 3 33 0x46bd6408d8729e08324f089402621ad594ef8b840) R25 7 4 4 8 (by decide) p26_4 p26_4 (by decide)
def r26_9 : Digits := (encodedSized 32 3 34 0xce7310432464022442bc0e141c36c401938ad4852f)
theorem p26_9 : PowerClaim 19 F R25 9 r26_9 := by
  exact mulStep 19 F r26_8 R25 r26_9 (encodedSized 32 3 33 0xb5362e7018e7147169522591125b5af01d83589c9) R25 7 8 1 9 (by decide) p26_8 u26 (by decide)
def r26_18 : Digits := (encodedSized 32 3 34 0x2046c603114926c88b0250c110e24060451c2d610c4)
theorem p26_18 : PowerClaim 19 F R25 18 r26_18 := by
  exact mulStep 19 F r26_9 r26_9 r26_18 (encodedSized 32 3 33 0x11209e83ca445b4ee18dcb7846388828790d173d0c) R25 7 9 9 18 (by decide) p26_9 p26_9 (by decide)
theorem p26_19 : PowerClaim 19 F R25 19 R26 := by
  exact mulStep 19 F r26_18 R25 R26 (encodedSized 32 3 33 0x760d01614217adc91a9e6444ea3912648da273189) R25 7 18 1 19 (by decide) p26_18 u26 (by decide)
theorem frob26 : FrobClaim 19 F 26 R26 :=
  powerStepAt 19 F R25 R26 25 26 (by decide) frob25 p26_19
def R27 : Digits := (encodedSized 32 3 34 0x4108e4f3886d940e64423041dad3806a311d169e0f)
theorem u27 : PowerClaim 19 F R26 1 R26 := powOneStep 19 _ _
def r27_2 : Digits := (encodedSized 32 3 34 0x4443dc421542701f20a1ce71cee81141221296c908)
theorem p27_2 : PowerClaim 19 F R26 2 r27_2 := by
  exact mulStep 19 F R26 R26 r27_2 (encodedSized 32 3 33 0x91096a3aa0c2142a2ad2c81c647a59002a0090cef) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 32 3 34 0x1e512020018d10b1c37c92d00087610ae42e4749d4d)
theorem p27_4 : PowerClaim 19 F R26 4 r27_4 := by
  exact mulStep 19 F r27_2 r27_2 r27_4 (encodedSized 32 3 33 0x413e493c94c3020e486513084d1c9477a0493124d) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_8 : Digits := (encodedSized 32 3 34 0x1c51411009886748d1331617212a41d124c504905d2)
theorem p27_8 : PowerClaim 19 F R26 8 r27_8 := by
  exact mulStep 19 F r27_4 r27_4 r27_8 (encodedSized 32 3 33 0x10934450924b58dd068c2c5360a82a0183d2d6c9d2) R26 7 4 4 8 (by decide) p27_4 p27_4 (by decide)
def r27_9 : Digits := (encodedSized 32 3 34 0x18981d2b132267be4e905c25856b5a8c94842410582)
theorem p27_9 : PowerClaim 19 F R26 9 r27_9 := by
  exact mulStep 19 F r27_8 R26 r27_9 (encodedSized 32 3 33 0xf040cb9040e129921ca4403da82c9477261012020) R26 7 8 1 9 (by decide) p27_8 u27 (by decide)
def r27_18 : Digits := (encodedSized 32 3 34 0x24b4343168169525e8089666c5f16b22b5b0c3038c5)
theorem p27_18 : PowerClaim 19 F R26 18 r27_18 := by
  exact mulStep 19 F r27_9 r27_9 r27_18 (encodedSized 32 3 33 0xb814ee101443b4ac30d5101c491254a3be4781412) R26 7 9 9 18 (by decide) p27_9 p27_9 (by decide)
theorem p27_19 : PowerClaim 19 F R26 19 R27 := by
  exact mulStep 19 F r27_18 R26 R27 (encodedSized 32 3 33 0x343d012b0c64b4ed0b4cc5ba12908f20bd487a52d) R26 7 18 1 19 (by decide) p27_18 u27 (by decide)
theorem frob27 : FrobClaim 19 F 27 R27 :=
  powerStepAt 19 F R26 R27 26 27 (by decide) frob26 p27_19
def R28 : Digits := (encodedSized 32 3 34 0x2011964b5052293c850094e3088a821a2494296a46e)
theorem u28 : PowerClaim 19 F R27 1 R27 := powOneStep 19 _ _
def r28_2 : Digits := (encodedSized 32 3 34 0xcb520c77a00c4a6442204c911a07c1e7520d05bc43)
theorem p28_2 : PowerClaim 19 F R27 2 r28_2 := by
  exact mulStep 19 F R27 R27 r28_2 (encodedSized 32 3 33 0x44ba4e7898d3a9926c0c651d8a798c77acea12e2d) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 32 3 34 0x8b70c8d6b56d1348e2445218e0b905cb3956179850)
theorem p28_4 : PowerClaim 19 F R27 4 r28_4 := by
  exact mulStep 19 F r28_2 r28_2 r28_4 (encodedSized 32 3 33 0x1131532904a724a06610e96302121c860be506182c) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_8 : Digits := (encodedSized 32 3 34 0x1b282a0444a2d648d22284e6a24952c03488cd319a2)
theorem p28_8 : PowerClaim 19 F R27 8 r28_8 := by
  exact mulStep 19 F r28_4 r28_4 r28_8 (encodedSized 32 3 33 0x106c4ee72e4f82202898e33112b6c5c12bdc948c67) R27 7 4 4 8 (by decide) p28_4 p28_4 (by decide)
def r28_9 : Digits := (encodedSized 32 3 34 0x14f8aa4a3a84f1004e0152c08d25849814c52e240ee)
theorem p28_9 : PowerClaim 19 F R27 9 r28_9 := by
  exact mulStep 19 F r28_8 R27 r28_9 (encodedSized 32 3 33 0x778c4c29ceb039c978dc949c718900e2ac0028250) R27 7 8 1 9 (by decide) p28_8 u28 (by decide)
def r28_18 : Digits := (encodedSized 32 3 34 0x12e041436c5e91382a230eb780022a44971a0f8292b)
theorem p28_18 : PowerClaim 19 F R27 18 r28_18 := by
  exact mulStep 19 F r28_9 r28_9 r28_18 (encodedSized 32 3 33 0x53b84631def82172239a448406831846340b5c1ee) R27 7 9 9 18 (by decide) p28_9 p28_9 (by decide)
theorem p28_19 : PowerClaim 19 F R27 19 R28 := by
  exact mulStep 19 F r28_18 R27 R28 (encodedSized 32 3 33 0x126424808406614123380a71c44698f211cae39412) R27 7 18 1 19 (by decide) p28_18 u28 (by decide)
theorem frob28 : FrobClaim 19 F 28 R28 :=
  powerStepAt 19 F R27 R28 27 28 (by decide) frob27 p28_19
def R29 : Digits := (encodedSized 32 3 34 0x1f279df13b1e2698a1745c84102f8a962931c053044)
theorem u29 : PowerClaim 19 F R28 1 R28 := powOneStep 19 _ _
def r29_2 : Digits := (encodedSized 32 3 34 0x318304f88d8939c6f1212a8c9062a1e982d02330ca)
theorem p29_2 : PowerClaim 19 F R28 2 r29_2 := by
  exact mulStep 19 F R28 R28 r29_2 (encodedSized 32 3 33 0x95340a7942a3154681dee1ad6e816092c4e7080af) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 32 3 34 0x2e915006b9ed2bdca3a180634c01a12c821a989986)
theorem p29_4 : PowerClaim 19 F R28 4 r29_4 := by
  exact mulStep 19 F r29_2 r29_2 r29_4 (encodedSized 32 3 33 0x11346722c514a22c4894603988011690002949932) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_8 : Digits := (encodedSized 32 3 34 0x206434063bccd430a8691048198b11c8b41d6220824)
theorem p29_8 : PowerClaim 19 F R28 8 r29_8 := by
  exact mulStep 19 F r29_4 r29_4 r29_8 (encodedSized 32 3 33 0x178a223390b7a8ec73931185a113200238b002cad) R28 7 4 4 8 (by decide) p29_4 p29_4 (by decide)
def r29_9 : Digits := (encodedSized 32 3 34 0x203025e449652428cd4115014912225858b5c451903)
theorem p29_9 : PowerClaim 19 F R28 9 r29_9 := by
  exact mulStep 19 F r29_8 R28 r29_9 (encodedSized 32 3 33 0x97220a399d22a2026a62769d47944858b6508244f) R28 7 8 1 9 (by decide) p29_8 u29 (by decide)
def r29_18 : Digits := (encodedSized 32 3 34 0x1c76b0c142e4b131e104592909643b5646a9af7480e)
theorem p29_18 : PowerClaim 19 F R28 18 r29_18 := by
  exact mulStep 19 F r29_9 r29_9 r29_18 (encodedSized 32 3 33 0x98941273e511a40c53c313ca51691cd2a1a71952e) R28 7 9 9 18 (by decide) p29_9 p29_9 (by decide)
theorem p29_19 : PowerClaim 19 F R28 19 R29 := by
  exact mulStep 19 F r29_18 R28 R29 (encodedSized 32 3 33 0xf38a4c5aa4133a5092ca72c5218982011e2e6c942) R28 7 18 1 19 (by decide) p29_18 u29 (by decide)
theorem frob29 : FrobClaim 19 F 29 R29 :=
  powerStepAt 19 F R28 R29 28 29 (by decide) frob28 p29_19
def R30 : Digits := (encodedSized 32 3 34 0x1e59322709a09820292b42f2bcf16a0030857011d0c)
theorem u30 : PowerClaim 19 F R29 1 R29 := powOneStep 19 _ _
def r30_2 : Digits := (encodedSized 32 3 34 0x225188311b20c228ae611424440003e2689a2d030c4)
theorem p30_2 : PowerClaim 19 F R29 2 r30_2 := by
  exact mulStep 19 F R29 R29 r30_2 (encodedSized 32 3 33 0x10488028c091684688acaa21e44335af6c1855182c) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 32 3 34 0x108312290400642cf1482229148169a2979cc98922e)
theorem p30_4 : PowerClaim 19 F R29 4 r30_4 := by
  exact mulStep 19 F r30_2 r30_2 r30_4 (encodedSized 32 3 33 0x422d86399c269d8f6bd2c122084c583130e53a822) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_8 : Digits := (encodedSized 32 3 34 0x421bd912a8047ac013843021c0a60dc71092181d4e)
theorem p30_8 : PowerClaim 19 F R29 8 r30_8 := by
  exact mulStep 19 F r30_4 r30_4 r30_8 (encodedSized 32 3 33 0x79110b1409043531118cc620898a58d8ae3203e0b) R29 7 4 4 8 (by decide) p30_4 p30_4 (by decide)
def r30_9 : Digits := (encodedSized 32 3 34 0x1821bde44198e40c408a1892c1b12a90c82ce91018b)
theorem p30_9 : PowerClaim 19 F R29 9 r30_9 := by
  exact mulStep 19 F r30_8 R29 r30_9 (encodedSized 32 3 33 0xb915a4824003884f80c8d29a4f6ba106410e5ad07) R29 7 8 1 9 (by decide) p30_8 u30 (by decide)
def r30_18 : Digits := (encodedSized 32 3 34 0xb12221088185605a9724e2941e7801d0941e8099b0)
theorem p30_18 : PowerClaim 19 F R29 18 r30_18 := by
  exact mulStep 19 F r30_9 r30_9 r30_18 (encodedSized 32 3 33 0xb038a3214f051d4e21572409c709a0e5be10620ca) R29 7 9 9 18 (by decide) p30_9 p30_9 (by decide)
theorem p30_19 : PowerClaim 19 F R29 19 R30 := by
  exact mulStep 19 F r30_18 R29 R30 (encodedSized 32 3 33 0x12809b21b8a3488ed8011208c801192b7ca4b9124e) R29 7 18 1 19 (by decide) p30_18 u30 (by decide)
theorem frob30 : FrobClaim 19 F 30 R30 :=
  powerStepAt 19 F R29 R30 29 30 (by decide) frob29 p30_19
def R31 : Digits := (encodedSized 32 3 34 0x91204913416c144ca730456a1e681dc618ca714629)
theorem u31 : PowerClaim 19 F R30 1 R30 := powOneStep 19 _ _
def r31_2 : Digits := (encodedSized 32 3 34 0x1c20b0048ca0f2b49163cc55b852940c3295a91b24a)
theorem p31_2 : PowerClaim 19 F R30 2 r31_2 := by
  exact mulStep 19 F R30 R30 r31_2 (encodedSized 32 3 33 0x109490311dd23804f1bc227918f030af319e60c0e1) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 32 3 34 0x1e6931899084e1c1d11b440924691acac23dc472812)
theorem p31_4 : PowerClaim 19 F R30 4 r31_4 := by
  exact mulStep 19 F r31_2 r31_2 r31_4 (encodedSized 32 3 33 0x68356e63ca94aa4e0ca2392863189e43407263886) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_8 : Digits := (encodedSized 32 3 34 0x8591e2f734cc1162114641000e8501c83c0044c924)
theorem p31_8 : PowerClaim 19 F R30 8 r31_8 := by
  exact mulStep 19 F r31_4 r31_4 r31_8 (encodedSized 32 3 33 0x10500ec211c7184286a44b790ec2c52f6405161230) R30 7 4 4 8 (by decide) p31_4 p31_4 (by decide)
def r31_9 : Digits := (encodedSized 32 3 34 0x22831c0b52df0585ed52986884c7698695b9c92a56f)
theorem p31_9 : PowerClaim 19 F R30 9 r31_9 := by
  exact mulStep 19 F r31_8 R30 r31_9 (encodedSized 32 3 33 0x3925cc7aa5248cc653cd0290ec38cc370d8890dce) R30 7 8 1 9 (by decide) p31_8 u31 (by decide)
def r31_18 : Digits := (encodedSized 32 3 34 0x452ad473b9ec00d90845ed2a5b01b2515344f74807)
theorem p31_18 : PowerClaim 19 F R30 18 r31_18 := by
  exact mulStep 19 F r31_9 r31_9 r31_18 (encodedSized 32 3 33 0x4592495a188444a14842a0a9a4729e870ccc73ca9) R30 7 9 9 18 (by decide) p31_9 p31_9 (by decide)
theorem p31_19 : PowerClaim 19 F R30 19 R31 := by
  exact mulStep 19 F r31_18 R30 R31 (encodedSized 32 3 33 0xb92d6c9086d8c468904061ae0e5ca001464733212) R30 7 18 1 19 (by decide) p31_18 u31 (by decide)
theorem frob31 : FrobClaim 19 F 31 R31 :=
  powerStepAt 19 F R30 R31 30 31 (by decide) frob30 p31_19
def R32 : Digits := (encodedSized 32 3 34 0x1a63c52332422084a71906033d0a289cd014f123dd1)
theorem u32 : PowerClaim 19 F R31 1 R31 := powOneStep 19 _ _
def r32_2 : Digits := (encodedSized 32 3 34 0x212744471060762491328e8200a45c24793d2a58c44)
theorem p32_2 : PowerClaim 19 F R31 2 r32_2 := by
  exact mulStep 19 F R31 R31 r32_2 (encodedSized 32 3 33 0x10235f10c9e46c981628c36960538c300c22693c81) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 32 3 34 0x4224852231c9792115c0866a1800c84474982749aa)
theorem p32_4 : PowerClaim 19 F R31 4 r32_4 := by
  exact mulStep 19 F r32_2 r32_2 r32_4 (encodedSized 32 3 33 0x91808878e020995001989329e7019a65a4ea04906) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_8 : Digits := (encodedSized 32 3 34 0x189419cf1ad090800c841497898871c2b8a90382581)
theorem p32_8 : PowerClaim 19 F R31 8 r32_8 := by
  exact mulStep 19 F r32_4 r32_4 r32_8 (encodedSized 32 3 33 0x46bde4535688a006244695158a2822458d4b90a24) R31 7 4 4 8 (by decide) p32_4 p32_4 (by decide)
def r32_9 : Digits := (encodedSized 32 3 34 0x18a01e493242f48d316ad0b7a481140ec081607b208)
theorem p32_9 : PowerClaim 19 F R31 9 r32_9 := by
  exact mulStep 19 F r32_8 R31 r32_9 (encodedSized 32 3 33 0xa7ac917482c21c316a22c71608510ef148401c241) R31 7 8 1 9 (by decide) p32_8 u32 (by decide)
def r32_18 : Digits := (encodedSized 32 3 34 0x805b5901258869d2232a0d6222e025e7840511a532)
theorem p32_18 : PowerClaim 19 F R31 18 r32_18 := by
  exact mulStep 19 F r32_9 r32_9 r32_18 (encodedSized 32 3 33 0xb1308e2c02d8094c829c440cec21d625208b70da8) R31 7 9 9 18 (by decide) p32_9 p32_9 (by decide)
theorem p32_19 : PowerClaim 19 F R31 19 R32 := by
  exact mulStep 19 F r32_18 R31 R32 (encodedSized 32 3 33 0x1062405008417a96590a512252348ca24848f2b86c) R31 7 18 1 19 (by decide) p32_18 u32 (by decide)
theorem frob32 : FrobClaim 19 F 32 R32 :=
  powerStepAt 19 F R31 R32 31 32 (by decide) frob31 p32_19
def R33 : Digits := (encodedSized 32 3 34 0x1037a045095311a82e7802d1192c1a4c989ccd0840c)
theorem u33 : PowerClaim 19 F R32 1 R32 := powOneStep 19 _ _
def r33_2 : Digits := (encodedSized 32 3 34 0x32421ae929ce8a4ca1b6012c5ee01cad83ca942dce)
theorem p33_2 : PowerClaim 19 F R32 2 r33_2 := by
  exact mulStep 19 F R32 R32 r33_2 (encodedSized 32 3 33 0x115b151814c84b04209dd248592294886118d1a889) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 32 3 34 0x2478002d0912e806521910112d2922944595834242a)
theorem p33_4 : PowerClaim 19 F R32 4 r33_4 := by
  exact mulStep 19 F r33_2 r33_2 r33_4 (encodedSized 32 3 33 0x1218f2945c348d211942f8248c19222081c5441cf) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_8 : Digits := (encodedSized 32 3 34 0x16c5952e2147121e4c248cd418e3480d0440ca48945)
theorem p33_8 : PowerClaim 19 F R32 8 r33_8 := by
  exact mulStep 19 F r33_4 r33_4 r33_8 (encodedSized 32 3 33 0x15a951699e294208248216052f69609138c38a940) R32 7 4 4 8 (by decide) p33_4 p33_4 (by decide)
def r33_9 : Digits := (encodedSized 32 3 34 0x1c84bc0f8359249e5044043204f2221017446b3c84a)
theorem p33_9 : PowerClaim 19 F R32 9 r33_9 := by
  exact mulStep 19 F r33_8 R32 r33_9 (encodedSized 32 3 33 0xa8004249c241012e0c4436a4090aa4f4a24d4b0d2) R32 7 8 1 9 (by decide) p33_8 u33 (by decide)
def r33_18 : Digits := (encodedSized 32 3 34 0x1a323ca468c472914f1a22d829896bdc66222d2c910)
theorem p33_18 : PowerClaim 19 F R32 18 r33_18 := by
  exact mulStep 19 F r33_9 r33_9 r33_18 (encodedSized 32 3 33 0x66b6282bdc68c8494844263127385068982d580e8) R32 7 9 9 18 (by decide) p33_9 p33_9 (by decide)
theorem p33_19 : PowerClaim 19 F R32 19 R33 := by
  exact mulStep 19 F r33_18 R32 R33 (encodedSized 32 3 33 0x1151822681408498b7c9e922c520a5824bd845adad) R32 7 18 1 19 (by decide) p33_18 u33 (by decide)
theorem frob33 : FrobClaim 19 F 33 R33 :=
  powerStepAt 19 F R32 R33 32 33 (by decide) frob32 p33_19
def R34 : Digits := (Digits.leaf [0, 1])
theorem u34 : PowerClaim 19 F R33 1 R33 := powOneStep 19 _ _
def r34_2 : Digits := (encodedSized 32 3 34 0x48541ea24a203a8ea20cc2141aa0b448784413062d)
theorem p34_2 : PowerClaim 19 F R33 2 r34_2 := by
  exact mulStep 19 F R33 R33 r34_2 (encodedSized 32 3 33 0x7730ec92dc24c1085b80a6b42641589248ee89db1) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 32 3 34 0xa07902090e4821564688674914c098208bce74a82e)
theorem p34_4 : PowerClaim 19 F R33 4 r34_4 := by
  exact mulStep 19 F r34_2 r34_2 r34_4 (encodedSized 32 3 33 0x493dd2249105b42a7920510632229032bcab03e03) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_8 : Digits := (encodedSized 32 3 34 0x1cf8c80912a0468c219280c1a892641d050c917b102)
theorem p34_8 : PowerClaim 19 F R33 8 r34_8 := by
  exact mulStep 19 F r34_4 r34_4 r34_8 (encodedSized 32 3 33 0x68904252942715ee12c618061023d908164a14624) R33 7 4 4 8 (by decide) p34_4 p34_4 (by decide)
def r34_9 : Digits := (encodedSized 32 3 34 0x161038683c0248984c5286930e31589cf7b92f3a9f1)
theorem p34_9 : PowerClaim 19 F R33 9 r34_9 := by
  exact mulStep 19 F r34_8 R33 r34_9 (encodedSized 32 3 33 0x118b1f220c0a385c9190e6308d190ca764a0e4b1c7) R33 7 8 1 9 (by decide) p34_8 u34 (by decide)
def r34_18 : Digits := (encodedSized 32 3 34 0xe13062669d0838c60111a062d4f00900219e624821)
theorem p34_18 : PowerClaim 19 F R33 18 r34_18 := by
  exact mulStep 19 F r34_9 r34_9 r34_18 (encodedSized 32 3 33 0x739d034b8e1624436a4f091cf14144e521234c103) R33 7 9 9 18 (by decide) p34_9 p34_9 (by decide)
theorem p34_19 : PowerClaim 19 F R33 19 R34 := by
  exact mulStep 19 F r34_18 R33 R34 (encodedSized 32 3 33 0x12219ee2bce9341a2389628acc62908723d472184c) R33 7 18 1 19 (by decide) p34_18 u34 (by decide)
theorem frob34 : FrobClaim 19 F 34 R34 :=
  powerStepAt 19 F R33 R34 33 34 (by decide) frob33 p34_19
theorem coprime1 : FrobCoprime 19 F 1 := by
  refine ⟨coprimeStep 19 1 F R1 (encodedSized 32 2 20 0x800000000000000000000240) (encodedSized 32 3 34 0xce89c6340220348c6000e9205a78b2435c164418c0) (encoded 32 2 0x198c14940395050a932805f2) (encoded 128 3 0x8349913698ea16ea16326aea3d298f29c58b66ac6ab227d2970a45295158b69abd8a150bd29f4648f160228781) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 19 F 2 := by
  refine ⟨coprimeStep 19 2 F R2 (encodedSized 32 3 34 0xb194a2b9346f5110a79e0a39831049ce6a5cd00604) (encodedSized 32 3 34 0x1c48492650983119a9624ad949e96c940394005b522) (encoded 32 3 0xd690eb3be089396e49e41391a88b08879a2e40c27) (encoded 32 3 0x400811b2388000000000000000120001a01000a100900000000000312f081a501d0200040) (encoded 64 4 0x31015215a26003c80000000001993c9909828b9b8883c035300044000d0000c036151f6880cc0c0000003000100000288000) frob2 (by decide) (by decide)⟩
theorem coprime17 : FrobCoprime 19 F 17 := by
  refine ⟨coprimeStep 19 17 F R17 (encodedSized 32 3 34 0x4003df278e0a8c86e135b0304c84214b645d0194a0) (encodedSized 32 3 34 0x13150c11325c3845a53b223480ab7b1925084f4a9f2) (encoded 32 3 0x124b9061ad461250b8820620585124b15109240152) (encoded 32 4 0x17569c208bd800000318000000000000000000000000000000000000000000000400000000000000d41) (encoded 128 3 0xa000000d201c38000945ab2c14b95341cd943ca57884a70b2158bd7c342857b7186891026711a41a00b16080c70b10503000a00000) frob17 (by decide) (by decide)⟩
theorem certified : (asPoly 19 F.flat).Monic ∧ Irreducible (asPoly 19 F.flat) ∧
    (asPoly 19 F.flat).natDegree = 34 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  apply certifyPackedFactor 19 F 34 (by decide) (by decide) (by decide) R34 frob34 (by rfl)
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
end Factor20

namespace Factor21
def F : Digits := (encodedSized 2 3 36 0xb000b0b8b)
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
def R6 : Digits := (encodedSized 2 3 33 0x12e5d9616)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 30 0x2e5c9702) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 31 0x72550202)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 30 0x2eec2c02) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 33 0x12c2a0404)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 26 0x2725c00) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 35 0x7220b8110)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 30 0x2eec9700) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 34 0x36a4768ff)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 34 0x2725e700d) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 35 0x5fca4155f)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 32 0x95795c96) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 33 0x1288a28a0)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 34 0x2c2795c9b) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 35 0x67369e391)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 30 0x2eee79e7) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 35 0x620d75979)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 34 0x25ec95ee8) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 35 0x74006f979)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 34 0x25c025728) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 34 0x25557027f)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 34 0x27002725a) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 35 0x5ddd80598)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 32 0xbbbb00b3) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 33 0x161600160)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 34 0x2c2c002e0) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 33 0x115020002)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 30 0x2c00002e) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 34 0x329100004)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 30 0x2e700000) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 35 0x58e4f0b9b)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 32 0x979c0001) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 35 0x740e3ee63)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 34 0x2c00b0b92) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 17 0x1a0a8)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 34 0x270027b93) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 33 0x144004440)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (Digits.leaf []) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 34 0x35dd8c995)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 30 0x2cbbbbbb) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 35 0x4a61bcf5f)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 32 0x95ec0b0a) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 34 0x236d8b535)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 34 0x2eee57b20) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 35 0x4f3cbcb98)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 32 0xb9e7272f) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 33 0x112303022)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 34 0x2ec2c2c0e) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 34 0x23d292914)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 2 30 0x2e727270) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 34 0x2a74d2fdb)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 2 32 0xb9ec2ec1) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 2 30 0x2e70979c)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 2 32 0xb25e7b9f) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 2 31 0x585dd800)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 24 0xb0bbb0) 6 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 33 0x160000000)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 2 26 0x2c00000) 6 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (Digits.leaf [0, 1])
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 2 30 0x2c002c2e) 7 34 35 (by decide) frob34 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 34 0x37ffc8343) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x4fff00404) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 3 34 0x2f50533cd) (encoded 2 2 0x47b9a571) (encoded 8 3 0x24924920924849249a45b4926d46da453451409248001) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 2 F 7 := by
  refine ⟨coprimeStep 2 7 F R7 (encodedSized 2 2 31 0x72550200) (encodedSized 2 2 32 0xca456a28) (encoded 2 2 0x530a617) (encoded 4 3 0x84105221a6a49a94555) (encoded 4 3 0x1004154914561104004000000000000) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 35 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 35 (by decide) (by decide) (by decide) R35 frob35 (by rfl)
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
end Factor21
