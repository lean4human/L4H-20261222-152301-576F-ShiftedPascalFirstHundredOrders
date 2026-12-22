import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP41Order49Line84
def F : Digits := (encodedSized 64 1 14 0x4f8e04872216c06836c6)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 41 F 0 R0 := rootStep 41 _
def R1 : Digits := (encodedSized 64 1 13 0x84237a708b8cf7032d9)
theorem u1 : PowerClaim 41 F R0 1 R0 := powOneStep 41 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 41 F R0 2 r1_2 := by
  exact mulStep 41 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 41 F R0 4 r1_4 := by
  exact mulStep 41 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 4 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 41 F R0 5 r1_5 := by
  exact mulStep 41 F r1_4 R0 r1_5 (Digits.leaf []) R0 4 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 41 F R0 10 r1_10 := by
  exact mulStep 41 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 4 5 5 10 (by decide) p1_5 p1_5 (by decide)
def r1_20 : Digits := (encodedSized 64 1 13 0x1e95a89c0237c38e67c4)
theorem p1_20 : PowerClaim 41 F R0 20 r1_20 := by
  exact mulStep 41 F r1_10 r1_10 r1_20 (Digits.leaf [13, 32, 14, 16, 21, 26, 26, 1]) R0 5 10 10 20 (by decide) p1_10 p1_10 (by decide)
def r1_40 : Digits := (encodedSized 64 1 13 0x1e1c02e50e54593dd2c1)
theorem p1_40 : PowerClaim 41 F R0 40 r1_40 := by
  exact mulStep 41 F r1_20 r1_20 r1_40 (encodedSized 64 1 12 0x9e4a243234de4cb497) R0 5 20 20 40 (by decide) p1_20 p1_20 (by decide)
theorem p1_41 : PowerClaim 41 F R0 41 R1 := by
  exact mulStep 41 F r1_40 R0 R1 (Digits.leaf [30]) R0 4 40 1 41 (by decide) p1_40 u1 (by decide)
theorem frob1 : FrobClaim 41 F 1 R1 :=
  powerStepAt 41 F R0 R1 0 1 (by decide) frob0 p1_41
def R2 : Digits := (encodedSized 64 1 13 0x254637e19e51d65e2794)
theorem u2 : PowerClaim 41 F R1 1 R1 := powOneStep 41 _ _
def r2_2 : Digits := (encodedSized 64 1 13 0x241856a141305e750153)
theorem p2_2 : PowerClaim 41 F R1 2 r2_2 := by
  exact mulStep 41 F R1 R1 r2_2 (encodedSized 64 1 12 0x5e28997444878094d3) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 64 1 13 0x105887da01d92731a54d)
theorem p2_4 : PowerClaim 41 F R1 4 r2_4 := by
  exact mulStep 41 F r2_2 r2_2 r2_4 (encodedSized 32 1 12 0xcc260a6f9c8fa91) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 64 1 13 0x16a094575f15b05730b)
theorem p2_5 : PowerClaim 41 F R1 5 r2_5 := by
  exact mulStep 41 F r2_4 R1 r2_5 (encodedSized 64 1 12 0x15d98461e3609d27d9) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 64 1 13 0x1364904d54791378154c)
theorem p2_10 : PowerClaim 41 F R1 10 r2_10 := by
  exact mulStep 41 F r2_5 r2_5 r2_10 (encodedSized 64 1 12 0x656c660515f265299) R1 5 5 5 10 (by decide) p2_5 p2_5 (by decide)
def r2_20 : Digits := (encodedSized 64 1 13 0xc39178c294613910686)
theorem p2_20 : PowerClaim 41 F R1 20 r2_20 := by
  exact mulStep 41 F r2_10 r2_10 r2_20 (encodedSized 64 1 12 0x8449d342331b4ca617) R1 5 10 10 20 (by decide) p2_10 p2_10 (by decide)
def r2_40 : Digits := (encodedSized 64 1 13 0x1f8912475407116c9758)
theorem p2_40 : PowerClaim 41 F R1 40 r2_40 := by
  exact mulStep 41 F r2_20 r2_20 r2_40 (encodedSized 32 1 12 0xad4a16e6de82082) R1 5 20 20 40 (by decide) p2_20 p2_20 (by decide)
theorem p2_41 : PowerClaim 41 F R1 41 R2 := by
  exact mulStep 41 F r2_40 R1 R2 (encodedSized 64 1 12 0x80391751142721141) R1 5 40 1 41 (by decide) p2_40 u2 (by decide)
theorem frob2 : FrobClaim 41 F 2 R2 :=
  powerStepAt 41 F R1 R2 1 2 (by decide) frob1 p2_41
def R3 : Digits := (encodedSized 64 1 13 0xa6dd85f9d48a164b143)
theorem u3 : PowerClaim 41 F R2 1 R2 := powOneStep 41 _ _
def r3_2 : Digits := (encodedSized 64 1 13 0x24942585883718a24096)
theorem p3_2 : PowerClaim 41 F R2 2 r3_2 := by
  exact mulStep 41 F R2 R2 r3_2 (encodedSized 64 1 12 0x42215a86355d5d0156) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 64 1 13 0x217883c09244d245b552)
theorem p3_4 : PowerClaim 41 F R2 4 r3_4 := by
  exact mulStep 41 F r3_2 r3_2 r3_4 (encodedSized 64 1 12 0x66216469674724f457) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 64 1 13 0x2835b00d36084c71f2c0)
theorem p3_5 : PowerClaim 41 F R2 5 r3_5 := by
  exact mulStep 41 F r3_4 R2 r3_5 (encodedSized 64 1 12 0x80280101d50350a493) R2 5 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 64 1 13 0x103905e79617635893d4)
theorem p3_10 : PowerClaim 41 F R2 10 r3_10 := by
  exact mulStep 41 F r3_5 r3_5 r3_10 (encodedSized 64 1 12 0x409c335c8655dd858) R2 5 5 5 10 (by decide) p3_5 p3_5 (by decide)
def r3_20 : Digits := (encodedSized 64 1 13 0x220c75c8108a1ba205d4)
theorem p3_20 : PowerClaim 41 F R2 20 r3_20 := by
  exact mulStep 41 F r3_10 r3_10 r3_20 (encodedSized 64 1 12 0x28b7435cd0c81a75e4) R2 5 10 10 20 (by decide) p3_10 p3_10 (by decide)
def r3_40 : Digits := (encodedSized 64 1 13 0x112928464421cc60f0e3)
theorem p3_40 : PowerClaim 41 F R2 40 r3_40 := by
  exact mulStep 41 F r3_20 r3_20 r3_40 (encodedSized 64 1 12 0x2022c84919878e068d) R2 5 20 20 40 (by decide) p3_20 p3_20 (by decide)
theorem p3_41 : PowerClaim 41 F R2 41 R3 := by
  exact mulStep 41 F r3_40 R2 R3 (encodedSized 64 1 12 0x3a77076d999f1d16c0) R2 5 40 1 41 (by decide) p3_40 u3 (by decide)
theorem frob3 : FrobClaim 41 F 3 R3 :=
  powerStepAt 41 F R2 R3 2 3 (by decide) frob2 p3_41
def R4 : Digits := (encodedSized 64 1 13 0x1566658a7972d94862cf)
theorem u4 : PowerClaim 41 F R3 1 R3 := powOneStep 41 _ _
def r4_2 : Digits := (encodedSized 64 1 13 0x241425209647c73e0227)
theorem p4_2 : PowerClaim 41 F R3 2 r4_2 := by
  exact mulStep 41 F R3 R3 r4_2 (encodedSized 64 1 12 0x4988024414a0355864) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 64 1 13 0x271c589694048d91b518)
theorem p4_4 : PowerClaim 41 F R3 4 r4_4 := by
  exact mulStep 41 F r4_2 r4_2 r4_4 (encodedSized 64 1 12 0x65a2e43998088e8518) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 64 1 13 0x163e3488882466000458)
theorem p4_5 : PowerClaim 41 F R3 5 r4_5 := by
  exact mulStep 41 F r4_4 R3 r4_5 (encodedSized 64 1 12 0x55d9197288c05c49c8) R3 5 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 64 1 13 0x1364b8426550c27d8a06)
theorem p4_10 : PowerClaim 41 F R3 10 r4_10 := by
  exact mulStep 41 F r4_5 r4_5 r4_10 (encodedSized 64 1 12 0x84155a99538d2175cd) R3 5 5 5 10 (by decide) p4_5 p4_5 (by decide)
def r4_20 : Digits := (encodedSized 64 1 13 0x227d15c65e371471e1dc)
theorem p4_20 : PowerClaim 41 F R3 20 r4_20 := by
  exact mulStep 41 F r4_10 r4_10 r4_20 (encodedSized 64 1 12 0x84485f9a12d888c64f) R3 5 10 10 20 (by decide) p4_10 p4_10 (by decide)
def r4_40 : Digits := (encodedSized 64 1 13 0xb8a43c980f25c8c8693)
theorem p4_40 : PowerClaim 41 F R3 40 r4_40 := by
  exact mulStep 41 F r4_20 r4_20 r4_40 (encodedSized 64 1 12 0x2145093137a51e6299) R3 5 20 20 40 (by decide) p4_20 p4_20 (by decide)
theorem p4_41 : PowerClaim 41 F R3 41 R4 := by
  exact mulStep 41 F r4_40 R3 R4 (encodedSized 32 1 12 0xe336c2b3be26607) R3 5 40 1 41 (by decide) p4_40 u4 (by decide)
theorem frob4 : FrobClaim 41 F 4 R4 :=
  powerStepAt 41 F R3 R4 3 4 (by decide) frob3 p4_41
def R5 : Digits := (encodedSized 64 1 13 0x106070ce1594c3825405)
theorem u5 : PowerClaim 41 F R4 1 R4 := powOneStep 41 _ _
def r5_2 : Digits := (encodedSized 64 1 13 0x2581525528628d413823)
theorem p5_2 : PowerClaim 41 F R4 2 r5_2 := by
  exact mulStep 41 F R4 R4 r5_2 (encodedSized 64 1 12 0x7cb7024c341b00f952) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 64 1 13 0x264c37d546196578e895)
theorem p5_4 : PowerClaim 41 F R4 4 r5_4 := by
  exact mulStep 41 F r5_2 r5_2 r5_4 (encodedSized 64 1 12 0x42571d303242654657) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 64 1 13 0x1004f68f4549673cb393)
theorem p5_5 : PowerClaim 41 F R4 5 r5_5 := by
  exact mulStep 41 F r5_4 R4 r5_5 (encodedSized 64 1 12 0x4e78e058a1d56d0756) R4 5 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 64 1 13 0x2829e68409031c224460)
theorem p5_10 : PowerClaim 41 F R4 10 r5_10 := by
  exact mulStep 41 F r5_5 r5_5 r5_10 (encodedSized 64 1 12 0x2853d34685a681a6c7) R4 5 5 5 10 (by decide) p5_5 p5_5 (by decide)
def r5_20 : Digits := (encodedSized 64 1 13 0x1a4c46ce29e7c891d51f)
theorem p5_20 : PowerClaim 41 F R4 20 r5_20 := by
  exact mulStep 41 F r5_10 r5_10 r5_20 (encodedSized 64 1 12 0x469974e36c320d996) R4 5 10 10 20 (by decide) p5_10 p5_10 (by decide)
def r5_40 : Digits := (encodedSized 64 1 13 0x221578217d849c11e446)
theorem p5_40 : PowerClaim 41 F R4 40 r5_40 := by
  exact mulStep 41 F r5_20 r5_20 r5_40 (encodedSized 64 1 12 0x5201176263de0d4602) R4 5 20 20 40 (by decide) p5_20 p5_20 (by decide)
theorem p5_41 : PowerClaim 41 F R4 41 R5 := by
  exact mulStep 41 F r5_40 R4 R5 (encodedSized 64 1 12 0x443794a1f2030c52d5) R4 5 40 1 41 (by decide) p5_40 u5 (by decide)
theorem frob5 : FrobClaim 41 F 5 R5 :=
  powerStepAt 41 F R4 R5 4 5 (by decide) frob4 p5_41
def R6 : Digits := (encodedSized 64 1 13 0x239d439c8966cc31f70d)
theorem u6 : PowerClaim 41 F R5 1 R5 := powOneStep 41 _ _
def r6_2 : Digits := (encodedSized 64 1 12 0x99086363894516586)
theorem p6_2 : PowerClaim 41 F R5 2 r6_2 := by
  exact mulStep 41 F R5 R5 r6_2 (encodedSized 64 1 12 0x2839001da64b9114ca) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 64 1 13 0x1341149881e30331f0d0)
theorem p6_4 : PowerClaim 41 F R5 4 r6_4 := by
  exact mulStep 41 F r6_2 r6_2 r6_4 (encodedSized 64 1 10 0x128425563962211) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 64 1 13 0x2328c0239a549d79b6ca)
theorem p6_5 : PowerClaim 41 F R5 5 r6_5 := by
  exact mulStep 41 F r6_4 R5 r6_5 (encodedSized 64 1 12 0x44659b6c00d9788927) R5 5 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 64 1 13 0x24a0989365b95d4ca481)
theorem p6_10 : PowerClaim 41 F R5 10 r6_10 := by
  exact mulStep 41 F r6_5 r6_5 r6_10 (encodedSized 64 1 12 0x9256cc1828237685e5) R5 5 5 5 10 (by decide) p6_5 p6_5 (by decide)
def r6_20 : Digits := (encodedSized 64 1 13 0x32a10d19e181d6c9144)
theorem p6_20 : PowerClaim 41 F R5 20 r6_20 := by
  exact mulStep 41 F r6_10 r6_10 r6_20 (encodedSized 64 1 12 0x644068114819755114) R5 5 10 10 20 (by decide) p6_10 p6_10 (by decide)
def r6_40 : Digits := (encodedSized 64 1 12 0x51e4c12028271c38e1)
theorem p6_40 : PowerClaim 41 F R5 40 r6_40 := by
  exact mulStep 41 F r6_20 r6_20 r6_40 (encodedSized 64 1 12 0x24704770942179a444) R5 5 20 20 40 (by decide) p6_20 p6_20 (by decide)
theorem p6_41 : PowerClaim 41 F R5 41 R6 := by
  exact mulStep 41 F r6_40 R5 R6 (encodedSized 64 1 11 0x2138498a7421a04e7) R5 5 40 1 41 (by decide) p6_40 u6 (by decide)
theorem frob6 : FrobClaim 41 F 6 R6 :=
  powerStepAt 41 F R5 R6 5 6 (by decide) frob5 p6_41
def R7 : Digits := (encodedSized 64 1 13 0xe2098da7d010b90b852)
theorem u7 : PowerClaim 41 F R6 1 R6 := powOneStep 41 _ _
def r7_2 : Digits := (encodedSized 64 1 13 0x235c798581502315540f)
theorem p7_2 : PowerClaim 41 F R6 2 r7_2 := by
  exact mulStep 41 F R6 R6 r7_2 (encodedSized 64 1 12 0x9113276579cf5da28c) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 64 1 13 0x2458f72629a980796309)
theorem p7_4 : PowerClaim 41 F R6 4 r7_4 := by
  exact mulStep 41 F r7_2 r7_2 r7_4 (encodedSized 64 1 12 0x9046ce2cb81714c9e4) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 64 1 13 0x230198a29cf3558a5165)
theorem p7_5 : PowerClaim 41 F R6 5 r7_5 := by
  exact mulStep 41 F r7_4 R6 r7_5 (encodedSized 64 1 12 0x7829e142475824639b) R6 5 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 64 1 13 0x178160e22dc3165517c5)
theorem p7_10 : PowerClaim 41 F R6 10 r7_10 := by
  exact mulStep 41 F r7_5 r7_5 r7_10 (encodedSized 64 1 12 0x92254a3d720c4099a4) R6 5 5 5 10 (by decide) p7_5 p7_5 (by decide)
def r7_20 : Digits := (encodedSized 64 1 13 0x23e81d64101d48270d5)
theorem p7_20 : PowerClaim 41 F R6 20 r7_20 := by
  exact mulStep 41 F r7_10 r7_10 r7_20 (encodedSized 64 1 12 0x94f60a5911d58d739c) R6 5 10 10 20 (by decide) p7_10 p7_10 (by decide)
def r7_40 : Digits := (encodedSized 64 1 13 0x206d461d96689b4626d3)
theorem p7_40 : PowerClaim 41 F R6 40 r7_40 := by
  exact mulStep 41 F r7_20 r7_20 r7_40 (encodedSized 64 1 12 0x100a084da0d2a0c702) R6 5 20 20 40 (by decide) p7_20 p7_20 (by decide)
theorem p7_41 : PowerClaim 41 F R6 41 R7 := by
  exact mulStep 41 F r7_40 R6 R7 (encodedSized 64 1 12 0x35e31310a3e1444704) R6 5 40 1 41 (by decide) p7_40 u7 (by decide)
theorem frob7 : FrobClaim 41 F 7 R7 :=
  powerStepAt 41 F R6 R7 6 7 (by decide) frob6 p7_41
def R8 : Digits := (encodedSized 64 1 13 0x1031089c0192a34db383)
theorem u8 : PowerClaim 41 F R7 1 R7 := powOneStep 41 _ _
def r8_2 : Digits := (encodedSized 64 1 13 0x284da6938286498512cb)
theorem p8_2 : PowerClaim 41 F R7 2 r8_2 := by
  exact mulStep 41 F R7 R7 r8_2 (encodedSized 64 1 12 0x81f08a82175c601a12) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 64 1 13 0x61d39c61487592417c1)
theorem p8_4 : PowerClaim 41 F R7 4 r8_4 := by
  exact mulStep 41 F r8_2 r8_2 r8_4 (encodedSized 64 1 12 0x5d0c81148c298f894) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 64 1 13 0x289623993cc3579cc74a)
theorem p8_5 : PowerClaim 41 F R7 5 r8_5 := by
  exact mulStep 41 F r8_4 R7 r8_5 (encodedSized 64 1 12 0xa205e3d488c65f84f) R7 5 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 64 1 13 0x8623100a2561441b321)
theorem p8_10 : PowerClaim 41 F R7 10 r8_10 := by
  exact mulStep 41 F r8_5 r8_5 r8_10 (encodedSized 64 1 12 0x6248c55651d0de012) R7 5 5 5 10 (by decide) p8_5 p8_5 (by decide)
def r8_20 : Digits := (encodedSized 64 1 13 0xb55145055c78394d292)
theorem p8_20 : PowerClaim 41 F R7 20 r8_20 := by
  exact mulStep 41 F r8_10 r8_10 r8_20 (encodedSized 64 1 12 0x5e78495d63603111e3) R7 5 10 10 20 (by decide) p8_10 p8_10 (by decide)
def r8_40 : Digits := (encodedSized 64 1 13 0x11707a0f94c998789352)
theorem p8_40 : PowerClaim 41 F R7 40 r8_40 := by
  exact mulStep 41 F r8_20 r8_20 r8_40 (encodedSized 64 1 12 0x9c060d7013077db18a) R7 5 20 20 40 (by decide) p8_20 p8_20 (by decide)
theorem p8_41 : PowerClaim 41 F R7 41 R8 := by
  exact mulStep 41 F r8_40 R7 R8 (encodedSized 64 1 12 0x86139a4846ce9e38e1) R7 5 40 1 41 (by decide) p8_40 u8 (by decide)
theorem frob8 : FrobClaim 41 F 8 R8 :=
  powerStepAt 41 F R7 R8 7 8 (by decide) frob7 p8_41
def R9 : Digits := (encodedSized 64 1 13 0xf9593c611d01c00084e)
theorem u9 : PowerClaim 41 F R8 1 R8 := powOneStep 41 _ _
def r9_2 : Digits := (encodedSized 64 1 13 0xe6a100300d64f9084cb)
theorem p9_2 : PowerClaim 41 F R8 2 r9_2 := by
  exact mulStep 41 F R8 R8 r9_2 (encodedSized 64 1 12 0x29d8d609b5a440369b) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 64 1 13 0x18168a0d2c639e4cb404)
theorem p9_4 : PowerClaim 41 F R8 4 r9_4 := by
  exact mulStep 41 F r9_2 r9_2 r9_4 (encodedSized 64 1 12 0x802a168503c17492a8) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 64 1 13 0x102c782564e0255d85c6)
theorem p9_5 : PowerClaim 41 F R8 5 r9_5 := by
  exact mulStep 41 F r9_4 R8 r9_5 (encodedSized 64 1 12 0x3d435a160484309241) R8 5 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 64 1 13 0x100d245c94ca1540e959)
theorem p9_10 : PowerClaim 41 F R8 10 r9_10 := by
  exact mulStep 41 F r9_5 r9_5 r9_10 (encodedSized 64 1 12 0x2a6a2328695c24d8e4) R8 5 5 5 10 (by decide) p9_5 p9_5 (by decide)
def r9_20 : Digits := (encodedSized 64 1 13 0x71c74568686505184dd)
theorem p9_20 : PowerClaim 41 F R8 20 r9_20 := by
  exact mulStep 41 F r9_10 r9_10 r9_20 (encodedSized 64 1 12 0x29c5247c908e9d875f) R8 5 10 10 20 (by decide) p9_10 p9_10 (by decide)
def r9_40 : Digits := (encodedSized 64 1 13 0xb58b9c391765311e513)
theorem p9_40 : PowerClaim 41 F R8 40 r9_40 := by
  exact mulStep 41 F r9_20 r9_20 r9_40 (encodedSized 64 1 12 0x21385b14a21d80520e) R8 5 20 20 40 (by decide) p9_20 p9_20 (by decide)
theorem p9_41 : PowerClaim 41 F R8 41 R9 := by
  exact mulStep 41 F r9_40 R8 R9 (encodedSized 64 1 12 0x3115e36c348b49050e) R8 5 40 1 41 (by decide) p9_40 u9 (by decide)
theorem frob9 : FrobClaim 41 F 9 R9 :=
  powerStepAt 41 F R8 R9 8 9 (by decide) frob8 p9_41
def R10 : Digits := (encodedSized 64 1 13 0x71c090e5206d882468d)
theorem u10 : PowerClaim 41 F R9 1 R9 := powOneStep 41 _ _
def r10_2 : Digits := (encodedSized 64 1 13 0xd393a03993208714403)
theorem p10_2 : PowerClaim 41 F R9 2 r10_2 := by
  exact mulStep 41 F R9 R9 r10_2 (encodedSized 64 1 12 0x51f2c038d5640122a7) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 64 1 13 0xa5d352118819b69298c)
theorem p10_4 : PowerClaim 41 F R9 4 r10_4 := by
  exact mulStep 41 F r10_2 r10_2 r10_4 (encodedSized 64 1 12 0x14288c8e5801008754) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 64 1 13 0xd3071a871b2d09cc6da)
theorem p10_5 : PowerClaim 41 F R9 5 r10_5 := by
  exact mulStep 41 F r10_4 R9 r10_5 (encodedSized 32 1 12 0xdddcd1e9b8e6fca) R9 5 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 64 1 13 0x600728829ca0a9939d0)
theorem p10_10 : PowerClaim 41 F R9 10 r10_10 := by
  exact mulStep 41 F r10_5 r10_5 r10_10 (encodedSized 64 1 12 0x160a020412d1001a1c) R9 5 5 5 10 (by decide) p10_5 p10_5 (by decide)
def r10_20 : Digits := (encodedSized 64 1 13 0x1445b3a89d435d1019df)
theorem p10_20 : PowerClaim 41 F R9 20 r10_20 := by
  exact mulStep 41 F r10_10 r10_10 r10_20 (encodedSized 64 1 12 0x92291a9dd599750091) R9 5 10 10 20 (by decide) p10_10 p10_10 (by decide)
def r10_40 : Digits := (encodedSized 64 1 13 0xf210a118ca6a13c620c)
theorem p10_40 : PowerClaim 41 F R9 40 r10_40 := by
  exact mulStep 41 F r10_20 r10_20 r10_40 (encodedSized 64 1 12 0x7ca2cc263922a108c1) R9 5 20 20 40 (by decide) p10_20 p10_20 (by decide)
theorem p10_41 : PowerClaim 41 F R9 41 R10 := by
  exact mulStep 41 F r10_40 R9 R10 (encodedSized 64 1 12 0x5069d28cf5566e3753) R9 5 40 1 41 (by decide) p10_40 u10 (by decide)
theorem frob10 : FrobClaim 41 F 10 R10 :=
  powerStepAt 41 F R9 R10 9 10 (by decide) frob9 p10_41
def R11 : Digits := (encodedSized 64 1 13 0xe2a70d78c344f7059cc)
theorem u11 : PowerClaim 41 F R10 1 R10 := powOneStep 41 _ _
def r11_2 : Digits := (encodedSized 64 1 13 0x58469c521520f6a4351)
theorem p11_2 : PowerClaim 41 F R10 2 r11_2 := by
  exact mulStep 41 F R10 R10 r11_2 (encodedSized 64 1 12 0x2134590c810311e467) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 64 1 13 0x262a35d795e9275944e2)
theorem p11_4 : PowerClaim 41 F R10 4 r11_4 := by
  exact mulStep 41 F r11_2 r11_2 r11_4 (encodedSized 64 1 12 0x6651a47953a8841856) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 64 1 13 0x436884946666258c356)
theorem p11_5 : PowerClaim 41 F R10 5 r11_5 := by
  exact mulStep 41 F r11_4 R10 r11_5 (encodedSized 64 1 12 0x52448e282a1e42621d) R10 5 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 64 1 13 0xb59c084344920441315)
theorem p11_10 : PowerClaim 41 F R10 10 r11_10 := by
  exact mulStep 41 F r11_5 r11_5 r11_10 (encodedSized 32 1 12 0x870225293970a02) R10 5 5 5 10 (by decide) p11_5 p11_5 (by decide)
def r11_20 : Digits := (encodedSized 32 1 13 0x1187568bbc1b641f6)
theorem p11_20 : PowerClaim 41 F R10 20 r11_20 := by
  exact mulStep 41 F r11_10 r11_10 r11_20 (encodedSized 64 1 12 0x9d65182d7a0b6260d6) R10 5 10 10 20 (by decide) p11_10 p11_10 (by decide)
def r11_40 : Digits := (encodedSized 64 1 13 0x1e5245e35162091651a5)
theorem p11_40 : PowerClaim 41 F R10 40 r11_40 := by
  exact mulStep 41 F r11_20 r11_20 r11_40 (encodedSized 32 1 12 0x15acf8f20bd3bcd) R10 5 20 20 40 (by decide) p11_20 p11_20 (by decide)
theorem p11_41 : PowerClaim 41 F R10 41 R11 := by
  exact mulStep 41 F r11_40 R10 R11 (encodedSized 64 1 12 0x15d71531d3ce9e70c3) R10 5 40 1 41 (by decide) p11_40 u11 (by decide)
theorem frob11 : FrobClaim 41 F 11 R11 :=
  powerStepAt 41 F R10 R11 10 11 (by decide) frob10 p11_41
def R12 : Digits := (encodedSized 64 1 13 0xc6227e31c3397884a08)
theorem u12 : PowerClaim 41 F R11 1 R11 := powOneStep 41 _ _
def r12_2 : Digits := (encodedSized 64 1 13 0xa54f1e341a7088c4052)
theorem p12_2 : PowerClaim 41 F R11 2 r12_2 := by
  exact mulStep 41 F R11 R11 r12_2 (encodedSized 64 1 12 0x8059a6a1299a740895) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 64 1 13 0x1e9509881466c89cf642)
theorem p12_4 : PowerClaim 41 F R11 4 r12_4 := by
  exact mulStep 41 F r12_2 r12_2 r12_4 (encodedSized 64 1 12 0x49b88a0dc253255528) R11 5 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 64 1 13 0x14a265e3845885247663)
theorem p12_5 : PowerClaim 41 F R11 5 r12_5 := by
  exact mulStep 41 F r12_4 R11 r12_5 (encodedSized 64 1 12 0x28c11f28512691b245) R11 5 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 64 1 13 0xd844a0c0c1105090507)
theorem p12_10 : PowerClaim 41 F R11 10 r12_10 := by
  exact mulStep 41 F r12_5 r12_5 r12_10 (encodedSized 64 1 12 0x7dc41a65d9cb9c1627) R11 5 5 5 10 (by decide) p12_5 p12_5 (by decide)
def r12_20 : Digits := (encodedSized 64 1 13 0x1b6951929a47d49113c6)
theorem p12_20 : PowerClaim 41 F R11 20 r12_20 := by
  exact mulStep 41 F r12_10 r12_10 r12_20 (encodedSized 64 1 12 0x1443c02dc9c142074e) R11 5 10 10 20 (by decide) p12_10 p12_10 (by decide)
def r12_40 : Digits := (encodedSized 64 1 13 0x264672453a259a211702)
theorem p12_40 : PowerClaim 41 F R11 40 r12_40 := by
  exact mulStep 41 F r12_20 r12_20 r12_40 (encodedSized 64 1 12 0x8168034a04d691d8a1) R11 5 20 20 40 (by decide) p12_20 p12_20 (by decide)
theorem p12_41 : PowerClaim 41 F R11 41 R12 := by
  exact mulStep 41 F r12_40 R11 R12 (encodedSized 64 1 12 0xa1292055765f7a55de) R11 5 40 1 41 (by decide) p12_40 u12 (by decide)
theorem frob12 : FrobClaim 41 F 12 R12 :=
  powerStepAt 41 F R11 R12 11 12 (by decide) frob11 p12_41
def R13 : Digits := (Digits.leaf [0, 1])
theorem u13 : PowerClaim 41 F R12 1 R12 := powOneStep 41 _ _
def r13_2 : Digits := (encodedSized 64 1 13 0x197034662871d510e4c0)
theorem p13_2 : PowerClaim 41 F R12 2 r13_2 := by
  exact mulStep 41 F R12 R12 r13_2 (encodedSized 64 1 12 0x54f59d6d57d86e58e6) R12 5 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 64 1 13 0x271d42e02623c68e2196)
theorem p13_4 : PowerClaim 41 F R12 4 r13_4 := by
  exact mulStep 41 F r13_2 r13_2 r13_4 (encodedSized 64 1 12 0x2949826580db15f90a) R12 5 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 64 1 13 0x46cf5dfa0d9c6189081)
theorem p13_5 : PowerClaim 41 F R12 5 r13_5 := by
  exact mulStep 41 F r13_4 R12 r13_5 (encodedSized 64 1 12 0x45b94f3cd7d88211a4) R12 5 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 64 1 13 0x2748f3015a039769f658)
theorem p13_10 : PowerClaim 41 F R12 10 r13_10 := by
  exact mulStep 41 F r13_5 r13_5 r13_10 (encodedSized 64 1 12 0x4118a14a811a88c603) R12 5 5 5 10 (by decide) p13_5 p13_5 (by decide)
def r13_20 : Digits := (encodedSized 64 1 13 0x177818a37cc919697847)
theorem p13_20 : PowerClaim 41 F R12 20 r13_20 := by
  exact mulStep 41 F r13_10 r13_10 r13_20 (encodedSized 64 1 12 0x120361044462305606) R12 5 10 10 20 (by decide) p13_10 p13_10 (by decide)
def r13_40 : Digits := (encodedSized 64 1 13 0x153a288895b5c03935c2)
theorem p13_40 : PowerClaim 41 F R12 40 r13_40 := by
  exact mulStep 41 F r13_20 r13_20 r13_40 (encodedSized 64 1 12 0x9456d80d420b0d9381) R12 5 20 20 40 (by decide) p13_20 p13_20 (by decide)
theorem p13_41 : PowerClaim 41 F R12 41 R13 := by
  exact mulStep 41 F r13_40 R12 R13 (encodedSized 64 1 12 0x1885469da66576065e) R12 5 40 1 41 (by decide) p13_40 u13 (by decide)
theorem frob13 : FrobClaim 41 F 13 R13 :=
  powerStepAt 41 F R12 R13 12 13 (by decide) frob12 p13_41
theorem coprime1 : FrobCoprime 41 F 1 := by
  refine ⟨coprimeStep 41 1 F R1 (encodedSized 64 1 13 0x84237a708b8cf703299) (encodedSized 64 1 13 0x135480a740e40331b764) (encoded 64 1 0x765724a101121de094) (encoded 64 2 0xd79faa35c64687ce000000000000000000) (encoded 64 2 0x30000000000000000007993da02569d1d3353) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 41 F.flat).Monic ∧ Irreducible (asPoly 41 F.flat) ∧
    (asPoly 41 F.flat).natDegree = 13 := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  apply certifyPackedFactor 41 F 13 (by decide) (by decide) (by decide) R13 frob13 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 6 at hle
  change d ∣ 13 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end RepairP41Order49Line84
