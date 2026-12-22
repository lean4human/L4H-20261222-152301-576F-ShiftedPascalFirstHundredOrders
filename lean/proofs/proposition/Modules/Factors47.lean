import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor139
def F : Digits := (encodedSized 8 3 37 0x14c220942630e20426d40d8ce221)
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
def R2 : Digits := (encodedSized 8 3 36 0xa65a234642f1a2620652185c7b2)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 2 22 0x200000)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf []) R1 6 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 8 3 36 0xc70b20764d666c4da8b1181626a)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (Digits.leaf [5, 3, 1, 4, 1, 5, 1]) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [5, 2, 0, 6, 3, 3, 6]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 36 0x58c30ebb382c44109389e8eb6d8)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 36 0xc7423078a0982ad654505594d41)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 35 0x1144d59168e1508d0030aa56a2b) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 36 0xbab0d121dae664eb182f3da918d)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 35 0x8081cba8a9a431529ab09a115c) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 36 0x84eb50410d0c328711169b71009)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 35 0x11d2591484d95044e44887908e3) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 35 0x1a341208a8a4a8c408834902822) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 36 0xd330056e834ba43ac26c87ac846)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 36 0x2e196c07106b8e9d02da4c19ba3)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 35 0x1135018941b65a24b12e5225d8c) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 35 0x191d2d10e7201708a132335e6eb)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 35 0x8dc0b271435d53835c1a4c5cd4) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 36 0x2cc42b6a4d84b7595a072904b99)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 33 0x131696a8724c18c2011262651) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 35 0x8ec5ec9008bc0ead502c469071) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 36 0x7318166c312181ada86c601471c)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 36 0x6b54167ab60e5211605ac1ab140)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 35 0x60563518895d4a7ab133b40899) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 36 0x9507a6308c52aa11aec2e44e2ab)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 35 0x114a885582e50d4999241a86404) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 36 0xb0e0897638810464a96e6c25a5b)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 35 0x8d0833402ea450571d2b5816de) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 35 0xa9c9e94ab9871ebabd49c63648) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 36 0xc1e80ba182988de45d56254d322)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 36 0x2b591084409b79c61c96ccb62c5)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 35 0xb67662a8226b046066c4799b8c) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 36 0x34170181241a4f541975b0f670a)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 35 0xe16e5c1b7442ab80c2207a566c) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 36 0x68d01c50c2dc24b7ad8eb9048d3)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 35 0x4e2500a411868b86a8a9159869) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 35 0x82545c6b14075e800b93d43c4b) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 36 0x22699b15cc852538404521102cd)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 36 0x4c4d352a9b4d1b1813b610a38f5)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 35 0x6a989b526dd11c228c81791246) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 36 0x65390cc314242aeaf05682c1d20)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 35 0x14b3ab4c1a44da34662b49720d3) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 36 0x4d54133659106a0104aeaac6759)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 35 0x93672a0a2e5272462b494f640e) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 35 0x149893a456b642da8090b419a84) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 36 0x28ccdca1c6b62dbaed224629b2a)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 36 0x24639531627530c8500daba5418)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 35 0x6a09cad978a4a9d6536320932c) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 36 0x324601635116a808614660eed9b)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 35 0x73caa54e0dd7a6ab2254c09d9c) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 36 0x30c23198c6d8a5a898411a58b4b)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 35 0x728e6bab37419a52694b696d46) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 35 0x556db6b4aee4347252ce42acc6) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 36 0x31e56b4c620e902b4ebb3743109)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 36 0x46a24d2355716d8b4279dd6c0aa)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 35 0x56210774053d840eb8c8525102) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 36 0x372d1576ed246d106dc4a980033)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 35 0x89462d1d3a152184214c7ad519) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 35 0x16cbad026ccda5e605892ac9a80)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 35 0x4c93340e08a569340013a16982) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 34 0x2d20b5a838811aaac869914c9e) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 36 0xcd32b36e61ac32ba62564b1c092)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 36 0xb5c7981142b3925a55594b52022)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 35 0x708ae2c591d1562d80ca8e4a56) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 36 0xcc9576a09d11a24c4a42da3680d)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 35 0x14856194dcf5969c31a1ddb621c) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 36 0x75880e48000a62b8824f0af1928)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 35 0x76430535c20a6e24a0cc17139c) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 35 0xe17b25844f3d63bb148596e765) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 36 0x65e36c18b0107a2370cb42d62d0)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 36 0xa1655183239501c2735ab799d13)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 35 0x74320934108c30725d1b568211) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 36 0x3191814c645d493c88261180d91)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 35 0xa12abd86d1e843d5259c090915) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 36 0xd094a514e040d01a5680cb1cc5d)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 35 0x703a36ecb0108420a6ab02b2db) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 35 0x6b0cca25ac8059144841ca1413) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 35 0x5570220079e4ec052cd6a32d61)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 36 0x98ed8a29e2065420c3d0ea9e213)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 35 0x928a6ac38e4cf635475871e99c) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 36 0x8c831b50ca11a02554798cd6c2b)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 35 0x16badcc59321cd8c89a8bae32f4) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 35 0x1520064cb63075900ba067736ac)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 35 0xb68297a3d0084c52cdae4d94ed) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 34 0xa40c6f18adcaa6994f542538e) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 36 0x29eac95b252695bc03818894aab)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 36 0x86c10582090e89406eb2ac2326c)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 33 0x143365a690cac2e98c6481a0c) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 36 0xc8dcdd0cdad90cb200681463a6e)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 34 0x21c8956d6c474e6de8b5a5e41d) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 36 0x4ccab3895975336c503452756ed)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 35 0x4c86280371b92020b59ca0808b) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 34 0x13a41a0a3631b192007256d36a) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 35 0x111a110944056e0b6bb644f52da)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 35 0x116590b9a973a948f68b04dba8a)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 35 0x53a6b00d42e8205a52de36dac8) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 36 0xca34ebad050232b55918ba76c1e)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 34 0x22d58474723944c2420d001ad8) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 36 0x781af1d0e42a115851c266c258a)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 35 0x4d9b08ccaf6755c660a8499866) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 35 0xf0a2561c412b2ed1dc2675db8c) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 36 0x8f6c35baaca9cdc7624c878a324)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 36 0x58d721266c6c0eb4a35946ed022)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 33 0x2ad412eb1cade132025c41c02) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 35 0x74d5b98895a4424857914e4d56)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 34 0xdb99a5840196d6c6085cb6af5) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 36 0x26b41c7929713601123acb50319)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 33 0x1611368559118052436230b00) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 34 0x2532d066676cf5069b62da23b5) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 36 0x2c4b058b3a6d599a4ba166e9071)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 36 0x8cd6c2aad7ad2248b4620868c36)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 35 0xb4483cd0274b9918b82b581183) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 36 0x364a357526cd94d36c0d4a4c50b)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 35 0xb54c6ae18f12ab49dadd5a6ae8) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 36 0x5b624ea1d2a554524c01dcdd635)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 35 0x4869ea5424e6cc51bc343a316c) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 35 0x424e6c88954b258195b2380ba5) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 36 0xc59020a1c0f175a774a5206b969)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 36 0x78c343db36cc031236d3055db04)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 35 0x650d6a04d5b916b36606aabc5c) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 36 0x90487689c4d266c419553419206)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 35 0xd63751011aa634153719705da5) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 36 0x7a60189854c64e14da1430aa381)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 35 0x83ba5035c5450a521c08563040) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 35 0xd2d5486cd89d94792264c19d48) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 36 0xa2a36182e9425adca1d2d484981)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 35 0x9e193a69a4a0aeacd38100225b)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 35 0x5856231c8dc319c8a4ad61a48d) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 36 0x4905946459168017512536404e3)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 34 0x2b6b22b6cf1d5d41429c588600) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 35 0x1127192eecc458e161b4684d885)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 35 0x10028648c7b63a81a5da96c200c) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 34 0x1b9ab3658b6cb001b96a8d5594) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 36 0x7a653297639ec95796da0d92418)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 35 0x9094c37240a4711366d9a037ae)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 35 0x135c0978cb737416221a134648a) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 36 0x30d6ded194e23a9d9081471b486)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 34 0x1c0554d27a2d410eeb928d07a8) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 36 0xa28109186b8909b1a5b4d1ad414)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 35 0x733a852b34c895ba58545a2b5c) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 35 0x135644932ccc71479094419bc64) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 36 0x96285036ec706d22ac76b8a2c08)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 36 0x67103025b9b28e1801072a220d1)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 35 0xa435d2abc68181bb175b65e556) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 36 0x48a051b540c9540d9646c88d070)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 35 0x9b832895a90d735aa64d341ce0) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 36 0x8b316bba805e90c4a299a94c705)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 35 0x103c6c06930068b58075832a672) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 35 0x1750b3b461a16184156319a2400) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 35 0x18eb5b2ce4da48e4aa25d44442d)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 36 0x8285a5d0d6d4ba459c8d32dbac4)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 35 0x888305692300d909eb10bb1913) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 36 0x4201a8315a93528d55149630d15)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 35 0x9575232e9989a3a62613c8658a) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 36 0x21b5a2ae5544294d153244e4975)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 35 0x136a6b12bb5ca99ca4973aca4a6) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 35 0x12380ed8e583ba575c76d041af2) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 36 0x76e0dd75a6693284805980957ad)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 36 0x7ac16940399c38b6ce383441840)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 33 0x16680d28633215b0c71472a34) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 36 0x68aa7319ea6c91029e7868813aa)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 34 0x23386c4620dd693662c390125d) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 35 0x1262ca984c48688469a60718044)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 35 0x8a52e3a977495e24b0294746f0) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 33 0x3319b73a4a444ad854e559121) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 36 0x4b141a02124994c20d074502445)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 36 0xb20955d8492da2d91d53352e2e9)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 35 0xac1a999522a30b4ceb23330dab) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 36 0x83408e89e23282bae832872eb0a)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 35 0x458f596a6102d11a211d40b49b) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 36 0x60aa3166d11ece10a2c9e79c4f5)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 35 0x9906e0026738a8c6468682b796) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 35 0xa44c1d4b7ab38164169a09859e) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 35 0x12ed4b9a11acbb49a01a810e111)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 36 0x59271d81617286a0cbd498c518e)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 35 0x10260546c2daa49974334404d05) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 36 0x74482e8a38e9d85010708114911)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 35 0x10824ba828d28cc69cdb1cb6871) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 36 0x85e060a91aee92e2d5cd13524f5)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 35 0xaaa9658c19c190a2254bc8c883) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 35 0x4ec0dbb59032a665115138ba53) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 35 0x9a30b60c89b99d1ab19caa0444)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 35 0x1503a160d82032e39c476195806)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 33 0x2299714802052383098b3361a) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 36 0x67034da93c46ba958cb7023688d)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 33 0x6055719b3189c80db54509441) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 36 0x74949858280e0150c5512cf4c1e)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 3 35 0x9630845d8e0c6094ad4c7a20cd) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 34 0x2c711d8a116600ca4cf3af0642) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 36 0xa2b79cb82ab1da5533d8a815ac8)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 36 0x346b0516cda912b7b265054209e)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 33 0x491884636e85bc69b766ee2f3) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 36 0x2ac455802583a5d9a28ad45c6c1)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 34 0x120f115c55d6dcb606c369a4a2) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 36 0x46150184a531c45aa43b4333681)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 35 0x5039644a8362411a1440b53300) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 34 0x2076669060ad558d3c4dab4724) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 36 0x48905bc1c04c2c36ce72a2c6900)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 36 0xa3130b0720cad0cc43d8ba04833)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 35 0x1354299065641101414f44e3d74) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 36 0xa8306421b14a0cd86a8ad009405)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 35 0x13378885d8aaa2423532b8ca212) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 36 0x6c900d2492ca3505a6b640c0575)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 35 0x12b54cc72724c69964c160240ee) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 35 0x7532271c195c893a8335cdd128) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 36 0x8b2740848c613a624e3748c2483)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 36 0x933acd5043b13566985563a3236)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 35 0x1035434684d92b466c78a6a8d61) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 36 0x520c413a5660cb392ad4da61d5c)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 35 0x40a36556ceca4d783314b8a6b3) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 36 0xd58ad2682a1c29a574162131242)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 35 0x10c1b33b44727424a892e48c658) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 35 0x16c26d474411940022ae3a1d42c) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 36 0x6c6ce456e684b81d928920ed664)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 36 0x5a4b85b14911012892115c3535e)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 35 0xa944116b8d88c0c14b95355d33) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 33 0x59184a2108110cdeca8c234b5)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 35 0x6e5324c3a7555342ad98842906) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 36 0x75830cc41054082258d351aba30)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 2 29 0x487321d4110e652bca4c9c) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 35 0x15026aa11ac54852e024d296353) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 36 0x6e486d28433000878a0f22e526b)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 36 0x6c4005374b80308d88a8d5b04a5)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 35 0x835b051b46549164a8237b68ac) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 36 0xa2b51c5764adcd48c10a8da164d)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 35 0x8364124046b92809d622231499) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 36 0xd986f290486d0502332466c80b4)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 35 0x13552822202614a9136dd544820) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 35 0x1013599b5a9138260b05cb66d66) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 36 0x753c5c2db200d53b69c020750e6)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 35 0xae8c68f0aed709681824182393)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 35 0x8636d554184b9cc286986ca2a6) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 36 0x2d883504dac51a52801240a062c)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 34 0x32a24958104a1555926321375d) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 36 0x80dd68855aa9af011956d39d84b)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 35 0x64a039ad45dd368e0d06b6098e) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 35 0x1500482845325b26746edcec813) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 36 0x88c983c6c2ae77442aa1091c288)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 36 0x3a960214a4dc87420652c46e183)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 35 0xa85b5801a81781544648340705) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 36 0xa8c6e6b0eab0466c0a375893943)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 35 0xdcbaaab330538a20bcc16de249) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 36 0xc2bc883859207718aad2ed6c4ea)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 35 0x12e66414124664e6756351a9550) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 35 0x10e412232dacbb4860058d7589d) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 36 0x859a854a578220399b39a249b2c)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 35 0x180c2acac1144f3970196421144)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 35 0xab39eb861919834db52e996093) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 36 0x85b634d6a4a46d053401dd8b02d)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 34 0x1ed26173593942462393733caa) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 35 0x6d98b8232224095415721898cc)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 35 0xa46f0849875d6435e272865c40) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 34 0x20b14d808d671608388286584b) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 35 0x1326306a86326826c478ecc2a05)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 36 0x2015adc180acd530c3b1b1667a5)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 35 0xa4354a91134b063168a365b1b4) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 36 0x58a8c3d3475a0edb9600bb1e848)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 35 0x10546b14678088d4b5a49cf2196) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 34 0x13b06aeaa9ece8a850284cd212)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 35 0x11325551646e26c8c1d51aa1975) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 33 0x1ab5081c0b000bb432cc4e673) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 34 0x12acc7b4a555222622a5c61d80)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 36 0x4e5ab198412c696d43ba1661696)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 33 0x2401611c851a34e50a2ca9cb5) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 36 0x536da02eec0cc26c3521e8da94b)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 34 0x9a75a23054d903005616a1cb6) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 36 0xd48ac4cddc1802d28814b775413)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 35 0x10d6b39704d194288a9ad71258e) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 34 0x190e380d18981a9a86d4829b71) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (Digits.leaf [0, 1])
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 36 0xa1949b7552f6d9a20058438c559)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 2 31 0x1052a2d9cd21308890b6214e) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 36 0x289b91cd594d20bd912a9a002a1)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 33 0x382552219d4a93b029c79a306) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 35 0x128416ab5d72d5d669c8d071000)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 35 0x5657518bb766426d354d094321) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 2 32 0x2934cc0d163585cd6e28ab30) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 36 0x6f5823c6d9a36d06c062d2432c6) (encoded 8 0 0xe326e) (encoded 16 3 0x1222312000324254860356249518d9625a77560301) (encoded 4 3 0x240000000000000044) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 7 F 2 := by
  refine ⟨coprimeStep 7 2 F R2 (encodedSized 8 3 36 0xa65a234642f1a2620652185c7aa) (encodedSized 8 3 36 0xa045ac2d2c597126f0d62b6ad1b) (encoded 8 3 0x120a05089c13c458683362e488d) (encoded 2 4 0x200000000000000000) (encoded 32 4 0xc0020c6a51daa5192d23cce8aa0c64a0e271918deb49e6d19e50a53dc5631046bca2620e94a0a64190431400) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 7 F 3 := by
  refine ⟨coprimeStep 7 3 F R3 (encodedSized 8 3 36 0x58c30ebb382c44109389e8eb6d0) (encodedSized 8 3 36 0xc1146592e046921caa84d409c61) (encoded 8 3 0x16e8c254a5220c97440f001a076) (encoded 8 4 0x30c00000000000000000000000000000100000000300010120a1) (encoded 32 4 0x4600804049d4b5a048439917ae2b8122892df1639f078a0eaa9d06a8085108658c2131002310200040008000) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 7 F 4 := by
  refine ⟨coprimeStep 7 4 F R4 (encodedSized 8 3 36 0xd330056e834ba43ac26c87ac876) (encodedSized 8 3 36 0x32ca848aa5160cb52bc8d094613) (encoded 8 3 0x192b1daaa3ad42bb0031b06eba3) (encoded 8 3 0x4020000004800000003900405800000009b240040) (encoded 16 4 0x248853236c855160a2032c88517002754a0386a20021102007b3104611300000020022) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 7 F 6 := by
  refine ⟨coprimeStep 7 6 F R6 (encodedSized 8 3 36 0xc1e80ba182988de45d56254d31a) (encodedSized 8 3 36 0x79315364d116aa9c94d9e905508) (encoded 8 3 0x1022f2558c981666230b1398676) (encoded 8 3 0x80000000000000000000000000000000018010c130a1) (encoded 32 4 0x88139502224c5400c4584aa511275c1538b50eab1335b0cb60cab62c4a7956c6b0a75980838c030000008000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 7 F 9 := by
  refine ⟨coprimeStep 7 9 F R9 (encodedSized 8 3 36 0x31e56b4c620e902b4ebb3743101) (encodedSized 8 3 36 0xa1264dcc82506c5d8445a22eb35) (encoded 8 3 0x15b829b2a5a12d4443128872064) (encoded 4 4 0x10000023800000000000000000000000008) (encoded 32 4 0x2018085198c7400603000110c0a4a50a5a8a45a58d735ea5288b59cd16a18e7b4ac8b88c62ca03080118400) frob9 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 7 F 12 := by
  refine ⟨coprimeStep 7 12 F R12 (encodedSized 8 3 35 0x5570220079e4ec052cd6a32d59) (encodedSized 8 3 35 0x14d992d2d1b692622388d6f3999) (encoded 8 3 0x524da4bcf6c956ab40129d6f0) (Digits.leaf [0, 0, 1]) (encoded 32 4 0x88621ca6218a31a94a53de84a8c95de488ef2caeb3465a4a7a5b29d60a8402a625eb5b4e641c6620000) frob12 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 7 F 18 := by
  refine ⟨coprimeStep 7 18 F R18 (encodedSized 8 3 36 0xa2a36182e9425adca1d2d4849b1) (encodedSized 8 3 36 0xb1188e795b41628c5d0e950a692) (encoded 8 3 0x12e24dd4642da5b86969cc59c19) (Digits.leaf []) (encoded 32 4 0xc210888638d075a9864914c5518a739d0665c293eb17458a4d5292514c31884334e610ca31180100c6220820) frob18 (by decide) (by decide)⟩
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
end Factor139

namespace Factor140
def F : Digits := (encodedSized 16 4 66 0x17cc541894444852390c497b5b957a79756b551ba48a319398c26947060a139518)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 13 F 0 R0 := rootStep 13 _
def R1 : Digits := (encodedSized 2 1 14 0x2000)
theorem u1 : PowerClaim 13 F R0 1 R0 := powOneStep 13 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 13 F R0 2 r1_2 := by
  exact mulStep 13 F R0 R0 r1_2 (Digits.leaf []) R0 7 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 13 F R0 3 r1_3 := by
  exact mulStep 13 F r1_2 R0 r1_3 (Digits.leaf []) R0 7 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 13 F R0 6 r1_6 := by
  exact mulStep 13 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 7 3 3 6 (by decide) p1_3 p1_3 (by decide)
def r1_12 : Digits := (encodedSized 2 1 13 0x1000)
theorem p1_12 : PowerClaim 13 F R0 12 r1_12 := by
  exact mulStep 13 F r1_6 r1_6 r1_12 (Digits.leaf []) R0 7 6 6 12 (by decide) p1_6 p1_6 (by decide)
theorem p1_13 : PowerClaim 13 F R0 13 R1 := by
  exact mulStep 13 F r1_12 R0 R1 (Digits.leaf []) R0 7 12 1 13 (by decide) p1_12 u1 (by decide)
theorem frob1 : FrobClaim 13 F 1 R1 :=
  powerStepAt 13 F R0 R1 0 1 (by decide) frob0 p1_13
def R2 : Digits := (encodedSized 16 4 65 0x75b40c3566c20353001175691bcab8492c03724061249bb07c0965b762b314907)
theorem u2 : PowerClaim 13 F R1 1 R1 := powOneStep 13 _ _
def r2_2 : Digits := (encodedSized 2 2 27 0x4000000)
theorem p2_2 : PowerClaim 13 F R1 2 r2_2 := by
  exact mulStep 13 F R1 R1 r2_2 (Digits.leaf []) R1 7 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 3 40 0x8000000000)
theorem p2_3 : PowerClaim 13 F R1 3 r2_3 := by
  exact mulStep 13 F r2_2 R1 r2_3 (Digits.leaf []) R1 7 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 16 4 65 0x863cc173cca6c7372b135ca028c1677b896794a093996b9ba48123150a823b24c)
theorem p2_6 : PowerClaim 13 F R1 6 r2_6 := by
  exact mulStep 13 F r2_3 r2_3 r2_6 (encodedSized 16 1 14 0x16b88746bb5c75) R1 7 3 3 6 (by decide) p2_3 p2_3 (by decide)
def r2_12 : Digits := (encodedSized 16 4 65 0x967251aa62a172a485c4c3086484a135a8b651004a59a99973ca4467507ab6412)
theorem p2_12 : PowerClaim 13 F R1 12 r2_12 := by
  exact mulStep 13 F r2_6 r2_6 r2_12 (encodedSized 16 3 64 0xcccc437c2991c5b0aa54a873627012041110245830944410441580bbca413568) R1 8 6 6 12 (by decide) p2_6 p2_6 (by decide)
theorem p2_13 : PowerClaim 13 F R1 13 R2 := by
  exact mulStep 13 F r2_12 R1 R2 (encodedSized 16 1 13 0x98c06c04b5764) R1 7 12 1 13 (by decide) p2_12 u2 (by decide)
theorem frob2 : FrobClaim 13 F 2 R2 :=
  powerStepAt 13 F R1 R2 1 2 (by decide) frob1 p2_13
def R3 : Digits := (encodedSized 16 4 65 0x158717021b7a128c5550690177c4c402a2b1344851023451874a6b97724263a3c)
theorem u3 : PowerClaim 13 F R2 1 R2 := powOneStep 13 _ _
def r3_2 : Digits := (encodedSized 16 4 65 0x4635b63bac761057767168114b50a7a406b72189063cc0c3436c42aaa925b7484)
theorem p3_2 : PowerClaim 13 F R2 2 r3_2 := by
  exact mulStep 13 F R2 R2 r3_2 (encodedSized 16 3 64 0xa07a9127329316873350b3b71972082a709542b06b48a0b0367baac6c646b454) R2 8 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 16 4 65 0x93c9cbc30c64322aa30bc44cba273a78612ca49a807cc2636b1411b3473212b02)
theorem p3_3 : PowerClaim 13 F R2 3 r3_3 := by
  exact mulStep 13 F r3_2 R2 r3_3 (encodedSized 16 3 64 0x2989c1434622c54a54c8c7c4578c20186716a3281024ac097a07ac7cc0850970) R2 8 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 16 4 65 0x4a444b68505a07cc69baa4904a644057014b19406a3b6447ca330cb06a8c51340)
theorem p3_6 : PowerClaim 13 F R2 6 r3_6 := by
  exact mulStep 13 F r3_3 r3_3 r3_6 (encodedSized 16 3 64 0x37a54a23c81958318784b5c2a9731847a8915564c513213120214022baa4c6a7) R2 8 3 3 6 (by decide) p3_3 p3_3 (by decide)
def r3_12 : Digits := (encodedSized 16 3 64 0x1b23679c562175ca3a00653155b40368a981588182502acba091663cabc587b9)
theorem p3_12 : PowerClaim 13 F R2 12 r3_12 := by
  exact mulStep 13 F r3_6 r3_6 r3_12 (encodedSized 16 3 64 0x378144130b3a64339061c022b933cc9594122a10b0834285b7b76b870311c817) R2 8 6 6 12 (by decide) p3_6 p3_6 (by decide)
theorem p3_13 : PowerClaim 13 F R2 13 R3 := by
  exact mulStep 13 F r3_12 R2 R3 (encodedSized 16 3 63 0x77c8c56c3a9266cb9168cbb712c6394c29b72b65a34659c1c7760c89b43ab58) R2 8 12 1 13 (by decide) p3_12 u3 (by decide)
theorem frob3 : FrobClaim 13 F 3 R3 :=
  powerStepAt 13 F R2 R3 2 3 (by decide) frob2 p3_13
def R4 : Digits := (encodedSized 16 4 65 0x710904a125b6581a54701a8c5343b263511745961bc8b7cb2244abb0c5c2246b8)
theorem u4 : PowerClaim 13 F R3 1 R3 := powOneStep 13 _ _
def r4_2 : Digits := (encodedSized 16 4 65 0xb94a591541c1a723c586542544c8b75bb2c776707a13416a122babb826b343c16)
theorem p4_2 : PowerClaim 13 F R3 2 r4_2 := by
  exact mulStep 13 F R3 R3 r4_2 (encodedSized 16 3 64 0x13834907802a3859ba61093178483b85348b34842770c50b792ba501797208c1) R3 8 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 16 4 65 0xa349980bb0c890b1b13958705645562b67b869920bc1922c88993a8c0781243c3)
theorem p4_3 : PowerClaim 13 F R3 3 r4_3 := by
  exact mulStep 13 F r4_2 R3 r4_3 (encodedSized 16 3 64 0xb05c1cc3b22c4288355945624cc99b494c2a9293a133ca5a16b7077a87939b37) R3 8 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 16 4 65 0x7a8289a1578b94549b047c9c6ab34b324a653aa8a8cc2339104c0b049a3027853)
theorem p4_6 : PowerClaim 13 F R3 6 r4_6 := by
  exact mulStep 13 F r4_3 r4_3 r4_6 (encodedSized 16 3 64 0x9a21275089183489a384844569c41885b1bc3c31073413c44c50c430bc829534) R3 8 3 3 6 (by decide) p4_3 p4_3 (by decide)
def r4_12 : Digits := (encodedSized 16 4 65 0x6410b621468bb526428bbb7057cc4b54b98995886c378957ca9c18833a4993bcb)
theorem p4_12 : PowerClaim 13 F R3 12 r4_12 := by
  exact mulStep 13 F r4_6 r4_6 r4_12 (encodedSized 16 3 64 0xa55c13c27c74796591261bb725b325b08a87b33a2a7284b86c225b79270b03a3) R3 8 6 6 12 (by decide) p4_6 p4_6 (by decide)
theorem p4_13 : PowerClaim 13 F R3 13 R4 := by
  exact mulStep 13 F r4_12 R3 R4 (encodedSized 16 3 64 0x6515792a0838857a27a66a73c497a958b6975c95bb2021ca99a4954c0b992559) R3 8 12 1 13 (by decide) p4_12 u4 (by decide)
theorem frob4 : FrobClaim 13 F 4 R4 :=
  powerStepAt 13 F R3 R4 3 4 (by decide) frob3 p4_13
def R5 : Digits := (encodedSized 16 4 65 0x6862c34912730980709199361801b644630c9942b89483c974915a19141ca3963)
theorem u5 : PowerClaim 13 F R4 1 R4 := powOneStep 13 _ _
def r5_2 : Digits := (encodedSized 16 4 65 0x8087cba32ba3b5a2ac125309862540209815337c1c581166093c329b6477c476b)
theorem p5_2 : PowerClaim 13 F R4 2 r5_2 := by
  exact mulStep 13 F R4 R4 r5_2 (encodedSized 16 3 64 0xa9022b6ac000a1ba37115632627c98cbaa8c1981235c3ba5b02b7428c58bab65) R4 8 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 16 3 64 0x1c825ba3c32b41c916bc92aa7925ab9567ba3741c979a342aa5575bb32b82203)
theorem p5_3 : PowerClaim 13 F R4 3 r5_3 := by
  exact mulStep 13 F r5_2 R4 r5_3 (encodedSized 16 3 64 0x46504794244687570c287b47682010c258c74375764861c6c018a2942c968779) R4 8 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 16 4 65 0x7797263ab9a09ca59b275b4bb4505c7943c027224aa276c876380976881109912)
theorem p5_6 : PowerClaim 13 F R4 6 r5_6 := by
  exact mulStep 13 F r5_3 r5_3 r5_6 (encodedSized 16 3 62 0x143b842a35bcb754a6510748a0394b127a92a36b5a2b2575c27a509b0ca129) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
def r5_12 : Digits := (encodedSized 16 4 65 0xa8643b76b66710655ab51c23002ab28b26965574b266198b51135422250a20985)
theorem p5_12 : PowerClaim 13 F R4 12 r5_12 := by
  exact mulStep 13 F r5_6 r5_6 r5_12 (encodedSized 16 3 64 0xa221ba86b86b81c8bc40b2cccc7561b5485b83388130aa932853b1a673362658) R4 8 6 6 12 (by decide) p5_6 p5_6 (by decide)
theorem p5_13 : PowerClaim 13 F R4 13 R5 := by
  exact mulStep 13 F r5_12 R4 R5 (encodedSized 16 3 64 0x55779218322280526733bb9746130068832a673b0221aa9891524015499c6443) R4 8 12 1 13 (by decide) p5_12 u5 (by decide)
theorem frob5 : FrobClaim 13 F 5 R5 :=
  powerStepAt 13 F R4 R5 4 5 (by decide) frob4 p5_13
def R6 : Digits := (encodedSized 16 4 65 0x175208193b867017628933ac33a32379006a7175384aa06032104a51ba42b76b3)
theorem u6 : PowerClaim 13 F R5 1 R5 := powOneStep 13 _ _
def r6_2 : Digits := (encodedSized 16 4 65 0x8487a1b16c6a44b42cb71bb76819c840c756b29885104761438b37acac2260c5a)
theorem p6_2 : PowerClaim 13 F R5 2 r6_2 := by
  exact mulStep 13 F R5 R5 r6_2 (encodedSized 16 3 64 0xa0350ca31956ba60662784171ccb62cc6c402175a77942492ba48a8b157595b8) R5 8 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 16 4 65 0x80341524108bc1c76663c498183a27187b052794616c31a1a85a2ab8718251560)
theorem p6_3 : PowerClaim 13 F R5 3 r6_3 := by
  exact mulStep 13 F r6_2 R5 r6_3 (encodedSized 16 3 64 0x9c14085cc8635c3950188706b177034a526a204b7aab45c3701b2ab4abcab5b7) R5 8 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 16 4 65 0x1b953c1aac75029a148b1153962531127b271b8574852c5484b8648ba9a0a60a0)
theorem p6_6 : PowerClaim 13 F R5 6 r6_6 := by
  exact mulStep 13 F r6_3 r6_3 r6_6 (encodedSized 16 3 64 0xc7b669ccb9c4b7718b587c19302015cb0c99106031b6b6186535cc57456b7120) R5 8 3 3 6 (by decide) p6_3 p6_3 (by decide)
def r6_12 : Digits := (encodedSized 16 4 65 0x4a791c36b38339ca077281a0844b8732017024878571ab1b8059b066992ba4230)
theorem p6_12 : PowerClaim 13 F R5 12 r6_12 := by
  exact mulStep 13 F r6_6 r6_6 r6_12 (encodedSized 16 3 64 0x1295c500502aa63b673214785554c09c419a12592695527685b91821aaa906b0) R5 8 6 6 12 (by decide) p6_6 p6_6 (by decide)
theorem p6_13 : PowerClaim 13 F R5 13 R6 := by
  exact mulStep 13 F r6_12 R5 R6 (encodedSized 16 3 64 0xb209743c282502618867b762a866c02671218a935a38c346bb74cb534bb00a0b) R5 8 12 1 13 (by decide) p6_12 u6 (by decide)
theorem frob6 : FrobClaim 13 F 6 R6 :=
  powerStepAt 13 F R5 R6 5 6 (by decide) frob5 p6_13
def R7 : Digits := (encodedSized 16 4 65 0x9173c295c0a75563373630172c3b3749a38c07c886a338c702005b56821588b14)
theorem u7 : PowerClaim 13 F R6 1 R6 := powOneStep 13 _ _
def r7_2 : Digits := (encodedSized 16 4 65 0x8c7989b9b62261a2437515881627309c8b564268561208077bb0518a4ba310882)
theorem p7_2 : PowerClaim 13 F R6 2 r7_2 := by
  exact mulStep 13 F R6 R6 r7_2 (encodedSized 16 3 64 0x17b5543303a3253714157805a386c237a252747564948466804778c3c927aab9) R6 8 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 16 4 65 0x624817722c470b389c0b94365956253350c00c11141b211747211971040788713)
theorem p7_3 : PowerClaim 13 F R6 3 r7_3 := by
  exact mulStep 13 F r7_2 R6 r7_3 (encodedSized 16 3 64 0x8c33681907847b2200bb5747898519b261b9b97a90b2450b14779b79080bc672) R6 8 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 16 4 65 0x2b0b313cc0377739278052956aa11029aa8a15a8a67759895a478c02b83c75726)
theorem p7_6 : PowerClaim 13 F R6 6 r7_6 := by
  exact mulStep 13 F r7_3 r7_3 r7_6 (encodedSized 16 3 64 0xa671340c985644a4832c321762c0c19204b1225852a7527c069225a1657002a2) R6 8 3 3 6 (by decide) p7_3 p7_3 (by decide)
def r7_12 : Digits := (encodedSized 16 4 65 0xa2a4a63236bb09846332269946566863a3a3936637083526329b8149b34b2b44a)
theorem p7_12 : PowerClaim 13 F R6 12 r7_12 := by
  exact mulStep 13 F r7_6 r7_6 r7_12 (encodedSized 16 3 64 0x430ca78789642ab72b695bc79829584ab41b9a1276a15cc36a6c241752751b90) R6 8 6 6 12 (by decide) p7_6 p7_6 (by decide)
theorem p7_13 : PowerClaim 13 F R6 13 R7 := by
  exact mulStep 13 F r7_12 R6 R7 (encodedSized 16 3 64 0xa2532a863b548acc04cabb95c8642232012460a4658a2740630aa0278019a970) R6 8 12 1 13 (by decide) p7_12 u7 (by decide)
theorem frob7 : FrobClaim 13 F 7 R7 :=
  powerStepAt 13 F R6 R7 6 7 (by decide) frob6 p7_13
def R8 : Digits := (encodedSized 16 4 65 0xb7361521130250b48b44baa9acb1907646a6ba6086b49901c7a8301b1029a08a1)
theorem u8 : PowerClaim 13 F R7 1 R7 := powOneStep 13 _ _
def r8_2 : Digits := (encodedSized 16 4 65 0xc181b5683a419506c0957a3161c238b8bb54b4c067620ab486a250855b6300171)
theorem p8_2 : PowerClaim 13 F R7 2 r8_2 := by
  exact mulStep 13 F R7 R7 r8_2 (encodedSized 16 3 64 0x3a8c845758c115a48345c40cc2373ca75741bb251b31682590677610c8475c7a) R7 8 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 16 4 65 0x5431623ab5c206c9237c2928b4524773b12746302c62c345b788723ca54aa00a3)
theorem p8_3 : PowerClaim 13 F R7 3 r8_3 := by
  exact mulStep 13 F r8_2 R7 r8_3 (encodedSized 16 3 64 0x46243aa340577593ab6c20c4724953a5690bb391c4a0856882780b0b16b27c55) R7 8 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 16 4 65 0x2609c8699a705a05034cc20bba41305b8b29b3025b3666901a0a2a536b6034910)
theorem p8_6 : PowerClaim 13 F R7 6 r8_6 := by
  exact mulStep 13 F r8_3 r8_3 r8_6 (encodedSized 16 3 64 0xc821752380bb3a1c7197c994bc9670a364cb7b0919c1acbbc080695a91745756) R7 8 3 3 6 (by decide) p8_3 p8_3 (by decide)
def r8_12 : Digits := (encodedSized 16 4 65 0x23a40462a657a998a395b11b6b145320600724636a68ab3046219584393743069)
theorem p8_12 : PowerClaim 13 F R7 12 r8_12 := by
  exact mulStep 13 F r8_6 r8_6 r8_12 (encodedSized 16 3 64 0x4932412515c756b24575265864a40358a56a66384b64100bc3a98cc5665ccc07) R7 8 6 6 12 (by decide) p8_6 p8_6 (by decide)
theorem p8_13 : PowerClaim 13 F R7 13 R8 := by
  exact mulStep 13 F r8_12 R7 R8 (encodedSized 16 3 64 0x57b85bab64779531546abca3b9c72291761987c4c37184b7808cb95698a21176) R7 8 12 1 13 (by decide) p8_12 u8 (by decide)
theorem frob8 : FrobClaim 13 F 8 R8 :=
  powerStepAt 13 F R7 R8 7 8 (by decide) frob7 p8_13
def R9 : Digits := (encodedSized 16 4 65 0x744660a96871051572b86726b4b37a5a15c99ccc466600a744470a5370529816c)
theorem u9 : PowerClaim 13 F R8 1 R8 := powOneStep 13 _ _
def r9_2 : Digits := (encodedSized 16 4 65 0xb4b410434156594480370846c65c895911b2128c744abc62c3cb54b941a605b4b)
theorem p9_2 : PowerClaim 13 F R8 2 r9_2 := by
  exact mulStep 13 F R8 R8 r9_2 (encodedSized 16 3 64 0x4943942681168889bc082c0c2545c97213431101a6810295215c387581a40852) R8 8 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 16 4 65 0x83cb122953a5cab4271b6961628b4a96a993ac8b6754a9c284c29027967154b81)
theorem p9_3 : PowerClaim 13 F R8 3 r9_3 := by
  exact mulStep 13 F r9_2 R8 r9_3 (encodedSized 16 3 64 0x423206581a0b74a6967399257374a3b3794b10aba66637b300ca32389573757b) R8 8 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 16 4 65 0x843a10167a58abc0c7518ab5562529c76b97b891932720034c764462c2b047344)
theorem p9_6 : PowerClaim 13 F R8 6 r9_6 := by
  exact mulStep 13 F r9_3 r9_3 r9_6 (encodedSized 16 3 64 0xc3abb10540001a9428750592c29196a1c52949444183ba78b4c402c468a72b5b) R8 8 3 3 6 (by decide) p9_3 p9_3 (by decide)
def r9_12 : Digits := (encodedSized 16 4 65 0x7cc44072168346974987444a92739546ab2020c1214a897752309505458ccab88)
theorem p9_12 : PowerClaim 13 F R8 12 r9_12 := by
  exact mulStep 13 F r9_6 r9_6 r9_12 (encodedSized 16 3 64 0xc683c85c3bc820c44720cc520931b3537c620ab1b226c6000a9c7397c76c40b1) R8 8 6 6 12 (by decide) p9_6 p9_6 (by decide)
theorem p9_13 : PowerClaim 13 F R8 13 R9 := by
  exact mulStep 13 F r9_12 R8 R9 (encodedSized 16 3 64 0xc6caa7993c55a584a5879ac04b14702948b0c2898419cb5131450174cbc26736) R8 8 12 1 13 (by decide) p9_12 u9 (by decide)
theorem frob9 : FrobClaim 13 F 9 R9 :=
  powerStepAt 13 F R8 R9 8 9 (by decide) frob8 p9_13
def R10 : Digits := (encodedSized 16 4 65 0x6c4c157389b178b2c4864c63b5352a655c9401b083219c107c37780c477ccb85a)
theorem u10 : PowerClaim 13 F R9 1 R9 := powOneStep 13 _ _
def r10_2 : Digits := (encodedSized 16 4 65 0x6990799243447108a1951283b718500389c545074764660b23417a0a12c755636)
theorem p10_2 : PowerClaim 13 F R9 2 r10_2 := by
  exact mulStep 13 F R9 R9 r10_2 (encodedSized 16 3 64 0xacb96091b32c298c539ab554b15a87950211326375ba0cb9b3c75c58a368b8b1) R9 8 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 16 4 65 0x97cb3c7ac722a9a7b10551237cbaa92a5c4c42949a5007531b6bc921708a54657)
theorem p10_3 : PowerClaim 13 F R9 3 r10_3 := by
  exact mulStep 13 F r10_2 R9 r10_3 (encodedSized 16 3 64 0x3127a451236ab04b00854a391b0302cc1b538c6298b23a496a0332ca4967caa0) R9 8 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 16 4 65 0x486322929992171737b5575c87ca398b718680a92969665c48cb1036586b97876)
theorem p10_6 : PowerClaim 13 F R9 6 r10_6 := by
  exact mulStep 13 F r10_3 r10_3 r10_6 (encodedSized 16 3 64 0x311c874a38aa963b9284b272441114a92c153583a325c457cb5327657103a977) R9 8 3 3 6 (by decide) p10_3 p10_3 (by decide)
def r10_12 : Digits := (encodedSized 16 4 65 0xb32cc100583c850522c3588a17b64174b25387acc7895091889327b98c9866b55)
theorem p10_12 : PowerClaim 13 F R9 12 r10_12 := by
  exact mulStep 13 F r10_6 r10_6 r10_12 (encodedSized 16 3 64 0x349c11124688ab09c71031b5628c363867a6514ab061a41c6140c0cb60c738ac) R9 8 6 6 12 (by decide) p10_6 p10_6 (by decide)
theorem p10_13 : PowerClaim 13 F R9 13 R10 := by
  exact mulStep 13 F r10_12 R9 R10 (encodedSized 16 3 64 0xc77a4031453b840cb481bb32cb6cc27c7ab2c53911581a656aaa83a654b8b973) R9 8 12 1 13 (by decide) p10_12 u10 (by decide)
theorem frob10 : FrobClaim 13 F 10 R10 :=
  powerStepAt 13 F R9 R10 9 10 (by decide) frob9 p10_13
def R11 : Digits := (encodedSized 16 4 65 0xb49a7660a652419a295187b8a591904a65241834265975338989910593765ba90)
theorem u11 : PowerClaim 13 F R10 1 R10 := powOneStep 13 _ _
def r11_2 : Digits := (encodedSized 16 4 65 0xb07717abb720583539087a78412ba4b4871524429a7323351498c5710586566a0)
theorem p11_2 : PowerClaim 13 F R10 2 r11_2 := by
  exact mulStep 13 F R10 R10 r11_2 (encodedSized 16 3 64 0xa9914c49c5cb828787b4961a0862664776483c906b050b3bc037a82992a6aa46) R10 8 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 16 4 65 0xa4b494927c84164a38c2b226182c6c378a83460a94857c33b105b5750962b4082)
theorem p11_3 : PowerClaim 13 F R10 3 r11_3 := by
  exact mulStep 13 F r11_2 R10 r11_3 (encodedSized 16 3 64 0x185b8777c8b3a251a134863760b64111a8c893c48ccbac1c61c742b859a0a533) R10 8 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 16 4 65 0x2619813b98b5619ab127287c5241388002056791b4394b9bb94b888283060370c)
theorem p11_6 : PowerClaim 13 F R10 6 r11_6 := by
  exact mulStep 13 F r11_3 r11_3 r11_6 (encodedSized 16 3 64 0x949188aa208c1b4871166986999671c84903b91a5934594a27a16b43507a359c) R10 8 3 3 6 (by decide) p11_3 p11_3 (by decide)
def r11_12 : Digits := (encodedSized 16 4 65 0x64781444cb037348664a5b539201350634286c9ca2a82a6b405b92bc174068bb0)
theorem p11_12 : PowerClaim 13 F R10 12 r11_12 := by
  exact mulStep 13 F r11_6 r11_6 r11_12 (encodedSized 16 3 64 0x497c145252220a8ca1395105b6982005c67b9543b56ba3523b92ba372b7c67b5) R10 8 6 6 12 (by decide) p11_6 p11_6 (by decide)
theorem p11_13 : PowerClaim 13 F R10 13 R11 := by
  exact mulStep 13 F r11_12 R10 R11 (encodedSized 16 3 64 0xa07c5054b3b218c0464a43392ca60a95814625c7148b4aac95701184090c65b0) R10 8 12 1 13 (by decide) p11_12 u11 (by decide)
theorem frob11 : FrobClaim 13 F 11 R11 :=
  powerStepAt 13 F R10 R11 10 11 (by decide) frob10 p11_13
def R12 : Digits := (encodedSized 16 4 65 0x578802c8201286cb420b522475b280c1bb313a5c6c63b99b237840ab3571ccb68)
theorem u12 : PowerClaim 13 F R11 1 R11 := powOneStep 13 _ _
def r12_2 : Digits := (encodedSized 16 4 65 0x4284942c1819808c7c49c5426a8353552b91b8a5c1804889a1a195107549a3875)
theorem p12_2 : PowerClaim 13 F R11 2 r12_2 := by
  exact mulStep 13 F R11 R11 r12_2 (encodedSized 16 3 64 0x48629a83a39099216a52a0154c320537c6a4b682ba1079a1441a191a4835b7c1) R11 8 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 16 4 65 0x27b15885492a07212ca0a268a99c2423ba6a4ab7659c9547b2467c91551a09a04)
theorem p12_3 : PowerClaim 13 F R11 3 r12_3 := by
  exact mulStep 13 F r12_2 R11 r12_3 (encodedSized 16 3 64 0x53c612b354098a56708bb6580514a17c901baa1459b3c5ac04a199c5919a2106) R11 8 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 16 4 65 0x76ac881ab2a2a58a98b659a13265693980363a993942265295274213946b31882)
theorem p12_6 : PowerClaim 13 F R11 6 r12_6 := by
  exact mulStep 13 F r12_3 r12_3 r12_6 (encodedSized 16 3 64 0x406335a372a6ba7a77476126b58cacb2b4b9070ca26771b7803652840b478105) R11 8 3 3 6 (by decide) p12_3 p12_3 (by decide)
def r12_12 : Digits := (encodedSized 16 4 65 0x4637b90862765287242c7285689911374b821cc1b778b78527777818c26943b6c)
theorem p12_12 : PowerClaim 13 F R11 12 r12_12 := by
  exact mulStep 13 F r12_6 r12_6 r12_12 (encodedSized 16 3 64 0xa1a81b966344a00385a10c9050b95b2798b45a1c4b6c2135147053b45485095c) R11 8 6 6 12 (by decide) p12_6 p12_6 (by decide)
theorem p12_13 : PowerClaim 13 F R11 13 R12 := by
  exact mulStep 13 F r12_12 R11 R12 (encodedSized 16 3 64 0x58360448c314c73a917085b5cb1950a771868a27cba58b1571b80913c601978c) R11 8 12 1 13 (by decide) p12_12 u12 (by decide)
theorem frob12 : FrobClaim 13 F 12 R12 :=
  powerStepAt 13 F R11 R12 11 12 (by decide) frob11 p12_13
def R13 : Digits := (encodedSized 16 4 65 0xb8a857784b4c921260c1897433b33b980ab4bb641a68a3179642b0a1650b5b4b1)
theorem u13 : PowerClaim 13 F R12 1 R12 := powOneStep 13 _ _
def r13_2 : Digits := (encodedSized 16 4 65 0x2817148b34bc75226615ba8c8b19080b1646b13b73b46c60144a35a5176623b80)
theorem p13_2 : PowerClaim 13 F R12 2 r13_2 := by
  exact mulStep 13 F R12 R12 r13_2 (encodedSized 16 3 64 0xcc5ca068c466770cb2a4170a6a844c131a31b3c236238178b5ba8978457621a8) R12 8 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 16 4 65 0x98065c106c066772ab39c9bab851c6984587c3791112c1c4096accc69487ca635)
theorem p13_3 : PowerClaim 13 F R12 3 r13_3 := by
  exact mulStep 13 F r13_2 R12 r13_3 (encodedSized 16 3 64 0xaa4a79464169aba8453b32597b3144865112738a7325a75ab299824aac12a911) R12 8 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 16 4 65 0x91b64a6b0860040c9ba8b31b01b8772930842b5c2b2c1522985240a3574bb9374)
theorem p13_6 : PowerClaim 13 F R12 6 r13_6 := by
  exact mulStep 13 F r13_3 r13_3 r13_6 (encodedSized 16 3 64 0x36c7a83c02953290a7399699662ccc4971136786c339a10b6883b13185c91261) R12 8 3 3 6 (by decide) p13_3 p13_3 (by decide)
def r13_12 : Digits := (encodedSized 16 4 65 0xba5634ab36675479453a7a2b4237457760a39ab542802c6780557b37839054771)
theorem p13_12 : PowerClaim 13 F R12 12 r13_12 := by
  exact mulStep 13 F r13_6 r13_6 r13_12 (encodedSized 16 3 64 0x3a2c15814928380a32502c0ab8127922884b095b26c2787110b70ac704abc20a) R12 8 6 6 12 (by decide) p13_6 p13_6 (by decide)
theorem p13_13 : PowerClaim 13 F R12 13 R13 := by
  exact mulStep 13 F r13_12 R12 R13 (encodedSized 16 3 64 0x32390b027a88590cccbc67ab360735783c6032256a3909200029080aca68c429) R12 8 12 1 13 (by decide) p13_12 u13 (by decide)
theorem frob13 : FrobClaim 13 F 13 R13 :=
  powerStepAt 13 F R12 R13 12 13 (by decide) frob12 p13_13
def R14 : Digits := (encodedSized 16 4 65 0x52cc28cc6b6766a55894bcb7ac6875c99723a02239934739074aa8b75b5900b2c)
theorem u14 : PowerClaim 13 F R13 1 R13 := powOneStep 13 _ _
def r14_2 : Digits := (encodedSized 16 4 65 0x8c90a617352ab068a28a1ba0110b5228500525791164286aa44100bc324166c64)
theorem p14_2 : PowerClaim 13 F R13 2 r14_2 := by
  exact mulStep 13 F R13 R13 r14_2 (encodedSized 16 3 64 0x45642b6881c8b550aaca135baaab7cb686602280880529131048c57b78c493cb) R13 8 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 16 3 64 0x3ab307a875221754789326b6b5522323933525384b6737c435675628a576accc)
theorem p14_3 : PowerClaim 13 F R13 3 r14_3 := by
  exact mulStep 13 F r14_2 R13 r14_3 (encodedSized 16 3 64 0xa9186843bc6b0402710a6ca59b8688bc209574000161839ca4c9201b026b760c) R13 8 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 16 4 65 0x139858b73a19b629b5b6b8b226b164b3659cb5253643c4846280565c32a42307c)
theorem p14_6 : PowerClaim 13 F R13 6 r14_6 := by
  exact mulStep 13 F r14_3 r14_3 r14_6 (encodedSized 16 3 62 0x9a1392a8644017a795792ab617139675b15bc18a20222c7579582caa199a3a) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
def r14_12 : Digits := (encodedSized 16 4 65 0x140a8c08b097bb29884816299b4ab61673c36872795a489216c4006415857aa36)
theorem p14_12 : PowerClaim 13 F R13 12 r14_12 := by
  exact mulStep 13 F r14_6 r14_6 r14_12 (encodedSized 16 3 64 0x1c972ba08305553079a93b35c83a49b477c84146c203b9010994a94883100911) R13 8 6 6 12 (by decide) p14_6 p14_6 (by decide)
theorem p14_13 : PowerClaim 13 F R13 13 R14 := by
  exact mulStep 13 F r14_12 R13 R14 (encodedSized 16 3 64 0xb1740c537bb2ca51a6c55b3114aac83c1367ab73b4b113c2681aa753804bb949) R13 8 12 1 13 (by decide) p14_12 u14 (by decide)
theorem frob14 : FrobClaim 13 F 14 R14 :=
  powerStepAt 13 F R13 R14 13 14 (by decide) frob13 p14_13
def R15 : Digits := (encodedSized 16 4 65 0x89c2b49a9723642b4956ac379a629b30c179ca40b484cb38c41cb751b542c75b5)
theorem u15 : PowerClaim 13 F R14 1 R14 := powOneStep 13 _ _
def r15_2 : Digits := (encodedSized 16 4 65 0x4a53811ca2894311a7885aa6981686c187b1397b10abcb0a343c0c269a91189aa)
theorem p15_2 : PowerClaim 13 F R14 2 r15_2 := by
  exact mulStep 13 F R14 R14 r15_2 (encodedSized 16 3 64 0xc1c66078aa90aaa67a55b458c465910309671c154598c1c5bcc24145607bb7c7) R14 8 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 16 4 65 0x737b5645122a31084a4aab2751798855023947441c6a40a52993abb91c2b46b39)
theorem p15_3 : PowerClaim 13 F R14 3 r15_3 := by
  exact mulStep 13 F r15_2 R14 r15_3 (encodedSized 16 3 64 0x79b2a0942476a24923b244b4604a9516683602b5410a504358941440169c9b39) R14 8 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 16 4 65 0x647744c230078588cab5a4024b1088b84151b24335c586c5b55086948c011a7b9)
theorem p15_6 : PowerClaim 13 F R14 6 r15_6 := by
  exact mulStep 13 F r15_3 r15_3 r15_6 (encodedSized 16 3 64 0xab123c22313644942b669aa0a4391ba718c55373978b89bc210ac369945bb319) R14 8 3 3 6 (by decide) p15_3 p15_3 (by decide)
def r15_12 : Digits := (encodedSized 16 4 65 0x1012c22382717a7b848a5c29b234c903c0379b450c0005874aa9a999a18185945)
theorem p15_12 : PowerClaim 13 F R14 12 r15_12 := by
  exact mulStep 13 F r15_6 r15_6 r15_12 (encodedSized 16 3 64 0xa44993b9a896156402164bc7094766ba66b9a37c707a92433a2393a591404663) R14 8 6 6 12 (by decide) p15_6 p15_6 (by decide)
theorem p15_13 : PowerClaim 13 F R14 13 R15 := by
  exact mulStep 13 F r15_12 R14 R15 (encodedSized 16 3 64 0x5666a9c73530c32b0b15939862879ab655c65a1c243b7a95575c489b65804642) R14 8 12 1 13 (by decide) p15_12 u15 (by decide)
theorem frob15 : FrobClaim 13 F 15 R15 :=
  powerStepAt 13 F R14 R15 14 15 (by decide) frob14 p15_13
def R16 : Digits := (encodedSized 16 4 65 0x6b51a1a31bab9795b721451915454857a88c692462aa5cc583b8441cc6bc91726)
theorem u16 : PowerClaim 13 F R15 1 R15 := powOneStep 13 _ _
def r16_2 : Digits := (encodedSized 16 4 65 0xc88a07663c2b1cb90a4741954a5cc75928830c30b840bc8141033b9b4b2366879)
theorem p16_2 : PowerClaim 13 F R15 2 r16_2 := by
  exact mulStep 13 F R15 R15 r16_2 (encodedSized 16 3 64 0xc884b15ab12b7865c4348930963639751526982ba7a755698072c55b7931a8b2) R15 8 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 16 4 65 0x4856c84ba47b4cb88cc6a20174a60bb950366985515627b52c870856457071776)
theorem p16_3 : PowerClaim 13 F R15 3 r16_3 := by
  exact mulStep 13 F r16_2 R15 r16_3 (encodedSized 16 3 64 0x572a15621539029cb1765b14864ba5911a19449a04599464983cc63578c385b0) R15 8 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 16 4 65 0x7b442a0341a6640139781733baa2511378569432568b9a380c564084a9c44bb91)
theorem p16_6 : PowerClaim 13 F R15 6 r16_6 := by
  exact mulStep 13 F r16_3 r16_3 r16_6 (encodedSized 16 3 64 0x341b0ac721348438446c7c45c78394316191034b64765a31a8ac6a8b35485976) R15 8 3 3 6 (by decide) p16_3 p16_3 (by decide)
def r16_12 : Digits := (encodedSized 16 4 65 0xb138a15a50434ab91b567c9051b4838a32b59858b3429b60469087baaa7b57819)
theorem p16_12 : PowerClaim 13 F R15 12 r16_12 := by
  exact mulStep 13 F r16_6 r16_6 r16_12 (encodedSized 16 3 64 0xa623464b66963c39514888b84bc2928a7b0621737c1415aa147b70c99c7c1bcc) R15 8 6 6 12 (by decide) p16_6 p16_6 (by decide)
theorem p16_13 : PowerClaim 13 F R15 13 R16 := by
  exact mulStep 13 F r16_12 R15 R16 (encodedSized 16 3 64 0xab76399776c5b830b42244330ac31348506b8a74921b018bc39231780ac6c130) R15 8 12 1 13 (by decide) p16_12 u16 (by decide)
theorem frob16 : FrobClaim 13 F 16 R16 :=
  powerStepAt 13 F R15 R16 15 16 (by decide) frob15 p16_13
def R17 : Digits := (encodedSized 16 4 65 0xc9858352456a26a376980213632134b1b28a7362c71181a34c2735c77095c4c15)
theorem u17 : PowerClaim 13 F R16 1 R16 := powOneStep 13 _ _
def r17_2 : Digits := (encodedSized 16 4 65 0x30ac0671034cb1c4205391817bcc84535116579097313c8923bc752248a3bcaa0)
theorem p17_2 : PowerClaim 13 F R16 2 r17_2 := by
  exact mulStep 13 F R16 R16 r17_2 (encodedSized 16 3 64 0xaa4a9c4681190abab116b65a8b7b9c509a460bc4c95143caa0c24a4b889b612b) R16 8 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 16 4 65 0x13bb37a2a2776a5c9c9b901b1c1195673bcb144821c6a59a013209cc509051cca)
theorem p17_3 : PowerClaim 13 F R16 3 r17_3 := by
  exact mulStep 13 F r17_2 R16 r17_3 (encodedSized 16 3 64 0x5b3b7c32510089ac17aa2aaa9201b1823251b5c6681c89176a1280b235976b92) R16 8 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 16 4 65 0x257a9a355a012c1440a18c2a004940992b68293947898b387338321530a70ac07)
theorem p17_6 : PowerClaim 13 F R16 6 r17_6 := by
  exact mulStep 13 F r17_3 r17_3 r17_6 (encodedSized 16 3 64 0x1c0a0c9785b126070aaba941a6411b1876883b591a4aa09663b898443226a76a) R16 8 3 3 6 (by decide) p17_3 p17_3 (by decide)
def r17_12 : Digits := (encodedSized 16 4 65 0x335bc182cc54aac39a45433c2c2093a4a62cbc68a72176411cb6a6ab516b820b2)
theorem p17_12 : PowerClaim 13 F R16 12 r17_12 := by
  exact mulStep 13 F r17_6 r17_6 r17_12 (encodedSized 16 3 64 0x4594846028ba21c9a67543965c821cb5c172b425aba71a3a8455733290cb2a51) R16 8 6 6 12 (by decide) p17_6 p17_6 (by decide)
theorem p17_13 : PowerClaim 13 F R16 13 R17 := by
  exact mulStep 13 F r17_12 R16 R17 (encodedSized 16 3 64 0x53acc4c8a58a96cc7c127231518202a475bba6b36707c90982b5c959754a9719) R16 8 12 1 13 (by decide) p17_12 u17 (by decide)
theorem frob17 : FrobClaim 13 F 17 R17 :=
  powerStepAt 13 F R16 R17 16 17 (by decide) frob16 p17_13
def R18 : Digits := (encodedSized 16 4 65 0x910a3418158b1654444b535a7980433b5a59b965269757a32a0277bcb6bb52591)
theorem u18 : PowerClaim 13 F R17 1 R17 := powOneStep 13 _ _
def r18_2 : Digits := (encodedSized 16 4 65 0x7612b702742c3c5661251445835017798840b97621b9739667c2657c3b2948021)
theorem p18_2 : PowerClaim 13 F R17 2 r18_2 := by
  exact mulStep 13 F R17 R17 r18_2 (encodedSized 16 3 64 0x11790482a884784010c1482b07a52008c357035992bb4621ab277ab51ab942c3) R17 8 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 16 4 65 0x3954c1666629c374cc09431c4191c81705b330b50664c2cc0110a03c638439491)
theorem p18_3 : PowerClaim 13 F R17 3 r18_3 := by
  exact mulStep 13 F r18_2 R17 r18_3 (encodedSized 16 3 64 0x62a24273047196019b58ccc1a2494150786aa254b6177a6629ca5a6195917017) R17 8 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 16 4 65 0x265246b26c0c18906b6c7bb699a0a462782a485908811164924733880c424b39b)
theorem p18_6 : PowerClaim 13 F R17 6 r18_6 := by
  exact mulStep 13 F r18_3 r18_3 r18_6 (encodedSized 16 3 64 0x941340b4bbb3a6c0841a731216358a02b519b0087a945c8cabc2227a48404a92) R17 8 3 3 6 (by decide) p18_3 p18_3 (by decide)
def r18_12 : Digits := (encodedSized 16 4 65 0x65697cb030037b81ccb8c597130479ab95a6044b1b4b1aa194523a44b639bb673)
theorem p18_12 : PowerClaim 13 F R17 12 r18_12 := by
  exact mulStep 13 F r18_6 r18_6 r18_12 (encodedSized 16 3 64 0x49ab003737082a3a59801a090456393924334baa579c97c28700451b80303c75) R17 8 6 6 12 (by decide) p18_6 p18_6 (by decide)
theorem p18_13 : PowerClaim 13 F R17 13 R18 := by
  exact mulStep 13 F r18_12 R17 R18 (encodedSized 16 3 64 0x703a20837374626ac8ba2b808996159ababab040509970975c4c64188b9c8535) R17 8 12 1 13 (by decide) p18_12 u18 (by decide)
theorem frob18 : FrobClaim 13 F 18 R18 :=
  powerStepAt 13 F R17 R18 17 18 (by decide) frob17 p18_13
def R19 : Digits := (encodedSized 16 3 64 0xb41458130bb3a480144864a9482606331ac1923a30a8cc27210533c20bcc9a57)
theorem u19 : PowerClaim 13 F R18 1 R18 := powOneStep 13 _ _
def r19_2 : Digits := (encodedSized 16 4 65 0xb712aac38567221b6b327145425c84272752c41769863c934a2739454a05b14c6)
theorem p19_2 : PowerClaim 13 F R18 2 r19_2 := by
  exact mulStep 13 F R18 R18 r19_2 (encodedSized 16 3 64 0x3ac57a4aa71a07881537a8cb42b8973364b94840b43b1abcc18322796c738cc1) R18 8 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 16 4 65 0x6a19ac808345c2aa30732138a285393949a178812b986748b2b095c90cb353694)
theorem p19_3 : PowerClaim 13 F R18 3 r19_3 := by
  exact mulStep 13 F r19_2 R18 r19_3 (encodedSized 16 3 64 0x852b74257443b83ac286c6b6839936a7a0715028005b82c3263301b61571a91a) R18 8 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 16 3 64 0x5311987752463c10c175661b2305ca4a753b6cb3466799984c534a20905bb54b)
theorem p19_6 : PowerClaim 13 F R18 6 r19_6 := by
  exact mulStep 13 F r19_3 r19_3 r19_6 (encodedSized 16 3 64 0xab6303abc06b609660bbb3b16bc618011bb1305acaa720789345ba6a0860cc7c) R18 8 3 3 6 (by decide) p19_3 p19_3 (by decide)
def r19_12 : Digits := (encodedSized 16 4 65 0xb0886670381970b70a664b71313590135a9089b0b822cb183b721528411710390)
theorem p19_12 : PowerClaim 13 F R18 12 r19_12 := by
  exact mulStep 13 F r19_6 r19_6 r19_12 (encodedSized 16 3 62 0xcb6aa5a1aa5b8205a307169463315c832903c0b49709570bb61b939ab40597) R18 7 6 6 12 (by decide) p19_6 p19_6 (by decide)
theorem p19_13 : PowerClaim 13 F R18 13 R19 := by
  exact mulStep 13 F r19_12 R18 R19 (encodedSized 16 3 64 0x8751821111b7189a3573cb58179971b414c8ab4515cbab8924503a28a4cc7a04) R18 8 12 1 13 (by decide) p19_12 u19 (by decide)
theorem frob19 : FrobClaim 13 F 19 R19 :=
  powerStepAt 13 F R18 R19 18 19 (by decide) frob18 p19_13
def R20 : Digits := (encodedSized 16 4 65 0x16cb47c741a7448b33115584c15747846976058200070675449b8419526c222b7)
theorem u20 : PowerClaim 13 F R19 1 R19 := powOneStep 13 _ _
def r20_2 : Digits := (encodedSized 16 4 65 0x890337594a3105143264c761498265a74b1107142782649c860cab22068603116)
theorem p20_2 : PowerClaim 13 F R19 2 r20_2 := by
  exact mulStep 13 F R19 R19 r20_2 (encodedSized 16 3 62 0x48cb1219b84b3271a7215412267408380a29022c95c9534188b9801a5865b7) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 16 4 65 0x60a579c6300107855591957897322a2b735c72ba06a27c54643641b22c01c6896)
theorem p20_3 : PowerClaim 13 F R19 3 r20_3 := by
  exact mulStep 13 F r20_2 R19 r20_3 (encodedSized 16 3 63 0xa94060129301ab211811790cc4b4624037cc16b697919675219b693b825ca7b) R19 8 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 16 3 64 0x881287b88485ac29771a4667ca3b552233b2bbac549855941458c6c326436528)
theorem p20_6 : PowerClaim 13 F R19 6 r20_6 := by
  exact mulStep 13 F r20_3 r20_3 r20_6 (encodedSized 16 3 64 0xa8927c4ac969a2c753c1c2ca8925517b960b0621cb9c1b60785b066b406c74ca) R19 8 3 3 6 (by decide) p20_3 p20_3 (by decide)
def r20_12 : Digits := (encodedSized 16 3 64 0x889b94892c104696275ba0c549b9085a17c8c103b93775c583a1247b260a5193)
theorem p20_12 : PowerClaim 13 F R19 12 r20_12 := by
  exact mulStep 13 F r20_6 r20_6 r20_12 (encodedSized 16 3 62 0xc55452c276647a7c433264ab8cb58277681416516c8bb106a33cb482a00976) R19 7 6 6 12 (by decide) p20_6 p20_6 (by decide)
theorem p20_13 : PowerClaim 13 F R19 13 R20 := by
  exact mulStep 13 F r20_12 R19 R20 (encodedSized 16 3 62 0xab70a89ac796134aa47b774b8c05247c51a38121b3a45a840a5206c7107cb5) R19 7 12 1 13 (by decide) p20_12 u20 (by decide)
theorem frob20 : FrobClaim 13 F 20 R20 :=
  powerStepAt 13 F R19 R20 19 20 (by decide) frob19 p20_13
def R21 : Digits := (encodedSized 16 4 65 0x86c8c247aa48750cc0530484104b9c8a318720082832a37c1a13bbb7532c45cac)
theorem u21 : PowerClaim 13 F R20 1 R20 := powOneStep 13 _ _
def r21_2 : Digits := (encodedSized 16 3 64 0x5900a57ac7b59980b8152ab5b92958754b19596415a7a946b52bc73164b2718a)
theorem p21_2 : PowerClaim 13 F R20 2 r21_2 := by
  exact mulStep 13 F R20 R20 r21_2 (encodedSized 16 3 64 0x150336810b2bc2a7a61aa515c39a216073c4776497537918880b08145b9a5220) R20 8 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 16 4 65 0xb720a61a2c3c62c50b26141630bb8a812c568901ab09432227190a7453cbb8383)
theorem p21_3 : PowerClaim 13 F R20 3 r21_3 := by
  exact mulStep 13 F r21_2 R20 r21_3 (encodedSized 16 3 63 0x54039a6a3a288478b69877b464c9c698a7902834182a16066c5186c897703ca) R20 8 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 16 4 65 0x27047011247b581b12082199183cb0402915c04b61065c5a4c9b739184375bbcb)
theorem p21_6 : PowerClaim 13 F R20 6 r21_6 := by
  exact mulStep 13 F r21_3 r21_3 r21_6 (encodedSized 16 3 64 0x498b12ca2197baa95a30643699a98419cb465634ac3ab995ca32454331a78193) R20 8 3 3 6 (by decide) p21_3 p21_3 (by decide)
def r21_12 : Digits := (encodedSized 16 4 65 0x79815b13974a607cc360a4ac02456731a03291222abc8255c666153b75767b552)
theorem p21_12 : PowerClaim 13 F R20 12 r21_12 := by
  exact mulStep 13 F r21_6 r21_6 r21_12 (encodedSized 16 3 64 0x401005237ba771a2877bba34274304365a761b6274154343a7203a5cc50b36aa) R20 8 6 6 12 (by decide) p21_6 p21_6 (by decide)
theorem p21_13 : PowerClaim 13 F R20 13 R21 := by
  exact mulStep 13 F r21_12 R20 R21 (encodedSized 16 3 64 0x729b352b188a7268052100c820614c60ac456102470834b597c9815487ac123a) R20 8 12 1 13 (by decide) p21_12 u21 (by decide)
theorem frob21 : FrobClaim 13 F 21 R21 :=
  powerStepAt 13 F R20 R21 20 21 (by decide) frob20 p21_13
def R22 : Digits := (encodedSized 16 4 65 0x8a307847ab722b94c7413b17426bb541a874262a80b908c43386329c19313b934)
theorem u22 : PowerClaim 13 F R21 1 R21 := powOneStep 13 _ _
def r22_2 : Digits := (encodedSized 16 4 65 0x4b0bb27573c592cba85058717b2b12a81b603a9521592a0a39093767b744c4a04)
theorem p22_2 : PowerClaim 13 F R21 2 r22_2 := by
  exact mulStep 13 F R21 R21 r22_2 (encodedSized 16 3 64 0xcc0a29440b429a8c64a6836c714c00251849835b059b80854867622c94659b1b) R21 8 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 16 4 65 0x21622756161a83080210c5485515725492a15bb7a76c8cc1073268b00c7c62581)
theorem p22_3 : PowerClaim 13 F R21 3 r22_3 := by
  exact mulStep 13 F r22_2 R21 r22_3 (encodedSized 16 3 64 0x6576983a7aa7453340453605682b81a7808307ac8b1a8406c133950720b772c1) R21 8 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 16 4 65 0x95146211411b88a21749b0a4191b985b27a00a40ac7974933635bc338a9a0a40a)
theorem p22_6 : PowerClaim 13 F R21 6 r22_6 := by
  exact mulStep 13 F r22_3 r22_3 r22_6 (encodedSized 16 3 64 0x422c0541880aa9ba180ba38295c968149aa94b3b562bbc251c3307b91533c267) R21 8 3 3 6 (by decide) p22_3 p22_3 (by decide)
def r22_12 : Digits := (encodedSized 16 4 65 0xb232292982a6aaacb30402944621737bb6756cc722556b5ca01624c72844483ab)
theorem p22_12 : PowerClaim 13 F R21 12 r22_12 := by
  exact mulStep 13 F r22_6 r22_6 r22_12 (encodedSized 16 3 64 0x3452c860525a83972a7236248b15713b76ac7938a33c53668318386ccacb3b03) R21 8 6 6 12 (by decide) p22_6 p22_6 (by decide)
theorem p22_13 : PowerClaim 13 F R21 13 R22 := by
  exact mulStep 13 F r22_12 R21 R22 (encodedSized 16 3 64 0xac3464c8c6b07174009243216cc9aa2cc3c8453043ba9cc34410a24a1372c123) R21 8 12 1 13 (by decide) p22_12 u22 (by decide)
theorem frob22 : FrobClaim 13 F 22 R22 :=
  powerStepAt 13 F R21 R22 21 22 (by decide) frob21 p22_13
def R23 : Digits := (encodedSized 16 4 65 0x334877637758187815207b15052937124a6c867149353214985b8b192c63940a8)
theorem u23 : PowerClaim 13 F R22 1 R22 := powOneStep 13 _ _
def r23_2 : Digits := (encodedSized 16 4 65 0x9635c61b5425173732561334769342011c79258304132259238cb0b15027b9494)
theorem p23_2 : PowerClaim 13 F R22 2 r23_2 := by
  exact mulStep 13 F R22 R22 r23_2 (encodedSized 16 3 64 0xcb59135ba16cc194a74425b570066418a830a0511b30c060a835245340a54a98) R22 8 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 16 4 65 0x4051234088ca80534ac83a22878b43b433c4a85822a4b6b9bbc44a434a49807b6)
theorem p23_3 : PowerClaim 13 F R22 3 r23_3 := by
  exact mulStep 13 F r23_2 R22 r23_3 (encodedSized 16 3 64 0x7b217c793864101489a700349109784632525c39c0270c1446a7b6395c6aa70b) R22 8 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 16 4 65 0x5834b3c5008024aa648b110c6257b1128722c080597c8803c9595294b2b351453)
theorem p23_6 : PowerClaim 13 F R22 6 r23_6 := by
  exact mulStep 13 F r23_3 r23_3 r23_6 (encodedSized 16 3 64 0x358c77cc8cb8190aa646538a8cb63112395c677ac95a5079caaa9956233a9159) R22 8 3 3 6 (by decide) p23_3 p23_3 (by decide)
def r23_12 : Digits := (encodedSized 16 4 65 0x5619628c1abc7c37bc9117c61a59ac29184412872a8274751c0055bc382c95025)
theorem p23_12 : PowerClaim 13 F R22 12 r23_12 := by
  exact mulStep 13 F r23_6 r23_6 r23_12 (encodedSized 16 3 64 0xc943b20477a45b6b972146a7781756073444158c325472003169652420168017) R22 8 6 6 12 (by decide) p23_6 p23_6 (by decide)
theorem p23_13 : PowerClaim 13 F R22 13 R23 := by
  exact mulStep 13 F r23_12 R22 R23 (encodedSized 16 3 64 0x1067b08531b50c64c1b3698017234874b18a54ab050694c942998344c76458c8) R22 8 12 1 13 (by decide) p23_12 u23 (by decide)
theorem frob23 : FrobClaim 13 F 23 R23 :=
  powerStepAt 13 F R22 R23 22 23 (by decide) frob22 p23_13
def R24 : Digits := (encodedSized 16 4 65 0xc66893bb91aa062170b798597541cb88a878753861a1b96c76bc5a53c2c7179c9)
theorem u24 : PowerClaim 13 F R23 1 R23 := powOneStep 13 _ _
def r24_2 : Digits := (encodedSized 16 4 65 0x5186606b009514524377c02a55487aac480c2607673561647473265614b3cb346)
theorem p24_2 : PowerClaim 13 F R23 2 r24_2 := by
  exact mulStep 13 F R23 R23 r24_2 (encodedSized 16 3 64 0x9767c649b6516c4ca314c93899a512462b721711a0b76b7aa603469a95c26464) R23 8 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 16 4 65 0x83426429c894a0985a415480b531a82999b0c310100ba8900a6c414aa68a535a0)
theorem p24_3 : PowerClaim 13 F R23 3 r24_3 := by
  exact mulStep 13 F r24_2 R23 r24_3 (encodedSized 16 3 64 0x248a46661c1c52540033610330c683ac715b6306458b2899b2755016cc74c036) R23 8 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 16 4 65 0x85a3b18018264b069127a8b8b19a9b6a5b204ac53a2c686096952a151322c5687)
theorem p24_6 : PowerClaim 13 F R23 6 r24_6 := by
  exact mulStep 13 F r24_3 r24_3 r24_6 (encodedSized 16 3 64 0xc3c016990b638ba1476cc641b9b1c5b338b415ac6428731c8154b5496a3a5754) R23 8 3 3 6 (by decide) p24_3 p24_3 (by decide)
def r24_12 : Digits := (encodedSized 16 4 65 0x3141aba2c1424a850286a6b5b048903508113068c8162011242a3949abb5c42c2)
theorem p24_12 : PowerClaim 13 F R23 12 r24_12 := by
  exact mulStep 13 F r24_6 r24_6 r24_12 (encodedSized 16 3 64 0xc94b0499c28b287b93b12562363098121064408a424c526a3c99b65117c59b11) R23 8 6 6 12 (by decide) p24_6 p24_6 (by decide)
theorem p24_13 : PowerClaim 13 F R23 13 R24 := by
  exact mulStep 13 F r24_12 R23 R24 (encodedSized 16 3 64 0x9136807220356bb83639c10723b32174969a05c8b04747b76a57bc03746b7b79) R23 8 12 1 13 (by decide) p24_12 u24 (by decide)
theorem frob24 : FrobClaim 13 F 24 R24 :=
  powerStepAt 13 F R23 R24 23 24 (by decide) frob23 p24_13
def R25 : Digits := (encodedSized 16 4 65 0x4974587aca058c79c520860273577c09a150b80475cb77648c4637c0b3899b301)
theorem u25 : PowerClaim 13 F R24 1 R24 := powOneStep 13 _ _
def r25_2 : Digits := (encodedSized 16 3 64 0x194991b4257413a8c38002804c430b617829c50c451671b245b878893584406b)
theorem p25_2 : PowerClaim 13 F R24 2 r25_2 := by
  exact mulStep 13 F R24 R24 r25_2 (encodedSized 16 3 64 0x172b2230c26b4ba2273cc16834c82459a5456a29c1493ca4bc7580c924c45b2c) R24 8 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 16 4 65 0x6513543c51b086a484c31bab15c71b49ccc8778b97249c661ba46112b5295a621)
theorem p25_3 : PowerClaim 13 F R24 3 r25_3 := by
  exact mulStep 13 F r25_2 R24 r25_3 (encodedSized 16 3 63 0xc41808a79c532544567c99ac92044b57a9ab8792352424193ab3786a1cb6849) R24 8 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 16 4 65 0x1b78185a68843151c40aa97965578543b5ac653ac41a63345038c6821a890206c)
theorem p25_6 : PowerClaim 13 F R24 6 r25_6 := by
  exact mulStep 13 F r25_3 r25_3 r25_6 (encodedSized 16 3 64 0xa30780a68b2364561c1a86560b531208612626882934180783517a268b78c05a) R24 8 3 3 6 (by decide) p25_3 p25_3 (by decide)
def r25_12 : Digits := (encodedSized 16 4 65 0x1793a65331266648c3226b38a70cab301308a451302ac179b95a4cc168c1c10a7)
theorem p25_12 : PowerClaim 13 F R24 12 r25_12 := by
  exact mulStep 13 F r25_6 r25_6 r25_12 (encodedSized 16 3 64 0x1258446b9b991ab2553bc3319a75b5209705265cc55208455ccbb4c7797a3219) R24 8 6 6 12 (by decide) p25_6 p25_6 (by decide)
theorem p25_13 : PowerClaim 13 F R24 13 R25 := by
  exact mulStep 13 F r25_12 R24 R25 (encodedSized 16 3 64 0xc6942135ca0ca41435c1694710aa2434237ac972592b834820b753cc7bbc389b) R24 8 12 1 13 (by decide) p25_12 u25 (by decide)
theorem frob25 : FrobClaim 13 F 25 R25 :=
  powerStepAt 13 F R24 R25 24 25 (by decide) frob24 p25_13
def R26 : Digits := (encodedSized 16 4 65 0xaa9a294053a0ac2869c70276c55013b74169ab750467936104261b908232662c7)
theorem u26 : PowerClaim 13 F R25 1 R25 := powOneStep 13 _ _
def r26_2 : Digits := (encodedSized 16 4 65 0x6938741a4c01cb942294539a96226b0430647c8048838154918a555317a7c7651)
theorem p26_2 : PowerClaim 13 F R25 2 r26_2 := by
  exact mulStep 13 F R25 R25 r26_2 (encodedSized 16 3 64 0x3c42555b2bb25302b37b88b840704536b967b847944a6669205a30c44921a810) R25 8 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 16 4 65 0xba2ba1914494ac536192429036577a9ab73a7165b225ab11b0931c24c589725b8)
theorem p26_3 : PowerClaim 13 F R25 3 r26_3 := by
  exact mulStep 13 F r26_2 R25 r26_3 (encodedSized 16 3 64 0xb0362904934b0472150c33ccb69508975b44861b43634905633b1a5ac02ab124) R25 8 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 16 4 65 0x42a212cb7a3582640207142883a43108c162b41b0390ab25811b3973c0c80c923)
theorem p26_6 : PowerClaim 13 F R25 6 r26_6 := by
  exact mulStep 13 F r26_3 r26_3 r26_6 (encodedSized 16 3 64 0x4a0a0268a03545600b2c59045a674c6537a2c3c02b284ab477237b34a62a9386) R25 8 3 3 6 (by decide) p26_3 p26_3 (by decide)
def r26_12 : Digits := (encodedSized 16 4 65 0x93a9117cac8396035a574416c32b02409b48c84362256a86084aa9c628ba84612)
theorem p26_12 : PowerClaim 13 F R25 12 r26_12 := by
  exact mulStep 13 F r26_6 r26_6 r26_12 (encodedSized 16 3 64 0x385679516b19864ba54c36095032b732782788504563b76bc5744558a9965ba9) R25 8 6 6 12 (by decide) p26_6 p26_6 (by decide)
theorem p26_13 : PowerClaim 13 F R25 13 R26 := by
  exact mulStep 13 F r26_12 R25 R26 (encodedSized 16 3 64 0xaa5c2c7a7a71656142c282a1b997906478bac90b28ac51bc61032a35bb57a051) R25 8 12 1 13 (by decide) p26_12 u26 (by decide)
theorem frob26 : FrobClaim 13 F 26 R26 :=
  powerStepAt 13 F R25 R26 25 26 (by decide) frob25 p26_13
def R27 : Digits := (encodedSized 16 4 65 0xb5111282240410a1a019ba8ab8456aa21366bca3830a8bcb4c524065c3bb838b6)
theorem u27 : PowerClaim 13 F R26 1 R26 := powOneStep 13 _ _
def r27_2 : Digits := (encodedSized 16 4 65 0x5a0c3006665a401c6ac88286574412317bc78c03221c82a27076c417872b02230)
theorem p27_2 : PowerClaim 13 F R26 2 r27_2 := by
  exact mulStep 13 F R26 R26 r27_2 (encodedSized 16 3 64 0x9763894a0b55036936834871a75150a91735277332162079c80957b25bb5a13b) R26 8 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 16 4 65 0x86339693690ac38b77a17519181539a45880557a1450606654627963834567681)
theorem p27_3 : PowerClaim 13 F R26 3 r27_3 := by
  exact mulStep 13 F r27_2 R26 r27_3 (encodedSized 16 3 64 0xb898a1b77368ab49c0c308a9064314cc532102876b637c5cb63c1702c184bcc8) R26 8 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 16 4 65 0x9c4320316a53676221b7b8658742c245a63b4196c497159bb83b095085057409b)
theorem p27_6 : PowerClaim 13 F R26 6 r27_6 := by
  exact mulStep 13 F r27_3 r27_3 r27_6 (encodedSized 16 3 64 0xcccbb88b57497928c2098828c2748aca5c502136462052c649c50b3bba12cac2) R26 8 3 3 6 (by decide) p27_3 p27_3 (by decide)
def r27_12 : Digits := (encodedSized 16 4 65 0x2b9a9075047b049b19428a5c1b82ca1c1a0b339a8b64239593ac1216279659063)
theorem p27_12 : PowerClaim 13 F R26 12 r27_12 := by
  exact mulStep 13 F r27_6 r27_6 r27_12 (encodedSized 16 3 64 0x30bb42904c8312b63969cc0288351412247b6a3825a541501041782868195cc5) R26 8 6 6 12 (by decide) p27_6 p27_6 (by decide)
theorem p27_13 : PowerClaim 13 F R26 13 R27 := by
  exact mulStep 13 F r27_12 R26 R27 (encodedSized 16 3 64 0x73990c3b88280a186b93b432b1b18c9840b35ca767a61316ac036208286071ca) R26 8 12 1 13 (by decide) p27_12 u27 (by decide)
theorem frob27 : FrobClaim 13 F 27 R27 :=
  powerStepAt 13 F R26 R27 26 27 (by decide) frob26 p27_13
def R28 : Digits := (encodedSized 16 4 65 0x6588cb119c403b58c07b566964c8511862c46b14b046a381ab46bc29240b89b00)
theorem u28 : PowerClaim 13 F R27 1 R27 := powOneStep 13 _ _
def r28_2 : Digits := (encodedSized 16 4 65 0xcb5153351cb44b3155b81828896989252bb665b076bcc859c8085a20724730561)
theorem p28_2 : PowerClaim 13 F R27 2 r28_2 := by
  exact mulStep 13 F R27 R27 r28_2 (encodedSized 16 3 64 0x44a935237104c079840aca721545435568097907817ac28025986b062164a326) R27 8 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 16 4 65 0x1190098ca307506b48572b57289b00b25280643238a613a84b8a0ab71b3a147cb)
theorem p28_3 : PowerClaim 13 F R27 3 r28_3 := by
  exact mulStep 13 F r28_2 R27 r28_3 (encodedSized 16 3 64 0x2b83b9397b8257b49930c11a3928a6169592ccba4503621267a523587a51b011) R27 8 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 16 4 65 0xb185856378c728858758a57b14a97b2963215a316694c5244523553a6422c546a)
theorem p28_6 : PowerClaim 13 F R27 6 r28_6 := by
  exact mulStep 13 F r28_3 r28_3 r28_6 (encodedSized 16 3 64 0x183666899a87aa8315c34569b02185974c954a362428995b673b757b1b5b7ca9) R27 8 3 3 6 (by decide) p28_3 p28_3 (by decide)
def r28_12 : Digits := (encodedSized 16 4 65 0x698060cc0346a3aa4b5a3ab81bb24786c24c8b33b461339843199807a45109432)
theorem p28_12 : PowerClaim 13 F R27 12 r28_12 := by
  exact mulStep 13 F r28_6 r28_6 r28_12 (encodedSized 16 3 64 0x472626b15830c274556341820a8c75032c3108937b73184409b15b64cba96179) R27 8 6 6 12 (by decide) p28_6 p28_6 (by decide)
theorem p28_13 : PowerClaim 13 F R27 13 R28 := by
  exact mulStep 13 F r28_12 R27 R28 (encodedSized 16 3 64 0x1512b80401a167648c78b62b682b77829739aa0796c030837529c40b8a0cac48) R27 8 12 1 13 (by decide) p28_12 u28 (by decide)
theorem frob28 : FrobClaim 13 F 28 R28 :=
  powerStepAt 13 F R27 R28 27 28 (by decide) frob27 p28_13
def R29 : Digits := (encodedSized 16 4 65 0x53c0735819b281810bb33caa20666a67533c775ba4bb8142984141ac10967a27c)
theorem u29 : PowerClaim 13 F R28 1 R28 := powOneStep 13 _ _
def r29_2 : Digits := (encodedSized 16 4 65 0x18909bc47383010b25848983136583c466b67502478a6106b91c949a8cc793462)
theorem p29_2 : PowerClaim 13 F R28 2 r29_2 := by
  exact mulStep 13 F R28 R28 r29_2 (encodedSized 16 3 64 0xa364bb4a013800871a60130c9093a39c2acc8501363c137491249cc79b450073) R28 8 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 16 4 65 0x592150bc55c5182c7491b8316a5327acc648cb6b1749c106a941cc2c01c4a347a)
theorem p29_3 : PowerClaim 13 F R28 3 r29_3 := by
  exact mulStep 13 F r29_2 R28 r29_3 (encodedSized 16 3 64 0x6b5822576042471b0c7b259acc1c92009ca8b5c79b42bb0008947ba0a378b572) R28 8 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 16 4 65 0x9a880468303000b449b33975c3883212713735520a889aa261576cac4b2602739)
theorem p29_6 : PowerClaim 13 F R28 6 r29_6 := by
  exact mulStep 13 F r29_3 r29_3 r29_6 (encodedSized 16 3 64 0xc6690506981635a4c414802c316715c89a89230ba98c5852a226c70026953690) R28 8 3 3 6 (by decide) p29_3 p29_3 (by decide)
def r29_12 : Digits := (encodedSized 16 4 65 0x6b2191a56614b71b207331c3a82bc57c89ca4b8c784ca638868aa5c11c79436bb)
theorem p29_12 : PowerClaim 13 F R28 12 r29_12 := by
  exact mulStep 13 F r29_6 r29_6 r29_12 (encodedSized 16 3 64 0x3352874b9a32402644256ba4332c29802cc9374003732cc105430ba41c758ccc) R28 8 6 6 12 (by decide) p29_6 p29_6 (by decide)
theorem p29_13 : PowerClaim 13 F R28 13 R29 := by
  exact mulStep 13 F r29_12 R28 R29 (encodedSized 16 3 64 0xa082a4913866b751b878a4055b78035c228c6935a40685134683c9b8c4849355) R28 8 12 1 13 (by decide) p29_12 u29 (by decide)
theorem frob29 : FrobClaim 13 F 29 R29 :=
  powerStepAt 13 F R28 R29 28 29 (by decide) frob28 p29_13
def R30 : Digits := (encodedSized 16 4 65 0x83454485b775a4671554c39420bc984098963b727912cb36a9347100a554a2563)
theorem u30 : PowerClaim 13 F R29 1 R29 := powOneStep 13 _ _
def r30_2 : Digits := (encodedSized 16 4 65 0x225a3c2439856ca01c760b2567a8bc3a323364986a40189c29ba3a9b786a71acb)
theorem p30_2 : PowerClaim 13 F R29 2 r30_2 := by
  exact mulStep 13 F R29 R29 r30_2 (encodedSized 16 3 64 0xcbcb97018220497a941cab0bc000ba27a878289268559c36a500700a7b389632) R29 8 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 16 4 65 0x996335a59a94890432675310860354026009c4518aac2c29791404198772559cb)
theorem p30_3 : PowerClaim 13 F R29 3 r30_3 := by
  exact mulStep 13 F r30_2 R29 r30_3 (encodedSized 16 3 64 0xab1ca590c6cc8688c06aa976052559628a5874921a543280465211015083c797) R29 8 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 16 4 65 0xb83277998a393411503b89b4498673c3144566c1c05bb2640368a1b3c5979494a)
theorem p30_6 : PowerClaim 13 F R29 6 r30_6 := by
  exact mulStep 13 F r30_3 r30_3 r30_6 (encodedSized 16 3 64 0x3bb8404abb616a09a7753c08b29172b928ccc79cb0389b11a3290c7329c5b179) R29 8 3 3 6 (by decide) p30_3 p30_3 (by decide)
def r30_12 : Digits := (encodedSized 16 4 65 0xa72b974025b42a764a999cc8957805ac890a403171c6b6768151b93630535a7a5)
theorem p30_12 : PowerClaim 13 F R29 12 r30_12 := by
  exact mulStep 13 F r30_6 r30_6 r30_12 (encodedSized 16 3 64 0x4586394b4a7459903079b52a4b7bb595c41401c0577c4a892b8125a4c3733137) R29 8 6 6 12 (by decide) p30_6 p30_6 (by decide)
theorem p30_13 : PowerClaim 13 F R29 13 R30 := by
  exact mulStep 13 F r30_12 R29 R30 (encodedSized 16 3 64 0xb1c89c11140b20090a3647c39231a5b7752164653a83150a192058caa8ac389c) R29 8 12 1 13 (by decide) p30_12 u30 (by decide)
theorem frob30 : FrobClaim 13 F 30 R30 :=
  powerStepAt 13 F R29 R30 29 30 (by decide) frob29 p30_13
def R31 : Digits := (encodedSized 16 4 65 0x449b1c76b0cb081689040043289c405c57a67bc956b184309b515892c2b2415c4)
theorem u31 : PowerClaim 13 F R30 1 R30 := powOneStep 13 _ _
def r31_2 : Digits := (encodedSized 16 4 65 0xaa6282779b4980ba3843c82a6ba207907c66c2082a6b930699295b06981b9a8a9)
theorem p31_2 : PowerClaim 13 F R30 2 r31_2 := by
  exact mulStep 13 F R30 R30 r31_2 (encodedSized 16 3 64 0xc3c92796623a628bb42162a8b445180512b64b4273223007079a39a8b8234400) R30 8 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 16 4 65 0x15487403ab1634180831984c324cb649a0a0b1617c899635799b079ca2780ba93)
theorem p31_3 : PowerClaim 13 F R30 3 r31_3 := by
  exact mulStep 13 F r31_2 R30 r31_3 (encodedSized 16 3 64 0x257425616333b04618161b0c534603b26253187c279621a3a505569b7ac57793) R30 8 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 16 4 65 0xacc05a582bcb9a2ccc6312419728159519115346779942334a45c809401318b84)
theorem p31_6 : PowerClaim 13 F R30 6 r31_6 := by
  exact mulStep 13 F r31_3 r31_3 r31_6 (encodedSized 16 3 64 0x13080150077577babc4682ca712b317940c5b2b30cc604762b1434027387571c) R30 8 3 3 6 (by decide) p31_3 p31_3 (by decide)
def r31_12 : Digits := (encodedSized 16 4 65 0x893b1cb597c46700ba63469726281596075390808ba0a4c0b386280b9082c9562)
theorem p31_12 : PowerClaim 13 F R30 12 r31_12 := by
  exact mulStep 13 F r31_6 r31_6 r31_12 (encodedSized 16 3 64 0x98c0ba13c0417143a45c282b5884b3201c1935894954a7aa91b94a7962b7c055) R30 8 6 6 12 (by decide) p31_6 p31_6 (by decide)
theorem p31_13 : PowerClaim 13 F R30 13 R31 := by
  exact mulStep 13 F r31_12 R30 R31 (encodedSized 16 3 64 0xccb375c3016bb4598941b23836250225890ac9c8bb529b873387aba802586c1a) R30 8 12 1 13 (by decide) p31_12 u31 (by decide)
theorem frob31 : FrobClaim 13 F 31 R31 :=
  powerStepAt 13 F R30 R31 30 31 (by decide) frob30 p31_13
def R32 : Digits := (encodedSized 16 4 65 0x13681225129c51c461acc7b8c4b38180a70c04c0096185c2a22297c690c881302)
theorem u32 : PowerClaim 13 F R31 1 R31 := powOneStep 13 _ _
def r32_2 : Digits := (encodedSized 16 3 64 0x4104b703409ca5118b8066885480a0c59c54508b6555c918887ba3b6b99339b6)
theorem p32_2 : PowerClaim 13 F R31 2 r32_2 := by
  exact mulStep 13 F R31 R31 r32_2 (encodedSized 16 3 64 0x3b1b6a42c1886bc034692b841a22569c579181c78618232c8168286048433b6b) R31 8 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 16 3 64 0x9c51618217a87656590358a714b53684c704b588a171352688c080b36b4ca699)
theorem p32_3 : PowerClaim 13 F R31 3 r32_3 := by
  exact mulStep 13 F r32_2 R31 r32_3 (encodedSized 16 3 63 0x3cb788c98369cb80b814499c9a80766b57367c4582167b854980ab46a6c114a) R31 8 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 16 4 65 0x95a7067bb53a33913c4b214aac2305596a1c7bcc2308a5b28a0b23a5665958b1b)
theorem p32_6 : PowerClaim 13 F R31 6 r32_6 := by
  exact mulStep 13 F r32_3 r32_3 r32_6 (encodedSized 16 3 62 0x3033700b4a9cbc0372406912317508a2c3620835810070689a885471333b4c) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
def r32_12 : Digits := (encodedSized 16 4 65 0x2387a0429a14218a8ba46094a20c95561647114457c2a077756c8673b998ac148)
theorem p32_12 : PowerClaim 13 F R31 12 r32_12 := by
  exact mulStep 13 F r32_6 r32_6 r32_12 (encodedSized 16 3 64 0x34b01c04c4131383742680aa0021078438069b93367b18324973b00a43481686) R31 8 6 6 12 (by decide) p32_6 p32_6 (by decide)
theorem p32_13 : PowerClaim 13 F R31 13 R32 := by
  exact mulStep 13 F r32_12 R31 R32 (encodedSized 16 3 64 0x83ab6796c6b0c518cc735445749b7c8ac58c12540a70b8290402783588005b57) R31 8 12 1 13 (by decide) p32_12 u32 (by decide)
theorem frob32 : FrobClaim 13 F 32 R32 :=
  powerStepAt 13 F R31 R32 31 32 (by decide) frob31 p32_13
def R33 : Digits := (encodedSized 16 4 65 0x20030a3380b6c692a9049c454602a05928767c2b81787378808161357aa8ca854)
theorem u33 : PowerClaim 13 F R32 1 R32 := powOneStep 13 _ _
def r33_2 : Digits := (encodedSized 16 4 65 0x41c793944146b01092a02b126693a3b24073364ca27c530c0bb38c612764c362c)
theorem p33_2 : PowerClaim 13 F R32 2 r33_2 := by
  exact mulStep 13 F R32 R32 r33_2 (encodedSized 16 3 64 0x1c35903676ac560841c7957b20123359680182690a330127775839b31464928c) R32 8 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 16 4 65 0x9667365c2c13a459a24a60a327a579658a37512b619740927c14a0934583790a1)
theorem p33_3 : PowerClaim 13 F R32 3 r33_3 := by
  exact mulStep 13 F r33_2 R32 r33_3 (encodedSized 16 3 64 0x4b598ca3babc16a3a59999387c5353626297ac015b983a72ab2b8bc9122c206b) R32 8 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 16 3 64 0x104b7cb6c9cb539ab595b8156600a477841713a349502a14540b4798a7acb67a)
theorem p33_6 : PowerClaim 13 F R32 6 r33_6 := by
  exact mulStep 13 F r33_3 r33_3 r33_6 (encodedSized 16 3 64 0x396cc100494096b4054572885480834426144081a7047569766279b497c30247) R32 8 3 3 6 (by decide) p33_3 p33_3 (by decide)
def r33_12 : Digits := (encodedSized 16 4 65 0x67c67952102552cc28833161531142b15630028c0426c51005ab1a59217113966)
theorem p33_12 : PowerClaim 13 F R32 12 r33_12 := by
  exact mulStep 13 F r33_6 r33_6 r33_12 (encodedSized 16 3 62 0x1660b7277426025c94c9a626058ac154846ac65a9634a1003754387ac05ba2) R32 7 6 6 12 (by decide) p33_6 p33_6 (by decide)
theorem p33_13 : PowerClaim 13 F R32 13 R33 := by
  exact mulStep 13 F r33_12 R32 R33 (encodedSized 16 3 64 0x69cb815224a017558a2c26a82673009283861ac0b463c54bbb97a3bcc3880441) R32 8 12 1 13 (by decide) p33_12 u33 (by decide)
theorem frob33 : FrobClaim 13 F 33 R33 :=
  powerStepAt 13 F R32 R33 32 33 (by decide) frob32 p33_13
def R34 : Digits := (encodedSized 16 4 65 0x70091b737275b8820476bc65a2542333b1455894ca57486a988a067371a156563)
theorem u34 : PowerClaim 13 F R33 1 R33 := powOneStep 13 _ _
def r34_2 : Digits := (encodedSized 16 4 65 0x531aba5908565b88287442793b80648390910953c7c4853c8b346aba134b0143b)
theorem p34_2 : PowerClaim 13 F R33 2 r34_2 := by
  exact mulStep 13 F R33 R33 r34_2 (encodedSized 16 3 64 0x4b550599b878503c91a15a39249116625972a5c95c78cc1bb9408c30b104778c) R33 8 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 16 4 65 0xca6b51493c85093378bc843b87709aa93874107649c2848c443614a14c164c25c)
theorem p34_3 : PowerClaim 13 F R33 3 r34_3 := by
  exact mulStep 13 F r34_2 R33 r34_3 (encodedSized 16 3 64 0xa15b1b79b4b3b2b95c8058476c5227268225b15605c87b196ca427980b66aa44) R33 8 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 16 4 65 0xc182180465760706a2a3c225661547a81299b8a76902bbc04b2ba2ac9b7814216)
theorem p34_6 : PowerClaim 13 F R33 6 r34_6 := by
  exact mulStep 13 F r34_3 r34_3 r34_6 (encodedSized 16 3 64 0x1c5bc7234c5c0373455a2646a1c90730058c340378c1cb8ac3c62733b5177651) R33 8 3 3 6 (by decide) p34_3 p34_3 (by decide)
def r34_12 : Digits := (encodedSized 16 4 65 0xa6500aa49890c71395301954b0a68b322759c37a53c2c6c427b057a73756b84c4)
theorem p34_12 : PowerClaim 13 F R33 12 r34_12 := by
  exact mulStep 13 F r34_6 r34_6 r34_12 (encodedSized 16 3 64 0x14ac41425489666841843272bc4b49ca7b226a790a23501775147b07882c2164) R33 8 6 6 12 (by decide) p34_6 p34_6 (by decide)
theorem p34_13 : PowerClaim 13 F R33 13 R34 := by
  exact mulStep 13 F r34_12 R33 R34 (encodedSized 16 3 64 0x723555303a57bcc395901168711392a5b9cb03961583c669595524584280c5b0) R33 8 12 1 13 (by decide) p34_12 u34 (by decide)
theorem frob34 : FrobClaim 13 F 34 R34 :=
  powerStepAt 13 F R33 R34 33 34 (by decide) frob33 p34_13
def R35 : Digits := (encodedSized 16 4 65 0x77838611c422400250206c5070c3c52a900349b197c4034600bb473865c187a54)
theorem u35 : PowerClaim 13 F R34 1 R34 := powOneStep 13 _ _
def r35_2 : Digits := (encodedSized 16 4 65 0x1395042b29729626696b68710c247635b094ab26a280672a0c60754764b1132a9)
theorem p35_2 : PowerClaim 13 F R34 2 r35_2 := by
  exact mulStep 13 F R34 R34 r35_2 (encodedSized 16 3 64 0xa86b544491c717642876c03554b4a559c35ac45c499585c78779a5a3ba089800) R34 8 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 16 4 65 0x8379a9609913a49a48852489c54221a27a97c30a9a07b3881473a9122ab40275b)
theorem p35_3 : PowerClaim 13 F R34 3 r35_3 := by
  exact mulStep 13 F r35_2 R34 r35_3 (encodedSized 16 3 64 0x7b670118a080388840b49a7a147491641b83c8a24869b0c88914c10977848182) R34 8 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 16 4 65 0x9aa3552635973917918189a44c0754342162c58ab427c1a30342014c7970c4742)
theorem p35_6 : PowerClaim 13 F R34 6 r35_6 := by
  exact mulStep 13 F r35_3 r35_3 r35_6 (encodedSized 16 3 64 0xc38258b71a41c6a2607c75c0364527c241989b783082c82818841748c54a14ca) R34 8 3 3 6 (by decide) p35_3 p35_3 (by decide)
def r35_12 : Digits := (encodedSized 16 4 65 0x69ba3358b9b79139008770c5928cb638857a45cbc47b61511aca1a01a46ccc050)
theorem p35_12 : PowerClaim 13 F R34 12 r35_12 := by
  exact mulStep 13 F r35_6 r35_6 r35_12 (encodedSized 16 3 64 0x332c033975b5253582800a9b8b1002c0228218b31a87807b0acc12683b2a7a77) R34 8 6 6 12 (by decide) p35_6 p35_6 (by decide)
theorem p35_13 : PowerClaim 13 F R34 13 R35 := by
  exact mulStep 13 F r35_12 R34 R35 (encodedSized 16 3 64 0x337347370194c633c926bca11bc79356baa42a44248119ac1341303320223676) R34 8 12 1 13 (by decide) p35_12 u35 (by decide)
theorem frob35 : FrobClaim 13 F 35 R35 :=
  powerStepAt 13 F R34 R35 34 35 (by decide) frob34 p35_13
def R36 : Digits := (encodedSized 16 4 65 0x794419150b68a238743ab1020547aa9ac5719983cc8a8a40070481c3c20aa05b0)
theorem u36 : PowerClaim 13 F R35 1 R35 := powOneStep 13 _ _
def r36_2 : Digits := (encodedSized 16 4 65 0x61b0808a1b0ac37716194b35219727c7562a110545a3258bcb4ca2a416ca6b145)
theorem p36_2 : PowerClaim 13 F R35 2 r36_2 := by
  exact mulStep 13 F R35 R35 r36_2 (encodedSized 16 3 64 0xa21376b7889586c106818781c1963ac4358350c39127196b6344291050693a93) R35 8 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 16 3 64 0x7399832c595718a16853167187524b94c048724bbb629c6599b51668370895bb)
theorem p36_3 : PowerClaim 13 F R35 3 r36_3 := by
  exact mulStep 13 F r36_2 R35 r36_3 (encodedSized 16 3 64 0x3242353259047281b119b49153a53cab321748b7a30313719b67b2460b176b36) R35 8 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 16 4 65 0x45446182b88cb3132375880855b664cb314166c47c0127a66596b7a65398c7660)
theorem p36_6 : PowerClaim 13 F R35 6 r36_6 := by
  exact mulStep 13 F r36_3 r36_3 r36_6 (encodedSized 16 3 62 0xab3b4095c1c42b911849b5795cc6117b2b666a32a0a5657c93134c42332917) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
def r36_12 : Digits := (encodedSized 16 4 65 0x788a211a45a5131a804853bb1630b21b4c70204ca9a537ac815529884467caa07)
theorem p36_12 : PowerClaim 13 F R35 12 r36_12 := by
  exact mulStep 13 F r36_6 r36_6 r36_12 (encodedSized 16 3 64 0x3657cc8951b6645c427b861b41a68387cb3412a0b5a4aba5c95bb9c445ab6064) R35 8 6 6 12 (by decide) p36_6 p36_6 (by decide)
theorem p36_13 : PowerClaim 13 F R35 13 R36 := by
  exact mulStep 13 F r36_12 R35 R36 (encodedSized 16 3 64 0xa9babc2811074b41113ac88a4a5926040bac48c1c7050ca1913994749acb135a) R35 8 12 1 13 (by decide) p36_12 u36 (by decide)
theorem frob36 : FrobClaim 13 F 36 R36 :=
  powerStepAt 13 F R35 R36 35 36 (by decide) frob35 p36_13
def R37 : Digits := (encodedSized 16 4 65 0xc67393c081bc79a527b20004203842c5aa98a57365c6c2c38c88b3339c82c9a3a)
theorem u37 : PowerClaim 13 F R36 1 R36 := powOneStep 13 _ _
def r37_2 : Digits := (encodedSized 16 4 65 0x46632851cab1b267249070b32c37568b58b8c6b80105b098b129804a8a5863473)
theorem p37_2 : PowerClaim 13 F R36 2 r37_2 := by
  exact mulStep 13 F R36 R36 r37_2 (encodedSized 16 3 64 0xa42b72cb9065c770856198a79b207021641b4230aa2b3606826b37a23445b61b) R36 8 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 16 4 65 0xccab02b20014c4c12a175540b7161b80103325c24924960a86206b96599440a52)
theorem p37_3 : PowerClaim 13 F R36 3 r37_3 := by
  exact mulStep 13 F r37_2 R36 r37_3 (encodedSized 16 3 64 0x2c4a3cb655a8503a344342217863bba2b4a8c84c28207818cb3951cb7bc22983) R36 8 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 16 4 65 0x5290c337386c12b67962b16c4cbba0c51247215a514c43715928c3a06c216abb3)
theorem p37_6 : PowerClaim 13 F R36 6 r37_6 := by
  exact mulStep 13 F r37_3 r37_3 r37_6 (encodedSized 16 3 64 0x184452b91a9a21accca57a2c347776a02c074b1c0a618353a330391a97717675) R36 8 3 3 6 (by decide) p37_3 p37_3 (by decide)
def r37_12 : Digits := (encodedSized 16 4 65 0x56812820108959604993859c862b6a059c967270c9aa1875a49c757808a88592b)
theorem p37_12 : PowerClaim 13 F R36 12 r37_12 := by
  exact mulStep 13 F r37_6 r37_6 r37_12 (encodedSized 16 3 64 0xc1864b5921c4448071037885835a9946cc2b56b10796a405939c509b06b25563) R36 8 6 6 12 (by decide) p37_6 p37_6 (by decide)
theorem p37_13 : PowerClaim 13 F R36 13 R37 := by
  exact mulStep 13 F r37_12 R36 R37 (encodedSized 16 3 64 0x9ba84852703b0c705a450319c73b1162142084baa21bc44b6411a8a90a85cb82) R36 8 12 1 13 (by decide) p37_12 u37 (by decide)
theorem frob37 : FrobClaim 13 F 37 R37 :=
  powerStepAt 13 F R36 R37 36 37 (by decide) frob36 p37_13
def R38 : Digits := (encodedSized 16 4 65 0x501b9633aa2314b84347aa4a588a29c5c879232c955b3c27183cb716926638c53)
theorem u38 : PowerClaim 13 F R37 1 R37 := powOneStep 13 _ _
def r38_2 : Digits := (encodedSized 16 4 65 0xbbc86b916a8c9a3b89b7b98ccc52372b6871b3342a199b72b0078299ccc631343)
theorem p38_2 : PowerClaim 13 F R37 2 r38_2 := by
  exact mulStep 13 F R37 R37 r38_2 (encodedSized 16 3 64 0x170809b05b323ca86a6a98a505715c67420b59c824786132630c56c5a2955704) R37 8 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 16 4 65 0xa79b653935c53329c519bba01c40726501aa481c895a2727c3c1a9180cbccb063)
theorem p38_3 : PowerClaim 13 F R37 3 r38_3 := by
  exact mulStep 13 F r38_2 R37 r38_3 (encodedSized 16 3 64 0x2228108765c0c71855b235c254587855acbc4181b35265bc13447a5422712085) R37 8 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 16 4 65 0xa49c8c59521928b23a0b598573177b10c02969cb05cc179a7664a3342245a4792)
theorem p38_6 : PowerClaim 13 F R37 6 r38_6 := by
  exact mulStep 13 F r38_3 r38_3 r38_6 (encodedSized 16 3 64 0x9cb46c40c46a477655147ac80646b80997c4b0379c0a54368b45b07b99b863c9) R37 8 3 3 6 (by decide) p38_3 p38_3 (by decide)
def r38_12 : Digits := (encodedSized 16 4 65 0x92b0636432c47760713a95910170b398504a004816a9184064135a591b9b44906)
theorem p38_12 : PowerClaim 13 F R37 12 r38_12 := by
  exact mulStep 13 F r38_6 r38_6 r38_12 (encodedSized 16 3 64 0x948973b5b6a204a44366912496aa2a73a4175221932a3797892267885a4b3393) R37 8 6 6 12 (by decide) p38_6 p38_6 (by decide)
theorem p38_13 : PowerClaim 13 F R37 13 R38 := by
  exact mulStep 13 F r38_12 R37 R38 (encodedSized 16 3 64 0x4b4327c58424a01bc2081bb451029116b390ccbb401253c1676135824376c15c) R37 8 12 1 13 (by decide) p38_12 u38 (by decide)
theorem frob38 : FrobClaim 13 F 38 R38 :=
  powerStepAt 13 F R37 R38 37 38 (by decide) frob37 p38_13
def R39 : Digits := (encodedSized 16 4 65 0x9732501c844695192b9395b394144716878a82953b2b179a89791b07181533729)
theorem u39 : PowerClaim 13 F R38 1 R38 := powOneStep 13 _ _
def r39_2 : Digits := (encodedSized 16 4 65 0x5662c17320ac9c94963bb7b32b702b5778173a73320a68146891a0a90b3007573)
theorem p39_2 : PowerClaim 13 F R38 2 r39_2 := by
  exact mulStep 13 F R38 R38 r39_2 (encodedSized 16 3 64 0xc7c680563ccc5c3552c79c84b542606c4a12cb7272ac609aa787a0a874498244) R38 8 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 16 4 65 0x598a4bb9b572726063440b20a65663257bb0ba0969ab603b3958c87b533870301)
theorem p39_3 : PowerClaim 13 F R38 3 r39_3 := by
  exact mulStep 13 F r39_2 R38 r39_3 (encodedSized 16 3 64 0xcb95b4963147ab61cc71659b02583a51782b330c9567166c6141340c2c1aa961) R38 8 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 16 4 65 0x8794ba77a8ab186898832279471364ca9ab78600ca19226427451624bc9a19105)
theorem p39_6 : PowerClaim 13 F R38 6 r39_6 := by
  exact mulStep 13 F r39_3 r39_3 r39_6 (encodedSized 16 3 64 0xc6186abcc50cca9c28819525895a5059b81608825124c2772b5bbb539c71bc96) R38 8 3 3 6 (by decide) p39_3 p39_3 (by decide)
def r39_12 : Digits := (encodedSized 16 4 65 0x8c4c91b95003c8b53c10a35a523c7223cc797a881cb4c22ac2695b2886a296864)
theorem p39_12 : PowerClaim 13 F R38 12 r39_12 := by
  exact mulStep 13 F r39_6 r39_6 r39_12 (encodedSized 16 3 64 0xc29b517c8444c4704b8c7c06547c365a7c63694321bc1c1ca0800c6341508441) R38 8 6 6 12 (by decide) p39_6 p39_6 (by decide)
theorem p39_13 : PowerClaim 13 F R38 13 R39 := by
  exact mulStep 13 F r39_12 R38 R39 (encodedSized 16 3 64 0x119877a1bb2527a4860a491cc33aa7718220909192cacac4844cb52943b6a412) R38 8 12 1 13 (by decide) p39_12 u39 (by decide)
theorem frob39 : FrobClaim 13 F 39 R39 :=
  powerStepAt 13 F R38 R39 38 39 (by decide) frob38 p39_13
def R40 : Digits := (encodedSized 16 4 65 0xc601b1972522c28b27264cc07b7958a44609a8759c27881733135cc155807c7c4)
theorem u40 : PowerClaim 13 F R39 1 R39 := powOneStep 13 _ _
def r40_2 : Digits := (encodedSized 16 4 65 0x72123bb97586808403290003477a35a67c24277355798cb193ab1666725423569)
theorem p40_2 : PowerClaim 13 F R39 2 r40_2 := by
  exact mulStep 13 F R39 R39 r40_2 (encodedSized 16 3 64 0x31804665a534921ab54214cb934592668068bcc6bbc5702a845a919969c15519) R39 8 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 16 4 65 0x7c6ccb74208b2b571292728099650625743677069233687c68c17574c57027c14)
theorem p40_3 : PowerClaim 13 F R39 3 r40_3 := by
  exact mulStep 13 F r40_2 R39 r40_3 (encodedSized 16 3 64 0xb38353838c34029340081115639a0075c1c93a83b276b50c92c273c3b0b78038) R39 8 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 16 4 65 0xac5c2845889a3c30859124294b454b922168c37238741bc1c2286b24406999a87)
theorem p40_6 : PowerClaim 13 F R39 6 r40_6 := by
  exact mulStep 13 F r40_3 r40_3 r40_6 (encodedSized 16 3 64 0xa77743832324bb59ac8ba9cc9540c4322767646386034a67927c87567a03c696) R39 8 3 3 6 (by decide) p40_3 p40_3 (by decide)
def r40_12 : Digits := (encodedSized 16 4 65 0x54081611885cb82a313920ab028a060848a95b32a4c27a87021a1504430aba678)
theorem p40_12 : PowerClaim 13 F R39 12 r40_12 := by
  exact mulStep 13 F r40_6 r40_6 r40_12 (encodedSized 16 3 64 0x982c064b7560b594034076a74bb1431539b2076286c6a4917930cc9a893cc37a) R39 8 6 6 12 (by decide) p40_6 p40_6 (by decide)
theorem p40_13 : PowerClaim 13 F R39 13 R40 := by
  exact mulStep 13 F r40_12 R39 R40 (encodedSized 16 3 64 0x632b9372159389c938b22c06b16608b88c778148980a0184484943424aa50202) R39 8 12 1 13 (by decide) p40_12 u40 (by decide)
theorem frob40 : FrobClaim 13 F 40 R40 :=
  powerStepAt 13 F R39 R40 39 40 (by decide) frob39 p40_13
def R41 : Digits := (encodedSized 16 3 64 0xbc949a355a7232b63578137844a790c273a1846253bac4624398c040a5a28406)
theorem u41 : PowerClaim 13 F R40 1 R40 := powOneStep 13 _ _
def r41_2 : Digits := (encodedSized 16 4 65 0x36950643221b10a49641ba3301987392bc1b07ccc09b82aa175c217c977220c45)
theorem p41_2 : PowerClaim 13 F R40 2 r41_2 := by
  exact mulStep 13 F R40 R40 r41_2 (encodedSized 16 3 64 0x171c00c51350a7880516376445b470c352a1251b90471a31c72b922a2ac86533) R40 8 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 16 4 65 0x2ac14658a6c3b152c9b9009050b6c8b5a434020998608367b7c00760017395127)
theorem p41_3 : PowerClaim 13 F R40 3 r41_3 := by
  exact mulStep 13 F r41_2 R40 r41_3 (encodedSized 16 3 64 0xa71a9aa7c641a8655b5830a8267c779787baa178a6b8a9a8840b85a742534960) R40 8 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 16 4 65 0x50ab0247a8924017874ab589434c5403c26b6140619251c5b79b1a5936a607419)
theorem p41_6 : PowerClaim 13 F R40 6 r41_6 := by
  exact mulStep 13 F r41_3 r41_3 r41_6 (encodedSized 16 3 64 0x4c35a38497b25799a46777a312897346b204098101123c1371a2710092858665) R40 8 3 3 6 (by decide) p41_3 p41_3 (by decide)
def r41_12 : Digits := (encodedSized 16 4 65 0x915629c8ac796974c790967306b5c7b22a68c8b9b4686ca0953823882c707aa69)
theorem p41_12 : PowerClaim 13 F R40 12 r41_12 := by
  exact mulStep 13 F r41_6 r41_6 r41_12 (encodedSized 16 3 64 0xc7b069968cc569c0a4006b0942453cc82b642524c826ca873c030c9a13c1c229) R40 8 6 6 12 (by decide) p41_6 p41_6 (by decide)
theorem p41_13 : PowerClaim 13 F R40 13 R41 := by
  exact mulStep 13 F r41_12 R40 R41 (encodedSized 16 3 64 0x4cc46438a986a9139c06a12102838a8047b02c45410c87b15214367a87565c17) R40 8 12 1 13 (by decide) p41_12 u41 (by decide)
theorem frob41 : FrobClaim 13 F 41 R41 :=
  powerStepAt 13 F R40 R41 40 41 (by decide) frob40 p41_13
def R42 : Digits := (encodedSized 16 4 65 0xa83a42913564288494bc89412ac08103c0b05671b1811786180c88236479a983c)
theorem u42 : PowerClaim 13 F R41 1 R41 := powOneStep 13 _ _
def r42_2 : Digits := (encodedSized 16 3 64 0x22b5c98c551a16c43a4575078c55313ba535166c68aaab937ca35b80021c9077)
theorem p42_2 : PowerClaim 13 F R41 2 r42_2 := by
  exact mulStep 13 F R41 R41 r42_2 (encodedSized 16 3 62 0x427166c98cac3381a29627051c90b18a54699c001241a70c2419591a3b6c72) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 16 3 64 0x8473a2c4b18b2714714258b4302504076211088810a50993200c09308c35ab83)
theorem p42_3 : PowerClaim 13 F R41 3 r42_3 := by
  exact mulStep 13 F r42_2 R41 r42_3 (encodedSized 16 3 62 0x99516662c823905981767c9282a31254341b347671cb94a1aa35274a497210) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 16 4 65 0xb89391a0b5436084759c24b05194ac51b9aa2962a1901a3c2b4a60492b3795c80)
theorem p42_6 : PowerClaim 13 F R41 6 r42_6 := by
  exact mulStep 13 F r42_3 r42_3 r42_6 (encodedSized 16 3 62 0xc67800894453741371a49a4148406c5a174bbb4169336b996106687230b616) R41 7 3 3 6 (by decide) p42_3 p42_3 (by decide)
def r42_12 : Digits := (encodedSized 16 4 65 0x9242878947a7916c22849a84c6945a9371282ac16cb592c28ac24852b47c98626)
theorem p42_12 : PowerClaim 13 F R41 12 r42_12 := by
  exact mulStep 13 F r42_6 r42_6 r42_12 (encodedSized 16 3 64 0x45a673057027543319059c4c2487190cc17767255352645b76941b3427aa82a9) R41 8 6 6 12 (by decide) p42_6 p42_6 (by decide)
theorem p42_13 : PowerClaim 13 F R41 13 R42 := by
  exact mulStep 13 F r42_12 R41 R42 (encodedSized 16 3 63 0x8933672c484990b0478645704c1388b767b74a03146c25417549a343b240943) R41 8 12 1 13 (by decide) p42_12 u42 (by decide)
theorem frob42 : FrobClaim 13 F 42 R42 :=
  powerStepAt 13 F R41 R42 41 42 (by decide) frob41 p42_13
def R43 : Digits := (encodedSized 16 3 64 0x9638488113c2048478c66b8965387320c33ac440b0038135b63b29122c050328)
theorem u43 : PowerClaim 13 F R42 1 R42 := powOneStep 13 _ _
def r43_2 : Digits := (encodedSized 16 4 65 0x975ba311a88b523825154a92b5786ab7c6aa83047c5788a5b48a52a6bc2a96813)
theorem p43_2 : PowerClaim 13 F R42 2 r43_2 := by
  exact mulStep 13 F R42 R42 r43_2 (encodedSized 16 3 64 0x96037017197b22b3024b0a681112500b91407035039c139323c65c83845b7923) R42 8 1 1 2 (by decide) u43 u43 (by decide)
def r43_3 : Digits := (encodedSized 16 4 65 0x240284322900612523ac17781cc638bc669bca9a1c22b6c06454b06267c2c9971)
theorem p43_3 : PowerClaim 13 F R42 3 r43_3 := by
  exact mulStep 13 F r43_2 R42 r43_3 (encodedSized 16 3 64 0xc6c077895563994502953843518c5781b10476257b2a03c2829c3a50712c8c16) R42 8 2 1 3 (by decide) p43_2 u43 (by decide)
def r43_6 : Digits := (encodedSized 16 4 65 0x69092b1a25aac37b59984433707c81482669c9b3042abca692561085c3a3957b8)
theorem p43_6 : PowerClaim 13 F R42 6 r43_6 := by
  exact mulStep 13 F r43_3 r43_3 r43_6 (encodedSized 16 3 64 0x41003cb8c53bac3032c412b727266c560158b1c32370520982791cbc23ac9484) R42 8 3 3 6 (by decide) p43_3 p43_3 (by decide)
def r43_12 : Digits := (encodedSized 16 4 65 0x2b2c0ab689b2c7977394483253756824044a946ba5065b528896a4519c09a3289)
theorem p43_12 : PowerClaim 13 F R42 12 r43_12 := by
  exact mulStep 13 F r43_6 r43_6 r43_12 (encodedSized 16 3 64 0xac734bb30b7ba94c790a60128102686c3787b531a14b9903a6032a082586cab2) R42 8 6 6 12 (by decide) p43_6 p43_6 (by decide)
theorem p43_13 : PowerClaim 13 F R42 13 R43 := by
  exact mulStep 13 F r43_12 R42 R43 (encodedSized 16 3 64 0x7cb168452c69364cc1432234a241982c64c241a1411a28acb5370100a9acb436) R42 8 12 1 13 (by decide) p43_12 u43 (by decide)
theorem frob43 : FrobClaim 13 F 43 R43 :=
  powerStepAt 13 F R42 R43 42 43 (by decide) frob42 p43_13
def R44 : Digits := (encodedSized 16 4 65 0xc200802689a032bcb6337149b37c369020a04427355a4645a75415a64b4571407)
theorem u44 : PowerClaim 13 F R43 1 R43 := powOneStep 13 _ _
def r44_2 : Digits := (encodedSized 16 4 65 0x45b38094c159a509c797608728606150c2097b471a54a78535ba3c63816652504)
theorem p44_2 : PowerClaim 13 F R43 2 r44_2 := by
  exact mulStep 13 F R43 R43 r44_2 (encodedSized 16 3 62 0x39482c0879060756c1074799949b215426b9462c293598920b8093322187c1) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_3 : Digits := (encodedSized 16 3 64 0x1ac06188392c41c08721532094056340cc764b013513415135449aa952a45146)
theorem p44_3 : PowerClaim 13 F R43 3 r44_3 := by
  exact mulStep 13 F r44_2 R43 r44_3 (encodedSized 16 3 63 0xac254b5a42c05298443c1a5127279702354720c077a8709016ba7911b670c70) R43 8 2 1 3 (by decide) p44_2 u44 (by decide)
def r44_6 : Digits := (encodedSized 16 4 65 0xc4681b8068082c4611181492a392cbb4cb7615c2a8195c2239a320064a3225102)
theorem p44_6 : PowerClaim 13 F R43 6 r44_6 := by
  exact mulStep 13 F r44_3 r44_3 r44_6 (encodedSized 16 3 62 0x1083883a663468948694661127a1165c02400944408cc155a708a885c86111) R43 7 3 3 6 (by decide) p44_3 p44_3 (by decide)
def r44_12 : Digits := (encodedSized 16 4 65 0x544252488257145c877683682231224342ba54ca94b294bb4371605535a976291)
theorem p44_12 : PowerClaim 13 F R43 12 r44_12 := by
  exact mulStep 13 F r44_6 r44_6 r44_12 (encodedSized 16 3 64 0x1b6259427c688404cb04590b8440643b37b569499595a64a47bb6678a619b1a2) R43 8 6 6 12 (by decide) p44_6 p44_6 (by decide)
theorem p44_13 : PowerClaim 13 F R43 13 R44 := by
  exact mulStep 13 F r44_12 R43 R44 (encodedSized 16 3 63 0x6b45642ba0a381a1b85141a1297c036701c7396b48044a2a275b637c3974575) R43 8 12 1 13 (by decide) p44_12 u44 (by decide)
theorem frob44 : FrobClaim 13 F 44 R44 :=
  powerStepAt 13 F R43 R44 43 44 (by decide) frob43 p44_13
def R45 : Digits := (encodedSized 16 4 65 0x157c2c6136c886880b873a7614949425599900289c9cc74127638c875324b1044)
theorem u45 : PowerClaim 13 F R44 1 R44 := powOneStep 13 _ _
def r45_2 : Digits := (encodedSized 16 4 65 0x1030c22367542b6220a2c23c0b063724865920486a94808061c06395b897c00ca)
theorem p45_2 : PowerClaim 13 F R44 2 r45_2 := by
  exact mulStep 13 F R44 R44 r45_2 (encodedSized 16 3 64 0x124148765bb53120127b4aa1b31c8bb428a547c252b7252031016255c0219850) R44 8 1 1 2 (by decide) u45 u45 (by decide)
def r45_3 : Digits := (encodedSized 16 4 65 0x119925547a4033a9b48b1a038643792b38a1875c6761634842b58748c5a2197bb)
theorem p45_3 : PowerClaim 13 F R44 3 r45_3 := by
  exact mulStep 13 F r45_2 R44 r45_3 (encodedSized 16 3 64 0xc9b27a7bb44778289127bc9819ac9ac05036a98a9c1c27514a30b964928ba489) R44 8 2 1 3 (by decide) p45_2 u45 (by decide)
def r45_6 : Digits := (encodedSized 16 4 65 0x272a69608959c3a9941997340544c73c9701167ab0734798653350c4607b5c22a)
theorem p45_6 : PowerClaim 13 F R44 6 r45_6 := by
  exact mulStep 13 F r45_3 r45_3 r45_6 (encodedSized 16 3 64 0x183b6021c00288a5737ba06c753ca30009121602a6ba1a8c80792011a60a26b9) R44 8 3 3 6 (by decide) p45_3 p45_3 (by decide)
def r45_12 : Digits := (encodedSized 16 4 65 0x1a742c2945b298346a7877c28a7515a94823caa3a6261a969710c2971b6a487ca)
theorem p45_12 : PowerClaim 13 F R44 12 r45_12 := by
  exact mulStep 13 F r45_6 r45_6 r45_12 (encodedSized 16 3 64 0x40993b49b5210c10b5ba6084108b9484393a047212a54c6c59c5170827705598) R44 8 6 6 12 (by decide) p45_6 p45_6 (by decide)
theorem p45_13 : PowerClaim 13 F R44 13 R45 := by
  exact mulStep 13 F r45_12 R44 R45 (encodedSized 16 3 64 0xcc6520aa754a252c3b92477a40b00b797246469a190962bb772825318b1015b5) R44 8 12 1 13 (by decide) p45_12 u45 (by decide)
theorem frob45 : FrobClaim 13 F 45 R45 :=
  powerStepAt 13 F R44 R45 44 45 (by decide) frob44 p45_13
def R46 : Digits := (encodedSized 16 4 65 0x1066bc9822b310b40b10c1cb2358793a305b66014b5c91858b3506403c1cb6a18)
theorem u46 : PowerClaim 13 F R45 1 R45 := powOneStep 13 _ _
def r46_2 : Digits := (encodedSized 16 4 65 0x66425a2a15468aaaa2b40093256528364cba2a640ac315aa54c2c0117b4675554)
theorem p46_2 : PowerClaim 13 F R45 2 r46_2 := by
  exact mulStep 13 F R45 R45 r46_2 (encodedSized 16 3 64 0x1364652c925b9c3361266806533a92356c18b61cc10aa82128992380b4043448) R45 8 1 1 2 (by decide) u46 u46 (by decide)
def r46_3 : Digits := (encodedSized 16 4 65 0x97057a7079999b27b4c584b17554a358639cb86b1c85c64014418c7c525ba9236)
theorem p46_3 : PowerClaim 13 F R45 3 r46_3 := by
  exact mulStep 13 F r46_2 R45 r46_3 (encodedSized 16 3 64 0x67799a2412884855816a65301bccb23653109589c369a69a0163a6773c2a126b) R45 8 2 1 3 (by decide) p46_2 u46 (by decide)
def r46_6 : Digits := (encodedSized 16 4 65 0x3b373c9b241069933a403bb558976803b62a377096ab43bc411a46702b465258c)
theorem p46_6 : PowerClaim 13 F R45 6 r46_6 := by
  exact mulStep 13 F r46_3 r46_3 r46_6 (encodedSized 16 3 64 0x316064b0b5360415762295bb580b03b3b42c4361c715868348c3a5a1c9c40c83) R45 8 3 3 6 (by decide) p46_3 p46_3 (by decide)
def r46_12 : Digits := (encodedSized 16 4 65 0xba3301c0cc42052c6cb627b326ca6ab43428576ac39998529894867a2bc39550b)
theorem p46_12 : PowerClaim 13 F R45 12 r46_12 := by
  exact mulStep 13 F r46_6 r46_6 r46_12 (encodedSized 16 3 64 0x93ab7a2393a960757c9bb698b00425594c69c9c0c53a80815124064c21a75812) R45 8 6 6 12 (by decide) p46_6 p46_6 (by decide)
theorem p46_13 : PowerClaim 13 F R45 13 R46 := by
  exact mulStep 13 F r46_12 R45 R46 (encodedSized 16 3 64 0xb1490528971427389692386b60aa529a098b5041649508443595a13c0088a24b) R45 8 12 1 13 (by decide) p46_12 u46 (by decide)
theorem frob46 : FrobClaim 13 F 46 R46 :=
  powerStepAt 13 F R45 R46 45 46 (by decide) frob45 p46_13
def R47 : Digits := (encodedSized 16 4 65 0x8a77445415ca511bb393863614776246aaa05b798c40981ccc5b48a6a80ca6a98)
theorem u47 : PowerClaim 13 F R46 1 R46 := powOneStep 13 _ _
def r47_2 : Digits := (encodedSized 16 4 65 0x9b318c7387bc777895a44bbc2b9a16813437597060025b7009c93b2019675740a)
theorem p47_2 : PowerClaim 13 F R46 2 r47_2 := by
  exact mulStep 13 F R46 R46 r47_2 (encodedSized 16 3 64 0x16a1a3a7c3b671118951540b9826bb15765515c249002092a95880921435784a) R46 8 1 1 2 (by decide) u47 u47 (by decide)
def r47_3 : Digits := (encodedSized 16 4 65 0x83b89b12998798a139c08c7a5275934ca4199a576a8ca9a9729a5c320b51c9623)
theorem p47_3 : PowerClaim 13 F R46 3 r47_3 := by
  exact mulStep 13 F r47_2 R46 r47_3 (encodedSized 16 3 64 0x901618a56020a2429baaa104acb3cca95636a3682a11c1472a17b9a3b6bc8108) R46 8 2 1 3 (by decide) p47_2 u47 (by decide)
def r47_6 : Digits := (encodedSized 16 4 65 0x9769948a48b6009638c4c51a8ac060501b4a914584c1421c6732911945b3b77a6)
theorem p47_6 : PowerClaim 13 F R46 6 r47_6 := by
  exact mulStep 13 F r47_3 r47_3 r47_6 (encodedSized 16 3 64 0xc374196b57a94088396906a3b3b381739204b60a026b19a823734571aabc2b02) R46 8 3 3 6 (by decide) p47_3 p47_3 (by decide)
def r47_12 : Digits := (encodedSized 16 4 65 0xc9cb41414a743956614a81c4914c7a943c12a882854069060c9bb08c0538417c6)
theorem p47_12 : PowerClaim 13 F R46 12 r47_12 := by
  exact mulStep 13 F r47_6 r47_6 r47_12 (encodedSized 16 3 64 0x31ab901763175095b09007a4297cc6219149390a4640078507580a214b8b65b7) R46 8 6 6 12 (by decide) p47_6 p47_6 (by decide)
theorem p47_13 : PowerClaim 13 F R46 13 R47 := by
  exact mulStep 13 F r47_12 R46 R47 (encodedSized 16 3 64 0xc3a45c795050890874268a29673abb78780a8c4870ac5b8488737bc1186047b5) R46 8 12 1 13 (by decide) p47_12 u47 (by decide)
theorem frob47 : FrobClaim 13 F 47 R47 :=
  powerStepAt 13 F R46 R47 46 47 (by decide) frob46 p47_13
def R48 : Digits := (encodedSized 16 4 65 0x9b7b10791a4c43a2a34b7856796c2632677a0b5394871b86118481098664b0522)
theorem u48 : PowerClaim 13 F R47 1 R47 := powOneStep 13 _ _
def r48_2 : Digits := (encodedSized 16 4 65 0x47367c17a9c011150479213c0cb62c7a1b8b69428171995c5a41864b0cc52c03a)
theorem p48_2 : PowerClaim 13 F R47 2 r48_2 := by
  exact mulStep 13 F R47 R47 r48_2 (encodedSized 16 3 64 0xcb400070655637c3409824243319b00c503525265760750c4b35c7824925875a) R47 8 1 1 2 (by decide) u48 u48 (by decide)
def r48_3 : Digits := (encodedSized 16 4 65 0x96040a8cac540833586aa139116c4b6a8760399ca7a8b974911a3c39633924227)
theorem p48_3 : PowerClaim 13 F R47 3 r48_3 := by
  exact mulStep 13 F r48_2 R47 r48_3 (encodedSized 16 3 64 0x62a21a56c58917b658a58c495225b16741994388b7b95c117410bccc244ba991) R47 8 2 1 3 (by decide) p48_2 u48 (by decide)
def r48_6 : Digits := (encodedSized 16 4 65 0x29a2653c2a1478c7527c17a948b1ca35063b6c82cc5220523728c04525b387552)
theorem p48_6 : PowerClaim 13 F R47 6 r48_6 := by
  exact mulStep 13 F r48_3 r48_3 r48_6 (encodedSized 16 3 64 0x392592a57ba297c0b69b9582035a7ab2649b462c790b29196b5a601c443b2261) R47 8 3 3 6 (by decide) p48_3 p48_3 (by decide)
def r48_12 : Digits := (encodedSized 16 4 65 0x873550c806191c7cb746b9ca813951335a342ab0373bac0173396caa8c4b21963)
theorem p48_12 : PowerClaim 13 F R47 12 r48_12 := by
  exact mulStep 13 F r48_6 r48_6 r48_12 (encodedSized 16 3 64 0x4843181102570660278bb23637ca471c14b414ab43443835a19188c030592c65) R47 8 6 6 12 (by decide) p48_6 p48_6 (by decide)
theorem p48_13 : PowerClaim 13 F R47 13 R48 := by
  exact mulStep 13 F r48_12 R47 R48 (encodedSized 16 3 64 0xc0627cc626688033ac886392c0b3c2432833397b8b924bb2194a58098a19a9a6) R47 8 12 1 13 (by decide) p48_12 u48 (by decide)
theorem frob48 : FrobClaim 13 F 48 R48 :=
  powerStepAt 13 F R47 R48 47 48 (by decide) frob47 p48_13
def R49 : Digits := (encodedSized 16 4 65 0x5c043609c9315832530a07058abb3449a9390489a723b9297bba90817bb976835)
theorem u49 : PowerClaim 13 F R48 1 R48 := powOneStep 13 _ _
def r49_2 : Digits := (encodedSized 16 4 65 0x4688cac9405689219474aca1311784c54c053ac986651a88bab711b7405c85b18)
theorem p49_2 : PowerClaim 13 F R48 2 r49_2 := by
  exact mulStep 13 F R48 R48 r49_2 (encodedSized 16 3 64 0x38c6c6c60261552b4076c0014b2cb2a689c066c05b916729319a131c64449756) R48 8 1 1 2 (by decide) u49 u49 (by decide)
def r49_3 : Digits := (encodedSized 16 4 65 0xb690a6656854b0a01488b903a155607318c15925881200042c634412398ab17b5)
theorem p49_3 : PowerClaim 13 F R48 3 r49_3 := by
  exact mulStep 13 F r49_2 R48 r49_3 (encodedSized 16 3 64 0xa268334808650b76a8291bc7b04633c55a9563335bcc102638a709b8a9019673) R48 8 2 1 3 (by decide) p49_2 u49 (by decide)
def r49_6 : Digits := (encodedSized 16 4 65 0x49552b7537194a2666c71cb20173596274053c1b76a8422b29912b55764185ba7)
theorem p49_6 : PowerClaim 13 F R48 6 r49_6 := by
  exact mulStep 13 F r49_3 r49_3 r49_6 (encodedSized 16 3 64 0x4046914c402b5b1b407b6789a00c30336b8674b3b82666c2436c8c057604bcbc) R48 8 3 3 6 (by decide) p49_3 p49_3 (by decide)
def r49_12 : Digits := (encodedSized 16 4 65 0x9c66bb13383512bb67324078aca9912ca259321a099b90c3897546810a5762045)
theorem p49_12 : PowerClaim 13 F R48 12 r49_12 := by
  exact mulStep 13 F r49_6 r49_6 r49_12 (encodedSized 16 3 64 0x3c188344302a7868ca25172b1462cb95420310393bc90410743040b63c02229c) R48 8 6 6 12 (by decide) p49_6 p49_6 (by decide)
theorem p49_13 : PowerClaim 13 F R48 13 R49 := by
  exact mulStep 13 F r49_12 R48 R49 (encodedSized 16 3 64 0x343375a8022a854204a3702b1610c069806477c441bb0217588aca4a4b529a2c) R48 8 12 1 13 (by decide) p49_12 u49 (by decide)
theorem frob49 : FrobClaim 13 F 49 R49 :=
  powerStepAt 13 F R48 R49 48 49 (by decide) frob48 p49_13
def R50 : Digits := (encodedSized 16 4 65 0xc88472bc84692762c9232991a0381067c10903ab797cb9c8a7b1ccc072529905b)
theorem u50 : PowerClaim 13 F R49 1 R49 := powOneStep 13 _ _
def r50_2 : Digits := (encodedSized 16 4 65 0xa1775cca1c9819486766a0377624cb540b80b1614309118254b07b56957358bc9)
theorem p50_2 : PowerClaim 13 F R49 2 r50_2 := by
  exact mulStep 13 F R49 R49 r50_2 (encodedSized 16 3 64 0xca86315659a5c3b1266abbc575264237062435140bc02341931899157b1aa522) R49 8 1 1 2 (by decide) u50 u50 (by decide)
def r50_3 : Digits := (encodedSized 16 4 65 0x82074770752cb2b126885144a281764703370c001442a584ac94b6a41193cb6a5)
theorem p50_3 : PowerClaim 13 F R49 3 r50_3 := by
  exact mulStep 13 F r50_2 R49 r50_3 (encodedSized 16 3 64 0xb986b7a012057386321b0098982865054861949b36a0493755592455c7a65495) R49 8 2 1 3 (by decide) p50_2 u50 (by decide)
def r50_6 : Digits := (encodedSized 16 4 65 0x96927c7522060c974a02b3000ab9314c74a7786a590392a576bca5a38655b90ca)
theorem p50_6 : PowerClaim 13 F R49 6 r50_6 := by
  exact mulStep 13 F r50_3 r50_3 r50_6 (encodedSized 16 3 64 0xc03c39a1c937331a96b0466c129314a6ba7bb66402789588a22a345a143cb40a) R49 8 3 3 6 (by decide) p50_3 p50_3 (by decide)
def r50_12 : Digits := (encodedSized 16 3 64 0x442cc3c08b864c362c4a499c9a4cab36847c0c155b60b68a37a0c00ab431b563)
theorem p50_12 : PowerClaim 13 F R49 12 r50_12 := by
  exact mulStep 13 F r50_6 r50_6 r50_12 (encodedSized 16 3 64 0x398913b19640047209466c192829aa0695c754a4ac179a4627016284129b4664) R49 8 6 6 12 (by decide) p50_6 p50_6 (by decide)
theorem p50_13 : PowerClaim 13 F R49 13 R50 := by
  exact mulStep 13 F r50_12 R49 R50 (encodedSized 16 3 63 0x76a43850161b846819b9745c757a76245990c1b97ab10a45122bc0198011557) R49 8 12 1 13 (by decide) p50_12 u50 (by decide)
theorem frob50 : FrobClaim 13 F 50 R50 :=
  powerStepAt 13 F R49 R50 49 50 (by decide) frob49 p50_13
def R51 : Digits := (encodedSized 16 4 65 0x1157b63ba8417539aa7c411b8672c6202bb2c7371977b9c81499593979344b245)
theorem u51 : PowerClaim 13 F R50 1 R50 := powOneStep 13 _ _
def r51_2 : Digits := (encodedSized 16 4 65 0x4b47214105916694b747c95488a52ca60146534b4a403531215a20aa5235063cc)
theorem p51_2 : PowerClaim 13 F R50 2 r51_2 := by
  exact mulStep 13 F R50 R50 r51_2 (encodedSized 16 3 64 0x1326787160c991019b8a742ba6472ac383217b1a333c7040bac545b25077501c) R50 8 1 1 2 (by decide) u51 u51 (by decide)
def r51_3 : Digits := (encodedSized 16 4 65 0x51733046c1b4901c7b91c350a37c80c0c498a42714598388bb28aa9c40587a1a1)
theorem p51_3 : PowerClaim 13 F R50 3 r51_3 := by
  exact mulStep 13 F r51_2 R50 r51_3 (encodedSized 16 3 64 0x9a3a46ba31b476b3784385c24348b9a6708b620037c8bb46c0c9182428689515) R50 8 2 1 3 (by decide) p51_2 u51 (by decide)
def r51_6 : Digits := (encodedSized 16 4 65 0xb38c06816714a3ca797a93b9a7031c6a7661075463a14b48a8918705520641b6c)
theorem p51_6 : PowerClaim 13 F R50 6 r51_6 := by
  exact mulStep 13 F r51_3 r51_3 r51_6 (encodedSized 16 3 64 0xc43066c60ba866601008845854705630b26b4c9406b86868405b8cc2509a717a) R50 8 3 3 6 (by decide) p51_3 p51_3 (by decide)
def r51_12 : Digits := (encodedSized 16 4 65 0x10926b003807bb65b0915318852b0bc4334b69c40c58a5449660786c97b5b9882)
theorem p51_12 : PowerClaim 13 F R50 12 r51_12 := by
  exact mulStep 13 F r51_6 r51_6 r51_12 (encodedSized 16 3 64 0x4c191489380baa36881c54418303737bba460723761b34337354193c373b3a38) R50 8 6 6 12 (by decide) p51_6 p51_6 (by decide)
theorem p51_13 : PowerClaim 13 F R50 13 R51 := by
  exact mulStep 13 F r51_12 R50 R51 (encodedSized 16 3 64 0xc2a56605731276ab33b117196c1279b3524a478938bbbc1096b320b01612c967) R50 8 12 1 13 (by decide) p51_12 u51 (by decide)
theorem frob51 : FrobClaim 13 F 51 R51 :=
  powerStepAt 13 F R50 R51 50 51 (by decide) frob50 p51_13
def R52 : Digits := (encodedSized 16 4 65 0xc3bc13ba2a90b92cb005502b1014bc932a508604097aab9992294a948491c1cca)
theorem u52 : PowerClaim 13 F R51 1 R51 := powOneStep 13 _ _
def r52_2 : Digits := (encodedSized 16 3 64 0x71b298016b0460987b9468cca8914a49542b802338c697756213c606483583b6)
theorem p52_2 : PowerClaim 13 F R51 2 r52_2 := by
  exact mulStep 13 F R51 R51 r52_2 (encodedSized 16 3 64 0x1883c0285055545a430782bb7b8098740c8c713581a3c4cb3785397ba6ba7c84) R51 8 1 1 2 (by decide) u52 u52 (by decide)
def r52_3 : Digits := (encodedSized 16 4 65 0x6851717bb90228b6cc2239cc8c4b85bc902aaaa90a549ab117a8256975499208b)
theorem p52_3 : PowerClaim 13 F R51 3 r52_3 := by
  exact mulStep 13 F r52_2 R51 r52_3 (encodedSized 16 3 63 0x7b3c68779357b3c486452aabb4638182739891757799c974394406048c42aa4) R51 8 2 1 3 (by decide) p52_2 u52 (by decide)
def r52_6 : Digits := (encodedSized 16 4 65 0x27b859b160136b60200176532858c2410461a4c614b2ca3a903b7205955ab2271)
theorem p52_6 : PowerClaim 13 F R51 6 r52_6 := by
  exact mulStep 13 F r52_3 r52_3 r52_6 (encodedSized 16 3 64 0xa049386536b553a2bb4b0881952ab27cc31c61642974918189a497aa6b633b32) R51 8 3 3 6 (by decide) p52_3 p52_3 (by decide)
def r52_12 : Digits := (encodedSized 16 4 65 0x173635138b5472573c4bcc759553b7041340b51ab02ab0688a07b580c94313296)
theorem p52_12 : PowerClaim 13 F R51 12 r52_12 := by
  exact mulStep 13 F r52_6 r52_6 r52_12 (encodedSized 16 3 64 0x406596982665b32b7248a881c532b5c4632aa6679551b67a733684c9685b3071) R51 8 6 6 12 (by decide) p52_6 p52_6 (by decide)
theorem p52_13 : PowerClaim 13 F R51 13 R52 := by
  exact mulStep 13 F r52_12 R51 R52 (encodedSized 16 3 64 0x1193379136422728094b1573c1062c16b0a9c64314a1660c720a81154b639169) R51 8 12 1 13 (by decide) p52_12 u52 (by decide)
theorem frob52 : FrobClaim 13 F 52 R52 :=
  powerStepAt 13 F R51 R52 51 52 (by decide) frob51 p52_13
def R53 : Digits := (encodedSized 16 4 65 0xb0c18819b7744989c479b07c53c1463246b0033078a595c99cb703c1008b40850)
theorem u53 : PowerClaim 13 F R52 1 R52 := powOneStep 13 _ _
def r53_2 : Digits := (encodedSized 16 4 65 0x8b2a6b3441b8682c165734192b9c42a5774583379ab58774b071233580492c53c)
theorem p53_2 : PowerClaim 13 F R52 2 r53_2 := by
  exact mulStep 13 F R52 R52 r53_2 (encodedSized 16 3 64 0x101a0bb811ba8465335a7830908c00a325090106a6788a294261c77c9a7690cb) R52 8 1 1 2 (by decide) u53 u53 (by decide)
def r53_3 : Digits := (encodedSized 16 4 65 0x45c007998c5b79aa44884532037bc9cb33203251557521caa148ab09cb0828318)
theorem p53_3 : PowerClaim 13 F R52 3 r53_3 := by
  exact mulStep 13 F r53_2 R52 r53_3 (encodedSized 16 3 64 0x545557732aacb6c9c856c48a418c585611a54c327c9ba6207c49118775b43821) R52 8 2 1 3 (by decide) p53_2 u53 (by decide)
def r53_6 : Digits := (encodedSized 16 4 65 0x530a7761a62766c99885c7b9b3c503bb633c4261635139c8749cc37c78ab126b1)
theorem p53_6 : PowerClaim 13 F R52 6 r53_6 := by
  exact mulStep 13 F r53_3 r53_3 r53_6 (encodedSized 16 3 64 0x364a4058b973800a4124b36a88aba67a37abcb3c2506070830c236b737b97ca3) R52 8 3 3 6 (by decide) p53_3 p53_3 (by decide)
def r53_12 : Digits := (encodedSized 16 4 65 0x3ca25aab9b6653b4033bb085a64072c7274432261b5053302214779b65187b625)
theorem p53_12 : PowerClaim 13 F R52 12 r53_12 := by
  exact mulStep 13 F r53_6 r53_6 r53_12 (encodedSized 16 3 64 0xcb988926037a97b669832bc1cc478455451aacaba36477108a489c490b92a556) R52 8 6 6 12 (by decide) p53_6 p53_6 (by decide)
theorem p53_13 : PowerClaim 13 F R52 13 R53 := by
  exact mulStep 13 F r53_12 R52 R53 (encodedSized 16 3 64 0xa58c79c8bb874888647539114198213998309c26553b7b3809621488884a1193) R52 8 12 1 13 (by decide) p53_12 u53 (by decide)
theorem frob53 : FrobClaim 13 F 53 R53 :=
  powerStepAt 13 F R52 R53 52 53 (by decide) frob52 p53_13
def R54 : Digits := (encodedSized 16 4 65 0x7c19198bca40587a967282c89114a342bc9ac2570c82127365598079424154b14)
theorem u54 : PowerClaim 13 F R53 1 R53 := powOneStep 13 _ _
def r54_2 : Digits := (encodedSized 16 4 65 0xb532985bb4ca9b702b1058bc064a22059b738a51caa6216c7985b73a834b513a6)
theorem p54_2 : PowerClaim 13 F R53 2 r54_2 := by
  exact mulStep 13 F R53 R53 r54_2 (encodedSized 16 3 64 0x4b9084b255850065988a752b59371b6c62b6a32579aa9732879c48a081c76999) R53 8 1 1 2 (by decide) u54 u54 (by decide)
def r54_3 : Digits := (encodedSized 16 4 65 0x63682c93a3c990c26b759238c5719a552c69a9bac95987c924b70783614973018)
theorem p54_3 : PowerClaim 13 F R53 3 r54_3 := by
  exact mulStep 13 F r54_2 R53 r54_3 (encodedSized 16 3 64 0x416452208555376b26499195b5c6c63c8416319ca866a0ca4a0b2b751519ac7c) R53 8 2 1 3 (by decide) p54_2 u54 (by decide)
def r54_6 : Digits := (encodedSized 16 4 65 0x4bc77179aa0a538152c11a922a8aab503cc31558aa85083828753aa1a947a8086)
theorem p54_6 : PowerClaim 13 F R53 6 r54_6 := by
  exact mulStep 13 F r54_3 r54_3 r54_6 (encodedSized 16 3 64 0xa54214b52119866046964cc717020a2625a374bc989c4291649c8623b3041074) R53 8 3 3 6 (by decide) p54_3 p54_3 (by decide)
def r54_12 : Digits := (encodedSized 16 4 65 0xac2542cc1418a494c864a523b79914464a1b2730934591b7814abbc74c9b25198)
theorem p54_12 : PowerClaim 13 F R53 12 r54_12 := by
  exact mulStep 13 F r54_6 r54_6 r54_12 (encodedSized 16 3 64 0x32b17b43776b08b18b3385a6483b1772a575c26ca82917725590324691655c8a) R53 8 6 6 12 (by decide) p54_6 p54_6 (by decide)
theorem p54_13 : PowerClaim 13 F R53 13 R54 := by
  exact mulStep 13 F r54_12 R53 R54 (encodedSized 16 3 64 0x6cc0b7c1a5462bc2caa2891947cb03b1a6c6a5bc4cc507337362443889307996) R53 8 12 1 13 (by decide) p54_12 u54 (by decide)
theorem frob54 : FrobClaim 13 F 54 R54 :=
  powerStepAt 13 F R53 R54 53 54 (by decide) frob53 p54_13
def R55 : Digits := (encodedSized 16 4 65 0x38570913642031ab34c4a1288b9a9bc51bb0351572483aa1a724c5bc63a76c80a)
theorem u55 : PowerClaim 13 F R54 1 R54 := powOneStep 13 _ _
def r55_2 : Digits := (encodedSized 16 4 65 0xb067978aaa9626223702c31c8b85317cac5cc1bb72b50509161c982613878b543)
theorem p55_2 : PowerClaim 13 F R54 2 r55_2 := by
  exact mulStep 13 F R54 R54 r55_2 (encodedSized 16 3 64 0xa72a36910932043738637343ca4a0cca5307ab2a373551b2481b8c4ab0a40870) R54 8 1 1 2 (by decide) u55 u55 (by decide)
def r55_3 : Digits := (encodedSized 16 3 64 0x775c10242739344848720cc980404a5181309010c57a38873130ba5952a92a76)
theorem p55_3 : PowerClaim 13 F R54 3 r55_3 := by
  exact mulStep 13 F r55_2 R54 r55_3 (encodedSized 16 3 64 0xc92687506c505c1799b62698a8725a2c796a8908a705841c49b715a8aa0bb014) R54 8 2 1 3 (by decide) p55_2 u55 (by decide)
def r55_6 : Digits := (encodedSized 16 4 65 0xa64131365b9840b12ca6248a0779962c981a3b39b112a52165613b57a800372a5)
theorem p55_6 : PowerClaim 13 F R54 6 r55_6 := by
  exact mulStep 13 F r55_3 r55_3 r55_6 (encodedSized 16 3 62 0xa2b4c2753a37c91c21a51b84c89972bb17117a160b0cb0cc74952820131cbc) R54 7 3 3 6 (by decide) p55_3 p55_3 (by decide)
def r55_12 : Digits := (encodedSized 16 4 65 0x188cc412710c79c394035c349c769061094b798a387b58cab8265b889445414b5)
theorem p55_12 : PowerClaim 13 F R54 12 r55_12 := by
  exact mulStep 13 F r55_6 r55_6 r55_12 (encodedSized 16 3 64 0x95cb921748c7b5b4132381a429088c83a3c825c9245c5a94531b8536a3c936a9) R54 8 6 6 12 (by decide) p55_6 p55_6 (by decide)
theorem p55_13 : PowerClaim 13 F R54 13 R55 := by
  exact mulStep 13 F r55_12 R54 R55 (encodedSized 16 3 64 0x761841b27b59983c91aa7492aaab3b5a74963bca904cc45b89c953604b62138b) R54 8 12 1 13 (by decide) p55_12 u55 (by decide)
theorem frob55 : FrobClaim 13 F 55 R55 :=
  powerStepAt 13 F R54 R55 54 55 (by decide) frob54 p55_13
def R56 : Digits := (encodedSized 16 4 65 0xb5c38c924342176177b980b5005445371434b5979851a5054aa082706846a9506)
theorem u56 : PowerClaim 13 F R55 1 R55 := powOneStep 13 _ _
def r56_2 : Digits := (encodedSized 16 4 65 0x46070c27c866320640452238c40679869c79b036125c316096951b9c2224b0136)
theorem p56_2 : PowerClaim 13 F R55 2 r56_2 := by
  exact mulStep 13 F R55 R55 r56_2 (encodedSized 16 3 64 0x9b0c63037a56c9a9777332a9229a67b4284558064a1a70b9a082b7793a36bc12) R55 8 1 1 2 (by decide) u56 u56 (by decide)
def r56_3 : Digits := (encodedSized 16 4 65 0x444a12c5870a86a6546c6150b9b9172c800462b684c720831a23b88ca68788305)
theorem p56_3 : PowerClaim 13 F R55 3 r56_3 := by
  exact mulStep 13 F r56_2 R55 r56_3 (encodedSized 16 3 64 0xc5629564278990a3bb8152b1a99618726012b84a4a3283c402261c06798856a2) R55 8 2 1 3 (by decide) p56_2 u56 (by decide)
def r56_6 : Digits := (encodedSized 16 4 65 0xcbc3c43a651c54bb72161841133c5c90881c3899a7224506c9b0ba1711c2ba006)
theorem p56_6 : PowerClaim 13 F R55 6 r56_6 := by
  exact mulStep 13 F r56_3 r56_3 r56_6 (encodedSized 16 3 64 0x3b09b87a663876c6921284839041b81a2b7a10cc5886b396801c413c772cb764) R55 8 3 3 6 (by decide) p56_3 p56_3 (by decide)
def r56_12 : Digits := (encodedSized 16 4 65 0x9a060b85050c8716479c2c2082073a3bb08ac2aa8070ba9137b342629602764ac)
theorem p56_12 : PowerClaim 13 F R55 12 r56_12 := by
  exact mulStep 13 F r56_6 r56_6 r56_12 (encodedSized 16 3 64 0x1a2871b191381987332bacb9090b061a4983049ca20c077815b6802162840903) R55 8 6 6 12 (by decide) p56_6 p56_6 (by decide)
theorem p56_13 : PowerClaim 13 F R55 13 R56 := by
  exact mulStep 13 F r56_12 R55 R56 (encodedSized 16 3 64 0x14799872b1cb7168c701a59c914203706a1529742a0495b14a80a0369a57713b) R55 8 12 1 13 (by decide) p56_12 u56 (by decide)
theorem frob56 : FrobClaim 13 F 56 R56 :=
  powerStepAt 13 F R55 R56 55 56 (by decide) frob55 p56_13
def R57 : Digits := (encodedSized 16 4 65 0x502a6c3480a2b06c15aa3a718a3804044a54800b8c576628782b31344b4a7551c)
theorem u57 : PowerClaim 13 F R56 1 R56 := powOneStep 13 _ _
def r57_2 : Digits := (encodedSized 16 4 65 0x93c88cba2501525b88850699767396436006b65b38210466c6b1215279641c313)
theorem p57_2 : PowerClaim 13 F R56 2 r57_2 := by
  exact mulStep 13 F R56 R56 r57_2 (encodedSized 16 3 64 0x445368bb199b9a46332458ca4a5b94b8c590a02b692017420b02913196469b29) R56 8 1 1 2 (by decide) u57 u57 (by decide)
def r57_3 : Digits := (encodedSized 16 4 65 0x274b422a6b12556b82974896594196bba78262935b6935c388ba4caa093592c62)
theorem p57_3 : PowerClaim 13 F R56 3 r57_3 := by
  exact mulStep 13 F r57_2 R56 r57_3 (encodedSized 16 3 64 0x895b33941942573a16967b52c1967c356c366c6629852a1b078c1ab319b32132) R56 8 2 1 3 (by decide) p57_2 u57 (by decide)
def r57_6 : Digits := (encodedSized 16 4 65 0x97972ca7aac9c32b60b38640c342651a63b633c9b6c3c09bc14bca2641259c184)
theorem p57_6 : PowerClaim 13 F R56 6 r57_6 := by
  exact mulStep 13 F r57_3 r57_3 r57_6 (encodedSized 16 3 64 0x404b27c7ca9038286849c16766a519b22c8abb00b760ac259882205923513220) R56 8 3 3 6 (by decide) p57_3 p57_3 (by decide)
def r57_12 : Digits := (encodedSized 16 4 65 0xa4b46ab934b174bac7b0a04c9c6c969aaa80877c2489371235673b47a206a87b7)
theorem p57_12 : PowerClaim 13 F R56 12 r57_12 := by
  exact mulStep 13 F r57_6 r57_6 r57_12 (encodedSized 16 3 64 0x31c3ac9471c5c1172a7a94c5200c48a610245033481720aa0baa5ab058c2c116) R56 8 6 6 12 (by decide) p57_6 p57_6 (by decide)
theorem p57_13 : PowerClaim 13 F R56 13 R57 := by
  exact mulStep 13 F r57_12 R56 R57 (encodedSized 16 3 64 0x6074c36cb39ccc78b801b96203831c457863981c6214138535ba59c6c87c7947) R56 8 12 1 13 (by decide) p57_12 u57 (by decide)
theorem frob57 : FrobClaim 13 F 57 R57 :=
  powerStepAt 13 F R56 R57 56 57 (by decide) frob56 p57_13
def R58 : Digits := (encodedSized 16 4 65 0x35994a3c2c970b1649bcb37b7a65caa57141157b3388181b4319530a85a13c39c)
theorem u58 : PowerClaim 13 F R57 1 R57 := powOneStep 13 _ _
def r58_2 : Digits := (encodedSized 16 4 65 0x5528c9176c6a8c6a899709b923469409c4556416874969966b1ab034a31b22052)
theorem p58_2 : PowerClaim 13 F R57 2 r58_2 := by
  exact mulStep 13 F R57 R57 r58_2 (encodedSized 16 3 64 0xc7945359885c25313287b9ab242724159a6ab1ba71994a00286a3bb2489ba038) R57 8 1 1 2 (by decide) u58 u58 (by decide)
def r58_3 : Digits := (encodedSized 16 4 65 0x916989013a8737a02351957b96ca2371142608c4b5595a11b1a7ba167ca5839a2)
theorem p58_3 : PowerClaim 13 F R57 3 r58_3 := by
  exact mulStep 13 F r58_2 R57 r58_3 (encodedSized 16 3 64 0xc636c5bb0269300161613855b55a61cbc9a15221c20b43b321b538119447c496) R57 8 2 1 3 (by decide) p58_2 u58 (by decide)
def r58_6 : Digits := (encodedSized 16 4 65 0x8243568b0017bba98373969c464c14a57361339050239779009866669038a3786)
theorem p58_6 : PowerClaim 13 F R57 6 r58_6 := by
  exact mulStep 13 F r58_3 r58_3 r58_6 (encodedSized 16 3 64 0x3a3a954432621814a298b06123b43bc7016ac6b4507ba6b64b49248b23101123) R57 8 3 3 6 (by decide) p58_3 p58_3 (by decide)
def r58_12 : Digits := (encodedSized 16 4 65 0x1b547191749c528292c21c732a4a71675637782b5138a37bb30aa619ab7530192)
theorem p58_12 : PowerClaim 13 F R57 12 r58_12 := by
  exact mulStep 13 F r58_6 r58_6 r58_12 (encodedSized 16 3 64 0xc02a6a8105a3445543c14323023833545967b6a50797830b1602a0932c205311) R57 8 6 6 12 (by decide) p58_6 p58_6 (by decide)
theorem p58_13 : PowerClaim 13 F R57 13 R58 := by
  exact mulStep 13 F r58_12 R57 R58 (encodedSized 16 3 64 0x5791245360c618a76911ca12ca68b6282447799466925c30b126472433b647a8) R57 8 12 1 13 (by decide) p58_12 u58 (by decide)
theorem frob58 : FrobClaim 13 F 58 R58 :=
  powerStepAt 13 F R57 R58 57 58 (by decide) frob57 p58_13
def R59 : Digits := (encodedSized 16 4 65 0xa2b57a6810684825c606a42413c64311a53b52a6b493a90c5a182aa40710c6ab3)
theorem u59 : PowerClaim 13 F R58 1 R58 := powOneStep 13 _ _
def r59_2 : Digits := (encodedSized 16 4 65 0x904b486c358a6c4b9aa154b6a46c0c69c2b4b6cc7b532604575328ba927a63068)
theorem p59_2 : PowerClaim 13 F R58 2 r59_2 := by
  exact mulStep 13 F R58 R58 r59_2 (encodedSized 16 3 64 0x96764cc788553074286b0171c373a987651cc9912b4011ac7a4422383831a034) R58 8 1 1 2 (by decide) u59 u59 (by decide)
def r59_3 : Digits := (encodedSized 16 4 65 0xab741666635c0b5b2b255640979a3a66231786705731948a0a28896672b07aacc)
theorem p59_3 : PowerClaim 13 F R58 3 r59_3 := by
  exact mulStep 13 F r59_2 R58 r59_3 (encodedSized 16 3 64 0x1cac7921133404c0bb201a7817c39894734921476c5c405904c99aa671629434) R58 8 2 1 3 (by decide) p59_2 u59 (by decide)
def r59_6 : Digits := (encodedSized 16 4 65 0x1c7a418aca6ca2801029383c42a7b8a38a33693c42a32635cac62a179298a2659)
theorem p59_6 : PowerClaim 13 F R58 6 r59_6 := by
  exact mulStep 13 F r59_3 r59_3 r59_6 (encodedSized 16 3 64 0x9132b7a2ca1c897370b4986b2878b224b545226a37287556bb0501139028a23c) R58 8 3 3 6 (by decide) p59_3 p59_3 (by decide)
def r59_12 : Digits := (encodedSized 16 4 65 0x9005c3171ccc57043692458cc638431c2409a595b110442a12c0337171868a383)
theorem p59_12 : PowerClaim 13 F R58 12 r59_12 := by
  exact mulStep 13 F r59_6 r59_6 r59_12 (encodedSized 16 3 64 0x1414905aa53789c48059156a710c32b76c29613b009088786865b98ac4051470) R58 8 6 6 12 (by decide) p59_6 p59_6 (by decide)
theorem p59_13 : PowerClaim 13 F R58 13 R59 := by
  exact mulStep 13 F r59_12 R58 R59 (encodedSized 16 3 64 0x1cb68acc006c0c8a978442c0b3b37986336b71376bb2b579a045ca59c27bca89) R58 8 12 1 13 (by decide) p59_12 u59 (by decide)
theorem frob59 : FrobClaim 13 F 59 R59 :=
  powerStepAt 13 F R58 R59 58 59 (by decide) frob58 p59_13
def R60 : Digits := (encodedSized 16 4 65 0x3a9bac3b2525870b9b4c838a0c7b12ba153484c3895a8100010535cc1b381081a)
theorem u60 : PowerClaim 13 F R59 1 R59 := powOneStep 13 _ _
def r60_2 : Digits := (encodedSized 16 4 65 0x3532c151273420ac3c74a29675c7b2b63b30b4118c1b25c254851884c19388b3a)
theorem p60_2 : PowerClaim 13 F R59 2 r60_2 := by
  exact mulStep 13 F R59 R59 r60_2 (encodedSized 16 3 64 0x934bab879168cbb214505385991083bb32b54354c815583119385a6717269328) R59 8 1 1 2 (by decide) u60 u60 (by decide)
def r60_3 : Digits := (encodedSized 16 4 65 0x660a1367a01935768a1b588a40a367c3010c9a73c10323ca3c0c9a9954b9c5929)
theorem p60_3 : PowerClaim 13 F R59 3 r60_3 := by
  exact mulStep 13 F r60_2 R59 r60_3 (encodedSized 16 3 64 0x42bc8c9896a414ab376425283bc24163c83716b0856784667a6152c93a0c9581) R59 8 2 1 3 (by decide) p60_2 u60 (by decide)
def r60_6 : Digits := (encodedSized 16 4 65 0x7a5b65987170a29b76017a2828266b2ac8c98933ccbb2334a2bc5279b00576498)
theorem p60_6 : PowerClaim 13 F R59 6 r60_6 := by
  exact mulStep 13 F r60_3 r60_3 r60_6 (encodedSized 16 3 64 0xa26c6095a9661a808950744427912cb5b238238552bb5cb939c199257a68a501) R59 8 3 3 6 (by decide) p60_3 p60_3 (by decide)
def r60_12 : Digits := (encodedSized 16 4 65 0x90aa6a66c4c44ba3675cba427353b7708b91680b1c636258c35cbab550ba57976)
theorem p60_12 : PowerClaim 13 F R59 12 r60_12 := by
  exact mulStep 13 F r60_6 r60_6 r60_12 (encodedSized 16 3 64 0xa528907259835c541684a4579c2622b0cb8b41c657948542470c64bc64220b24) R59 8 6 6 12 (by decide) p60_6 p60_6 (by decide)
theorem p60_13 : PowerClaim 13 F R59 13 R60 := by
  exact mulStep 13 F r60_12 R59 R60 (encodedSized 16 3 64 0xcca263258050a38c9aa49777c9151b5572506686c5145975cc7c87400c451891) R59 8 12 1 13 (by decide) p60_12 u60 (by decide)
theorem frob60 : FrobClaim 13 F 60 R60 :=
  powerStepAt 13 F R59 R60 59 60 (by decide) frob59 p60_13
def R61 : Digits := (encodedSized 16 4 65 0x2376329b18a6976689945097703624b5a6678aa695ba428016823c08778161937)
theorem u61 : PowerClaim 13 F R60 1 R60 := powOneStep 13 _ _
def r61_2 : Digits := (encodedSized 16 4 65 0x93b156365265863751b737c6b28799a0a0989820963a774143c4351288498663b)
theorem p61_2 : PowerClaim 13 F R60 2 r61_2 := by
  exact mulStep 13 F R60 R60 r61_2 (encodedSized 16 3 64 0x9a241680c69c1798b990c6b6aa8a043a9885894152651452b0c629b361633c53) R60 8 1 1 2 (by decide) u61 u61 (by decide)
def r61_3 : Digits := (encodedSized 16 4 65 0x72cbab7805c89264326c19ac0677743aaa15c60cb558528a2b3976a98366a2893)
theorem p61_3 : PowerClaim 13 F R60 3 r61_3 := by
  exact mulStep 13 F r61_2 R60 r61_3 (encodedSized 16 3 64 0x118392496a62787185769379ca803b07a1abc70951009c75752ba63a63012672) R60 8 2 1 3 (by decide) p61_2 u61 (by decide)
def r61_6 : Digits := (encodedSized 16 4 65 0x34cccc77046692917b9541a9803639390443131cc6b61093c75017bb601b123c7)
theorem p61_6 : PowerClaim 13 F R60 6 r61_6 := by
  exact mulStep 13 F r61_3 r61_3 r61_6 (encodedSized 16 3 64 0xaa8a50c91a860b6967b303343a93bb856ba85923caa6c3a367c687b49c32694a) R60 8 3 3 6 (by decide) p61_3 p61_3 (by decide)
def r61_12 : Digits := (encodedSized 16 4 65 0x2902634b1548252812c89c402b06348069659242a6a4942450739c66c08a29a35)
theorem p61_12 : PowerClaim 13 F R60 12 r61_12 := by
  exact mulStep 13 F r61_6 r61_6 r61_12 (encodedSized 16 3 64 0x90654071972a1c7a525134582b14c050c0a02399379b502a4c729361238155bc) R60 8 6 6 12 (by decide) p61_6 p61_6 (by decide)
theorem p61_13 : PowerClaim 13 F R60 13 R61 := by
  exact mulStep 13 F r61_12 R60 R61 (encodedSized 16 3 64 0x65195a242a9a31bb0556c49a959142635ab8cb75703a4a898c64b57172449087) R60 8 12 1 13 (by decide) p61_12 u61 (by decide)
theorem frob61 : FrobClaim 13 F 61 R61 :=
  powerStepAt 13 F R60 R61 60 61 (by decide) frob60 p61_13
def R62 : Digits := (encodedSized 16 4 65 0x328bb237945c071602520817054670341674123655a420330b268bc1348359801)
theorem u62 : PowerClaim 13 F R61 1 R61 := powOneStep 13 _ _
def r62_2 : Digits := (encodedSized 16 4 65 0x89b092a9bb8784b4c74448a9a2569c357608476ba6403487741c356c50c51128c)
theorem p62_2 : PowerClaim 13 F R61 2 r62_2 := by
  exact mulStep 13 F R61 R61 r62_2 (encodedSized 16 3 64 0x4aaa158632020b73b297bb02801715ac0a65b8b7795ac2a2aa3a227a4bbb6ac3) R61 8 1 1 2 (by decide) u62 u62 (by decide)
def r62_3 : Digits := (encodedSized 16 4 65 0x536530c5a699cbbc4a52971c7c56b6ca6812c44933545354425968c8187b27514)
theorem p62_3 : PowerClaim 13 F R61 3 r62_3 := by
  exact mulStep 13 F r62_2 R61 r62_3 (encodedSized 16 3 64 0x380c471b6b007a96ca8281cab8449b6b74b3a5c5b09504a329489627c567032a) R61 8 2 1 3 (by decide) p62_2 u62 (by decide)
def r62_6 : Digits := (encodedSized 16 4 65 0x6c6481a44529cc3a179c4cb911b90a977b3530c2077065c6c7249324469cb6814)
theorem p62_6 : PowerClaim 13 F R61 6 r62_6 := by
  exact mulStep 13 F r62_3 r62_3 r62_6 (encodedSized 16 3 64 0xcb43465293a71722b908431a290c98b92069c556b4639386220b644196b0b388) R61 8 3 3 6 (by decide) p62_3 p62_3 (by decide)
def r62_12 : Digits := (encodedSized 16 4 65 0xa394b19a2461175a1a11564901a4220835b00cc80bb90120064680626559797a5)
theorem p62_12 : PowerClaim 13 F R61 12 r62_12 := by
  exact mulStep 13 F r62_6 r62_6 r62_12 (encodedSized 16 3 64 0xa976908188b411592998b0a52bc958852933ba17c0303a57ac69a7bc75731213) R61 8 6 6 12 (by decide) p62_6 p62_6 (by decide)
theorem p62_13 : PowerClaim 13 F R61 13 R62 := by
  exact mulStep 13 F r62_12 R61 R62 (encodedSized 16 3 64 0x70063c7b45045b680b13395a97accb090562b6b9ca55360c26c050cca99a6241) R61 8 12 1 13 (by decide) p62_12 u62 (by decide)
theorem frob62 : FrobClaim 13 F 62 R62 :=
  powerStepAt 13 F R61 R62 61 62 (by decide) frob61 p62_13
def R63 : Digits := (encodedSized 16 3 64 0x6a326b77446707a70471964b87b11a99481366c82132c3cab597044c4ac89a59)
theorem u63 : PowerClaim 13 F R62 1 R62 := powOneStep 13 _ _
def r63_2 : Digits := (encodedSized 16 4 65 0xa857a4ca8476665c7a400a5922b595b15211b3915bb6265c8245608071b27b117)
theorem p63_2 : PowerClaim 13 F R62 2 r63_2 := by
  exact mulStep 13 F R62 R62 r63_2 (encodedSized 16 3 64 0x9123749b2777396669c819392c4515944c68c1606b0220399a11653597303929) R62 8 1 1 2 (by decide) u63 u63 (by decide)
def r63_3 : Digits := (encodedSized 16 4 65 0xb3875c13b3acc764a368612bc43ca528978b6913779bca1232a070c36a74c46b8)
theorem p63_3 : PowerClaim 13 F R62 3 r63_3 := by
  exact mulStep 13 F r63_2 R62 r63_3 (encodedSized 16 3 64 0x4339a618bb05746c191509314c98c9835180a7549a0aa0c32a3c2a6181162b18) R62 8 2 1 3 (by decide) p63_2 u63 (by decide)
def r63_6 : Digits := (encodedSized 16 4 65 0xc737a280b0aa889860a486c9aacac4386902721220b7b8778a36c270a3684c51b)
theorem p63_6 : PowerClaim 13 F R62 6 r63_6 := by
  exact mulStep 13 F r63_3 r63_3 r63_6 (encodedSized 16 3 64 0x4c1366323593c3b86657402c13308cb72c534860058bb4cb3310ca35b639b055) R62 8 3 3 6 (by decide) p63_3 p63_3 (by decide)
def r63_12 : Digits := (encodedSized 16 4 65 0x595325970a30c4aa407a911362c1245795065c979c10c9337751bc9c4522cc216)
theorem p63_12 : PowerClaim 13 F R62 12 r63_12 := by
  exact mulStep 13 F r63_6 r63_6 r63_12 (encodedSized 16 3 64 0x159a0c7bb41402ac98068867016879c292c5184284bc390791b62c6ba4b787c3) R62 8 6 6 12 (by decide) p63_6 p63_6 (by decide)
theorem p63_13 : PowerClaim 13 F R62 13 R63 := by
  exact mulStep 13 F r63_12 R62 R63 (encodedSized 16 3 64 0x2a560477a04c30b41443559b284269a383362ab59b1ca581374b1321c43ba13b) R62 8 12 1 13 (by decide) p63_12 u63 (by decide)
theorem frob63 : FrobClaim 13 F 63 R63 :=
  powerStepAt 13 F R62 R63 62 63 (by decide) frob62 p63_13
def R64 : Digits := (encodedSized 16 4 65 0xab0422785837510cbbb7167751274029462ac8c6888acb77451659b2330697046)
theorem u64 : PowerClaim 13 F R63 1 R63 := powOneStep 13 _ _
def r64_2 : Digits := (encodedSized 16 4 65 0x6a23cb819974808b42840c81ac37352692b0ca769273a11023b76ba8b5538863a)
theorem p64_2 : PowerClaim 13 F R63 2 r64_2 := by
  exact mulStep 13 F R63 R63 r64_2 (encodedSized 16 3 62 0xab4c22a3918c2006158471005aa651baa8835426c04a760ba8bc1722b583c4) R63 7 1 1 2 (by decide) u64 u64 (by decide)
def r64_3 : Digits := (encodedSized 16 4 65 0x7384c5834b6a3652b38a3c59ca6ac24835a90a664a3942c3910ab197b67363529)
theorem p64_3 : PowerClaim 13 F R63 3 r64_3 := by
  exact mulStep 13 F r64_2 R63 r64_3 (encodedSized 16 3 63 0xabbb7895b0b77b2c541bc1aa424059a20460a81a62c211c88b3a50396242b12) R63 8 2 1 3 (by decide) p64_2 u64 (by decide)
def r64_6 : Digits := (encodedSized 16 4 65 0x99142571806660cb5088816659234544b812492788353445679c9736075ba70bb)
theorem p64_6 : PowerClaim 13 F R63 6 r64_6 := by
  exact mulStep 13 F r64_3 r64_3 r64_6 (encodedSized 16 3 64 0xab2719a708522a0032595901c9ab401a9c4b5c880bb863c9807567963c6cb10c) R63 8 3 3 6 (by decide) p64_3 p64_3 (by decide)
def r64_12 : Digits := (encodedSized 16 4 65 0x2858b986ca15429b4b91826c939016a0918b0615ca959302324b10979c1b32749)
theorem p64_12 : PowerClaim 13 F R63 12 r64_12 := by
  exact mulStep 13 F r64_6 r64_6 r64_12 (encodedSized 16 3 64 0x3bc73095bbc11177274a3c21a6473a7110c836289cc4593137012437260b5221) R63 8 6 6 12 (by decide) p64_6 p64_6 (by decide)
theorem p64_13 : PowerClaim 13 F R63 13 R64 := by
  exact mulStep 13 F r64_12 R63 R64 (encodedSized 16 3 63 0xca62125a11b5cb67117cca661c6b9289bcc809560b73b99a14a97c30417365b) R63 8 12 1 13 (by decide) p64_12 u64 (by decide)
theorem frob64 : FrobClaim 13 F 64 R64 :=
  powerStepAt 13 F R63 R64 63 64 (by decide) frob63 p64_13
def R65 : Digits := (Digits.leaf [0, 1])
theorem u65 : PowerClaim 13 F R64 1 R64 := powOneStep 13 _ _
def r65_2 : Digits := (encodedSized 16 4 65 0x8c6bb94b1a7cbaa33574426cb343633ccc8a7307127b2b5b8620154c585839a8c)
theorem p65_2 : PowerClaim 13 F R64 2 r65_2 := by
  exact mulStep 13 F R64 R64 r65_2 (encodedSized 16 3 64 0x91691c5a36b37873255193451a142b0528c5024736097c0c6224c93bc718a533) R64 8 1 1 2 (by decide) u65 u65 (by decide)
def r65_3 : Digits := (encodedSized 16 3 64 0x4cc74ab64771115ac064968c9a3a022c4708606831451125a054a26386a1abc9)
theorem p65_3 : PowerClaim 13 F R64 3 r65_3 := by
  exact mulStep 13 F r65_2 R64 r65_3 (encodedSized 16 3 64 0x2c6b576979a78c4974246233c651349770134223157343669320c382b0c24823) R64 8 2 1 3 (by decide) p65_2 u65 (by decide)
def r65_6 : Digits := (encodedSized 16 4 65 0x3ccb11b504ba4822114014486615c0c5441abb7aa617c11951763328976b6a689)
theorem p65_6 : PowerClaim 13 F R64 6 r65_6 := by
  exact mulStep 13 F r65_3 r65_3 r65_6 (encodedSized 16 3 62 0x3a44393909026b415021964450413608c8261664c0c174438c656ba5742379) R64 7 3 3 6 (by decide) p65_3 p65_3 (by decide)
def r65_12 : Digits := (encodedSized 16 4 65 0xc5c7c61ac12cb04764103a4b2cb9913bc0a1220a2606a27b978103a946ca67856)
theorem p65_12 : PowerClaim 13 F R64 12 r65_12 := by
  exact mulStep 13 F r65_6 r65_6 r65_12 (encodedSized 16 3 64 0x9965b45890343b824079878939c0a1897b57ca4022a5635a12302bbc3c76aa3b) R64 8 6 6 12 (by decide) p65_6 p65_6 (by decide)
theorem p65_13 : PowerClaim 13 F R64 13 R65 := by
  exact mulStep 13 F r65_12 R64 R65 (encodedSized 16 3 64 0x350bb2c4ac1719099bc6b77a8b50138b4531ba4523a37081c8a738b9a4aa732b) R64 8 12 1 13 (by decide) p65_12 u65 (by decide)
theorem frob65 : FrobClaim 13 F 65 R65 :=
  powerStepAt 13 F R64 R65 64 65 (by decide) frob64 p65_13
theorem coprime1 : FrobCoprime 13 F 1 := by
  refine ⟨coprimeStep 13 1 F R1 (encodedSized 16 1 14 0x100000000000c0) (encodedSized 16 3 63 0xb148b575b13b3332cac31c36290ac8362336143c164124c0ab46b793a42bbc2) (encoded 16 1 0xb2114361328) (encoded 32 4 0x196c3a1119c1d255da50c0f0245cf6d6563d579bb678ab23173a328464c9d2e3a45f1834d7309ae034090248000005) (encoded 8 1 0x208202780) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 13 F 5 := by
  refine ⟨coprimeStep 13 5 F R5 (encodedSized 16 4 65 0x6862c34912730980709199361801b644630c9942b89483c974915a19141ca3953) (encodedSized 16 4 65 0x19a690a5732b2266a124bca732796527630298647b08ba55c016770c44a5ab192) (encoded 16 3 0x6741ab154056836311823c7a493834a8135647755c235bb06799540b693c038c) (encoded 64 4 0x400001400c00021c70000000c00001c128d08f0d23cb60b68238e19800a25300f54614d18cb9e2820d90e60021ce3475c036a51901344d51309d00f0164ce48b28700c01000000200000300000000030010c0020030000000000060820c7) (encoded 32 4 0x840118403014e00008518c0913c000000000000000000000000000200000000000000000008800000012000001000000000280800000000060100a63006d6010b01a09014001810038568089c000000) frob5 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 13 F 13 := by
  refine ⟨coprimeStep 13 13 F R13 (encodedSized 16 4 65 0xb8a857784b4c921260c1897433b33b980ab4bb641a68a3179642b0a1650b5b4a1) (encodedSized 16 4 65 0xc731266a91c42b54bc608283b19908833613791019c599bb8ca81962a02c5cb11) (encoded 16 3 0x2387b7a74abc7b865916241542239c19067602528437a8984431406b11828630) (encoded 32 4 0x220c00000022312000000000400800004cbb2a52d280d158000308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000820) (encoded 64 5 0xa30c1800000830c70c000000310918400c00200a0c52000000000000010000001140004c460b70575164b25445c7621d75cc88e1e18d65d721a51f9655db896cd18569e076354e69f66459655791889955549c3d358a452050206391188100000) frob13 (by decide) (by decide)⟩
theorem certified : (asPoly 13 F.flat).Monic ∧ Irreducible (asPoly 13 F.flat) ∧
    (asPoly 13 F.flat).natDegree = 65 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  apply certifyPackedFactor 13 F 65 (by decide) (by decide) (by decide) R65 frob65 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 32 at hle
  change d ∣ 65 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he13 : d = 13
  · subst d; exact coprime13
  interval_cases d <;> norm_num at *
end Factor140

namespace Factor141
def F : Digits := (encodedSized 2 4 75 0x7670000076707600767)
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
def R7 : Digits := (encodedSized 2 4 66 0x2d9c1d80188810114)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 55 0x6a284045dc585c) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 68 0xbafc7a806aa840454)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 57 0x1b4f94152ad392c) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 72 0xbe2274506022404540)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 61 0x1b53a61707601170) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 74 0x26a64e87cfafc81bc34)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 69 0x1b5518cc3f4033b03c) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 63 0x5e1a5e41fe1a0000)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 73 0x1afb001afb1ae0554b0) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 65 0x16e80000000000000)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 51 0x6d52c00000000) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 73 0x1b4fffffe4b01b554e3)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 55 0x6d3fffff92c06d) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 73 0x1563333326501577625)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 71 0x716666661700711160) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 73 0x106b7b7b6b10107a6b1)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 71 0x6ce7e7e78b006c8ce0) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 73 0x116ccb7cda10117cda1)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 71 0x6a2f512f3b006a42e0) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 74 0x29078f3cdaf0293cdaf)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 71 0x6a457e143b006a28a2) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 74 0x262b740fd6fcd5f859d)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 73 0x1b2413e3cd915e2a998) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 73 0x1b5e715b31ebb5f5443)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 4 73 0x1afaa97fcc53d1c94c6) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 74 0x389b89ccd64cd6775f8)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 71 0x71660c3ee88ee8f99f) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 73 0x1c098d57db14c8908d6)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 73 0x1d819aa2982a1c971aa) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 74 0x2a102d9b842ba13048c)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 71 0x7600ceaa588e9ef8e8) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 72 0xae9de7fe23c4ef8ab9)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 73 0x1b383da2ee5ba9c03c3) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 74 0x34a5e69293fc754ea99)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 69 0x1b3f2bd91330fbc828) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 73 0x1f3d93a751b9cc9d255)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 73 0x1c430e132cbfd061e5c) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 74 0x3b913684e1826560d63)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 71 0x77c383c0b8c0c87e66) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 74 0x22fb28018b498ac0386)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 73 0x1d9db385134696544cd) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 73 0x117ca10107b006b6ca1)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 73 0x1a914514219135b1587) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 74 0x22ea100022fb4f6d942)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 71 0x6a45143b6a457e798d) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 71 0x6a4514512f512f3c9b)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 73 0x1a9143b01a91593a349) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 73 0x1217167175017512237)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 67 0x71101101610161766) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 70 0x303396a503a5039695)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 71 0x6b808c0ceb0ceb6080) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 72 0xc0cf1b87658765487e)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 65 0x1c2888203820383d9) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 74 0x2c3e0beccd87214892e)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 4 69 0x1c28882054aa963fbe) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 73 0x1573580daefd43bfce1)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 4 73 0x1b4884a0b34a1770987) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 74 0x2fa3b5468d3a576f11e)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 71 0x6ce78dc8da29f3ddc9) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 74 0x3289650fbcda76af791)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 73 0x1b5503f2bde69b7c197) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 69 0x1c7ac73f41540de10b)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 4 73 0x1c33b70a49f83dd51ae) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 73 0x1510878946454211652)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 63 0x7607af632d610111) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 74 0x32add78f889f143b0ac)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 71 0x6ce08633096ed10038) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 74 0x26725f28482a2dce67e)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 73 0x1c33adebc53bb8ac022) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 72 0xd9426bc40f0a4e4144)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 73 0x1afac45b10a9c001fb0) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 69 0x1c2e2c761c96819d9c)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 69 0x1c585ace15892db3b4) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 3 63 0x7600545142000202)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 63 0x7601617076067006) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 65 0x13400202284000404)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 3 51 0x76707600cec00) 7 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 67 0x7c10282a101010010)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 55 0x6bec6b808b0000) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 71 0x70b8208a1010100100)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 59 0x77c25bb33b00000) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 73 0x1352000e19d61716117)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 67 0x76016171d8033b011) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 74 0x26a4000026b82e2c22e)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 71 0x6bec00006bec760045) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 74 0x3284000436d432a1339)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 73 0x1afb00001afb1ae01af) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 69 0x17a284044da809a101)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 73 0x1c33b6ce12f3b0002c0) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 74 0x3c90e4a99d91d811535)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 3 63 0x6d536e03eee3033c) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 74 0x31b7afcd99a8d5c66d1)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 73 0x1debb35625054dcfe40) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 65 0x192b8a00018b8b8a0)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 73 0x1c2f826f08ac2f9e1db) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 74 0x2837d73b526f0654395)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 3 55 0x70c9cbe7e7e7e7) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 72 0x9bd824b764e87e91e4)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 73 0x1b22ad4f30fbd44bf47) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 74 0x369e4aab887f695f63e)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 69 0x1afb6c90550492c022) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 73 0x1c4ceeeed0b185d981c)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 73 0x1c59999e93a16b3f018) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 71 0x71a5e745b060171670)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 71 0x76066ae1fb6b9d1660) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 65 0x1afc1170076016170)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 67 0x7607c492b16177610) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 65 0x12114202020000002)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 3 55 0x71170760161776) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 66 0x382a1011100000004)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 3 55 0x6b808b00000000) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 68 0xc48ac440440000010)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 3 57 0x1d802e2c0000000) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 72 0xca8040440000000100)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 3 61 0x1c2e2c0000000000) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 3 64 0xca808a00ca81ca44)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 69 0x1c33ac2e2c0000002c) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 3 64 0xca44ca81ca440000)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 3 53 0x1c33ac2e3033b0) 7 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 65 0x18a00000000000000)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 3 53 0x1c33b000000000) 7 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 73 0x1532e5cb821cac54044)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 3 55 0x70b972e5bb2e2c) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 72 0xafb53e6d24e677a677)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 71 0x6ce12f3da2f3b06b01) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 72 0xe18d6c0c00ed60ed60)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 4 69 0x1b3f4043643c671ac7) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 73 0x1d916d80001c001c000)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 69 0x1d8045aa285c001c00) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 3 64 0xd916d9c101160000)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 4 71 0x76701c45dc582a0000) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 65 0x1d9c0000000000000)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 3 53 0x1c585c00000000) 7 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (Digits.leaf [0, 1])
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 3 55 0x76700000767076) 8 73 74 (by decide) frob73 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 73 0x16e8000016e816ffe91) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x9800000098009ff800) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 4 74 0x34136db6ef7eef49108) (Digits.leaf [1, 1, 0, 1]) (encoded 2 4 0xb6c0000020002000f6f) (encoded 2 3 0x6db6c000c0090000) frob2 (by decide) (by decide)⟩
theorem coprime37 : FrobCoprime 2 F 37 := by
  refine ⟨coprimeStep 2 37 F R37 (encodedSized 2 4 74 0x3289650fbcda76af793) (encodedSized 2 4 74 0x3fe30d229b6dd10b9b3) (encoded 2 4 0x1bfea35df721d54524c) (encoded 4 5 0x41a95800000000000000000000000000000000000000000000000000000000000000040) (encoded 8 5 0x120a20828844c20928140b65a6914516dc8e76e251a89a4632da91caa36996a24648a24d349029929a452451009008008) frob37 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 74 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 74 (by decide) (by decide) (by decide) R74 frob74 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 37 at hle
  change d ∣ 74 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he37 : d = 37
  · subst d; exact coprime37
  interval_cases d <;> norm_num at *
end Factor141
