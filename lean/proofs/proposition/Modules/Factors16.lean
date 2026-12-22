import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor46
def F : Digits := (encodedSized 8 3 43 0x63435c282560e27282560e27282560e3)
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
def R2 : Digits := (encodedSized 8 3 42 0x11181433a06664573a0666457380665a)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 2 22 0x200000)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf []) R1 6 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 8 3 42 0x1ca0a210da911d8d0da911d8d0da911c)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (Digits.leaf [1]) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [4, 3, 1, 4, 0, 6, 3]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 42 0x140366711692cab2956b1b582894906b)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 42 0xa488b68c648693aa946b5e8401334a6)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 41 0x44912e3ba9c9c2d9d0298bc62614b14) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 42 0x241230e38ecce454a752418d0a40318e)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 41 0x29654c4db2d2966903205e50278208a) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 42 0x16591254094a210b2931732646125649)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 41 0x2775666b4e41e1a59212c8b58913cb0) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 41 0x4b8430c10ad92715ba64f28197ab912) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 42 0x32688548963436960d2a71a5886ce558)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 42 0x1e502c41dad4b0736cd43b1b95ca0995)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 41 0x41234703a5c160f24eb491cdc82d5b6) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 42 0xd83482a7938a5b85611990c4e38e618)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 41 0x60f12185093a46b4c754d577080032d) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 42 0x2ac905ab45b54b8dd6edc0ca59cee14e)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 41 0x1d98d0966655267144544a3a8701245) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 41 0x3b4e46e6e571907546d32c8d24644d6) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 42 0x20913098ca12ab02b3ac10d926c73998)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 42 0xc474b2c3866b3242948653c49780058)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 41 0x1db36aa608515763526d22219a48330) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 41 0x58da48e38391362012a7a5814283a80)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 41 0x6520baa5419b538b6890218dba00400) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 42 0x2096a51265d4c319b720a9cd592cd14d)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 39 0x119acbb5212b9764cba23771ae516b) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 41 0x3672da9b73ca6b0b38001e6ab5a44a0) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 42 0x13573cde60ac70cd4c6996c0b21532aa)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 42 0xaa640f1cb1d422da92bb75c334c64d5)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 41 0x2c96668c710b06eed962d666e528383) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 42 0xc173459c609305256136ce176394325)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 41 0x4c9a48584385d408d90481aed561153) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 42 0x9cd508e5a445bc802e339a549193568)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 41 0x1908409cf63ad5597a6716c22ba42f6) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 41 0x445202429254685530eaabce61b1344) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 42 0x22011c4e553c6b042969bac016482d6d)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 42 0x32c323ad984d04d8356dae9c56aab619)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 41 0x460e624b8071ecae3730817298f6751) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 42 0x931c0ddceb1a9d94285d4929b2d1c0a)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 41 0x540e91ad282e344956d0550f0823288) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 41 0x379ba31c75906d2c94341349469ea5e)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 41 0x1a5c62a29885484919d764d1c682154) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 40 0xd5e6f3519b0ea94644b7305269a288) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 42 0x3236d08175cd92adc8d95622493553a4)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 42 0xac42741d047b50e355055165d088da3)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 41 0x225e8c989b26b5ae236268d04322c65) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 42 0x1a821b208f52750c020b4d4551da0b70)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 41 0x437588471e8d43ae45d8a540e83691d) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 41 0x1b8bc44d23a8566d2c429b19e0f114c)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 41 0x29a53415207b564d60a4702b12d9cd9) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 40 0x9ad90b09d3a226ac6ea64992c73cdb) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 42 0x182e61643add492ad659cdd0d4d6a4cb)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 42 0x2b174c483a0d4c84c34d78049ed2a5a1)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 41 0x1ce259a7a04220864147b205a6884ed) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 42 0x1b1ac9940158d68c272024dbb0350855)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 41 0x2c856d58ca5b10eb98dace314285a0a) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 42 0x13daaaca8c06054e67b3b4d3506abade)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 41 0x275d68a629a9bd6072da13b45d0822c) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 41 0x5419b9c245836c4129292404a753540) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 42 0xa6f0d8d065831cd9a4579d6a6a21c63)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 42 0x14a5506499e3b3d5b6082e107112a8d6)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 41 0x2d0c6458c435cc53c694187a18e9481) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 42 0x24432c95d763760628186a33b38c6a0a)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 41 0x65589918dd773ba5cc64ed82a3ac513) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 42 0x282965a055c8822a40b4a43a6887399d)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 41 0x261ea980f6a8bba262c2d1723bb0842) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 41 0x161a4eb3b1ac322265bba813367186c) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 42 0xcd4d6218e1d33d22b31b5b4280eb52b)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 42 0xb11d6990890b4b508d9b045b3b8a24a)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 41 0x10140684189b33808e5c2a683b51ad8) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 42 0x252898ee3a2a5b6b3218d86322110cf1)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 41 0x129ebb34630965aca184492d329ab8c) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 42 0x14cb2a094e1a1dd3120010d96c8026a2)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 41 0x290d116253a14c6eae3749881790682) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 41 0x200365539d840aea105d8294996d431) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 42 0x1088d48219d4494738f0945058936500)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 42 0x19970970029a568950e3463660086226)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 41 0x188c145a156b060db2899eaaa6b5529) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 42 0x207a49256b24b2a05ce941886175eb9e)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 41 0x339284403658891d38c6a42f294d21c) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 42 0x16a56d6e9b6d006b647022a075850af1)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 41 0x2c49a25306072434b7525b4d8619a58) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 41 0x2d0d89242326ecb171c884d5a56c4a1) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 42 0x28c35443520c083858707820ecd86a6e)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 42 0x157166b52c68c186453038938999482d)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 41 0x4b422827a0976b49aadcd33b4b10af3) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 41 0x3175303a2886ba84a109ab071b419a4)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 41 0x4348b9144e48ba6b453829521aae651) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 41 0x251db5494684ca1241c58818b853774)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 39 0xb0049b9cb6c5a0b5b89a8a267694c) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 40 0x89e42058b3124c8c56810d5eb5344d) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 42 0xd8040a6750ca2a723762168d634652c)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 42 0x2052ab74d227694758c0860544ae9c8b)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 41 0x4a2bd89d2da9e01a591492a89d0826c) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 42 0x245359728cc31c13469aa4312a2aa041)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 41 0x681ec754de82d23634029e30d6a8b09) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 42 0x1a0701ab0c54cb24c726d056a088930d)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 41 0x2601881babca3a6dd404344e9033b99) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 41 0x1d69bb250201e563929d8d86c75e80c) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 42 0x20b1b14d162d2b2b114c45261d84d699)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 42 0x2a7b1b468361632a46c0c889a9851b93)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 41 0x1d9a32554edaaa2106e5b50d6b5591a) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 42 0x21c65793d1686530691489bd6a468083)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 41 0x511b446153742c25010788a94b44bb3) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 42 0x2e7519020c6b406dc19d995216d92692)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 41 0x206d91a29972bb1e935282c5ab65160) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 41 0x586521484a94472a861600c1a1b35a8) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 41 0x32f06ecd5945c45e782c0c08d5aa3b2)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 42 0x152a28e1b6b42498b4818c810269b8e8)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 41 0x2ce9d4ea997b602cd4548b39d8ae79d) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 42 0xc536c5a784914b2202928d370a10012)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 41 0x14c618d00890d873a108803586a2a2c) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 42 0x132e9b18b86a6288c4cb84b12572b208)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 41 0x1876a05c80310d2a7040e14db38c5b6) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 41 0x1215c745126eb685309253d95a12a84) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 42 0x286c5780699808343885b4578bc26160)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 42 0x230ab155cd372275b2cb2428332d3ba9)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 39 0xa84da28c895c2138c0e668e24c269) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 41 0x2b4dad114c04074817195bcac988655)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 40 0xa016608da64b59039a262561295936) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 42 0x2055572dc1d236434bad98a0d4796cde)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 39 0x1233963250f551b19684b8dcae942c) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 40 0xb604decf068e6518d3410436b8a4ec) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 42 0x186e3ad082302e6589aa850502d1ccb3)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 42 0x2d2d021d7b63b1576c637355640e52d4)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 41 0x4b49ca28cd3b276e721a62ac89291a9) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 42 0x3111a92302e959a803ae222473318612)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 41 0x441da42db318bd2a2d24b251849c024) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 42 0x355a880a3086e2b6975841b44848eb75)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 41 0x1262425ce3ae6b1c559622072b2016a) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 41 0x26dd14e56dd5431207561dc1d0c4336) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 41 0x2d8c04580508b96dca88898c802bd8d)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 42 0x139a5083cd9065d5da0b76ea98911a59)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 41 0x2c9019a95e3430e9c745524b36d2255) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 42 0x2a3aa963b8d622363a0116978c023a8e)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 41 0x6d0ed1dbb232a60c343ad100b958236) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 42 0x28a00794ace8e5870cad0e192695cda1)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 41 0x4813734d5179a462d16941c5cc740a8) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 41 0x164544a0259148241a86cb912181cac) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 42 0x34246a91a941294ca75b91b3990d6d4d)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 42 0x1656348ec0a29529849c766a6b000823)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 39 0x10a2dc98429655c6207a991d06e785) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 42 0x32a01b4cd95656352c512556194ab99d)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 40 0x84bad2281801a212563558224f0b59) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 42 0xad258a2291954d3096cd36b037532ed)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 41 0x1cb46454208da194b76a9accc2b060a) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 40 0x494daba29b60c63663b59a84c1e382) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 42 0x1851101a9b10a28886906edda4c1dd04)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 42 0x1a175220a5599ad8b69d01694ebad455)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 41 0x14c32a48e84266a15426db2625050c2) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 41 0x65b1283b2039e38cad81307965ab95c)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 41 0x42902863891298f44f198992e12dda0) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 41 0x691651e85bc4956086c718ac112228c)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 39 0x70c6436daae2eeda1115830b41804) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 40 0x282b044aa3b43664e07599400c4573) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 42 0x23cf4c6043075b4032e53ad9ac15c8dc)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 42 0x33462326b9c87433374b160a96ad9052)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 41 0x2ce0ca5406a857268a519a16cd68760) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 42 0x282c3246102812d700c21243265750a6)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 41 0x418c34e1930d5d2dbb5d3579b988013) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 42 0x263703942c28f2350bac55aadc33612b)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 41 0x4ba6cca4d6250db53b04d28811938d4) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 41 0x5b1171944288bc181223151a2606635) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 42 0x34baccea58a383c755298aaaab616729)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 42 0x2b21390d484183374a92ae3d4a4b579b)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 41 0x2462176d0a481913c6286dc061ac892) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 42 0x23dad95074d3962c1a103248ea851080)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 41 0x67aa5844a641bb8668878a1802dd724) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 42 0x18513a0815e3ac8a6a24312c146d00b1)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 41 0x24404944706ad121a424a98d626a482) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 41 0x57947695b119611900d78a962c55931) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 42 0x10d5035a0cc790491d8b660c0c958304)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 42 0x117645b474bc0c55836c930a20b8e828)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 41 0x14adaa0d6206b36465d4dec29503c55) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 42 0x2534dc6966952d44b58176c64aa36281)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 41 0x538a2e9289d5c1028ee09bc552a0832) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 42 0xd502b81688c0032b4d9021885a2da9e)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 41 0x2922d0bc49c2d78cb0acb48cbcecc93) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 41 0x6606c46c8ba5b6b256d0d569c11e603) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 42 0x21c6e84b64275535e483d9a560181050)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 42 0x1cd69d9aad671d26c643b6dd20280223)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 41 0x4b8d2c05a640919065b7b0d3454381a) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 41 0x2153740c13740af3a2b9444ca5206ee)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 41 0x6bab4a4b31940520760d4619a69368a) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 42 0x1a6a00dc64a5698f1483d8c688533c89)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 3 39 0x12aa724e98d8131982c64134c03088) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 41 0x628a286683c4545c7649800e9a00a96) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 42 0xa6a5073062a4132c8dc5988cc16eae0)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 42 0x19928a8946e7704e1d4db2eb8101d355)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 41 0x206e781c7374c7862582b3798833183) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 42 0x2ccae83010cd0d8620b540520e24269c)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 41 0x528b06c671af182b85258d9a9899409) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 42 0x2ba98af34367004a60c94dad9572a793)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 41 0x46e1253aac6258f28e372c319ba5c82) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 41 0x601c92dc19d4901430a78629340b498) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 42 0x188916d8d83984500b28c09cd6a75a61)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 42 0x3245358a40e6b672d073a0b5924c0780)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 41 0x10044b459086ad81a1acc509b6a0240) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 42 0x2c0db84ccd472410ea63d532eb901acb)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 41 0x69224138d3aad88d85944e20583384e) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 42 0xb940d2570a16d3a570dc550d6ade72a)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 41 0x479c0c595b11e2941a2869b32a5b4e8) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 41 0x13941b2b906a30a1286cb696d42854a) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 42 0x26b1eab574984d2066253236e02b1453)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 41 0x3670a33d5920b1689b13a6818594213)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 41 0x2c46adea10ad10684c672b59156d674) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 42 0x2b66ad43ca0ce2c1c76394ad62d8b68e)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 40 0x46aaa4c1d46c800423c6a7746c254e) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 42 0x2a9a9caad968a1d1856c72230e32395c)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 41 0x41989528330ae431352cb4c59d6b356) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 41 0x14061565150d6029863d34d2421aaf5) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 42 0x1618892c886d9588d8643b0d449ac653)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 42 0x3120d4dd2c080a0c6744891681c8b749)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 41 0x2a74c05c18149cdc554a304d5b4e2e5) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 42 0x25596cee662af5d164696b322a6664eb)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 41 0x30db76cd9d45961242c38e293053140) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 42 0x23a56c52b6656aac98022f119459ba6c)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 3 41 0x2966d7476275d96d7086a04eda89d9c) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 41 0x20c510e8d959375165c784b206734db) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 42 0x206800905726eb38c4822d9a19d8d8b6)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 42 0x1b953418493553cc052d8c2c21aaa473)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 41 0x439a2f1c028c36c382032806da91762) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 42 0x1640022e802d0e268823c1938552e276)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 41 0x604e21a4884ce0114c23499aba2ba01) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 42 0x3065ead9786ca455e3248a69468ed680)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 41 0x423688379b94b06c4ce8f03a208c28d) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 41 0x551cc1b25ea02c5c16b56591a81b91d) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 41 0x6319d4db4dd2a78402ad25cca58bcaa)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 42 0x2841d686b80af6c1b276d609211752ca)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 41 0x2c668060630b28084712734f38cc2c2) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 42 0x856105d722384681d2606c252cac059)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 41 0x68d08e154316632d755283365991a26) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 40 0x85a700d16a3015e275d7302139b722)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 41 0x16c80b536c734a909b5048aa8a89cea) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 39 0x9e66d6862db194393ac618ca8bb91) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 42 0xccebd5acd4c493038c9c62c50204341)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 42 0x20b01360200162333c7268079640ca34)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 39 0x48890d03d8bb4e42165a9a5562700) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 42 0x1ba16d6023635482c52c34b318ca9061)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 40 0x7b0b20b996e54d92729697695284c0) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 42 0x2a8ce900702c4ead34f5461c6cd81682)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 41 0x261d04d871c5182baf130209906ba42) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 40 0x4a509279426ad488a209494b269491) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 42 0x2ed64dac1200c35515b56f1b98811d44)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 42 0x2c271894468c916a071b8200e1222d65)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 41 0x18a5b7580b05cdb50e6b05d2981d951) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 42 0x151963326a10665ac7998ce3b1cb5c72)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 41 0x5884ba52b12e8045199592a1111d6a9) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 41 0x4c2976a9b2c1d196a468a1573a5d469)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 41 0x49150b5d5a02c723b129150e10690e9) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 40 0x9a88482b68936ce233b5eaf251389e) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 42 0x357028706a385625ed1b030a41141cce)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 42 0x2636982a6cedadc326ddb2a2344b2d1b)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 41 0x4582c16a4ec76b450f03250609b370a) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 42 0x1b8e44950430c2b6a2ca913066b2b646)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 41 0x6525caeab025db91b51a5ea2b650a32) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 42 0x1e86810e90660dd22d1cb32c25ac9095)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 41 0x2665baec2620bbadc05d2dcdb8d3b69) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 41 0x1411cca5aa5222ee003034276c85ac0) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 42 0x2165aa316ae5941a926e56aa02705c92)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 42 0x1ab91549b0b399a5c6eb3916d625a316)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 41 0x10aa2f5122792a144820188d4a8d363) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 42 0x2a902199b0487299815d2a278dc0d666)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 41 0x481b2291abb4b8d4cd8d5c0932ae55b) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 42 0x28399c49a83ccd0a15b2a319b2809a56)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 41 0x48843b6506a454de32ec9ca6a475a53) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 41 0x26cc4ab4cc35e46d6acacb852096b2a) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (encodedSized 8 3 41 0x48b456096a810535108c30b04359125)
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 42 0x8b0d1699ab4d2b5e44bba628eb244c2)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 3 41 0x2164c8e8540c9b9331a6ca81c09e64b) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 42 0x2dc22b341b69aeb100b0040b5aba8303)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 41 0x4c71c31cb3905b82402365a93c28865) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 42 0x2d6f4d498d2cd232495976429b2a4966)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 41 0x4c35a5a462b228b3d2500225ecf3d51) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 3 41 0x62ce80d4520b538102442c2a9712c18) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
def R37 : Digits := (encodedSized 8 3 42 0x1486e082009c2d9aa8e4c235046098a8)
theorem u37 : PowerClaim 7 F R36 1 R36 := powOneStep 7 _ _
def r37_2 : Digits := (encodedSized 8 3 42 0x2e784c1d0e876a6e8c45956823933744)
theorem p37_2 : PowerClaim 7 F R36 2 r37_2 := by
  exact mulStep 7 F R36 R36 r37_2 (encodedSized 8 3 39 0x984284b375982bc1aa8432d50c220) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 8 3 42 0x8acd81537065081e99c30d3a4584a52)
theorem p37_3 : PowerClaim 7 F R36 3 r37_3 := by
  exact mulStep 7 F r37_2 R36 r37_3 (encodedSized 8 3 40 0xda484431a0e5081a2d8c276ca8b336) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 8 3 42 0x1dcf02da4e582a9b6a5aaa1d5c48c730)
theorem p37_6 : PowerClaim 7 F R36 6 r37_6 := by
  exact mulStep 7 F r37_3 r37_3 r37_6 (encodedSized 8 3 41 0x168c89564c1046c6c0eda0113694096) R36 7 3 3 6 (by decide) p37_3 p37_3 (by decide)
theorem p37_7 : PowerClaim 7 F R36 7 R37 := by
  exact mulStep 7 F r37_6 R36 R37 (encodedSized 8 3 40 0xb4812e6e49a206814935541bb897b0) R36 7 6 1 7 (by decide) p37_6 u37 (by decide)
theorem frob37 : FrobClaim 7 F 37 R37 :=
  powerStepAt 7 F R36 R37 36 37 (by decide) frob36 p37_7
def R38 : Digits := (encodedSized 8 3 41 0x54c290340b15c7410864cc6c422b704)
theorem u38 : PowerClaim 7 F R37 1 R37 := powOneStep 7 _ _
def r38_2 : Digits := (encodedSized 8 3 42 0x24ab32897a88a06ad99841aa490698db)
theorem p38_2 : PowerClaim 7 F R37 2 r38_2 := by
  exact mulStep 7 F R37 R37 r38_2 (encodedSized 8 3 41 0x41a3b231437744d8d81ca4dabd9d52e) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 8 3 42 0x1d081ceb7a435d842ce87425729a495c)
theorem p38_3 : PowerClaim 7 F R37 3 r38_3 := by
  exact mulStep 7 F r38_2 R37 r38_3 (encodedSized 8 3 41 0x1c74753b43cdbac44152c90c28a1029) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 8 3 42 0xe0902ca0d4272650a93186b8556594a)
theorem p38_6 : PowerClaim 7 F R37 6 r38_6 := by
  exact mulStep 7 F r38_3 r38_3 r38_6 (encodedSized 8 3 41 0x224c288ab550e226544124553b92d98) R37 7 3 3 6 (by decide) p38_3 p38_3 (by decide)
theorem p38_7 : PowerClaim 7 F R37 7 R38 := by
  exact mulStep 7 F r38_6 R37 R38 (encodedSized 8 3 41 0x233680ec8b0ae355a561a5c0c486551) R37 7 6 1 7 (by decide) p38_6 u38 (by decide)
theorem frob38 : FrobClaim 7 F 38 R38 :=
  powerStepAt 7 F R37 R38 37 38 (by decide) frob37 p38_7
def R39 : Digits := (encodedSized 8 3 42 0x32d251108b3b4402855424bba3064376)
theorem u39 : PowerClaim 7 F R38 1 R38 := powOneStep 7 _ _
def r39_2 : Digits := (encodedSized 8 3 42 0x2dce32c364c283ba98e0c862a9d690b0)
theorem p39_2 : PowerClaim 7 F R38 2 r39_2 := by
  exact mulStep 7 F R38 R38 r39_2 (encodedSized 8 3 39 0x1267618768d694c381810b0871824b) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 8 3 42 0x326336710e2172230d1009b908daca14)
theorem p39_3 : PowerClaim 7 F R38 3 r39_3 := by
  exact mulStep 7 F r39_2 R38 r39_3 (encodedSized 8 3 40 0x95432a3514129420ec459b0d4202f1) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 8 3 42 0x114ab94546b88136580a702c651b08ae)
theorem p39_6 : PowerClaim 7 F R38 6 r39_6 := by
  exact mulStep 7 F r39_3 r39_3 r39_6 (encodedSized 8 3 41 0x1d9c7b594882ba4d203c19935a74081) R38 7 3 3 6 (by decide) p39_3 p39_3 (by decide)
theorem p39_7 : PowerClaim 7 F R38 7 R39 := by
  exact mulStep 7 F r39_6 R38 R39 (encodedSized 8 3 40 0x706145d0cc4235069d1a46f02954b6) R38 7 6 1 7 (by decide) p39_6 u39 (by decide)
theorem frob39 : FrobClaim 7 F 39 R39 :=
  powerStepAt 7 F R38 R39 38 39 (by decide) frob38 p39_7
def R40 : Digits := (encodedSized 8 3 42 0x340338f1699865114586c733052ca304)
theorem u40 : PowerClaim 7 F R39 1 R39 := powOneStep 7 _ _
def r40_2 : Digits := (encodedSized 8 3 40 0xb6db9e5ac9656cacf519b34acccac4)
theorem p40_2 : PowerClaim 7 F R39 2 r40_2 := by
  exact mulStep 7 F R39 R39 r40_2 (encodedSized 8 3 41 0x1c1e24d2cc8d900161ea65333d0d796) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 8 3 42 0xc09862e4199aa169ca6d99c40c9a98d)
theorem p40_3 : PowerClaim 7 F R39 3 r40_3 := by
  exact mulStep 7 F r40_2 R39 r40_3 (encodedSized 8 3 39 0xa62e169166d769a8b860d10c33884) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 8 3 42 0x197516732c6b7205374b3666f1006ae4)
theorem p40_6 : PowerClaim 7 F R39 6 r40_6 := by
  exact mulStep 7 F r40_3 r40_3 r40_6 (encodedSized 8 3 41 0x19110a42b28f07092a9aac6e97ad150) R39 7 3 3 6 (by decide) p40_3 p40_3 (by decide)
theorem p40_7 : PowerClaim 7 F R39 7 R40 := by
  exact mulStep 7 F r40_6 R39 R40 (encodedSized 8 3 41 0x4610ce16209235896e0451819052d62) R39 7 6 1 7 (by decide) p40_6 u40 (by decide)
theorem frob40 : FrobClaim 7 F 40 R40 :=
  powerStepAt 7 F R39 R40 39 40 (by decide) frob39 p40_7
def R41 : Digits := (encodedSized 8 3 42 0x31ab2b6e36a84a52e61169b2e3c5232c)
theorem u41 : PowerClaim 7 F R40 1 R40 := powOneStep 7 _ _
def r41_2 : Digits := (encodedSized 8 3 42 0x2ec6a86bc4b974225b1e8ae95a56e06e)
theorem p41_2 : PowerClaim 7 F R40 2 r41_2 := by
  exact mulStep 7 F R40 R40 r41_2 (encodedSized 8 3 41 0x15446c3af291ba0d96da019a0d43b21) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 8 3 41 0x110402a181b493210accb26a8d4d78c)
theorem p41_3 : PowerClaim 7 F R40 3 r41_3 := by
  exact mulStep 7 F r41_2 R40 r41_3 (encodedSized 8 3 41 0x2c8456260ea1a432ac42c171b0f4cb2) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 8 3 42 0x362362496464b092da426f3ac040ccc1)
theorem p41_6 : PowerClaim 7 F R40 6 r41_6 := by
  exact mulStep 7 F r41_3 r41_3 r41_6 (encodedSized 8 3 39 0x58799c32b8eaa15102c922972291d) R40 7 3 3 6 (by decide) p41_3 p41_3 (by decide)
theorem p41_7 : PowerClaim 7 F R40 7 R41 := by
  exact mulStep 7 F r41_6 R40 R41 (encodedSized 8 3 41 0x11b21b3ba552bceb571345c8a625a18) R40 7 6 1 7 (by decide) p41_6 u41 (by decide)
theorem frob41 : FrobClaim 7 F 41 R41 :=
  powerStepAt 7 F R40 R41 40 41 (by decide) frob40 p41_7
def R42 : Digits := (Digits.leaf [0, 1])
theorem u42 : PowerClaim 7 F R41 1 R41 := powOneStep 7 _ _
def r42_2 : Digits := (encodedSized 8 3 42 0x2d385a0855461a562b256c308d405133)
theorem p42_2 : PowerClaim 7 F R41 2 r42_2 := by
  exact mulStep 7 F R41 R41 r42_2 (encodedSized 8 3 41 0x1356786621c414040ed08bcca08cc62) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 8 3 42 0x26c6e885416aa5736a05ae38ea82c65a)
theorem p42_3 : PowerClaim 7 F R41 3 r42_3 := by
  exact mulStep 7 F r42_2 R41 r42_3 (encodedSized 8 3 41 0x2da96de2b5196102a3522c79dce50f1) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 8 3 42 0x137a19b3696ca557265b9a124cb118d9)
theorem p42_6 : PowerClaim 7 F R41 6 r42_6 := by
  exact mulStep 7 F r42_3 r42_3 r42_6 (encodedSized 8 3 41 0x2aa0272ce05581801b0b8b73098b121) R41 7 3 3 6 (by decide) p42_3 p42_3 (by decide)
theorem p42_7 : PowerClaim 7 F R41 7 R42 := by
  exact mulStep 7 F r42_6 R41 R42 (encodedSized 8 3 41 0x50aa99e36c8ed7080abb92b9521db16) R41 7 6 1 7 (by decide) p42_6 u42 (by decide)
theorem frob42 : FrobClaim 7 F 42 R42 :=
  powerStepAt 7 F R41 R42 41 42 (by decide) frob41 p42_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 42 0x351ae063add031650812d2d54c70ea62) (encoded 8 0 0x192372) (encoded 16 3 0x34329796667867215769c3759942788484365a134a315321) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 7 F 2 := by
  refine ⟨coprimeStep 7 2 F R2 (encodedSized 8 3 42 0x11181433a06664573a06664573806652) (encodedSized 8 3 42 0x1aaad0d29215503982abd6c8059009ab) (encoded 8 3 0x6985275af234a29a16e5721342e5884) (encoded 16 4 0x343137a3f1725b3f52127030751c14717000632d030040000010000000000023000550002210020001) (encoded 16 3 0x50200000000041500001023066a410064623cb76000147005730000002100) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 7 F 3 := by
  refine ⟨coprimeStep 7 3 F R3 (encodedSized 8 3 42 0x140366711692cab2956b1b5828949063) (encodedSized 8 3 42 0xaa59d1a581132d6da504db25d0d4c34) (encoded 8 3 0x216a2c3296cd06e112ca288522b648e) (encoded 8 4 0x2d002800000b0000000000800000000000000040000000040006110e4001) (encoded 32 4 0x1000041000519c0210c00004e949d0b60cca3016b6a14a6248719570739064a00002489414a6204202100600c001000008020) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 7 F 6 := by
  refine ⟨coprimeStep 7 6 F R6 (encodedSized 8 3 42 0x13573cde60ac70cd4c6996c0b21532a2) (encodedSized 8 3 42 0x2d54e2a6919cd60f57a342a3b51ad4ca) (encoded 8 3 0x3cca770a8ea13c5bda926b6e1d8e251) (encoded 4 4 0x10000000000000000000000000000020004030000) (encoded 32 4 0x42011cc400546394a64a1c559d637be478326c845a88c6cf74ecf555d648e85738a4631ca325205204121c05010800080008000) frob6 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 7 F 7 := by
  refine ⟨coprimeStep 7 7 F R7 (encodedSized 8 3 42 0x22011c4e553c6b042969bac016482d65) (encodedSized 8 3 41 0x481a2c4b00c5e419d8355d6ad40279c) (encoded 8 3 0x48d51298c865510886cb066249c6ec) (encoded 16 4 0x111322615552314390680522400a0600320000630040000000300020300000000020000022100000) (encoded 32 4 0x4200000000000000000000000001800002000180a2000c141800404010924931805a200201e073904941405190630000330c01) frob7 (by decide) (by decide)⟩
theorem coprime14 : FrobCoprime 7 F 14 := by
  refine ⟨coprimeStep 7 14 F R14 (encodedSized 8 3 42 0xd8040a6750ca2a723762168d6346524) (encodedSized 8 3 42 0x1312a91689670c323073846b228ac106) (encoded 8 3 0x2b127685a8b54d66910899210901363) (encoded 16 4 0x131039511132006006504800060000000000000000000000000000000000000000000000000001000) (encoded 32 4 0x40000000000410022000000044000582309a4511f20a9ed4552e2be7c0a58f6ad846228d4bded4a58f3a0eb0982400002) frob14 (by decide) (by decide)⟩
theorem coprime21 : FrobCoprime 7 F 21 := by
  refine ⟨coprimeStep 7 21 F R21 (encodedSized 8 3 42 0x1851101a9b10a28886906edda4c1dd34) (encodedSized 8 3 42 0x2d845c1d0f00ce8ea818b0602c7288ad) (encoded 8 3 0x18c029d886671913756ce528399b854) (encoded 16 4 0x6100000460002036017e70303052000000700000000000550000000000000000000000000000) (encoded 16 4 0x2101350002059000150040000000002040037843702577737d5be00377b66458936e9eebdca56558541) frob21 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 42 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 42 (by decide) (by decide) (by decide) R42 frob42 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 21 at hle
  change d ∣ 42 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he7 : d = 7
  · subst d; exact coprime7
  by_cases he14 : d = 14
  · subst d; exact coprime14
  by_cases he21 : d = 21
  · subst d; exact coprime21
  interval_cases d <;> norm_num at *
end Factor46

namespace Factor47
def F : Digits := (encodedSized 16 2 26 0x18639103a90240674146478a67)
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
def R2 : Digits := (encodedSized 16 2 25 0x74287020841371a4154095334)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 2 25 0x6298626a21a9a369022074a29)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 2 20 0x133a5650a7a716560585) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 2 24 0x79957580a48199108a061751)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x690284a0033) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 2 25 0x28aa3a6626aa062a820535617)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 2 22 0x59650951533512a7107107) R1 6 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x2377a303851) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 2 25 0x427295a930674083435325714)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 2 25 0x4aaa572335724407991208322)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 2 24 0x5575244a988850633a192232) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 2 25 0x4634965253170359a3269a661)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 2 24 0x576a42586497119642467982) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 2 24 0x598a06437537a8790981886a)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 2 24 0x6a3455839407574a00909187) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 2 25 0x3370377207403726670a3063a)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 2 22 0x3004906169832a5a824835) R2 6 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 2 24 0xa897a68860920135a8a62912) R2 6 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 2 25 0x6899641668579653300862627)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 2 25 0x712185369681a5a3360842248)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 2 24 0x5923a282647a5015934a6079) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 2 24 0x3004a89a2715aa2315362256)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 2 24 0x579a68a9a4a6538743026222) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 2 25 0x675004a140919975648765425)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 2 23 0x199355299796532a4204a29) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 2 25 0xa5a2765682a2008845762a849)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 2 24 0x35789238615282a703a91a17) R3 6 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 2 24 0x768630a58598737061100a41) R3 6 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 2 24 0x431616483a8a644a48563286)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 2 25 0x908457a4a4988a6a3a4489668)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 2 24 0x3678326173525a1495067389) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 2 25 0x3628014aa95a8184552855303)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 2 24 0x412580788599379173880344) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 2 25 0x5845a9a210891897602711068)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 2 24 0x7427096417a7039131848325) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 2 25 0x97a4773837039297155318568)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 2 24 0x311345245a7298008169a268) R4 6 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 2 24 0xa18511395066a1aa83160aa4) R4 6 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 2 25 0x65240908404a52724731508a3)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 2 25 0x129a070336600392300627495)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 2 22 0x5657611866547431899116) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 2 25 0x367718892054881344690a52a)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 2 24 0x1741431115a940124661024a) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 2 25 0x8505620a0a9655a6a573a6160)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 2 23 0x138a22a500929501009a407) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 2 25 0x45a750616174a4857a9a0a6aa)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 2 24 0x98618095752262a7938a0498) R5 6 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 2 23 0x5353aa703611aa620694985) R5 6 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 2 24 0x525849a125791232a892a30a)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 2 25 0x1a67a23731311498861586034)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 2 24 0x33779377a25631a85aa821a7) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 2 25 0x75947931958a38626237a4451)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 2 24 0x11a1677162984a38a072622a) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 2 25 0x97767a75141398525017866a6)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 2 24 0x94709345439a7889a9351679) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 2 24 0xa98467531100328346178155)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 2 24 0x464593111a4a35945762aa56) R6 6 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 2 23 0x59098973051078360761787) R6 6 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 2 25 0x4908570986a42a8a412526154)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 2 25 0x642082647077a64901aa44963)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 2 22 0x3720458aa6012684438756) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 2 25 0xa1112489195a98a087731a609)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 2 24 0x326245508a573039a65a8420) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 2 25 0x765890406733941188a664680)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 2 23 0x6a720278568164833228145) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 2 25 0x5413131764a28310749a0499a)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 2 24 0x50a0a7480444208671652768) R7 6 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 2 23 0x365326a7229076352aa5a69) R7 6 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 2 25 0xa1039263239770827362918a6)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 2 25 0x7643a4218aa4a959317921775)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 2 24 0x5a410098a5aa082521069a00) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 2 24 0x9a7504965744590101592727)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 2 24 0x5078877201a8271a81768911) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 2 25 0x9a21754a327a823a72a55692a)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 2 23 0x396034570a64975641a4151) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 2 25 0x300255838437a308a21359260)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 2 24 0x45610761a984514054463a98) R8 6 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 2 24 0x18726975734485854a6a0477) R8 6 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 2 25 0x909171650a151a31987462456)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 2 25 0x3032098706935734a4110a25a)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 2 24 0x11912a06755414340a8a240a) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 2 25 0xa032242350837967212459746)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 2 24 0x95121044053a899a26336744) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 2 25 0x334591056938a099a87052765)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 2 24 0x128749353088634641313766) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 2 25 0x5a311a019a638862aa8286593)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 2 24 0x914032a7356a296343807110) R9 6 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 2 24 0x62a666679a832413154a7568) R9 6 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 2 25 0xa26a6541410a140a425885640)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 2 25 0x79215971a5997283864731746)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 2 24 0x419581588281132906262859) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 2 25 0x925161117878971109172493a)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 2 24 0x59726977498a020a2843811a) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 2 25 0x1293767606477942255744a66)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 2 24 0x485237078148975900134203) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 2 25 0x3132255711356249680163921)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 2 24 0x17493643303661114168a215) R10 6 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 2 24 0x5285536aa278753707172004) R10 6 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 2 25 0x6902a68046853958224448142)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 2 25 0x439859212964627a06438a332)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 2 24 0x1a5062029098685351558376) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 2 25 0x815a51202597a668a7381556a)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 2 24 0x563a8a04407a510243926597) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 2 25 0x7a0013a1a40924535856a7819)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 2 24 0x320a1a2142622191a9614865) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 2 25 0x8212460500336509790a06935)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 2 24 0x517018093253687821778993) R11 6 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 2 24 0x313996295119a4a5a195a456) R11 6 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 2 25 0x4864839299469247917079544)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 2 25 0x7459a2835888937744512a424)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 2 24 0x377544122830a18881467a20) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 2 25 0x601521918a765736220428918)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 2 24 0x55545364905a634227a82779) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 2 25 0x9507585218511a16683431389)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 2 24 0x3818717454a94a50a1042261) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 2 25 0x5306a3a672065147278590876)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 2 24 0x43a545310160155644856656) R12 6 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 2 24 0x8a9038647278722827602559) R12 6 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 2 25 0x670516945473762251a97881a)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 2 25 0x11457041111753a8084394448)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 2 24 0x5202959a138592246225a019) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 2 25 0x8a2a3881155a5a15773651227)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 2 24 0x15763487a771390a750a1335) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 2 25 0x72983850141a8a78499374317)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 2 24 0xa2505233263236090aa79743) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 2 25 0x3757126861577a897a86a2595)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 2 24 0x5a9177622a966734a47a4170) R13 6 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 2 24 0x100967a187749326190a37a3) R13 6 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 2 25 0x41904a59438823415075054a9)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 2 25 0x4044a761694658a9340432060)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 2 24 0x3525aa61714199669556a938) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 2 25 0x833562993379a637505636a72)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 2 24 0x543258277497274207281486) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 2 25 0x343885300886aa01831894a38)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 2 24 0x499817a083a1200436644a38) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 2 25 0x2585414301838213a35977a44)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 2 24 0x9716933982667377843a4a57) R14 6 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 2 24 0x13931aa10162336113169266) R14 6 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 2 25 0x3463a694a90747a0199757380)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 2 25 0x77631905aa4818539a4019296)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 2 24 0x512375026257a77781056326) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 2 25 0x861650835847425008011a68a)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 2 24 0x53204729a459054013994a1a) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 2 25 0x2171185aa8870963580375896)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 2 24 0xa7a472312a0a866481769821) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 2 24 0x23319a186384615162261a35)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 2 24 0x459337383223190875709126) R15 6 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 2 23 0x85022982894044114363438) R15 6 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 2 25 0x62617a7a5696170a237455531)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 2 25 0x5a24900a6692676aa4787246a)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 2 24 0x978a0706335a720804196688) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 2 25 0x1414185a97843277423941a78)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 2 24 0x3a007398340307a54428826a) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 2 25 0xa475a57931244960096406293)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 2 24 0x335984825550653a32579489) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 2 25 0x142081567188323260282a020)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 2 24 0x16356923a506192311465576) R16 6 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 2 24 0x338a4716944a992159610383) R16 6 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 2 25 0x609351358871505365625a026)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 2 25 0x209aa21078526338355439713)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 2 24 0x3033092877210a15806a2356) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 2 25 0xa110551a07a9606529808aa6a)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 2 24 0x41416a70599a4a18a7a796a3) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 2 25 0x343012645277a826019036a55)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 2 24 0x58791a4521518855a6a80607) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 2 25 0x2516714850a90514810648867)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 2 24 0x9712123a5710a1a890788371) R17 6 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 2 24 0x1412337563646498a9256138) R17 6 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 2 25 0x5350543715309a93339046871)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 2 25 0x82449343a25183711521a49a5)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 2 24 0x397551a1326573aaa2566806) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 2 25 0x641a27764821a880a24234286)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 2 24 0x9448678a7549aa814653a879) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 2 25 0x31a96a7a61a456a54a1a81624)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 2 24 0x309040162890269478453913) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 2 25 0x905a2866794a9a471aa778a0a)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 2 24 0x907242098232404a74858824) R18 6 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 2 24 0xa89397568aa234a062a3a99a) R18 6 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 2 25 0x264688a7197aa295432199762)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 2 25 0x4197301252480a744a7017216)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 2 24 0x36488a9873475535aa56a804) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 2 25 0x997962a7a6443160976386153)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 2 24 0x5124547036826801121a0110) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 2 25 0x714a5220a4887379519a83871)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 2 24 0x1979924aa4161435536a6505) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 2 25 0x6aa3247727820804481248659)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 2 24 0x57446a1144939a5101196192) R19 6 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 2 24 0x8485475a7a29045549156a81) R19 6 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 2 25 0x96400837399243a819180a254)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 2 25 0xa168371429264a514408aa059)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 2 24 0x434a482536686425778a7044) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 2 25 0x263a827a83729aa098010080a)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 2 24 0x11808151008582633a0729a7) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 2 25 0x89000a14716a9063076558528)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 2 24 0x43262878a0a46092377a7738) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 2 25 0x6319929255532976927988a4a)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 2 24 0x961616a200874a544a68aa33) R20 6 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 2 24 0x118a2784a986a47777595537) R20 6 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 2 25 0x24609946576776aa9077143a5)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 2 25 0x2aa2296451670a27428927789)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 2 24 0x4a4a00814003329a998299a1) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 2 25 0x280367a159893833257a7a727)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 2 24 0x488763a4198a5047a129a709) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 2 25 0x8a41910875a16040026677735)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 2 24 0x76aa52a687a83148a92aa928) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 2 25 0x91843507242542463a1021a88)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 2 24 0x9003964506a9053612aa2a64) R21 6 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 2 24 0x497a89992777950149387667) R21 6 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 2 25 0xa158312a46174342614970814)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 2 25 0xa727527500849538554918374)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 2 24 0x4613a43204809a1a99664463) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 2 25 0x89a504836348a044825876153)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 2 24 0x10672636a711276445742a35) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 2 25 0x104a657a7156774238390a241)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 2 24 0x5a5032379550945aa2094142) R22 6 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 2 25 0x2364164475212158706527130)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 2 24 0x130a71200153096353245888) R22 6 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 2 24 0x44296379181a620348287191) R22 6 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 2 25 0x28a5a05673121059980911804)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 2 25 0x28664a14904030a7099a69a17)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 2 24 0x11a4807162635a43915968a6) R23 6 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 2 25 0x5a227041119377a754a553745)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 2 24 0x409319351446227178998430) R23 6 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 2 24 0x94108135123890116201a497)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 2 24 0x623390353500199a219525a5) R23 6 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 2 25 0x9202478775826601596276518)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 2 22 0x4793a09a59a429248a6079) R23 6 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 2 24 0x228970084a39710411a39934) R23 6 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (Digits.leaf [0, 1])
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 2 25 0xa396396902914a75521954315)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 2 24 0x403140444187653917a50330) R24 6 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 2 25 0xaa2017672479639a923612690)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 2 24 0x1897120578152a088a379702) R24 6 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 2 25 0x5110729937790592613216915)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 2 24 0x96581965098027128a983904) R24 6 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 2 25 0x4a8a57051a170579009a78502)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 2 24 0x3867521a53546a5342467a48) R24 6 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 2 24 0x8a813a73a816635764a15809) R24 6 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 2 25 0x980367104547659175a3aa495) (encoded 16 1 0x92778797633) (encoded 64 3 0x61c944e49671c4546925545d651349461b62469d59a38a240002) (Digits.leaf [0, 1]) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 11 F 5 := by
  refine ⟨coprimeStep 11 5 F R5 (encodedSized 16 2 24 0x431616483a8a644a48563276) (encodedSized 16 2 25 0x6210aa5167505478348601855) (encoded 16 2 0x2a1051713266818274898a1) (encoded 32 3 0xe3008000800000000000000000000000000000002a3908c5ae3360c20) (encoded 32 3 0x100000006600c50319705cd501248a620f24108b48800000000000000002) frob5 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 25 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 25 (by decide) (by decide) (by decide) R25 frob25 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 12 at hle
  change d ∣ 25 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he5 : d = 5
  · subst d; exact coprime5
  interval_cases d <;> norm_num at *
end Factor47

namespace Factor48
def F : Digits := (encodedSized 2 3 37 0x130e086b6b)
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
def R6 : Digits := (encodedSized 2 3 34 0x300010114)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 29 0x13501dac) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 36 0xe00040454)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 31 0x5e106b1c) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 36 0xd5a3e0a49)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 35 0x5ac46c77f) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 36 0xcec174222)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 35 0x5f37464b9) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 36 0xc1e8ce52b)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 35 0x5e4af161d) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 36 0xb42708029)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 35 0x5e1104944) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 34 0x3a9d35961)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 35 0x48b224de0) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 34 0x26a65634d)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 31 0x5a8deea4) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 36 0xc92af02e7)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 31 0x4c3caf22) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 32 0xda8ae719)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 35 0x5e5c1af64) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 36 0xf6ba69974)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 27 0x5f6cb3b) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 36 0x90fb3bdeb)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 35 0x5be6a15f1) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 36 0xc8ce4cd0a)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 35 0x4c752cd3d) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 36 0xfa6788666)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 35 0x5e5d7520e) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 33 0x12a33f15f)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 35 0x5bb8ee4e1) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 36 0xc44772fa8)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 29 0x1319c4c3) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 35 0x4c4a02219)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 35 0x5e032847f) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 32 0xdea131ef)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 33 0x130e1edea) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 36 0xe019d5af8)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 27 0x5f7fe73) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 35 0x402675194)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 35 0x5ac46d0ec) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 2 30 0x24e5320e)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 33 0x1350196fa) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 2 32 0xb2cb442a)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 23 0x4c70da) 6 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 36 0xf91282363)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 27 0x48a5fa5) 6 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 36 0xfa169f5ca)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 35 0x5bbd19ebd) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 36 0xf041c26d9)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 35 0x5bb8f8fe3) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 36 0xb53fa91c6)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 35 0x5bf17efc5) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 33 0x122cc429b)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 35 0x48b310a7d) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 33 0x16eb81777)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 29 0x131d157e) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 35 0x4e49f1d0d)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 2 29 0x122df4c8) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 33 0x101160000)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 33 0x130acadc7) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (Digits.leaf [0, 1])
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 2 29 0x13500eee) 7 35 36 (by decide) frob35 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 35 0x77d03ec93) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0xcf0079004) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 33 0x112b64f5d) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x21649490) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 36 0xaf6da12f6) (encoded 2 0 0xb3) (encoded 2 3 0x123040dfff3) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 36 0xf519a5c52) (encoded 2 1 0xe7cb) (encoded 8 3 0x24829244929200a48949269371249a281209) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 3 34 0x300010116) (encodedSized 2 3 35 0x602034e4d) (encoded 2 2 0xbc4b0fad) (encoded 8 4 0x124924149220125249349c6d371c6524d2413291452048201) (encoded 2 4 0x40000000000000010) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 3 36 0xcec174220) (encodedSized 2 3 36 0x9927da195) (encoded 2 3 0x678155a17) (encoded 4 3 0x10000000044000006548588e6655555) (encoded 4 3 0x101441ee141000000001000000000000) frob9 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 2 F 12 := by
  refine ⟨coprimeStep 2 12 F R12 (encodedSized 2 3 34 0x3a9d35963) (encodedSized 2 3 36 0x930e41c0d) (encoded 2 3 0x1cf21c5e2) (encoded 4 3 0x40180000000554055044094194145000) (encoded 4 3 0x4009104094000100400900000000040) frob12 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 2 F 18 := by
  refine ⟨coprimeStep 2 18 F R18 (encodedSized 2 3 36 0xc8ce4cd08) (encodedSized 2 3 34 0x2f8ce1106) (encoded 2 3 0x1f5004ce7) (encoded 4 3 0x185644450595b9a6a455) (encoded 4 3 0x2a5a1a0400000000500000000000) frob18 (by decide) (by decide)⟩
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
end Factor48
