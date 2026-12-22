import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor193
def F : Digits := (encodedSized 8 2 30 0xac222e33b56b3a4666d616)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 7 F 0 R0 := rootStep 7 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 7 F R0 1 R0 := powOneStep 7 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 7 F R0 2 r1_2 := by
  exact mulStep 7 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 7 F R0 3 r1_3 := by
  exact mulStep 7 F r1_2 R0 r1_3 (Digits.leaf []) R0 5 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 7 F R0 6 r1_6 := by
  exact mulStep 7 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 5 3 3 6 (by decide) p1_3 p1_3 (by decide)
theorem p1_7 : PowerClaim 7 F R0 7 R1 := by
  exact mulStep 7 F r1_6 R0 R1 (Digits.leaf []) R0 5 6 1 7 (by decide) p1_6 u1 (by decide)
theorem frob1 : FrobClaim 7 F 1 R1 :=
  powerStepAt 7 F R0 R1 0 1 (by decide) frob0 p1_7
def R2 : Digits := (encodedSized 8 2 29 0x10a40e39693b6ad0d63931)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 2 22 0x200000)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf []) R1 5 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 8 2 29 0x1c0eb880b3c1ab5502975c)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (encodedSized 8 1 14 0xdaa0233da4) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [1, 1, 6, 5, 0, 4, 1]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 2 29 0x64c4720190414d1b5b2c9d)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 2 29 0x2428116d4c2cb2a89630d4)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 2 28 0x352d4a6b01758407b341b) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 2 29 0x200c7a6ca6d8a883c1945e)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 2 28 0x55a0c0ad010d4f5db6a92) R2 6 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 2 29 0x50a5b2304450cb6a39e04c)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 2 28 0x9b561598116a563a2bbb3) R2 6 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 2 28 0xb13aaea71124284ad0289) R2 6 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 2 29 0x5db5c1e40c42a476540402)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 2 29 0x18b2b83bb358b318b8586c)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 2 28 0x265b93998292172c33198) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 2 29 0x456bc4bc74224270602671)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 2 28 0xc09429aea25909d0e90ca) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 2 26 0x97ad7b66f5d5e84c014)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 2 28 0x548d343634487551428db) R3 6 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 2 25 0x6691cd490dada31b6eb) R3 6 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 2 29 0x250378678c650b01468ba3)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 2 29 0x595274021ead8cd5856d80)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 2 28 0x8dbc8b858ad946ea0e333) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 2 29 0x64d4c342ae8734a56b529c)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 2 28 0x8358d0669262930d75964) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 2 29 0x44caa75a8b6e869119b8b0)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 2 28 0x261126172cd68821a6af5) R4 6 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 2 28 0xc763948c84ae38646a56b) R4 6 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 2 29 0x58754da64b9a551ccd0151)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 2 29 0x522ad30d897447aed01b03)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 2 28 0x81b451d36722626168bb1) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 2 29 0x3d522830c05a39a8ad1d1a)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 2 28 0x7b11031036db7812c8b68) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 2 28 0x895095869c5e0b624c506)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 2 28 0x525b2d20a01ba6d808b72) R5 6 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 2 27 0x5d276265041009854184) R5 6 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 2 29 0x3cb0690c3399da95698ccd)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 2 29 0x36046d1913d243ac808534)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 2 28 0x90818e7228b2b1906e78b) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 2 29 0x65748edb5836cb0e01c4a4)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 2 28 0x30a814aa60c69118e92a0) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 2 29 0x6359b65c830c4c908ee232)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 2 28 0x242b4c6d198296c033810) R6 6 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 2 28 0x50c35048bb4685cc6e8e3) R6 6 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 2 29 0x2262834a334ebadc8c0232)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 2 28 0x34345935238cd86235d55)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 2 28 0x5016c81822a87218d6109) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 2 29 0x599ad4b6e052e32b85cb66)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 2 27 0xcd4423619b3dacdb3d42) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 2 29 0x575950a4a96558f0a83d70)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 2 28 0x9112ce01370b580a49aae) R7 6 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 2 28 0x2ac049a65cdc924c0e38a) R7 6 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 2 29 0x37b4098201d84ae52e3071)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 2 29 0x229ed1499200942daf128b)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 2 28 0x8d956c54415d85a57221e) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 2 29 0x57167458aa92278c4938c1)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 2 28 0x8eb3b00f1511581723cea) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 2 29 0x675ba1049808225501441c)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 2 28 0x856c6844b531831651d53) R8 6 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 2 28 0xab062a95125668399b560) R8 6 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 2 29 0x3436ba50ab9911546616b2)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 2 29 0x1d081a10106e19194696da)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 2 28 0x42e99b0ed5ae080419201) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 2 29 0x3af4d2634ab25cda2d4ce4)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 2 28 0x655b2a6ee0e8733141842) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 2 29 0x3988ab012ca9ed1189e870)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 2 28 0x541c2c7720230127993ad) R9 6 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 2 28 0x4d63608e136b5a005b462) R9 6 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 2 29 0x6332b7121cc6a1ac6b6b25)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 2 29 0x28503a96686d303035ad90)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 2 28 0x461a9ea8c8445994c202b) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 2 29 0x638e1857b59497a1330a91)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 2 28 0xd16c8dcb2ba97828a2781) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 2 29 0x49a56c040d05a428486942)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 2 28 0x2eb188b59583205441629) R10 6 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 2 28 0xae182eb8e4d23539b2989) R10 6 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 2 29 0x6cde815a328ab454db5972)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 2 29 0x62629a1451572285a454cc)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 2 28 0x2d2862433929473915298) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 2 29 0x439e289a480c5683300cd1)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 2 28 0x2ea155c692de24bc52672) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 2 28 0x4d1c60c560d2b19c8b8e8)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 2 28 0x50b1058de94868981e376) R11 6 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 2 27 0x159ac2949c1e58580dcf2) R11 6 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 2 29 0x196e6853264028b63a8725)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 2 29 0x6943aa28d68a2523ae6a66)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 2 28 0x21bad66e1b09b4a456d2a) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 2 28 0x96d7b31a0d8cc4b8560c6)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 2 28 0x2b18dd494525bad6d5ac1) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 2 29 0x469db0d9594acd95a11c49)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 2 26 0x114dd86324845338e688) R12 6 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 2 28 0x6498612a136e2242cb693) R12 6 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 2 29 0x2b737598e882aa5b91c0c9)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 2 29 0x6c9b49b0a2776c867b574d)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 2 28 0x38d32e6ca718d9b8b3469) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 2 29 0x4908068b00794d746e4075)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 2 28 0xd2aa5168db8ac917584a1) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 2 29 0x42608cba0ad158917b660a)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 2 28 0x40b9922ddab660d788ac5) R13 6 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 2 28 0x8a6ba030a30dc36394c6d) R13 6 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 2 29 0x1acd310674b756c2361b26)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 2 29 0x32088350687246a58188cb)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 2 28 0x961c0e32eaca34098429a) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 2 29 0x426a37415e15baa4a315a6)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 2 28 0xd5547579b31db64693973) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 2 29 0x397241594b51da94740d74)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 2 28 0x51db255811366314e59b3) R14 6 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 2 28 0xd08da6c8604949c591d6a) R14 6 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 2 29 0x322d28031c980545a6c211)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 2 29 0x36a2453708a5ea1688c8c9)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 2 28 0x2518c86db1456184d8390) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 2 28 0x2c8b9904e556db121da26)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 2 28 0x7688e5c9d360574b45708) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 2 29 0x483121668108cd1e82ad6c)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 2 26 0xc885645146cf3bb65ab) R15 6 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 2 28 0x8a296674d530063a8858d) R15 6 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 2 27 0x185c532290ea858683666)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 2 29 0x5a3449c79e56a44ec097a6)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 2 28 0x4b6a03a856a3a34d9b85d) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 2 29 0x1060a947184a5c03206b8b)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 2 28 0x32a583b2288a720320384) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 2 29 0x305035c18346e87499b38d)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 2 28 0x346d008c31662f6cac38b) R16 6 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 2 28 0x580425ab3bab0e4431711) R16 6 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 2 29 0x3c8ccc08d646572d74415c)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 2 29 0x2782d046c826d66a755b56)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 2 24 0x35320c7293657886f5) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 2 29 0x2b4b59a42e8153616cc640)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 2 26 0x29002d09a5989e862026) R17 6 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 2 29 0x204854cb68c484abc2d753)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 2 28 0x962690cd08b341b134a0b) R17 6 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 2 26 0x2ccca699476975591b80) R17 6 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 2 29 0x67aeb0c82425147118b51d)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 2 29 0x5a597507b5401da80da1a6)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 2 28 0x506d85475c0042cd9b4d4) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 2 29 0x3459a513427a296cba1126)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 2 28 0x24361d92e55019b1a06a3) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 2 29 0x60541a554a75d8c6648b28)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 2 28 0x45b36a6cc55b09925dd26) R18 6 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 2 28 0x82956246ba69a10119845) R18 6 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 2 29 0x3d8ba1061ec4406c492b35)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 2 29 0x44cb796989942701b6e08d)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 2 28 0x384071276ca1534a4a509) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 2 29 0x46c692a31dcf6b508da0e1)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 2 28 0x708d20695ba2a75ca2af4) R19 6 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 2 29 0x1ca4c28d2d0c682d8c8aa2)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 2 28 0x5968ee34b3abd89addd29) R19 6 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 2 28 0xd931866a574c21c090b6a) R19 6 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 2 29 0x6d0a8ec69bc86ba52ccab0)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 2 29 0x6b2ea40701d6a99120874b)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 2 28 0x51e05d39c504355d59cd6) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 2 29 0x4c444b15843048e02c24c5)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 2 28 0x858ac9003031704833c34) R20 6 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 2 29 0x1d2398a462b443a8af038a)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 2 28 0x48088016941d8c52ded65) R20 6 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 2 28 0x700a168f596e51b6b2c64) R20 6 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 2 29 0x6d1230399e94925295c869)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 2 29 0x469b01049e11ea18b95925)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 2 28 0x20a704694a40750c532c5) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 2 29 0x3ac4523859d74aa9419c58)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 2 28 0x66a434a09a0c85c8a0d08) R21 6 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 2 29 0x3453923c1488b89551a820)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 2 28 0x5409b374a44c8ae39c7a0) R21 6 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 2 28 0x86101aa76b31456894541) R21 6 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 2 29 0x6982666d3614554d63075a)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 2 29 0x338c11a59e99c730b12020)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 2 28 0x208b411996b07b0774bb6) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 2 29 0x16428f40e3c434644f4314)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 2 28 0x8aaa152a34eb8f68ad2f4) R22 6 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 2 29 0x36b4994bb07994f436561b)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 2 28 0x3222b5364182935250d59) R22 6 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 2 28 0x82222612bab26c0a6d0a6) R22 6 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 2 29 0x42c386c71c8e050abaa6ea)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 2 29 0x44c878d6140eb35a23294c)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 2 28 0x32206c4ca7b38004ca6d8) R23 6 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 2 29 0x5cde3b54418ce80c62e461)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 2 28 0x6563a861296b32896db20) R23 6 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 2 29 0x16d8d1b688012d148ad815)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 2 28 0x8ccb11d4011d342003814) R23 6 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 2 28 0xcc840c0ea14b724cc82ee) R23 6 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 2 29 0x60e678c261570260d76b06)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 2 29 0x6476315126a6a82db28c18)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 2 28 0x52843686e434849a8251b) R24 6 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 2 29 0x40c306b92e61c2065a648a)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 2 28 0x663555018484a09980db2) R24 6 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 2 29 0x69414f5da865a78c302d89)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 2 28 0x4f50d5b1dd75ba280bc2c) R24 6 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 2 28 0x6b0724b034122eda4980c) R24 6 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 2 29 0x15a40c6398d113b6aa49a2)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 2 29 0x5d514644ad32b6c0213c0a)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 2 28 0x376231440294acd7aaa19) R25 6 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 2 29 0x25a89208a18625a3683595)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 2 28 0x5240c1c031906a8caa518) R25 6 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 2 29 0x64ed305d440ed609519da4)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 2 28 0x8211a5d948694cb64bc68) R25 6 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 2 28 0x2d9689c333a44e8ca9276) R25 6 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 2 28 0xb8989452418da06833ce8)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 2 28 0xba9881405acea10b334e1)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 2 28 0x2b19404b541b3ac68411c) R26 6 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 2 29 0x52ac2d3b81c95c89228215)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 2 27 0x17508a714b5dce52d5d9b) R26 6 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 2 29 0x6399a610eda8997295e2d6)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 2 28 0x88068892614aa735b2582) R26 6 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 2 28 0xc76ce2703a12c2b126592) R26 6 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 2 29 0x1848171c61013036a86ce8)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 2 29 0x40c176b81889ed73c2208b)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 2 26 0x23420824b1c76c113743) R27 6 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 2 28 0x3521594b4105aa0c8c6cd)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 2 27 0x1a98210d4809c44d96a9d) R27 6 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 2 29 0x37634e8d1894da948564f3)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 2 26 0x912e25cc33ccd2a248e) R27 6 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 2 27 0x5ea82301c75b0300c820) R27 6 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (Digits.leaf [0, 1])
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 2 29 0x584a45d04a466a554a20e5)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 2 28 0x382329a0944aa59691985) R28 6 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 2 29 0x506154620ec1aae4b5d409)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 2 28 0xa32102c569aeb2e888171) R28 6 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 2 29 0x1d64aeca8a872cde4a1dac)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 2 28 0x990892a921146ac2a3293) R28 6 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 2 28 0x24a7b0c9e165301885a90) R28 6 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 2 29 0x66e354d1126892a392e744) (encoded 8 0 0x1ae971) (encoded 32 3 0x8e6528ca4290c6cdd194a4c5bdac52dea4310709841) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 29 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 29 (by decide) (by decide) (by decide) R29 frob29 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 14 at hle
  change d ∣ 29 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor193

namespace Factor194
def F : Digits := (encodedSized 8 3 47 0x5342966198ec91ada50e8841607352a46b2)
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
def R2 : Digits := (encodedSized 8 3 46 0x21a48185615753a315aa12d70e8a3131443)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 2 22 0x200000)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf []) R1 6 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 2 3 43 0x40000000000)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (Digits.leaf []) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [2, 1, 5, 1]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 46 0x1555aa8b4e0460b26cf44927ad7723abaa4)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 44 0x929605d327120651a944802172d8d40c0)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 45 0x29a19469667022aecd9a80a6c1a02751a1) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 46 0x233911b5603d9879932261548b775b04924)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 43 0x968825435b175682172038ad045ad4e5) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 46 0x2132167510a1a9a75882c1d40d2a5450ba9)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 45 0x2db4a43ba1253b5369e9ac8020229264ac) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 45 0x29163895335b1cb42023ac70879e49da83) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 46 0x22af14313a3c9d4759364b4b9b35d372541)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 45 0x351d0e26640282f3502a0561bb6d8f684c)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 45 0x4b1506e6966d584b8e008003476c42c0ce) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 46 0xc366541d7150d98a01b64c8f5a339b42b4)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 44 0xc30cb37542d4820db458302604aa6a39e) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 46 0x22b59c837063564b3a6a70c8f22168a582e)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 45 0x1cf207468e5b2323a5424db112db045d5d) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 45 0x128c8eeaa1904c43c557700540f0c00069) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 46 0x25418903c4ecac0a298b25662b174cc1ad4)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 46 0x13b6bcf52a688b89548d46919d9356e48eb)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 45 0x2a249a42cb60b2f690c66cd636de985ce6) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 45 0x6a132d1c1ec0861538446da4819ec051a3)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 45 0x1164ba109b2f1c61013b9390d90b971060) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 46 0x3568b0aea5bbb326e5410cc28c96c115a98)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 43 0x542f2da019bd5b65326e06cd36af4361) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 45 0x3b6c081ab14cb0313b355c428cd232c4dd) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 45 0x26a931633276231442ea938c8ad494ed36)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 46 0x15da5cddad34c53505a35b2315226c2e9b3)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 45 0x235db9e98006249b880a8982028e65059b) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 46 0x8b18b0a04114d06ac9991c96625ed83385)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 45 0x1064aeab0c184a731a9aa06e53ae2d3988) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 46 0x140721852136d8430123520b1bca898532d)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 45 0x1b21c2ed90cd646baad923a61925c12233) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 45 0x1670d255b695581303652221e636aa6828) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 46 0x341724b3392671cc3635414884ca606aa20)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 46 0x1381955b18d40a5b44cc1b1ceb80c669361)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 43 0x1248e8611d0c22e26b590b6832331d730) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 45 0x245389b6834a46e84f1786d4aa412b0531)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 44 0x90e24c175549a9406d2f1949d61ca6d0e) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 46 0x2a644aae591414a4c48bae616165c930686)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 43 0x103a8d74258b168311ab034442b34b319) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 44 0x78852b0ab76229a0c329a0e0c424ea8a4) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 46 0x1b4d8c75a63a95690b76304aa08ae56b0eb)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 46 0x132e61b46d5acb58115e84970860016d8a8)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 45 0x194bc10cf00de465a2a90caacad8db1d08) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 46 0x2d099cc5554af1c964ae02e762400a934b4)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 45 0x55a5d4cc439141759580eb263501c4189d) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 46 0x286107a476e38528550cadd5a616149c25b)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 45 0x41840b14ac8b0c323568e986944e0cd6db) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 45 0x2466816276d1016e904b6c44d69aaa60ca) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 46 0x1a05aa2c56c82e0b00a57a381836ecae203)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 45 0x4b76b635751602d8c0d00618a054b9e0f6)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 45 0x205b78b068386d4ec1cc06d28780829ae5) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 46 0x1d8f574829566d4f3cd93abaa8a8b910813)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 44 0xadaa200006da4ceb33c71aa02892f44a4) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 46 0x1a4a626b786b49a7439b1695288c590690d)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 45 0x2b4e524db68180c336c6ae4cd4d4cf54da) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 45 0x29094317495506a46ec3992b25b194645e) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 46 0x106ee7a334087074dccc9058801446eb072)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 46 0x1b80aa01d602b3ca1ad9cb4c8526c1b3401)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 45 0x22c41a82ae413719293b2a86b494b9b714) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 46 0x2c3b5ad1858a49a25740a0d60465dd25aa3)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 45 0x2908c98b11896885831930801c159b4568) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 46 0xad5030c45a418c446844655623a8353145)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 45 0x498c8400506364803a214c5141127002b2) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 45 0x34a96ca2e980675c6240f1404aa4695553) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 46 0xc95268678c00b504b25aab54d7b4471cae)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 46 0x36d6a72a8ea0c1669921d64c6889d11b48d)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 45 0x4c9dd5abb0208bb14c362e803233489973) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 46 0xeb0cb9d82a47548187261e39230c246a56)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 45 0x550a181282710d5b9328cd07305b9b0992) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 45 0x4718b9c96656d81d4cec52d13902930d98)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 45 0x16a6c860215293915616317b4a1640e294) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 44 0x31248922c0e4306545789c19010bb67b4) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 46 0x1d42d3156b45b5a229ab51bc852020898d4)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 46 0x226c08a296b6f62cc845ceb69b8f2695180)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 45 0x1ca6c7380561448e58a4817a434628b4a4) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 46 0x14ae86882598c03996cb974576c2a2d4cec)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 45 0x4688aed176b5559cd756c45190b14a8a45) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 46 0x28491b61db5c2d22ec2daaa98a493d9c994)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 45 0x42602c11a0d73b33d9971b6ab15b75508e) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 45 0x564511402546dd7664dd19c0bcc28ce273) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 46 0x2aaf1ad9c1e451d934c02ea1436481b6190)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 46 0x2619cb9b619a6a0a9d5c1ad182b6b5488d9)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 45 0x2a0956495c59a61ac85790203b9261e92c) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 46 0x91252c28ac401744ceea2601629c28e766)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 45 0x5090a0144d2e502479e2cc896828a1c58e) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 46 0x1b7420608b1da90f075cae1b9469b3607ab)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 45 0x115a81ecc828482061d08a8954323b2046) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 45 0x2d64c3184d634788b5203031e8d586538e) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 46 0x2114369eada94965b930569b1dc6c470759)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 46 0x307ae748c63301194745283a1a832729c68)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 45 0x4b2a684d4c3a934d8e1200a03063399488) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 46 0x1955bd8abad921ae2c7006a40d84ba50710)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 45 0x228969bb6e1706cd4b3c95b5380a21d3b0) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 46 0x15c8d8edb5bb4a2e9258d0d360198a235a5)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 45 0x24e42ca8b3809491b690994544e1623791) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 45 0x34930e300c8eac0e251d0680211a5962ab) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 46 0x9824bb294e726c20c8ab6570998836b376)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 46 0x30d86a552f40a867444a62d6c2145868d49)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 45 0x284c2e5c458e8643553bad8612e3d6e0f0) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 46 0x2d1359897b1c9baeb340a6e7aacee44d0ed)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 45 0x305c769c03335133828a313ac15c06c455) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 46 0x2880b3b4848aa0116019bb04a263421ac4b)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 45 0x41b09462a37b5716a928f12ab0ae7154d4) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 45 0x61434eb35524284ad9520c15b3337b66da) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 46 0x25029475943b9a7b348e951b819ae1864a5)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 46 0x2822479509e98d861cce54a4b2368373d63)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 45 0x118c4cc3b1469384b71c250f1604485496) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 46 0x11cd0ba2029a85d980d020606695325ba80)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 45 0x549014b486486434525584910c455a6b0a) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 46 0x28cca590926cd66ae043919d2c2214c1c51)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 45 0x46024c92e8040842511b8a74494b8350a3) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 45 0x5402cd0d0956e4624e28e3632a34caa514) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 45 0x33b0664234a247535acae3419a603133a6)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 46 0x2191b435066d831add6cd4c4f08ed22edae)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 45 0x22cec520ec4c1295aedc54a4b87006961e) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 46 0xe5628a678545960d2736892604ca01db83)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 45 0x2cc9399a5aaeb1220e2aa8966da91106eb) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 46 0x1685c2114990d106299c62a81c482726a76)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 45 0x16dad6d93148129036432e6ee15520e41d) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 45 0x181e54390e659cae5739539988d8455a1d) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 46 0xe154875a326186a351808575c1a999bba2)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 46 0x16800568b2276002c2c3c51949665ae28ab)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 43 0x96a862158748c4c68a9a8b55b4c80c86) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 46 0xebac32c853ae0459c9538284a60d4516c2)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 44 0xc5b32ec18550d4e45156bd717456d5221) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 46 0x9c1b8a0a127493a2c253b6045044dad163)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 45 0x168a01149a82429140d3120e2a1549eac4) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 44 0x77695bb83c18da8d998521865451442f1) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 45 0x479c96e38e31d654cc60de6ab980ba67b1)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 46 0x1d1a894d1094aac9b20c774222774458b6c)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 45 0x178bc194b3cd30d41223b6a1c72c106450) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 46 0x8b106e26a4c9b1548284506c819072acb3)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 45 0x366683034ba9aae0873da44c97597834b6) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 46 0x304b4a8570a586c505315a588654e2aed2d)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 45 0x1b2676e2630db243aa655e3b3330324ab2) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 45 0x67a56e4444846590851b838d175a2a4951) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 46 0x1325a9707a260dc30255595a140f0b86069)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 46 0x26a4d2a3ad93822957b6901888132a66bb3)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 43 0xb4488b9a6a57aa5020696465739a3d36) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 44 0x4d419c0658b56b4951840a81122194ac3)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 44 0x534531d851b1ccbd4db434860a46844e8) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 46 0x31d248041344ad28ccc95b6623b58914b49)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 41 0x49016ecca581d68eab6c89509c3396c) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 44 0x68a78698005068ab1068a3b26130ead48) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 46 0x32ad5612ac6775acd46db7582d0b4594d9d)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 46 0x1e60228219b31396aa85ad0394aa68e970e)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 45 0x4823835cce1acd36a124b44da7325011a9) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 46 0x2e54c9490898e445c454ad86299b019d6c5)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 45 0x6565872a0c95b82b0291664d28d39ae484) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 46 0x2811cca48f405568045379bb598d4262c1e)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 45 0x46d6186c6c68830108a50015d9a268a46e) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 45 0x359dd4d02047580c74c27308184412555c) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 45 0x1c6a8ab586d01794858d31a59ca6392130)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 46 0x13b912cb0ad6cb46410ccc3083d0b569886)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 45 0x12da8ec040db4c9e448b6ca1c736a4b966) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 46 0x368abd743a31b08584d2b33311b517140ca)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 45 0x5a03b0375816bb62b26149a24a4a68d6e8) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 46 0x1bc5a4cd51565640d2a5670482159a424e9)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 45 0x1136d1d469ca82aac55050d24a91b81055) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 45 0x459444870d248da1398d427338e2690cc6) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 46 0xd4563a218cb0e45638ec8e0c1c0045ab50)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 46 0x12975523c8e5864a5a406596915836ec54a)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 43 0x594d6cd241c704d9b094c4075a8654b6) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 46 0xd71385a059a68cc51627a8952d55a63c84)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 44 0x4f2b5234bc938d576606075395c9ada2d) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 46 0x2e6422dba12d66c0e685d2430861ccdbd88)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 45 0x13540813213832260ee933a45964c5d901) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 44 0xb692d817684eba55ae570cd09a8193230) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 46 0x1a54cda50a44b6b43b962a46caa404dc695)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 45 0x6a25783d2074c699833d4d35486b8664b2)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 45 0x12e62a986e7344f526b0e5c4eab4006286) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 46 0x15598a5d089d74c6b2d0a2aa532ac8ab356)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 44 0xc88065c2b529b95b5d4c8d2ca95b1bb9c) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 46 0x1511d52181bd02a9bc68a6119c54310c4f6)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 45 0x4b3030526d81c85ca462b2ced54aa55271) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 45 0x286c28a31b80c98045ecc08cbca0b65791) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 46 0x356f115d655b0eaeca2884c4a5c4b5ab728)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 46 0x29ba8558363288bb289894109262c753b05)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 45 0x224a252ae5da8a94462160a280b6cdcd0b) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 46 0x2b388b6d0c525c0da8a44e3a216b4b730c2)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 45 0x189151d4f61a2498491cd0a6a9322282d1) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 46 0x33651cd144d6db87321ec0e925daeb0b502)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 3 45 0x435b3aea19d04d6653012aab0728111761) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 45 0x4cf265c7ad59dce2893842022611666995) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 44 0xa2ed041442882438467aad65d86676b4d)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 46 0x13745acb00d49d43485a4d1a255445957a5)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 45 0x157354a78d676423631665595715ba1991) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 46 0x1a750c61142943bab4cc596da84ce26a518)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 45 0x58b1843da1bb026994600e099af17919a0) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 46 0xe60c3129233b13b48f163147558ac68383)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 45 0x2204c1b4c21b5083566253c1c5010e880a) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 45 0x62cda6c3b06ca3ad08ca915a96c9056a61) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 45 0x66ecb5d324619128582728330250aa9c60)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 46 0x2e36e926c83a20594510d42b69b1819d183)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 41 0x4d5bc0869276a2e59061b39a6329044) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 46 0x2ed460e201cd8c59ead5daea26d5d0c8c42)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 43 0x10a10dc2096c21e36eb289a47a1811adb) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 46 0x243442aac642c4c40b62ac17402d4ace544)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 45 0x4668c0ec9b41901a6b3c9375a8257a64c0) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 43 0x18d515aa02980b00cc21a48125803512b) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 46 0x2550a82a0c05320d592284cc864d53a25a5)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 46 0xc91832448b79cab1a1a8e43ad629041712)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 43 0x72ac568345aba03839022ab48ebb4c56) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 44 0xd5c9add40b9608639169e4420890c2318)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 44 0xc68045a05555a0b399b232ec4046cb3b0) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 46 0x30a5e50a61c406bb3ab2d8d4f0ba56dd02c)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 41 0x156081a8d96c44868920b564ed1acc5) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 44 0x2b39a6cd265b89e103d612a3cdb9aeb99) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 45 0x3c71b822708407262ae9b59a51713906da)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 46 0xc80a318c718a5b2470b18888b662149012)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 45 0x2340205b2479388a95098188eca669d8d1) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 45 0x2c46288a250194192a5d9a70329839b1a5)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 45 0x4c353057a6231c684f684d8b0299a13d9e) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 46 0x2526975ac4304aba438c82ab3264520449c)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 3 43 0x113c250294a155014bd95252480151988) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 45 0x2269a15c16d2e08578eaa511683596e58a) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 46 0x20c7481d8cb01009060390b0b118a71bc45)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 46 0x121b6935b00b1eb96c73a088700d2b93a66)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 43 0xa0825c8bd73db2c106837684d438c506) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 46 0x19454495a2670155d0b6235220665342208)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 44 0xdae35545d1891732456b174a981d232ae) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 46 0x34c24648b0dc50650d169114c37a1c18ae0)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 45 0x24cb195d421754f3c01c588db4684d0568) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 44 0x9690f596d2e3815ba1ac028e22d305049) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 46 0xd79e96b24b2c48a9c684f2b95cc68a0871)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 45 0x4466c36799252a43c821362a995dd2d88b)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 45 0x264525a1202406e0c6d96e6812f6615dac) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 46 0xd8c563466a8338ac86a406a0eb596488d8)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 44 0x50244e3896506aedb5a68831443c4339c) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 46 0xb155cc6ba8636cc16098ee6b280eb22a25)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 45 0x123466eb092164f0624ce524c41a916051) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 45 0x482e91a45a99834aa146c6cc867159a035) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 46 0x285262c391574ac1ed61018caac060a3a5d)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 46 0x22cd2a84d26d75d33ca1902261b0b2f6695)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 45 0x137450b59636b4c34e512edb040b24d265) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 46 0x256767ab315a8dd9276b5938991b2c9429d)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 45 0x409037004e0500a9005cc4075942922020) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 46 0x36b0969dc70b5e51da23cec32a564b0a809)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 45 0x23aa661966a73919535a7400169aa9c91d) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 45 0x66636ec305910a014b54e379902b4d6a8d) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 46 0xc302c014b636d268940d23013d14ae60c6)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 45 0x57658c129bc68081a9d58e690015754213)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 45 0x4cc8ae4b40d6b70d3240d843387460c0d4) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 46 0x1dbb4d70768b339a3622325b8d326d44c11)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 44 0x81618374cc03ab6081813d96206b06628) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 45 0x58283a571e08b240c62c622260d9a1bd32)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 45 0x2b1a34270db25a02484a9c240711d943a3) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 44 0x9556b359e21638475a98eb6b0924ced6a) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 46 0x2e6ac58dc640a55036f333601812e2e0430)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 46 0x20042bb57a0b860ac8664adc0331a8918c8)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 45 0x1ce44ce1607743b3c8c6f628351a40da6c) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 46 0x18ba96d268542a10eade02235c719446680)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 45 0x43292ea2369a8a1c910c1e4f3d41b10b98) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 46 0x2101191e4522b419bd13088cd1ced95c54e)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 45 0x27086a4b36c3100e4f36d00e36313760ec) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 45 0x45aa326b89db1c93b0440326d0a6653414) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 46 0xec18b52b5609cc30a6d54e8ec62a26d88a)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 45 0x2d1b91cb502a8cd269422c64369451b799)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 45 0x47b5672a198098b232acd399b8434e3143) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 46 0x148604751983a9b4c1ada3454840b985104)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 44 0x656b0d4c5386d0c0e09951147ae10e8d5) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 46 0x1bb804cdaf1463300351c9640a39136ed10)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 45 0x431eb4669e44b19ad7298aaccb8058bb19) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 45 0x1672a0bcd20de28205a8dd0f2b7306b6b6) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (encodedSized 8 3 46 0x10b9c91d0f543639981e33124486551b799)
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 46 0x31a9ab25014741cab92b355aeacdc863402)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 3 45 0x1722088c6d1338064552a9a41381c626f1) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 46 0x2c1a6cdc6154801736f2409610b0302490d)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 45 0x68060501a631e71e0dbb9ada50cd840153) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 46 0x3219cd12b124a113389948984c431d23082)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 45 0x48f305896bc49811208518252533a09891) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 3 45 0x6b81d320e625498c9902dc26b0f4d20715) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
def R37 : Digits := (encodedSized 8 3 46 0x30004571b618c9b1b6b23750b35a30954b3)
theorem u37 : PowerClaim 7 F R36 1 R36 := powOneStep 7 _ _
def r37_2 : Digits := (encodedSized 8 3 46 0x363184cc79ed6646dd4644391a6ab89c69c)
theorem p37_2 : PowerClaim 7 F R36 2 r37_2 := by
  exact mulStep 7 F R36 R36 r37_2 (encodedSized 8 3 45 0x4cf473339404005d61eae9a82485d71032) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 8 3 46 0x192a94a58c27487588554130626a394b421)
theorem p37_3 : PowerClaim 7 F R36 3 r37_3 := by
  exact mulStep 7 F r37_2 R36 r37_3 (encodedSized 8 3 45 0x55a0b531a086257612e8733b3c490f0d8d) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 8 3 44 0x63162ac868481aec220d396da0b68b90e)
theorem p37_6 : PowerClaim 7 F R36 6 r37_6 := by
  exact mulStep 7 F r37_3 r37_3 r37_6 (encodedSized 8 3 45 0x251e49689a0486c803135a0c92d995ca21) R36 7 3 3 6 (by decide) p37_3 p37_3 (by decide)
theorem p37_7 : PowerClaim 7 F R36 7 R37 := by
  exact mulStep 7 F r37_6 R36 R37 (encodedSized 8 3 43 0x195c11383a406b3b6636eb06cf6586595) R36 7 6 1 7 (by decide) p37_6 u37 (by decide)
theorem frob37 : FrobClaim 7 F 37 R37 :=
  powerStepAt 7 F R36 R37 36 37 (by decide) frob36 p37_7
def R38 : Digits := (encodedSized 8 3 46 0x2869374c554c40888d4adb3410031650923)
theorem u38 : PowerClaim 7 F R37 1 R37 := powOneStep 7 _ _
def r38_2 : Digits := (encodedSized 8 3 45 0x52d22a2b2c46590a23677561668960cc71)
theorem p38_2 : PowerClaim 7 F R37 2 r38_2 := by
  exact mulStep 7 F R37 R37 r38_2 (encodedSized 8 3 45 0x1a54d63d9a8f1cc0ad8bad83534d350c1c) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 8 3 46 0x358c5b2cac1612584895af0d816d8795400)
theorem p38_3 : PowerClaim 7 F R37 3 r38_3 := by
  exact mulStep 7 F r38_2 R37 r38_3 (encodedSized 8 3 44 0x488b2c06b648d0e8944f0a0ab4b6c6625) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 8 3 46 0x194b3c55870b89ae8c1c2cccb37924712c9)
theorem p38_6 : PowerClaim 7 F R37 6 r38_6 := by
  exact mulStep 7 F r38_3 r38_3 r38_6 (encodedSized 8 3 45 0x14f0c12676b5e12c18b7b484d80d6f6ccb) R37 7 3 3 6 (by decide) p38_3 p38_3 (by decide)
theorem p38_7 : PowerClaim 7 F R37 7 R38 := by
  exact mulStep 7 F r38_6 R37 R38 (encodedSized 8 3 45 0x4b138e985a649ba516e311926a2e31d9b0) R37 7 6 1 7 (by decide) p38_6 u38 (by decide)
theorem frob38 : FrobClaim 7 F 38 R38 :=
  powerStepAt 7 F R37 R38 37 38 (by decide) frob37 p38_7
def R39 : Digits := (encodedSized 8 3 46 0x28bb0d366a0a1e684b16d08892c1ac14c43)
theorem u39 : PowerClaim 7 F R38 1 R38 := powOneStep 7 _ _
def r39_2 : Digits := (encodedSized 8 3 46 0x1a4842002b0d58b0b32ecc155b52cc738c2)
theorem p39_2 : PowerClaim 7 F R38 2 r39_2 := by
  exact mulStep 7 F R38 R38 r39_2 (encodedSized 8 3 45 0x4d9831a4d08543960c565160c70a431028) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 8 3 46 0x2a5518b64487982404ab64d9928b6ba0064)
theorem p39_3 : PowerClaim 7 F R38 3 r39_3 := by
  exact mulStep 7 F r39_2 R38 r39_3 (encodedSized 8 3 45 0x1219c5b6195702d349c5803067546c66f1) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 8 3 46 0x1e3b0bb030917201da69c740754e341135e)
theorem p39_6 : PowerClaim 7 F R38 6 r39_6 := by
  exact mulStep 7 F r39_3 r39_3 r39_6 (encodedSized 8 3 45 0x4a9976b000183d43ce2391b9c333a5279d) R38 7 3 3 6 (by decide) p39_3 p39_3 (by decide)
theorem p39_7 : PowerClaim 7 F R38 7 R39 := by
  exact mulStep 7 F r39_6 R38 R39 (encodedSized 8 3 45 0x11102092cd4eb323b2c5648348e266e90c) R38 7 6 1 7 (by decide) p39_6 u39 (by decide)
theorem frob39 : FrobClaim 7 F 39 R39 :=
  powerStepAt 7 F R38 R39 38 39 (by decide) frob38 p39_7
def R40 : Digits := (encodedSized 8 3 46 0x8cae50901942624a6497996056e5d20db5)
theorem u40 : PowerClaim 7 F R39 1 R39 := powOneStep 7 _ _
def r40_2 : Digits := (encodedSized 8 3 46 0xd8d591d72dc34c2629466664e0547643a2)
theorem p40_2 : PowerClaim 7 F R39 2 r40_2 := by
  exact mulStep 7 F R39 R39 r40_2 (encodedSized 8 3 45 0x4d5b22650370ed3088e9918164eac2bba8) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 8 3 46 0xa19bda4ceaa4d08da16572af5a694b102a)
theorem p40_3 : PowerClaim 7 F R39 3 r40_3 := by
  exact mulStep 7 F r40_2 R39 r40_3 (encodedSized 8 3 45 0x525e87355656803268cd3642535e62c34a) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 8 3 46 0x21198132959a0992e22d0f491055d52820d)
theorem p40_6 : PowerClaim 7 F R39 6 r40_6 := by
  exact mulStep 7 F r40_3 r40_3 r40_6 (encodedSized 8 3 45 0x15192cb699d8c79244a351a53374874463) R39 7 3 3 6 (by decide) p40_3 p40_3 (by decide)
theorem p40_7 : PowerClaim 7 F R39 7 R40 := by
  exact mulStep 7 F r40_6 R39 R40 (encodedSized 8 3 45 0x608a44095055a1597aac66699a9d37168d) R39 7 6 1 7 (by decide) p40_6 u40 (by decide)
theorem frob40 : FrobClaim 7 F 40 R40 :=
  powerStepAt 7 F R39 R40 39 40 (by decide) frob39 p40_7
def R41 : Digits := (encodedSized 8 3 46 0xe4d22192b45a22b042806264a228868b30)
theorem u41 : PowerClaim 7 F R40 1 R40 := powOneStep 7 _ _
def r41_2 : Digits := (encodedSized 8 3 46 0x8d9ec0ab0d91078a72370261a569c0030b)
theorem p41_2 : PowerClaim 7 F R40 2 r41_2 := by
  exact mulStep 7 F R40 R40 r41_2 (encodedSized 8 3 45 0x1b9d01c8de662b60c4ab5b4282e588c004) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 8 3 46 0x1b2dac6a41030c10e5a000026998c08554c)
theorem p41_3 : PowerClaim 7 F R40 3 r41_3 := by
  exact mulStep 7 F r41_2 R40 r41_3 (encodedSized 8 3 45 0x1b8281278e8580a9aa6ae5b268580c37aa) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 8 3 46 0x231952ed143b0b424016261da00cd41ab13)
theorem p41_6 : PowerClaim 7 F R40 6 r41_6 := by
  exact mulStep 7 F r41_3 r41_3 r41_6 (encodedSized 8 3 45 0x20968e26d26f6925d1a9328c0a12c9ec8b) R40 7 3 3 6 (by decide) p41_3 p41_3 (by decide)
theorem p41_7 : PowerClaim 7 F R40 7 R41 := by
  exact mulStep 7 F r41_6 R40 R41 (encodedSized 8 3 45 0x44538b1a298264303a96ced29191b13274) R40 7 6 1 7 (by decide) p41_6 u41 (by decide)
theorem frob41 : FrobClaim 7 F 41 R41 :=
  powerStepAt 7 F R40 R41 40 41 (by decide) frob40 p41_7
def R42 : Digits := (encodedSized 8 3 46 0x136960015450316c1770215811a8582929d)
theorem u42 : PowerClaim 7 F R41 1 R41 := powOneStep 7 _ _
def r42_2 : Digits := (encodedSized 8 3 46 0xcae27ac024810a9ea56aa48224346ca14d)
theorem p42_2 : PowerClaim 7 F R41 2 r42_2 := by
  exact mulStep 7 F R41 R41 r42_2 (encodedSized 8 3 45 0x16f3aeb54b372b4d8420d24022e3933101) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 8 3 46 0x10cb0a7454c343415c62a140e3ae5af0616)
theorem p42_3 : PowerClaim 7 F R41 3 r42_3 := by
  exact mulStep 7 F r42_2 R41 r42_3 (encodedSized 8 3 45 0x134ed9c79a046c4699445982db436348d4) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 8 3 45 0x200db4a8086649a050c9a50e8a91188595)
theorem p42_6 : PowerClaim 7 F R41 6 r42_6 := by
  exact mulStep 7 F r42_3 r42_3 r42_6 (encodedSized 8 3 45 0x4c184ec2da4040f594b3920b28ed1a6d9d) R41 7 3 3 6 (by decide) p42_3 p42_3 (by decide)
theorem p42_7 : PowerClaim 7 F R41 7 R42 := by
  exact mulStep 7 F r42_6 R41 R42 (encodedSized 8 3 44 0x4595317883320aa52daab02ca6a968201) R41 7 6 1 7 (by decide) p42_6 u42 (by decide)
theorem frob42 : FrobClaim 7 F 42 R42 :=
  powerStepAt 7 F R41 R42 41 42 (by decide) frob41 p42_7
def R43 : Digits := (encodedSized 8 3 46 0x2b1989adc59ad6aeaa5a25d6ad683a9b222)
theorem u43 : PowerClaim 7 F R42 1 R42 := powOneStep 7 _ _
def r43_2 : Digits := (encodedSized 8 3 46 0x11a4b309831c8059d8d89266ddd68d64d5b)
theorem p43_2 : PowerClaim 7 F R42 2 r43_2 := by
  exact mulStep 7 F R42 R42 r43_2 (encodedSized 8 3 45 0x486329db94450b2da75ba96a41ae4ed82c) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_3 : Digits := (encodedSized 8 3 46 0x1561299516430632b05031e25e8b54e8b32)
theorem p43_3 : PowerClaim 7 F R42 3 r43_3 := by
  exact mulStep 7 F r43_2 R42 r43_3 (encodedSized 8 3 45 0x4011372c68226b01a500360e1824aac643) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
def r43_6 : Digits := (encodedSized 8 3 46 0x1386a73208cd9cb1480860b33615baee11c)
theorem p43_6 : PowerClaim 7 F R42 6 r43_6 := by
  exact mulStep 7 F r43_3 r43_3 r43_6 (encodedSized 8 3 45 0x4a696096768618a3b4681c48a61294e8c0) R42 7 3 3 6 (by decide) p43_3 p43_3 (by decide)
theorem p43_7 : PowerClaim 7 F R42 7 R43 := by
  exact mulStep 7 F r43_6 R42 R43 (encodedSized 8 3 45 0x48ca20660015d73636e36ac59291219412) R42 7 6 1 7 (by decide) p43_6 u43 (by decide)
theorem frob43 : FrobClaim 7 F 43 R43 :=
  powerStepAt 7 F R42 R43 42 43 (by decide) frob42 p43_7
def R44 : Digits := (encodedSized 8 3 45 0x640aa0364eae66f6d8c29232e192888ca2)
theorem u44 : PowerClaim 7 F R43 1 R43 := powOneStep 7 _ _
def r44_2 : Digits := (encodedSized 8 3 46 0xa2b57a9cb258691e0abd5a49e341d0951c)
theorem p44_2 : PowerClaim 7 F R43 2 r44_2 := by
  exact mulStep 7 F R43 R43 r44_2 (encodedSized 8 3 45 0x429b0cc0f59991a9846003d300c3db1118) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_3 : Digits := (encodedSized 8 3 46 0x23c48a5a45c45825b491d4684b2de149cae)
theorem p44_3 : PowerClaim 7 F R43 3 r44_3 := by
  exact mulStep 7 F r44_2 R43 r44_3 (encodedSized 8 3 45 0x57308b3c6cd854b126b2c44d2cc3ccb691) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
def r44_6 : Digits := (encodedSized 8 3 46 0x134f46e14d9223cc956e4db6c3a984e34b1)
theorem p44_6 : PowerClaim 7 F R43 6 r44_6 := by
  exact mulStep 7 F r44_3 r44_3 r44_6 (encodedSized 8 3 45 0x2d0596158677169c5a1c9ab7374a188ab0) R43 7 3 3 6 (by decide) p44_3 p44_3 (by decide)
theorem p44_7 : PowerClaim 7 F R43 7 R44 := by
  exact mulStep 7 F r44_6 R43 R44 (encodedSized 8 3 45 0x32489ab9482e3c504acb002342d615d4b0) R43 7 6 1 7 (by decide) p44_6 u44 (by decide)
theorem frob44 : FrobClaim 7 F 44 R44 :=
  powerStepAt 7 F R43 R44 43 44 (by decide) frob43 p44_7
def R45 : Digits := (encodedSized 8 3 46 0x3062e505d6b471d936c05128f055e280259)
theorem u45 : PowerClaim 7 F R44 1 R44 := powOneStep 7 _ _
def r45_2 : Digits := (encodedSized 8 3 46 0x1d82ca8b66a4d565112958e99b888b6101d)
theorem p45_2 : PowerClaim 7 F R44 2 r45_2 := by
  exact mulStep 7 F R44 R44 r45_2 (encodedSized 8 3 43 0x4e51230a27587400a5b1092ad188d18b) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_3 : Digits := (encodedSized 8 3 46 0x10125af46a55b455030c38250255c42400c)
theorem p45_3 : PowerClaim 7 F R44 3 r45_3 := by
  exact mulStep 7 F r45_2 R44 r45_3 (encodedSized 8 3 44 0x8092637990c6788946461030691c99043) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
def r45_6 : Digits := (encodedSized 8 3 46 0x36dac8a6032d88a5dc855735503844b46f3)
theorem p45_6 : PowerClaim 7 F R44 6 r45_6 := by
  exact mulStep 7 F r45_3 r45_3 r45_6 (encodedSized 8 3 45 0x4d188a35658d4304174ad3132841c96bb3) R44 7 3 3 6 (by decide) p45_3 p45_3 (by decide)
theorem p45_7 : PowerClaim 7 F R44 7 R45 := by
  exact mulStep 7 F r45_6 R44 R45 (encodedSized 8 3 44 0x3114db02680c71864c4f5d484dca8099e) R44 7 6 1 7 (by decide) p45_6 u45 (by decide)
theorem frob45 : FrobClaim 7 F 45 R45 :=
  powerStepAt 7 F R44 R45 44 45 (by decide) frob44 p45_7
def R46 : Digits := (Digits.leaf [0, 1])
theorem u46 : PowerClaim 7 F R45 1 R45 := powOneStep 7 _ _
def r46_2 : Digits := (encodedSized 8 3 46 0x13d9544ed1a4dbd74a2a859c494458ac765)
theorem p46_2 : PowerClaim 7 F R45 2 r46_2 := by
  exact mulStep 7 F R45 R45 r46_2 (encodedSized 8 3 45 0x1a84d2174ab62a56541c92d150a8129345) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_3 : Digits := (encodedSized 8 3 45 0x170c31b98586a6812f243158098e4b40e9)
theorem p46_3 : PowerClaim 7 F R45 3 r46_3 := by
  exact mulStep 7 F r46_2 R45 r46_3 (encodedSized 8 3 45 0x531e05636d273216868731623a93c8c64a) R45 7 2 1 3 (by decide) p46_2 u46 (by decide)
def r46_6 : Digits := (encodedSized 8 3 46 0x1839e93461838d20618b8a085a7ac42592e)
theorem p46_6 : PowerClaim 7 F R45 6 r46_6 := by
  exact mulStep 7 F r46_3 r46_3 r46_6 (encodedSized 8 3 43 0x6611365d64461c44d61124d32baaaa19) R45 7 3 3 6 (by decide) p46_3 p46_3 (by decide)
theorem p46_7 : PowerClaim 7 F R45 7 R46 := by
  exact mulStep 7 F r46_6 R45 R46 (encodedSized 8 3 45 0x4d4275d97385539bb408048f491a0d4013) R45 7 6 1 7 (by decide) p46_6 u46 (by decide)
theorem frob46 : FrobClaim 7 F 46 R46 :=
  powerStepAt 7 F R45 R46 45 46 (by decide) frob45 p46_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 46 0x10c8e56930b81b04e02a5a06d42c3baa5a2) (encoded 8 0 0x99323) (encoded 16 3 0x11223450451532995877734776276366124567357b6225641221) (encoded 2 3 0x100000000000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 7 F 2 := by
  refine ⟨coprimeStep 7 2 F R2 (encodedSized 8 3 46 0x21a48185615753a315aa12d70e8a3131473) (encodedSized 8 3 46 0x25ca85656dd0a8c9244bca6bb166945e2d3) (encoded 8 3 0x2ccb2e5b83c1c4d3b6c51256adb420a444) (encoded 16 4 0x1000004103000007035006200000410703006008245072020100000000003520000000042500000000000) (encoded 16 4 0x2242500125250010222030000320034a140010202a0540000000600011023031490006501353000021044501200) frob2 (by decide) (by decide)⟩
theorem coprime23 : FrobCoprime 7 F 23 := by
  refine ⟨coprimeStep 7 23 F R23 (encodedSized 8 3 46 0xd4563a218cb0e45638ec8e0c1c0045ab48) (encodedSized 8 3 46 0x18c7188569b71568a274b5ad96946341a96) (encoded 8 3 0x3599b66d0120eb95295b191b10daa766cb) (encoded 32 4 0x100000008020140400401110e6010000080000800000c04004630187004c2580ab280a00022698883480e3034044a127225292946200041) (encoded 16 4 0x1010202020202010000000003210106013510d0200000000000000070145000000030010100000000000001200) frob23 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 46 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 46 (by decide) (by decide) (by decide) R46 frob46 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 23 at hle
  change d ∣ 46 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he23 : d = 23
  · subst d; exact coprime23
  interval_cases d <;> norm_num at *
end Factor194

namespace Factor195
def F : Digits := (encodedSized 2 4 90 0x338033b033800000338033b)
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
def R7 : Digits := (encodedSized 2 4 81 0x19d81fd70000100009c96)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 40 0xf2542220a2) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 82 0x33b038f9115031401392e)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 4 72 0xce000001e844a8a166) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 84 0xe4a8f0ce5410d44064238)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 74 0x338000007ad033f0584) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 88 0xe844f62a5054da0062c500)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 78 0x307600007fa1558059c0) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 88 0xe41e34ece4da909ae562c4)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 86 0x304580007fe723c66c45dc) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 88 0xc062847c30ca453c30b60e)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 86 0x30763fa2ac2e198075b61a) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 88 0xc0d44ba860d48a1a505e4a)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 4 86 0x33b04645c5c009e71f9e1a) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 86 0x3b5215b518c48becdafb03)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 86 0x33b079e71670db6c8309f5) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 86 0x2a6845149d48bece30f93a)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 82 0x304a5725f0db6357da79d) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 79 0x45be5be45e405e1bba40)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 82 0x3f600000aaa9f69c09c9c) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 89 0x1068107806800016ef81079)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 68 0xf2aaaaa70daaa700f) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 65 0x117fee90000000000)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 88 0xf258f2a7f25800f258f2a7) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 88 0xf2aa58ff0d555555a7ff0f)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 40 0xf2aa58ff0d) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 89 0x18445c1981ddddddc599818)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 86 0x3088b83303bbbbbb8b3303) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 89 0x14011515213434342035202)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 88 0xcece00c00e0e0e0ec0c00e) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 88 0x980198923f93a7933f933f)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 88 0xfd7160f0018161819cf001) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 89 0x15901584ad4ec1f4ad4ed47)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 86 0x3c5bc9a24e057764ca5ebe) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 88 0xb000b1b87fc0f254608bce)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 88 0xfdbf537cdf350411edeea1) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 87 0x508b2e67b0f300c09fb4d0)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 86 0x3fae0c22b504e3444c8e1c) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 89 0x116913d7968282bd6e83ad1)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 84 0xfd72aaa8fff27f027fd57) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 88 0xa09bb1347efbb836c477f0)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 88 0xf2aaa67785dc489558f2b7) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 87 0x75b743fe88e1ed09741ef5)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 86 0x3f5c64586700f5caf5902b) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 88 0xbe8116a66527b7379337cd)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 84 0xc11ae3cb562c31d184094) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 89 0x13d156c1544f3cf1544da53)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 86 0x3f9e49ad5228874ae9b6ce) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 89 0x1a823a82cd2f5ae4b4d9cf5)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 88 0xf15c646907c302b47c63d0) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 88 0x9d2f4bad4619336ec01c39)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 88 0xcd34ece2d4ccc4535d90d8) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 89 0x1cb5827e9fde9363b108a4a)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 86 0x3c541d4d54fc73c3432e91) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 88 0xc18fd7e74a7c59dea840c1)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 4 88 0xc1dbc96d22e7dea251627b) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 89 0x16549a06a11c49d2c3df8c3)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 4 86 0x33b0845bb0089291c9b28e) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 89 0x168f580ba969d3b0745de97)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 88 0xfeb7e88530a0fc72821f3e) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 89 0x1b9d21ef0dadce9d21e9c82)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 88 0xfe8495060703bd180ae7c5) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 86 0x3076f19e360ed83b509b70)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 4 88 0xcdc67a1f55b817385033cc) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 89 0x19c000005c01c1dc19dc1d8)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 4 82 0x33b08b8383b8003808308) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 89 0x15340021213500150114000)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 88 0xce00cec00000000ece0ec0) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 89 0x19e833e133e8002833a833b)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 88 0xfd80000160016180fd8001) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 88 0xa0a8a7ea22000b0b21a8b1)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 88 0xce033b06b8057760ce024c) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 88 0x9a80e844b8a0b8108a818a)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 86 0x3f5c6760585076003f4c11) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 88 0x90f8d42230b80000919a10)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 86 0x3c583c67304580002c582c) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 88 0xe4a84440a0a8a1ca206244)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 86 0x3c676c1de06710004c115c) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 80 0x9a114044da10dac49a10)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 86 0x3076000040004045b07600) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 87 0x5a9b372c000001a85b3280)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 70 0x3c580000a1db670a80) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 89 0x17db7a6ca117cdb6ccb6cca)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 84 0xfe87600dbb933145eadb6) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 86 0x3f9e46452bcf3cf3f0a2b7)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 88 0xfe791914af3c0db6db9e79) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 89 0x19d844458581981998405d8)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 82 0x30bb3b388330330300883) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 89 0x14143435013415212001140)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 88 0xce00000e00c0c0000ec000) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 88 0x9b919d833e82a51338019b)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 88 0xfd719d70fc00fcf0fd8161) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 89 0x156454c0ad0a816ebd80157)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 86 0x3c58cec1b80282a0ce06be) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 87 0x4de0f2542b806becade144)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 88 0xfd8fd718b828d8542dafd7) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 88 0xa0bf7a22806b00e04de9a0)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 84 0xf163045a88822800db610) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 89 0x1c26feb4f08a0a91718170f)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 86 0x3f5c679e2145b1105f3b0d) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 88 0x9010916c5a38a066d0de10)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 88 0xc1e7ad06a18013b0f7a23b) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 89 0x1177f0c3638e8e501167e1b)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 86 0x3c675c586067a221dbf8e1) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 89 0x1a115f5a50beffe1054ea08)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 88 0xf2aa646ac7ff91f69cca03) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 88 0x91df475e7f199bd7a2ec71)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 88 0xcd08888999988666ab6ef7) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 87 0x4e96776f29f9f2793d6592)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 86 0x3c679d8cb0edd3a39fc559) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 89 0x1d290d3ea457a5ddb375b44)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 4 84 0xf150753942ad69aaf9fc0) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 88 0xf150b5ce276b1d8e27496c)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 4 88 0xc115c99f476b3dcb767ef4) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 87 0x50a8f176009d954d5971b2)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 4 86 0x308bb3838b0b4a9ef63d6e) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 89 0x169522a1c55686b986ee0ac)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 84 0xfd72960d7019aee94a758) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 89 0x155841f062789aecb49c8a6)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 88 0xfe8458025c0606b08f4582) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 87 0x7854c90257d06720b61554)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 88 0xfd8cdfaca5a0dfe125cec0) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 84 0xc116c2e2067608b0d8cec)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 84 0xc22dc5820ecafd7579174) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 77 0x19d85c004581d9c019d8)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 78 0x33b0b8008b03b38033b8) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 65 0x15200000002000202)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 3 64 0xce00000ece0ec00e) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 66 0x39100000111011004)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 3 40 0xfd80fd7000) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 68 0xce000000440044410)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 3 42 0x30763045c00) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 72 0xc04400004044400100)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 3 46 0x338033b00000) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 80 0xc08a0000400040454000)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 3 54 0x33b0458045c000) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 89 0x152015381d80001c1d8c117)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 70 0x33b076007670000045) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 4 65 0x1808a800000000000)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 88 0xfd80fd70fd8033b08b808b) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 89 0x15c454003704045015d4456)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 3 40 0xcec11602e2) 8 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (encodedSized 2 4 89 0x19298f907bac58a00938ed7)
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 4 88 0xfdb08b40b8b16000ff77e9) 8 77 78 (by decide) frob77 (by decide)
def R79 : Digits := (encodedSized 2 4 89 0x1a6402d1d02018b97021c95)
theorem frob79 : FrobClaim 2 F 79 R79 :=
  squareStep F R78 R79 (encodedSized 2 4 88 0xce308b81dbb58171a93080) 8 78 79 (by decide) frob78 (by decide)
def R80 : Digits := (encodedSized 2 4 86 0x3a5c83ca7e5cb865f0dd82)
theorem frob80 : FrobClaim 2 F 80 R80 :=
  squareStep F R79 R80 (encodedSized 2 4 88 0xcd049917e35812d6b8c159) 8 79 80 (by decide) frob79 (by decide)
def R81 : Digits := (encodedSized 2 4 87 0x74b907fccc18b972917291)
theorem frob81 : FrobClaim 2 F 81 R81 :=
  squareStep F R80 R81 (encodedSized 2 4 82 0x3045716385c8a03b68a0b) 8 80 81 (by decide) frob80 (by decide)
def R82 : Digits := (encodedSized 2 4 89 0x1433e4e923972e5cad41010)
theorem frob82 : FrobClaim 2 F 82 R82 :=
  squareStep F R81 R82 (encodedSized 2 4 84 0xc115c58e17224de5eb117) 8 81 82 (by decide) frob81 (by decide)
def R83 : Digits := (encodedSized 2 4 88 0x8d7ca6130fc6bad1f1170f)
theorem frob83 : FrobClaim 2 F 83 R83 :=
  squareStep F R82 R83 (encodedSized 2 4 88 0xfd72580d70272557ff000d) 8 82 83 (by decide) frob82 (by decide)
def R84 : Digits := (encodedSized 2 4 88 0xb6710fc808aecf66d7d818)
theorem frob84 : FrobClaim 2 F 84 R84 :=
  squareStep F R83 R84 (encodedSized 2 4 86 0x3ca646bb691094c1b8f303) 8 83 84 (by decide) frob83 (by decide)
def R85 : Digits := (encodedSized 2 4 89 0x1fd17606601e66180606600)
theorem frob85 : FrobClaim 2 F 85 R85 :=
  squareStep F R84 R85 (encodedSized 2 4 86 0x3fa2ec2e94ceb8420c0cc0) 8 84 85 (by decide) frob84 (by decide)
def R86 : Digits := (encodedSized 2 4 80 0xfd71fc9661706116fd70)
theorem frob86 : FrobClaim 2 F 86 R86 :=
  squareStep F R85 R86 (encodedSized 2 4 88 0xc2ec2ec0ec001e4b4e0050) 8 85 86 (by decide) frob85 (by decide)
def R87 : Digits := (encodedSized 2 4 88 0xf160f1618000019cf0fd70)
theorem frob87 : FrobClaim 2 F 87 R87 :=
  squareStep F R86 R87 (encodedSized 2 4 70 0x30b800008cec608b50) 8 86 87 (by decide) frob86 (by decide)
def R88 : Digits := (encodedSized 2 4 65 0x19c019d8000000000)
theorem frob88 : FrobClaim 2 F 88 R88 :=
  squareStep F R87 R88 (encodedSized 2 4 86 0x308bb0b8808bb0b8308b00) 8 87 88 (by decide) frob87 (by decide)
def R89 : Digits := (Digits.leaf [0, 1])
theorem frob89 : FrobClaim 2 F 89 R89 :=
  squareStep F R88 R89 (encodedSized 2 3 40 0xce00cec0ce) 8 88 89 (by decide) frob88 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 88 0x8bff74808bffffff74008b) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x7fcc00007fffffcc00004) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 89 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 89 (by decide) (by decide) (by decide) R89 frob89 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 44 at hle
  change d ∣ 89 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor195
