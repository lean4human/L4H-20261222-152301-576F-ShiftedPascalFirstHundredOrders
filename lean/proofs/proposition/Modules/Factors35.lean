import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor103
def F : Digits := (encodedSized 8 3 54 0xccf6a9920a0dcd8136880b990146a04743941141)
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
def R2 : Digits := (encodedSized 2 3 50 0x2000000000000)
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
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf []) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 53 0x399c4cb46a51d3710a5d220f2a5986626b8e8b5d)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 53 0x40a95800a298246c12a09d95556916d01126566e)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 46 0xb6886765598468332294b4830c1699b251) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 53 0x2a9b3492183206deae595eb9d26a2ca66448d88c)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 49 0x4a2d704c519744a3466290b9cd06a76210333) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 53 0x1a3693175818450a1a1634a1c348d6038815e90d)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 52 0x903a928d632bd4261b6160ebb9e8e0db4660804) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 49 0x1310608d70d8689bb730560ac4339a82637a2) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 53 0x68e813100534655a88b41801caebb68835a0c508)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 53 0x4076803795c666058acab1289311c704de22ecdc)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 52 0x4a4a1b85386a758144d18c2d4c1c111a1450430) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 53 0x6ace081041108c8661c752a4d571d5e28a8e00f3)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 52 0xaf59830d238600bd89566b0e89c214849701943) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 53 0x4128635396442740a126db46e824536b454c554d)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 52 0x2316ceca6da4845c8c82b370241676b5ed0ac44) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 52 0xacea5bc0c4423482b318cac14d681a00b57606c) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 53 0x6b2d92b540b5c8e214e61c1a396d25c89104d620)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 53 0x400a62c80aca54c26408f6ae8c2611825ba3089d)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 52 0x29920d663934168b2c88674aa618b6048cdbae2) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 52 0x29ba8014b5a244c79e4369182b055906e9426ca)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 52 0x73499186b6c081c232864946722b248602002a5) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 53 0x5188ba0263204025ba8aaa4c514e09e4457ad2a8)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 50 0x89ab0e0530201aa20356901b515ad110b3374) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 52 0x56e8f0a15b81d6092482ec9ea19c8a733d53958) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 53 0x176035980668c44194eb044315986ca56e9b26e8)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 53 0x531800075cda3cd6da679505ad61d58c466d6534)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 52 0x22461ec9c25814a482b4d16d005d2446a39210b) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 52 0x3a029db5b0e1069989568daa634619c9b034245)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 52 0x48b8c608ca91cb079579d3750a9d34d769ab792) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 53 0x3ca60c5091ca36a6c308e335ca2d76e0dd519c22)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 50 0x9c666853968ac4636d9cc834e58996687361a) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 52 0x81435a04d8041ae38ba830591888a4cca8c0598) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 53 0x1859723a285b545947442c8ce90c01a494ad4aee)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 53 0x6560946309ba924309ed85d71559c10513065382)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 52 0x2ab5236ad7a36f4aeed5b0a46c5513ad0b0b245) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 53 0x54eece8b2b16d7b139adb4a1ea92cf64db80e0f3)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 52 0xcc3566d63a2834e962d5179ba98a82ce470c524) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 53 0x6721b2bc4d61b4268e28d38531ae60857200e023)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 52 0x90932949dbb4ad09525b1a8dc546dcce2a844e6) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 52 0xd284a111608d24d0d51650ec620c03b41ba6219) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 53 0x269465c66ccd1176ce08aca182decea120cb686b)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 53 0x6874a76ab5cd577072278648051529565b146ba8)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 52 0x31b1555907222a2721361c917b326cc8a314c71) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 53 0x36805612cdcee683691483b8865dcb2704ce1443)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 52 0xd313b2888368aa8111694c5a4552750a86ec154) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 52 0x61cc8484c71a2452cb4f4c94492d8a971609a06)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 52 0x4e024e00a58c2569736c9d7143555caf36b6143) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 51 0xc22454f3189db1a548d615119ed184e4b103a5) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 53 0x10d1cf0aee91c2401752642d034bab480d772398)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 53 0x22e355d7a2bb0120ad5b8a024c2eca072e8503ae)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 52 0x8d3659b8919acb3d36a930a080a56c5200ebce3) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 53 0x55594e001502634c04510361d270cf474c652d42)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 52 0x983310c6a472cdbccc523a00c4e05cc04735d9a) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 53 0x40a56531582ab13179e963d4db2a884addc847ab)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 52 0x90090bc8371d786d833016a8054291b92ae4891) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 52 0x25522381d09055668e96a9680f59a06dd8818b2) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 53 0x228eaf65505119a19b118b076951511802ce1744)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 53 0x6591daa120b4515b090512335786d2d696d8cccb)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 52 0x2d312b262aad146a5bb3039da0086924895e034) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 53 0x65815a5821a1a6de5b2cce6ce6d0264b16221d5c)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 52 0xdb562b54149829324664326bad256c8e5c26673) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 53 0x274e5ac55c46b36c24e64916e3a40a0043b63354)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 52 0x3a4a3580435a842c8e6a190a265d25173ab154d) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 52 0x4ac0a0668d06210b44c888288694c9a5c09b6eb) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 53 0x423585d4e0c0a1465b2d29a9416682a85960cdb1)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 52 0xb4c91a69a14da960a268e400c12290b52b55d68)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 52 0x8ae513958cec34a3a5419169c54c92473266312) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 53 0x16e4c24876a8b18b77136a6f2b8818a976c946c3)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 51 0xd908e518b094765284d1b1399bc7525d02c534) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 53 0x1db0c01611212bac4b499c0991611738596e2bb1)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 52 0x2884ca06da80cd4b42d348dbd260b64093b2209) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 52 0x55139c29d250819b1183114e76258ca2ed33c63) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 53 0x4d5554ea6550a3a2369520345c9156b844908062)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 53 0x5ab594ea6b60c0218004697659316ad2e8d826d9)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 52 0x41a098c6e4dbccaaf0d23865c2559cd0bd592d0) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 53 0x5249d52ad6962a967948e910a964ad86224dd4e3)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 52 0xc4824d77616145b88a598c805993abba166e9ad) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 53 0x6cea71dcae1298167499202d082e0ed0e67900c9)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 52 0x8662c638ed46d9304c1533684ad60c8433b1b51) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 52 0x72e5b15048605ae84974b3b638890a20e61435e) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 53 0x16230c02a450ac4e8a2bb586cc84b8a22b4d591e)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 53 0x2ad654891b40c0b0c4405bce47358e351956ec08)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 52 0x554c228f60748e101288ed4198c1b544b0b580c) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 53 0x49054a3a9159e55a91abb354626625090a763350)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 52 0x22146474e659ba22e584bd1d374d45695b23b80) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 53 0x5ce496d6f2a1dc650740f386610dad2aae146753)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 52 0x4dba0c19b8b447606aba48a194d28674210dc2c) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 52 0xc8d7aa65dac269c396481c6e6b5a3241a81a2f0) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 53 0x10c6258a6d0a413600b56485e01cb852cc789771)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 52 0x98451e51ad85966d56a166d3c332139ab51d158)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 52 0x2966aca54243da2101b5eb9ec73cac371126b69) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 53 0x28a02916d44e14cdb8521189dcb291960e9716f0)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 51 0x11066c60dc313708216064b452bd8360e670c68) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 53 0x54ec415a2348492ad90a5681e74ca180c615350c)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 52 0x806474a1dc5e162874d4970041c2a285a8138f3) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 52 0xb2b04481eaf09a390e4d490585e51882ca0542a) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 53 0x535c24b28e718b24362ce3d0dab6694368a52374)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 53 0x3325b05cf32ac1408eb063926870cce4ee4aa9a0)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 52 0x2d6a207615756062e48a202db8151a3a02ac209) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 53 0x6258d36064908362946d33a02d4127442ca913b5)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 52 0x6e6505cac554bb078e571c081a24d292a40ac2a) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 53 0x622b6d5a46749066ae07502d3b2a90b4e3865419)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 52 0x25b79ea9e625b136f566112832514e005982b0b) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 52 0xd60d69a45b6509bca1a1cb65adb54041c8d395c) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 50 0x1cd88d65d234a8112162420d49b1570622252a)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 53 0x609166302db226901240e596035376828856ad9c)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 52 0x8508c9924819b4cd5360d4e10892534a1b5badd) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 53 0x64689042342e1023854cf3c9057647040dc20283)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 52 0x54cc6985b386873cd46eb1112c505962457668e) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 53 0x655155125a9b30292e909cc41a8136a85dc0db85)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 52 0x384560c262f5b711b20b58a8c850617b378a204) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 52 0x47096da11b5ca4a390c628069b26491962e9924) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 53 0x339cda1c8cd0e68e8734e1dab91d4c6b08ad2152)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 52 0xac6cea0cd8c814a42bcf620505a0a269c0de66a)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 46 0x128522d1c8644a0188298cc64c36a595a8a) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 53 0x3a614c2c0561cb95869aed2137b02a3908a06ccc)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 48 0x33111944e036460b902218ed55220da8d928) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 53 0x36d5a0e09ada1c7035cae3acb7620ce5848f2b76)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 52 0x44c64295dbaecf2094cb1442983a902f5674953) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 49 0x2cc08de421a14850543db44a140aad44aa8ab) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 52 0xd8e631126b5e15329b024171c6311c1832094ca)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 53 0x189294104cb0e206492829b5428e78c61db74c65)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 52 0x56a2110d435279cd9ed8246b4658a86c388a226) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 53 0x30cb52d2d12ada538e4c802eb6c08caa6cc4cb36)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 52 0x64a333105aed00882e2acc726cd19064420092c) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 53 0x2a9c22364500d09640a863bac5ad0152a26b5863)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 52 0x5997a601096d0a26a965e568a62249bb54564ad) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 52 0xc0cd2a1a3586b2c76c3339331897882046d8ab4) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 53 0x60ec3857986d62a60a556486460dc14ce3322472)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 53 0x3cad4b19906c3209a307088d3c6e61ca68345073)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 50 0xd374d4669b2e5445422ccd086a6b8adaec629) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 53 0x1523b6dc42855260b5525c18cb444d28484352eb)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 51 0x1198dc62460a76b4238a66e030cd4b595b6459b) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 53 0x4741b72d48c1c24b2e3da28cba53230d0d784710)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 52 0x23429db1961ec1d50255c36350269c3622e3a42) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 51 0xd54206d071cc64a042c355cb5b5214e19b276d) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 53 0x115b06e61031164adaece12b50f6790d68d9695c)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 52 0x844d842f1cda7531199ab805972d5b784b26a1c)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 52 0x2e26db643b1e31e271a2b46e955acc899d02340) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 53 0x134821848db7230915a6dd566156836360d73a63)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 51 0xcc536616cce64d02e71dd5aa656a12c1d05aed) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 53 0x396612885289c171cd0a926032e44f65444d908a)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 52 0x3747a1632c6d184b0d31cb21521293355a90190) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 52 0x863c132e255271398e534a2d506866c90c74020) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 53 0x62eb83324eb88d59d1ba617303aa0840f565582a)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 52 0x9451aa31bcab4754b4b1a962b15ac63024eac8e)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 52 0x2f362221cc20c26c0576e621754b2b570592913) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 53 0x26d00c46e36cc22c10224a75a8a52f2192195ad5)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 51 0x11dce2a4982c0557b30ca81cce49b189b3997b5) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 53 0x1aa15ad89832052092d990050ac806e86c80eb55)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 52 0x8f032009baf5a22b73893a52874cc4583c325a6) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 52 0x26062902132ca8996a0cb872058c415aad21ce4) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 53 0x27b269a2d4502ccba342e0189af388b1699a9d1b)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 53 0x6a42621cc2c6a288c8a604905cd9522a03b0280a)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 52 0x27585a000b086d4449264c4b460d9561107226a) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 53 0x6430530da5b44a4852a89e5906ab460d6b6f1b95)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 52 0x305c6593384089cd0a7686b439b0eb44b79471e) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 53 0x279b8f4132a4218384cb618757ad065488c4d370)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 52 0x39405642b419b185b4431029b90286ac001a704) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 52 0xa0bb44ad4b76b6db345062d90b2224054b4b894) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 53 0x14eea80c29da85b1b94944d6dcd901a548a1d773)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 53 0x3418c058e0d324005ad3b4329ada44c79845cb91)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 52 0x8e0591d2816a1b456905cb9a4750dc11c8ce651) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 53 0x3c423069b3b7453654950b3a6681a8ea2cb9b14e)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 52 0xce538925448cd943b5170c654e139e229c980cc) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 53 0x255b84555574b511c29cc28ab92bb0c122ac2582)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 52 0x41585ab54b9534d56092c12087122011831d92e) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 52 0x846735503543a0c2cbae90c258cc04d85d60b83) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 53 0x5d5b75ac9dc9228b74e8c36e398d2e56680b229d)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 53 0x1856c9d25c49c6838f296b2eca350eb6240f6b30)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 52 0x223d14545cc249154c3113b07a400a225d550d2) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 53 0x30c6cda19a463a082dd04942d2815886998db516)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 52 0x2a88a9c558c46cb0762402983760da05aab6311) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 53 0x330c16678e50dd9c06434d459a51424821c93250)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 52 0x59a733c59b2659bcc8d2d2dbb5230d26b919d09) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 52 0x69958c20d193d6c04bd21d73b13d896f29206da) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 53 0x11b319545d65ad0409a284b220934a1a590d0cee)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 52 0x23618b8948480ed38c0296898a14e38d444ca86)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 52 0x8ac2ec0c30cac6cb948c46aeb25491b5b0dc095) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 53 0x4a236a6ccb6448ae6208de7981a641604d9b3762)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 51 0x145da6970559c26b748d4cd608560911bacdcc0) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 53 0x4935530adcb13af642195b870111d9b054c4c12e)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 3 52 0x5205462cbc065a60c88ee46850a12acd8423825) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 52 0xda2b2cce3b46092382d1d1a58ad6a981c4b205b) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 53 0x3c5bcdc4d375d8dab5eb2108368843340414bd85)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 53 0x374a64a6084e6a4a3a343684e73448d92bb61284)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 52 0x2c979bac417219292a1ab2118d114b702b22924) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 53 0x37628e0a0b99e20a71970bcdb61571d11b29d575)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 52 0x772618050d540d692368231b86db70872572645) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 53 0x20ddda6cee79dc9149066898a38bc35301550654)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 52 0x4cd1a9a85a58ad04e3260c456c5ce6c11553850) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 52 0x58145d45a685822863b1e85124b744a53a82d25) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 53 0x56e4a314eb42b61e552d8a536ca1d28d710a1d86)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 51 0x16e49c5a918645384c730b333a0542d1bd200c4)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 52 0x412559cad29d98daacd8b5995b3630d55055840) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 53 0x34c119d10a40a6212953042a1899d76373ce2db4)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 50 0xe444359ad311538488ed760265285758c2c8a) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 53 0x62c948d82879e6aa989324920d4cb5640cba98ca)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 52 0x50e66165838d0cc702b6c7814d26e9aa8bb5128) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 52 0x89c910cde684900496ac4882c05d42729a8406c) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 53 0x5b12706b2a155b831ae1a961ec6816aa6328d332)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 52 0x66a95062401200b1685a8c59d743569a1486499)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 52 0x808308a5c8d5a2804638848a672152645030220) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 53 0x5d8449ea6c0d1c82b00adcdad2eab8d814d6d56e)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 51 0x5dcb5da887152a15a6152ca411c1e9726c49b0) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 53 0x50c5919c1bb43098425a6b0d23992d9a74902a4d)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 52 0x88a870a08a86711481c4d016483141db67a0b9b) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 52 0x99cd2c32ca734a9bb5576b06aedb742c67a4500) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 53 0x5c4ed72c146e8986a242b485e89e04511809ea99)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 52 0x364589768cb579841ea999298808c25804a496a)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 52 0x998795299950cb5cab75b62652390e28c7a44aa) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 53 0x298830437293154d4c4ab2c9cc1b26468e8ab685)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 51 0x15826e8988d42559765880a17318192c531e68e) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 52 0xda89232cc4a0092cc0c7365e964966ba50d2465)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 3 52 0x814c62a2c6834086ae0d90c17630050327b4cde) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 51 0x9ed0d988d926f3a7432631b48c4b4840c8cb82) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 53 0x5330b0434e12cc13072952a30cb2035650194cd2)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 53 0x231b90b5b2c1409c6a92e53151259a1d33081073)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 52 0x88552162d6abc1d45b3126e2740a54a8c448245) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 53 0x4871b2b2295a5a148942edd052f02156d1a28692)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 52 0x7617a1126c6c6aa512444142a76071472c4a931) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 53 0x60d0d6405ad035720c940bc26c114262f5762d00)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 52 0x4c4ccc46b5ae674850341a3620e6200c6c9848c) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 52 0x41676cb064150dc948cac0dd2e828a46e0d632d) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 52 0x78dc56a6bc3030e59a8618356182c4276954760)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 52 0xd412d0281945dac4e43582d221b0208cc04b2db)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 52 0x875292a4270904e2c92b49114deb5ec55925669) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 53 0x5286d813453308090deb984a01a199180dc6210e)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 51 0x9219c9184980b358161601d1a96b54223b22e0) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 53 0x206e88e0184ac682d0ca54388a61b5e40656a98e)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 52 0x8405b638e893658d3116401872081d50d4e4b62) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 52 0x705789188ab37358696153a122b0b41b384ec9d) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 53 0x6046a66c0354666a61a95c7ac4d62826f3b94bb6)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 53 0x679a2d071271dc918c60006052291ad7a4869d1d)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 50 0x1041ad456e2523301d9d5ad4b362ea969610a2) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 53 0x6326ce0a4bce40b6cd0a53b591292a2383365b6d)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 51 0x1088f30d1731898d5e8f6b4905559b19081524a) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 53 0x179a6548852b5cc5a92c83559d8e30b0368934ca)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 52 0x2634d6533a10a562c3420a2391a69c27536e182) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 51 0xd8b29d190f623051e7162c282e2368527102d1) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 53 0x568c18b789b8b828243789932515936c0952dcf2)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 52 0x3882d5b26b8486596e46b05948961928374ad2d)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 52 0x2cbaa2606489486d4a2064ed2a0616724a5a363) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 53 0x56cd4a46da47377170871e89ec303932ec4344d1)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 51 0x1a812a79c32a2ce8960cbd9e94b874710c0db91) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 52 0xc2bcb2cab8911acc807198cb2d38d38cd361605)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 52 0x80d28c6336d4da1d2c97118316bd14ba46e40a3) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 51 0x5c4990c282aa720d14441b234a249cadc5a398) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 53 0x35a620192009858544131b499b9dc63273c1b52c)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 53 0x6c8a18ed2c1a206b571d10a5930d38da8162d16b)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 52 0x82c2e452b49ea9a0e50ebcc9d8a4a020c80b0e9) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 53 0x610d14117060851545a03555cb9045a55c09989b)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 52 0x54b570283691698cb282138d621cb2d452f4923) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 53 0x38d3d9202626d1a84b391c30b0756c02f5ab0460)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 52 0x2d4b0d30ac0082e2024100634013a25ad1a3cc2) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 52 0x321945403303285c853240b36a02a221a6b5a1b) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 53 0x46c14031438005ae6d3c1e6c251c81d29a8f6070)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 53 0x19556c374594b9691090a80c2ab58a108b609b14)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 52 0x52d126b0dd58cdc99e8dcb99acb40b29ac6d21d) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 53 0x231471925d18b4dd0a8581db276c748acb25e16b)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 52 0x69ccdc909b5132ac4cb5d4d24caa9dd65d90816) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 53 0x1bb62440d67594dbcad6dd016070c8d23549bd19)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 52 0x8b31b5535d740f4134cc6372b6c7aa09a372131) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 52 0x75e65c65d76920da1ba649367b4413ae1561624) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (encodedSized 8 3 53 0x4c8aa2460bc84386c250ec35c645b8b176094474)
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 53 0x6ca8d8a44c333a8d35aa408d3a3219682ad68d9c)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 3 52 0x4b460661035102696171b16888a74c82a600063) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 53 0x61abc0a629976246433744d946036468154b531d)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 52 0x6a004ea5ed247a2b00d2c3b2020005680ab5642) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 53 0x5b4c6ea26b01da640e4d898000ce909074974128)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 52 0x2ed0021a0265d9302465425223416946a4a2124) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 3 52 0xd2870351d18b8721720017904d161921146420b) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
def R37 : Digits := (encodedSized 8 3 53 0x52ae06375b303c6e06359bb5c0360eb8f3060b8a)
theorem u37 : PowerClaim 7 F R36 1 R36 := powOneStep 7 _ _
def r37_2 : Digits := (encodedSized 8 3 53 0x30217add9242991e795503d61ba4340b80acd100)
theorem p37_2 : PowerClaim 7 F R36 2 r37_2 := by
  exact mulStep 7 F R36 R36 r37_2 (encodedSized 8 3 52 0x57098ac4dab4c36c486f2211012023a26b4dab2) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 8 3 53 0x671059428edb10cbab141d8ad886a80c53235d88)
theorem p37_3 : PowerClaim 7 F R36 3 r37_3 := by
  exact mulStep 7 F r37_2 R36 r37_3 (encodedSized 8 3 52 0xb6b79e46ccc54a8760b5c2808885b2a002b44f0) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 8 3 52 0x524919b0a11d063af18ab2235ae683d1d955d12)
theorem p37_6 : PowerClaim 7 F R36 6 r37_6 := by
  exact mulStep 7 F r37_3 r37_3 r37_6 (encodedSized 8 3 52 0x300741ac5331ae2d8551241165e5aac4821342d) R36 7 3 3 6 (by decide) p37_3 p37_3 (by decide)
theorem p37_7 : PowerClaim 7 F R36 7 R37 := by
  exact mulStep 7 F r37_6 R36 R37 (encodedSized 8 3 51 0x5d4c6dab275b5212b690186146a5b60a6ad66e) R36 7 6 1 7 (by decide) p37_6 u37 (by decide)
theorem frob37 : FrobClaim 7 F 37 R37 :=
  powerStepAt 7 F R36 R37 36 37 (by decide) frob36 p37_7
def R38 : Digits := (encodedSized 8 3 53 0x184d4adc6e31494433645cc558ac12920e4296e6)
theorem u38 : PowerClaim 7 F R37 1 R37 := powOneStep 7 _ _
def r38_2 : Digits := (encodedSized 8 3 53 0x492414da41a022e830311236b6d8313c80973958)
theorem p38_2 : PowerClaim 7 F R37 2 r38_2 := by
  exact mulStep 7 F R37 R37 r38_2 (encodedSized 8 3 52 0x841382b3509d54d70e8126ee2465049a839c40c) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 8 3 53 0x24ce56b17118401e329c1c62e95816528846314e)
theorem p38_3 : PowerClaim 7 F R37 3 r38_3 := by
  exact mulStep 7 F r38_2 R37 r38_3 (encodedSized 8 3 52 0xc198cca8b764aa6a4049cc062dbad12134e1ce9) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 8 3 53 0x2625a8d2dca46c240cd444405862a1e522451876)
theorem p38_6 : PowerClaim 7 F R37 6 r38_6 := by
  exact mulStep 7 F r38_3 r38_3 r38_6 (encodedSized 8 3 52 0x99dd816ec860c250c3aa1c74c32714bb492c872) R37 7 3 3 6 (by decide) p38_3 p38_3 (by decide)
theorem p38_7 : PowerClaim 7 F R37 7 R38 := by
  exact mulStep 7 F r38_6 R37 R38 (encodedSized 8 3 52 0x762b90cae0662036816ed14004b0ab99dc09506) R37 7 6 1 7 (by decide) p38_6 u38 (by decide)
theorem frob38 : FrobClaim 7 F 38 R38 :=
  powerStepAt 7 F R37 R38 37 38 (by decide) frob37 p38_7
def R39 : Digits := (encodedSized 8 3 53 0x4863a418f25814aec348c4d2b96b3044e18a84e0)
theorem u39 : PowerClaim 7 F R38 1 R38 := powOneStep 7 _ _
def r39_2 : Digits := (encodedSized 8 3 53 0x3753165a56b5608b50480562896970ad4256aa36)
theorem p39_2 : PowerClaim 7 F R38 2 r39_2 := by
  exact mulStep 7 F R38 R38 r39_2 (encodedSized 8 3 52 0x31e289c30bb66d68551a62228ee651036cd6c02) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 8 3 53 0x61804024f2770193460c0e210b5d9a425dc5a66e)
theorem p39_3 : PowerClaim 7 F R38 3 r39_3 := by
  exact mulStep 7 F r39_2 R38 r39_3 (encodedSized 8 3 52 0x6e626411b623076a6e6612b40aab680a3a32af2) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 8 3 51 0x51c5d4854dd102b344b352c442858cab2244f5)
theorem p39_6 : PowerClaim 7 F R38 6 r39_6 := by
  exact mulStep 7 F r39_3 r39_3 r39_6 (encodedSized 8 3 52 0x2e92d9704acbce4d42543923356780922302b6b) R38 7 3 3 6 (by decide) p39_3 p39_3 (by decide)
theorem p39_7 : PowerClaim 7 F R38 7 R39 := by
  exact mulStep 7 F r39_6 R38 R39 (encodedSized 8 3 50 0xa619d5039ca2c12d2730b002125acb1ae3a9a) R38 7 6 1 7 (by decide) p39_6 u39 (by decide)
theorem frob39 : FrobClaim 7 F 39 R39 :=
  powerStepAt 7 F R38 R39 38 39 (by decide) frob38 p39_7
def R40 : Digits := (encodedSized 8 3 53 0x42cd402530c8954e95eb0920c2c6b0985331b592)
theorem u40 : PowerClaim 7 F R39 1 R39 := powOneStep 7 _ _
def r40_2 : Digits := (encodedSized 8 3 52 0x7b62332c35586f0424303c837710a55acb40226)
theorem p40_2 : PowerClaim 7 F R39 2 r40_2 := by
  exact mulStep 7 F R39 R39 r40_2 (encodedSized 8 3 52 0x4c2086ace60e3a139346baac7b556599e2e4319) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 8 3 53 0x258db889a5265d2439ca1d32d86c331344481d2e)
theorem p40_3 : PowerClaim 7 F R39 3 r40_3 := by
  exact mulStep 7 F r40_2 R39 r40_3 (encodedSized 8 3 51 0x156350ab34caa8aba60a9351786208dab0c4129) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 8 3 53 0x6cb1d5378a6c1a862364dc1001b278eb4c56d8eb)
theorem p40_6 : PowerClaim 7 F R39 6 r40_6 := by
  exact mulStep 7 F r40_3 r40_3 r40_6 (encodedSized 8 3 52 0x98c6abc4234335c0a54a545daa6ab594e6002f5) R39 7 3 3 6 (by decide) p40_3 p40_3 (by decide)
theorem p40_7 : PowerClaim 7 F R39 7 R40 := by
  exact mulStep 7 F r40_6 R39 R40 (encodedSized 8 3 52 0x65442e172a8e15692b961c8a8d681c681c9255d) R39 7 6 1 7 (by decide) p40_6 u40 (by decide)
theorem frob40 : FrobClaim 7 F 40 R40 :=
  powerStepAt 7 F R39 R40 39 40 (by decide) frob39 p40_7
def R41 : Digits := (encodedSized 8 3 53 0x115075ab31c5ca568563342984410d402684b906)
theorem u41 : PowerClaim 7 F R40 1 R40 := powOneStep 7 _ _
def r41_2 : Digits := (encodedSized 8 3 53 0x6ca114b6aecb66e8d9cc62861b69ae5a052050c3)
theorem p41_2 : PowerClaim 7 F R40 2 r41_2 := by
  exact mulStep 7 F R40 R40 r41_2 (encodedSized 8 3 52 0x435941c768cd2d8a53640d4e260a4bc9859ed89) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 8 3 53 0x36c3ad449131bb208039aa4502b2513396d9c946)
theorem p41_3 : PowerClaim 7 F R40 3 r41_3 := by
  exact mulStep 7 F r41_2 R40 r41_3 (encodedSized 8 3 52 0x72bc2e28eb536ccc692c62b158ec68b66601d70) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 8 3 53 0x64ed2ab314524459b23cd895bc996186d5571a46)
theorem p41_6 : PowerClaim 7 F R40 6 r41_6 := by
  exact mulStep 7 F r41_3 r41_3 r41_6 (encodedSized 8 3 52 0x4db8dd695b1daa5aa60caa26065b54b92250202) R40 7 3 3 6 (by decide) p41_3 p41_3 (by decide)
theorem p41_7 : PowerClaim 7 F R40 7 R41 := by
  exact mulStep 7 F r41_6 R40 R41 (encodedSized 8 3 52 0x6b48c48b68ca13485e79908225c58b4c1ab052e) R40 7 6 1 7 (by decide) p41_6 u41 (by decide)
theorem frob41 : FrobClaim 7 F 41 R41 :=
  powerStepAt 7 F R40 R41 40 41 (by decide) frob40 p41_7
def R42 : Digits := (encodedSized 8 3 53 0x3915588931043dae91a79e6740b40c192b71040b)
theorem u42 : PowerClaim 7 F R41 1 R41 := powOneStep 7 _ _
def r42_2 : Digits := (encodedSized 8 3 53 0x5ba4d52431a03a8391d6c00a0399c58733b8c3a1)
theorem p42_2 : PowerClaim 7 F R41 2 r42_2 := by
  exact mulStep 7 F R41 R41 r42_2 (encodedSized 8 3 52 0x2f1a3101b51c041771aea55c46c393783ab6818) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 8 3 53 0x570ec69c8e2c52686f224121064ada699a0538db)
theorem p42_3 : PowerClaim 7 F R41 3 r42_3 := by
  exact mulStep 7 F r42_2 R41 r42_3 (encodedSized 8 3 52 0xbab7683ac06a6524e82b37918064752763a8243) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 8 3 53 0x6a6d8b4c550e66f389ace4bab2082f476a221574)
theorem p42_6 : PowerClaim 7 F R41 6 r42_6 := by
  exact mulStep 7 F r42_3 r42_3 r42_6 (encodedSized 8 3 52 0x8267ac4962e8892414b0cd4a88302dd02aec32d) R41 7 3 3 6 (by decide) p42_3 p42_3 (by decide)
theorem p42_7 : PowerClaim 7 F R41 7 R42 := by
  exact mulStep 7 F r42_6 R41 R42 (encodedSized 8 3 52 0xc896543024923b37b2530ae6620a75c42060300) R41 7 6 1 7 (by decide) p42_6 u42 (by decide)
theorem frob42 : FrobClaim 7 F 42 R42 :=
  powerStepAt 7 F R41 R42 41 42 (by decide) frob41 p42_7
def R43 : Digits := (encodedSized 8 3 53 0x1a236884001b096d6a493156c41262e77409428a)
theorem u43 : PowerClaim 7 F R42 1 R42 := powOneStep 7 _ _
def r43_2 : Digits := (encodedSized 8 3 53 0x481900b2f079d9035a3d9e44229d4dda9a32b6c4)
theorem p43_2 : PowerClaim 7 F R42 2 r43_2 := by
  exact mulStep 7 F R42 R42 r43_2 (encodedSized 8 3 52 0x4b202510b740ce5cd31490633b4a9060db4d075) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_3 : Digits := (encodedSized 8 3 53 0x6a1e69da839a55600cb28e583a456650b38eb99a)
theorem p43_3 : PowerClaim 7 F R42 3 r43_3 := by
  exact mulStep 7 F r43_2 R42 r43_3 (encodedSized 8 3 52 0xa6ea1b54119d0c160623239a19a01095d93388b) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
def r43_6 : Digits := (encodedSized 8 3 53 0x3141045ad520534a29dd226227a94dc90bd4e05e)
theorem p43_6 : PowerClaim 7 F R42 6 r43_6 := by
  exact mulStep 7 F r43_3 r43_3 r43_6 (encodedSized 8 3 52 0x22e10b363c96a3625cb5b7862891ad9a0735015) R42 7 3 3 6 (by decide) p43_3 p43_3 (by decide)
theorem p43_7 : PowerClaim 7 F R42 7 R43 := by
  exact mulStep 7 F r43_6 R42 R43 (encodedSized 8 3 52 0x530d4d6c03114dd39bd1549d7245ac72d8dea42) R42 7 6 1 7 (by decide) p43_6 u43 (by decide)
theorem frob43 : FrobClaim 7 F 43 R43 :=
  powerStepAt 7 F R42 R43 42 43 (by decide) frob42 p43_7
def R44 : Digits := (encodedSized 8 3 53 0x299e4cb75a20bc6a190c88316799a65369080c19)
theorem u44 : PowerClaim 7 F R43 1 R43 := powOneStep 7 _ _
def r44_2 : Digits := (encodedSized 8 3 53 0x6a42416a6b756d60721d5c7a56990ab2a250c9b1)
theorem p44_2 : PowerClaim 7 F R43 2 r44_2 := by
  exact mulStep 7 F R43 R43 r44_2 (encodedSized 8 3 52 0x393ba12cc085a4b2930a8098d62da300e5050ab) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_3 : Digits := (encodedSized 8 3 53 0x20e209902629e0a8993a2d3a2a733582c8b9131c)
theorem p44_3 : PowerClaim 7 F R43 3 r44_3 := by
  exact mulStep 7 F r44_2 R43 r44_3 (encodedSized 8 3 52 0xd1021dd240cc30c85d183326d4c55959a64395d) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
def r44_6 : Digits := (encodedSized 8 3 53 0x40f67aa542ac9718cd6c351b3d6b16b84cb6965e)
theorem p44_6 : PowerClaim 7 F R43 6 r44_6 := by
  exact mulStep 7 F r44_3 r44_3 r44_6 (encodedSized 8 3 52 0x95c02b26a304c2c1404202ae10d694a54876303) R43 7 3 3 6 (by decide) p44_3 p44_3 (by decide)
theorem p44_7 : PowerClaim 7 F R43 7 R44 := by
  exact mulStep 7 F r44_6 R43 R44 (encodedSized 8 3 52 0x92a4a069220c6de7836a04aa371135499863714) R43 7 6 1 7 (by decide) p44_6 u44 (by decide)
theorem frob44 : FrobClaim 7 F 44 R44 :=
  powerStepAt 7 F R43 R44 43 44 (by decide) frob43 p44_7
def R45 : Digits := (encodedSized 8 3 53 0x40e6988819c9dc684734992cb773a308e8903b49)
theorem u45 : PowerClaim 7 F R44 1 R44 := powOneStep 7 _ _
def r45_2 : Digits := (encodedSized 8 3 51 0x194d4b4c15988db95d2942f150936b5a06602d3)
theorem p45_2 : PowerClaim 7 F R44 2 r45_2 := by
  exact mulStep 7 F R44 R44 r45_2 (encodedSized 8 3 52 0x815125620c1cab59b54f6ad4aeb2e4916750aa5) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_3 : Digits := (encodedSized 8 3 52 0xb81b36d2e188606a4a0562c64122530d8125d86)
theorem p45_3 : PowerClaim 7 F R44 3 r45_3 := by
  exact mulStep 7 F r45_2 R44 r45_3 (encodedSized 8 3 50 0x2980836e688920adbb13ba2c73534a02320524) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
def r45_6 : Digits := (encodedSized 8 3 53 0x4a06549af3799ce612b2346636a286a0053748d4)
theorem p45_6 : PowerClaim 7 F R44 6 r45_6 := by
  exact mulStep 7 F r45_3 r45_3 r45_6 (encodedSized 8 3 50 0x22950a853a39922a5a5d2507956d564507422c) R44 7 3 3 6 (by decide) p45_3 p45_3 (by decide)
theorem p45_7 : PowerClaim 7 F R44 7 R45 := by
  exact mulStep 7 F r45_6 R44 R45 (encodedSized 8 3 52 0x272b2e21265d60ea32cc8b866d52ceb2a3704f3) R44 7 6 1 7 (by decide) p45_6 u45 (by decide)
theorem frob45 : FrobClaim 7 F 45 R45 :=
  powerStepAt 7 F R44 R45 44 45 (by decide) frob44 p45_7
def R46 : Digits := (encodedSized 8 3 53 0x4a298b008168ea320658f56708ce372764108774)
theorem u46 : PowerClaim 7 F R45 1 R45 := powOneStep 7 _ _
def r46_2 : Digits := (encodedSized 8 3 52 0x9aa7015147714dc08134183171a4eeba9cc9d08)
theorem p46_2 : PowerClaim 7 F R45 2 r46_2 := by
  exact mulStep 7 F R45 R45 r46_2 (encodedSized 8 3 52 0x59360b2c578dd30b22733d41220d95b11b91489) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_3 : Digits := (encodedSized 8 3 53 0x4132d2000b70035c20997458204e5b4d4da31783)
theorem p46_3 : PowerClaim 7 F R45 3 r46_3 := by
  exact mulStep 7 F r46_2 R45 r46_3 (encodedSized 8 3 51 0x9590b4ac34d666c7169186a80612476cc7600c) R45 7 2 1 3 (by decide) p46_2 u46 (by decide)
def r46_6 : Digits := (encodedSized 8 3 53 0x6071d34401cd95000332a1c0186bd185a4ab6b01)
theorem p46_6 : PowerClaim 7 F R45 6 r46_6 := by
  exact mulStep 7 F r46_3 r46_3 r46_6 (encodedSized 8 3 52 0x599242699aae41c4cd31b0cd673725c3590dd81) R45 7 3 3 6 (by decide) p46_3 p46_3 (by decide)
theorem p46_7 : PowerClaim 7 F R45 7 R46 := by
  exact mulStep 7 F r46_6 R45 R46 (encodedSized 8 3 52 0x6998a9848bb0a86055a32036ac851ed1a705354) R45 7 6 1 7 (by decide) p46_6 u46 (by decide)
theorem frob46 : FrobClaim 7 F 46 R46 :=
  powerStepAt 7 F R45 R46 45 46 (by decide) frob45 p46_7
def R47 : Digits := (encodedSized 8 3 53 0x6b6138084108a198cb6a1b28d0ab6e073001004b)
theorem u47 : PowerClaim 7 F R46 1 R46 := powOneStep 7 _ _
def r47_2 : Digits := (encodedSized 8 3 53 0x627256e84a30a0a3b2506300a6dd0b3cc956b930)
theorem p47_2 : PowerClaim 7 F R46 2 r47_2 := by
  exact mulStep 7 F R46 R46 r47_2 (encodedSized 8 3 52 0x521d9412e09838395e703b1d029886629825782) R46 7 1 1 2 (by decide) u47 u47 (by decide)
def r47_3 : Digits := (encodedSized 8 3 53 0x289251c35a94e65ad566e48c2c1302622437676d)
theorem p47_3 : PowerClaim 7 F R46 3 r47_3 := by
  exact mulStep 7 F r47_2 R46 r47_3 (encodedSized 8 3 52 0x64d505688ceda80743a46785749d9d7184d80aa) R46 7 2 1 3 (by decide) p47_2 u47 (by decide)
def r47_6 : Digits := (encodedSized 8 3 53 0x384aa0cc04c6a49d2eace00da3b57539210eaae5)
theorem p47_6 : PowerClaim 7 F R46 6 r47_6 := by
  exact mulStep 7 F r47_3 r47_3 r47_6 (encodedSized 8 3 52 0x805a0064800049ace612b0d6376225669cf2c26) R46 7 3 3 6 (by decide) p47_3 p47_3 (by decide)
theorem p47_7 : PowerClaim 7 F R46 7 R47 := by
  exact mulStep 7 F r47_6 R46 R47 (encodedSized 8 3 52 0xb33495c1658422d0210e2c2d4722a5ca09854db) R46 7 6 1 7 (by decide) p47_6 u47 (by decide)
theorem frob47 : FrobClaim 7 F 47 R47 :=
  powerStepAt 7 F R46 R47 46 47 (by decide) frob46 p47_7
def R48 : Digits := (encodedSized 8 3 52 0xa343149226e0474259569d4a6dc072d99640173)
theorem u48 : PowerClaim 7 F R47 1 R47 := powOneStep 7 _ _
def r48_2 : Digits := (encodedSized 8 3 53 0x450b2aca1378e81c4c03928e535a4cd75822069e)
theorem p48_2 : PowerClaim 7 F R47 2 r48_2 := by
  exact mulStep 7 F R47 R47 r48_2 (encodedSized 8 3 52 0x213b6624ec009906decf0d1b2984cc8ab30eb1b) R47 7 1 1 2 (by decide) u48 u48 (by decide)
def r48_3 : Digits := (encodedSized 8 3 53 0x10b42b07606202c18602c0a8e44579b671d2c716)
theorem p48_3 : PowerClaim 7 F R47 3 r48_3 := by
  exact mulStep 7 F r48_2 R47 r48_3 (encodedSized 8 3 52 0x7a9d5dc362544f54d69a068d08e78e7b1073435) R47 7 2 1 3 (by decide) p48_2 u48 (by decide)
def r48_6 : Digits := (encodedSized 8 3 53 0x16698e5c5d87628154e0b43836dad819a16ea991)
theorem p48_6 : PowerClaim 7 F R47 6 r48_6 := by
  exact mulStep 7 F r48_3 r48_3 r48_6 (encodedSized 8 3 52 0x2c5a6c400582d33966654ced0c52dbbb0c2d308) R47 7 3 3 6 (by decide) p48_3 p48_3 (by decide)
theorem p48_7 : PowerClaim 7 F R47 7 R48 := by
  exact mulStep 7 F r48_6 R47 R48 (encodedSized 8 3 52 0xd8bb6d2f4304440ab528b0ec76e820745a5e288) R47 7 6 1 7 (by decide) p48_6 u48 (by decide)
theorem frob48 : FrobClaim 7 F 48 R48 :=
  powerStepAt 7 F R47 R48 47 48 (by decide) frob47 p48_7
def R49 : Digits := (encodedSized 8 3 53 0x3991cf4485491c756f1a0dbb6a7053541d96b9ac)
theorem u49 : PowerClaim 7 F R48 1 R48 := powOneStep 7 _ _
def r49_2 : Digits := (encodedSized 8 3 53 0x234e2ae32050c901d4220559aa95b9301dbb1650)
theorem p49_2 : PowerClaim 7 F R48 2 r49_2 := by
  exact mulStep 7 F R48 R48 r49_2 (encodedSized 8 3 50 0x255040d9c2942e6c0d127161867493994c6db2) R48 7 1 1 2 (by decide) u49 u49 (by decide)
def r49_3 : Digits := (encodedSized 8 3 52 0xc032998e441ca99d3174c399bad4c3121c9ea24)
theorem p49_3 : PowerClaim 7 F R48 3 r49_3 := by
  exact mulStep 7 F r49_2 R48 r49_3 (encodedSized 8 3 51 0xc589b83177105c961485755888dae42bdab613) R48 7 2 1 3 (by decide) p49_2 u49 (by decide)
def r49_6 : Digits := (encodedSized 8 3 53 0x5a482898460ad0104c321338458031374133329c)
theorem p49_6 : PowerClaim 7 F R48 6 r49_6 := by
  exact mulStep 7 F r49_3 r49_3 r49_6 (encodedSized 8 3 50 0xb6d098d4729ab72c2056ec895218065282ccd) R48 7 3 3 6 (by decide) p49_3 p49_3 (by decide)
theorem p49_7 : PowerClaim 7 F R48 7 R49 := by
  exact mulStep 7 F r49_6 R48 R49 (encodedSized 8 3 51 0x113b4a0c4b0e0984130c42466e933281d8a3b41) R48 7 6 1 7 (by decide) p49_6 u49 (by decide)
theorem frob49 : FrobClaim 7 F 49 R49 :=
  powerStepAt 7 F R48 R49 48 49 (by decide) frob48 p49_7
def R50 : Digits := (encodedSized 8 3 53 0x32e46d0b2a56205eb914dcc566a8982d01075801)
theorem u50 : PowerClaim 7 F R49 1 R49 := powOneStep 7 _ _
def r50_2 : Digits := (encodedSized 8 3 53 0x5ac3c24425902154844591b5951558e3720c2733)
theorem p50_2 : PowerClaim 7 F R49 2 r50_2 := by
  exact mulStep 7 F R49 R49 r50_2 (encodedSized 8 3 52 0x4a570b986da0b84cb3b94794a02a9c495532736) R49 7 1 1 2 (by decide) u50 u50 (by decide)
def r50_3 : Digits := (encodedSized 8 3 53 0x61a9c50bb03768a077132c50992d803256990c41)
theorem p50_3 : PowerClaim 7 F R49 3 r50_3 := by
  exact mulStep 7 F r50_2 R49 r50_3 (encodedSized 8 3 52 0x2f0a82a6310a909d2a295a0ea6d0d4366361a64) R49 7 2 1 3 (by decide) p50_2 u50 (by decide)
def r50_6 : Digits := (encodedSized 8 3 53 0x307164a5622ea8300deccdb4359a8c49438808cc)
theorem p50_6 : PowerClaim 7 F R49 6 r50_6 := by
  exact mulStep 7 F r50_3 r50_3 r50_6 (encodedSized 8 3 52 0x2ed94132c549713170705555563d2570318cc34) R49 7 3 3 6 (by decide) p50_3 p50_3 (by decide)
theorem p50_7 : PowerClaim 7 F R49 7 R50 := by
  exact mulStep 7 F r50_6 R49 R50 (encodedSized 8 3 52 0x505c06a259442966b19b14e961c2ebacdb31c59) R49 7 6 1 7 (by decide) p50_6 u50 (by decide)
theorem frob50 : FrobClaim 7 F 50 R50 :=
  powerStepAt 7 F R49 R50 49 50 (by decide) frob49 p50_7
def R51 : Digits := (encodedSized 8 3 53 0x6c5a8d14f6864d00c02c26565575966a663432eb)
theorem u51 : PowerClaim 7 F R50 1 R50 := powOneStep 7 _ _
def r51_2 : Digits := (encodedSized 8 3 53 0x6569c1ea9858cc833095a408d593ced5494e48b4)
theorem p51_2 : PowerClaim 7 F R50 2 r51_2 := by
  exact mulStep 7 F R50 R50 r51_2 (encodedSized 8 3 52 0x54cd934dc225393592258931cf4a332ee0e8d8c) R50 7 1 1 2 (by decide) u51 u51 (by decide)
def r51_3 : Digits := (encodedSized 8 3 53 0x40e0071595595b10d99096482c282464c6d73d22)
theorem p51_3 : PowerClaim 7 F R50 3 r51_3 := by
  exact mulStep 7 F r51_2 R50 r51_3 (encodedSized 8 3 52 0x8f34510118d911e98d50bd1132c296b42d9d892) R50 7 2 1 3 (by decide) p51_2 u51 (by decide)
def r51_6 : Digits := (encodedSized 8 3 53 0x5d303923a2ab1d038190c033545619ba8e5681a9)
theorem p51_6 : PowerClaim 7 F R50 6 r51_6 := by
  exact mulStep 7 F r51_3 r51_3 r51_6 (encodedSized 8 3 52 0x5939860832c911282365e45501b32bc4582c323) R50 7 3 3 6 (by decide) p51_3 p51_3 (by decide)
theorem p51_7 : PowerClaim 7 F R50 7 R51 := by
  exact mulStep 7 F r51_6 R50 R51 (encodedSized 8 3 52 0x3467a4742886b8e5480e8b666318a68b3919785) R50 7 6 1 7 (by decide) p51_6 u51 (by decide)
theorem frob51 : FrobClaim 7 F 51 R51 :=
  powerStepAt 7 F R50 R51 50 51 (by decide) frob50 p51_7
def R52 : Digits := (encodedSized 8 3 52 0xd82b09744aa330d2d4a01af2b0170b56b361140)
theorem u52 : PowerClaim 7 F R51 1 R51 := powOneStep 7 _ _
def r52_2 : Digits := (encodedSized 8 3 53 0x4833993749d42d49ba593296061c30561b6636a9)
theorem p52_2 : PowerClaim 7 F R51 2 r52_2 := by
  exact mulStep 7 F R51 R51 r52_2 (encodedSized 8 3 52 0x34c99d9483064a025ccf60b6785b8daaa828c61) R51 7 1 1 2 (by decide) u52 u52 (by decide)
def r52_3 : Digits := (encodedSized 8 3 53 0x130e8265ac0450b4d510e3d70dad39b87189d4cc)
theorem p52_3 : PowerClaim 7 F R51 3 r52_3 := by
  exact mulStep 7 F r52_2 R51 r52_3 (encodedSized 8 3 52 0x6760530156ad01d62bd658699699aeae4c6926e) R51 7 2 1 3 (by decide) p52_2 u52 (by decide)
def r52_6 : Digits := (encodedSized 8 3 53 0x642146e096ab352a4704b2d2655dda832a214d0a)
theorem p52_6 : PowerClaim 7 F R51 6 r52_6 := by
  exact mulStep 7 F r52_3 r52_3 r52_6 (encodedSized 8 3 52 0x36322638b5438227a526255c66e5b54e8c30400) R51 7 3 3 6 (by decide) p52_3 p52_3 (by decide)
theorem p52_7 : PowerClaim 7 F R51 7 R52 := by
  exact mulStep 7 F r52_6 R51 R52 (encodedSized 8 3 52 0x2a65292208cd26559dda2222114432c48ce2cb6) R51 7 6 1 7 (by decide) p52_6 u52 (by decide)
theorem frob52 : FrobClaim 7 F 52 R52 :=
  powerStepAt 7 F R51 R52 51 52 (by decide) frob51 p52_7
def R53 : Digits := (Digits.leaf [0, 1])
theorem u53 : PowerClaim 7 F R52 1 R52 := powOneStep 7 _ _
def r53_2 : Digits := (encodedSized 8 3 53 0x5c8300d5744d0803459b4d255b9d745533a2c1a4)
theorem p53_2 : PowerClaim 7 F R52 2 r53_2 := by
  exact mulStep 7 F R52 R52 r53_2 (encodedSized 8 3 50 0xd61acdd0cdc288f2520673b6ac1b3996e4c1b) R52 7 1 1 2 (by decide) u53 u53 (by decide)
def r53_3 : Digits := (encodedSized 8 3 53 0x10097858147a5325871ac54f34c30c88b4a6bb1e)
theorem p53_3 : PowerClaim 7 F R52 3 r53_3 := by
  exact mulStep 7 F r53_2 R52 r53_3 (encodedSized 8 3 51 0x9081874bd143691b4421404c5191b44948b521) R52 7 2 1 3 (by decide) p53_2 u53 (by decide)
def r53_6 : Digits := (encodedSized 8 3 53 0x6245ca528395a6b049d6c4b1e81606e1b2c0d536)
theorem p53_6 : PowerClaim 7 F R52 6 r53_6 := by
  exact mulStep 7 F r53_3 r53_3 r53_6 (encodedSized 8 3 52 0x2dc513a5569e52040970caed31d686b34ac0452) R52 7 3 3 6 (by decide) p53_3 p53_3 (by decide)
theorem p53_7 : PowerClaim 7 F R52 7 R53 := by
  exact mulStep 7 F r53_6 R52 R53 (encodedSized 8 3 51 0x591a33b109e4ed38da1e0b2835db1492c720b0) R52 7 6 1 7 (by decide) p53_6 u53 (by decide)
theorem frob53 : FrobClaim 7 F 53 R53 :=
  powerStepAt 7 F R52 R53 52 53 (by decide) frob52 p53_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 53 0x52446b07934eabaab8b369c505b36c066b8dd7ab) (encoded 8 0 0x155426) (encoded 16 3 0x367aa9eea875042047966579660296962437c84334c6679950556000001) (encoded 4 3 0x4000010000000000000988) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 53 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 53 (by decide) (by decide) (by decide) R53 frob53 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 26 at hle
  change d ∣ 53 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor103

namespace Factor104
def F : Digits := (encodedSized 2 4 66 0x3000000030003033b)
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
def R7 : Digits := (encodedSized 2 3 64 0xffffffff0000ff0f)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 64 0xffffffff0000ff0d) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 65 0x19999999800019818)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 62 0x3333333300003303) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 65 0x15353535200015202)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 64 0xc0c0c0c00000c00e) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 64 0x92a792a70000933f)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 64 0xf0fcf0fc0000f001) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 65 0x1e90f4e9c0000e8fc)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 62 0x3f03c3f300003f3f) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 65 0x174e900dc4e9c9c82)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 64 0xcc3f0033c3f3f3fe) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 65 0x19d3a74e99d3a3a3f)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 64 0xf30fcc3ff30f0f01) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 61 0x13684da125ec84ca)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 64 0xc0cf033ccc3ff0fd) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 65 0x112a29a10388a28a0)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 56 0xfcf3c00f33cf3c) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 64 0xec1e5be445bfa1e6)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 64 0xff03c3fcc03f3cf2) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 64 0x8b7eb8cf5c66fcf0)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 62 0x33cfff33c30cff3c) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 65 0x1fe18666018181800)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 62 0x3fc30ccc03030300) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 63 0x7335534152000002)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 64 0xcccc00c0c0c0c0ce) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 65 0x137a2a682a4000004)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 60 0xcfcfcf0fc000000) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 65 0x1e789a00fa9060666)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 64 0xfcf33c033f000002) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 63 0x747200e890727522)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 64 0xcc0cc03ff00c0cc2) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 63 0x729072e47291ca44)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 60 0xcf00cfc0cf033c0) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 63 0x72e4e80150441010)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 60 0xcfc3f0000000000) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 65 0x122a08a80a8a0a800)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 60 0xcfc33f03f3c3f00) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 65 0x1e41a1bffe5fe01e6)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 64 0xfc03c3ff3c3f00f2) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 63 0x656ea8e533320122)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 64 0xcc0fff3ccccc00c2) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 65 0x1656c65ca2e28ca44)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 60 0xc0f0c33cfcf33c0) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 65 0x1cb97cb7e00012f66)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 64 0xf3f0f3cf0000cf02) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 65 0x12e5cb9720000e522)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 64 0xcfc33f0c0000fcc2) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 64 0xa4de937ae93700af)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 64 0xfc33f0cf3f0c00f1) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 64 0xf53a69cfa69c00fc)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 62 0x3c0fcf33fcf3003f) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 65 0x18d7c0cf0fd800180)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 62 0x330f033c3f300030) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 65 0x115d289d141520002)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 64 0xc030f330c00000ce) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 65 0x1f97993a0033a033f)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 64 0xff0f30fcc0cf0001) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 65 0x127428cec8e4a0a8a)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 64 0xccc0f33ff3c3033d) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 65 0x1a426805fe4b7beaf)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 64 0xfc0cf0033c3c3f31) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 63 0x5e805eda5e816cca)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 64 0xc3f003f303f0cffd) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 63 0x789a000114505044)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 60 0xf33c00000000000) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 65 0x13210b8a022008a80)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 3 60 0xcc03f3c0cc033f0) 7 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 65 0x1f3e516fefe1aff0f)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 64 0xfcfc00ff3fc33f0d) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 65 0x132b6656c656c65ca)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 64 0xccfccc0fcc0fccfd) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 65 0x1f6f4b6da2d279aaf)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 3 64 0xfcfc3cf30f0c3331) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 65 0x136db368480016cca)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 64 0xccf3ccf0f000cffd) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 3 64 0xb6db6db70001daaf)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 3 64 0xfcf3cf3c0000f331) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 65 0x1e79e79e679e67818)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 62 0x3cf3cf3ccf3ccf03) 7 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 3 63 0x7527527552755202)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 64 0xcc0cc0ccc0ccc00e) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 65 0x12386a522a522a404)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 3 60 0xcf0fc0cfc0cfc00) 7 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 3 64 0xe519ae8fae8faf66)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 3 64 0xfc033ff33ff33f02) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 65 0x1ced7e8fc7e186660)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 3 62 0x33f0ff3f0fc30ccc) 7 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 3 62 0x3f7483c8f1352002)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 3 64 0xcfcc30f3fc0cccce) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 3 61 0x19c83391e26a4004)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 3 58 0x3330cf03ccfc000) 7 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 65 0x152026a441a0a9010)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 3 56 0xc0cfc003c3f000) 7 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 3 64 0x86a4005a48be170f)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 3 64 0xf0fc0003033f000d) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 3 64 0xbece1a90becfd818)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 3 62 0x3ff3c3f03ff3f303) 7 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 3 64 0xf330c0cf0fc0cf00)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 3 62 0x3ccc3033c3f033c0) 7 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 65 0x19818180018180000)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 3 62 0x3303030003030000) 7 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 65 0x15341520000000002)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 3 64 0xc0c000c0c000c0ce) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 3 64 0x93a390030003033f)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 3 64 0xf0fcf00000000001) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 3 64 0xe80ce40c000c0cfc)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 3 62 0x3f033c030003033f) 7 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 3 64 0xce4000c000c0cfc0)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 3 62 0x33c00030003033f0) 7 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 3 64 0xc0ce8000c0cfc000)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 3 62 0x3033f0003033f000) 7 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 3 64 0xc000c0cfc0000000)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 3 62 0x30003033f0000000) 7 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 65 0x18000000000000000)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 3 62 0x3000000000000000) 7 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (Digits.leaf [0, 1])
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 3 64 0xc0000000c000c0ce) 8 64 65 (by decide) frob64 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 64 0x800000008000808b) (Digits.leaf [1]) (Digits.leaf [1]) (Digits.leaf [0, 0, 1]) frob1 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 3 62 0x372e4e4f5972e5cb) (encoded 2 2 0x12e5c5c5) (encoded 4 4 0x5001400140000000400100055416a5bbe5ea95a55441) (encoded 2 3 0x4810000000000000) frob5 (by decide) (by decide)⟩
theorem coprime13 : FrobCoprime 2 F 13 := by
  refine ⟨coprimeStep 2 13 F R13 (encodedSized 2 4 65 0x19d3a74e99d3a3a3d) (encodedSized 2 4 65 0x12b2699b9edf87869) (encoded 2 3 0x9fa373c562c8ca0c) (encoded 2 2 0x80000) (encoded 16 4 0x1102221221223332144445425644554575587788657778766798867687565875754577655434554464443334542312334222000221110001100100000) frob13 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 65 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 65 (by decide) (by decide) (by decide) R65 frob65 (by rfl)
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
end Factor104

namespace Factor105
def F : Digits := (encodedSized 2 2 19 0x48cb3)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 2 F 0 R0 := rootStep 2 _
def R1 : Digits := (Digits.leaf [0, 0, 1])
theorem frob1 : FrobClaim 2 F 1 R1 :=
  squareStep F R0 R1 (Digits.leaf []) 5 0 1 (by decide) frob0 (by decide)
def R2 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem frob2 : FrobClaim 2 F 2 R2 :=
  squareStep F R1 R2 (Digits.leaf []) 5 1 2 (by decide) frob1 (by decide)
def R3 : Digits := (encodedSized 2 1 9 0x100)
theorem frob3 : FrobClaim 2 F 3 R3 :=
  squareStep F R2 R3 (Digits.leaf []) 5 2 3 (by decide) frob2 (by decide)
def R4 : Digits := (encodedSized 2 2 17 0x10000)
theorem frob4 : FrobClaim 2 F 4 R4 :=
  squareStep F R3 R4 (Digits.leaf []) 5 3 4 (by decide) frob3 (by decide)
def R5 : Digits := (encodedSized 2 2 18 0x3d3c7)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 15 0x49ed) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 17 0x1d71c)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 17 0x178f7) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 17 0x16e5c)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 1 15 0x5f44) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 17 0x13c45)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 1 15 0x4c43) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 17 0x164de)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 1 15 0x4895) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 1 14 0x22a4)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 1 15 0x4c50) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 18 0x24ada)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 1 9 0x126) 5 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 1 16 0xc5ea)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 17 0x1233a) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 17 0x1a1d7)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 1 13 0x16e1) 5 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 17 0x1d776)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 1 15 0x5ab1) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 17 0x17a18)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 1 15 0x5f44) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 1 16 0xdb72)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 1 15 0x4c0e) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 17 0x14955)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 1 13 0x16bf) 5 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (Digits.leaf [0, 1])
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 1 15 0x4d61) 6 17 18 (by decide) frob17 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 17 0x1c237) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x3004c) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 1 15 0x40d1) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 1 0x100) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 17 0x15b8b) (encoded 2 0 0x5d) (encoded 4 2 0x41014509541) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 17 0x1d71e) (encodedSized 2 1 16 0xc871) (encoded 2 1 0x2045) (encoded 2 1 0x801) (encoded 4 2 0x14545592a1060000) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 2 17 0x164dc) (encodedSized 2 2 18 0x33e3b) (encoded 2 1 0xf8f3) (encoded 2 2 0x401823) (encoded 2 2 0xc9a6088) frob9 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 18 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 18 (by decide) (by decide) (by decide) R18 frob18 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 9 at hle
  change d ∣ 18 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he9 : d = 9
  · subst d; exact coprime9
  interval_cases d <;> norm_num at *
end Factor105
