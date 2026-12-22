import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor118
def F : Digits := (encodedSized 8 3 46 0xe7332843034a4726ae82452a08ac4e20e2)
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
def R2 : Digits := (encodedSized 8 3 45 0x6d06a7356461045d75e5b4023900785a85)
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
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [1, 5, 5, 1, 1]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 44 0xa9ec41755c3455a22e5b3b1b2017ae686)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 44 0xd32363416b6601b751406172469b51235)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 44 0x2c01a0b5a32c498cc3adc460b438b1bab) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 45 0x36c4ad496a49d0eaaee19a4f3c9bd64116)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 43 0x6aa9522688b20b33484012157672b716) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 45 0x5595cac130c730f3ab4ae36c683158d066)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 44 0x5b5b8821a37258d8cbd51ba10b13ac249) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 44 0x4899a42d43653a2c52c5c22820494e005) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 45 0x5219a50d10b1662326a2cec359921a1560)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 45 0x131e031c2a2f652619909d348642cb3295)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 42 0x238aa8e862d5a5b340c695e67386985d) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 45 0x32e60c685623192d2ce364a113865213aa)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 43 0x169b40112b0dd2a3a872c722d29d30640) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 45 0x56c5a6b8724c5c1b02891501e949384743)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 44 0x4450aca6328388945d421ba6516a41154) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 43 0x10c49a969ae04a5aa380a21cb8a2d580a) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 45 0x39122d399605e485c6cd0b43430e833906)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 45 0x5d0d05d6293a17594f4d4cba20828b6093)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 44 0x81b14657531e2a8373b730930ab876612) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 45 0x23a524976a230153d3245672d7ab416460)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 44 0x9208120b5892a8446e8dd648b1ed8bce0) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 45 0x16b4a2429b652a464140c882d76e8cb421)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 44 0x842789c648a03b44de7003b40ca6a08b3) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 44 0xa2e870b50af55b607141569954237570c) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 45 0x527462c0d2d90ccbcb0a3065ea02d8a59e)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 44 0xcd1034229c9b6ae9a86a17236d9a996ed)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 44 0x5649a5c463686e363249c08108e70bb6d) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 45 0x36182e26ed2cb2362eda4c55d8db28060a)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 43 0x1146d6452061b4006886e28c9b23b4720) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 45 0x32b64688a9a72285b146a3414082489c4b)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 44 0x591a1b6a9c2568baaa7b142b648361824) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 44 0x4eb3114c53441b3d06963998d6bc8b706) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 45 0x138289e20eb080a83b01310d18f2456a93)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 45 0x1b1905ad0840e04615a23210b0e89512ab)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 44 0x83315e25e549a70513d8589ad69a2b186) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 45 0x4cd1068a75b3283117481e5968f1af2434)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 44 0xac1b812d8155a128139420e93a2298030) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 45 0x27736b1984da1b808d0c6c665a1612d453)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 44 0x475ba465b95d533cd9a63cce19e706c1b) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 44 0x7b59ae320a204d48cd30c022a9085916c) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 45 0x390c526b0879a6f52c842052320912675e)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 45 0x4919493b21b1e8e442389624e49a79a271)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 44 0x2f54d4051d1aa6a8d8b708f4b48d28654) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 45 0x3153225218a36a6230838e70ba6ac9d85b)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 44 0x964a64113ce177324e36a29c6a0d2a568) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 45 0x616c2708f309e4ad60334628d3ac48ad46)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 44 0x4ab924a0bacdc987a09440198d90aa8f5) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 44 0xd4624aaed4ae90d506735b982161326de) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 45 0x639065c6dc4533910e90a3b44168ccaa22)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 44 0x8202646ac310ce8d8d22a0f02054e20b2)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 44 0x5654444312f68a32696ead59094b00313) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 43 0x56372a027a366525c36d07526042d881)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 43 0x146c250ced5cd468d2816036c09350ada) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 45 0x28157063b1ba8771b5a07164c572780812)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 40 0x3645a9bb0329d88655471429a16043) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 44 0xd63ac3cd156d0ea4a92c91230034ec4e5) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 45 0x171d8b06aea083940b315278c091b5352a)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 44 0x3328062519b059e28d51e58e621042769)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 44 0x3b6b59a1d73652b25525a004c65465635) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 45 0x190562a51022c87139ed94ae31a0650ca0)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 43 0x19b198a897742e83ae10232907501d4d9) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 45 0x62ccc528ac88580064565332024a740250)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 44 0x293488708ca3c41628b304d4004a1a9b0) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 44 0x3905028ac864af009c2268cb59422256e) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 45 0x659b8594db9042994b4acb4dea494d638c)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 45 0x464aba3d05caba041034286036595454a0)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 44 0x2052c698a1b15ac45a6f26d2261b15162) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 45 0x6d13ad4916c851706e03b3869a2b4d9819)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 44 0x96a52c1680503452931aaa649a8812b03) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 45 0x67a5516d45bae0da89504ecf697698c19a)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 44 0x2c3af385e50374870e064b000f65159b3) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 44 0xdb28ee2c008b27311b8684c63018440e0) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 45 0x4c0e0d9361824575484175583bb1b6e2ea)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 45 0x166030e94388e63355246d8d4364751498)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 44 0x30224daa376a0e2a00a1bd0b633224621) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 45 0x42804492496910e4c95b438860aa6862a0)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 44 0xd6e75e9a490b092ad9b41c1575434b820) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 45 0x3cd8d16dabcad20c8b67859ad5227666c4)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 44 0x4c155ea29b107361539984e2bb0b46365) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 44 0x92c113962c72bb3cb686d6a0a8e8ed218) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 45 0x6a626cd7643b196396b3639156ac1297aa)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 45 0x2845d9254b8f160506061ba4e3566c2930)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 44 0x45818ea6c66a99d70098321e0f6aacd1a) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 45 0x228a7886ce5451a82a4ae3462cdbd843a5)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 44 0x26e62e1142b2d0a8c20cd44ca912d8411) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 45 0x6b016ceaf50718942220234264e8d624e8)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 44 0x86902892905baa6328811b5b6347030da) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 44 0x6e81435ad71bd318e81922dbd2139694e) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 45 0x641d81b54366590b05d26c20e6a23034e8)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 45 0x549a14a4238031210f34c183612c8556d4)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 44 0x36116999604691c55c8ae371100d23950) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 45 0x5106a74aeb0e8d4239ab5e4515a9099081)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 44 0x526cf00ec80429e956708b90c91a418a8) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 45 0x461a1a212551a9b6765870c6a448248252)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 44 0x924015743b4036e323cc94e884a31c503) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 44 0x7922428a48d9d6088d1926e256354e6e2) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 45 0x1b1b55ed0e363d4a894b8ea1a88819b696)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 45 0x308cb5a51b8da68602a59667008b09a701)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 44 0x32c99301d78d222c10c25180d0e91890b) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 45 0x58655281b65041138e9b544ccc642b38e9)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 44 0x8dc08ea624365a635a10b2d10cc4d270b) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 45 0x54dd70049e39549da6242c6452ec0ec74d)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 44 0x890731812695cf590b32e56cc52aedbad) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 44 0x4eed23b6e24989361072b1659131892c4) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 45 0x56ab945895d46a348ca07310a7842ccce0)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 45 0x2752a51c154188c28f2b20d9b6834c9922)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 44 0x331cd1a82cb4b4c5aa79909bb422422e3) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 45 0x60ae81141052c86a7660b5d8462e18e870)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 44 0x451b6a425ca2b2d161729c592a4a91a36) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 45 0x2a0441388130690915c14135d8d6aea60c)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 44 0x24dac006c4cb72e613d36532c45686205) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 44 0x4d4cf365296e572628b766ca435191b95) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 45 0x30a8642941bb10469abb90a09b4115ccc8)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 45 0x554dbb08948f2656861072075b312d6690)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 44 0x992a29db642bb1cd6c0a61113a5ad32b0) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 44 0x734b8858c4662f388bba9b6b20404e195)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 44 0x854b328408542e1223022701c19c408a1) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 45 0x220d8812402816abd15174b1e055ab5468)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 42 0x154b33680511651084a102bd852d0702) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 44 0x62b56c30b574cf6991450a12b69b15998) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 45 0x11080e925ed82a700f0576109972b5c042)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 45 0x6700108828a63a4662c4db571205a1ab40)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 44 0x48bb51b70b0b9ac59c4b18a8c0d528340) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 45 0x418c79474231cd1b7591900cad504c1508)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 44 0x9a6898adc7588de966da5bb6971a5ed98) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 45 0x5659d15b818b42cd31973277174c0dca8d)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 44 0x493723ab4945a0e862c5e763645c942c9) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 44 0x2f5660ada4d0132976d315353936ab40e) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 45 0x283374c38a1a97581536ec6c32b449842e)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 45 0x62961312329a610c065543d0127444b631)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 44 0x2716f3b2e8cbb0ab0e288d49506c6dacd) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 45 0x353514b9abdaa706221ce4886065745710)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 44 0xc0b0194d8ac26eaab14762b02ab4e8959) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 45 0x360c4b34b6d73826cac70e6c4419c522e6)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 44 0x40b4ab77430b82e622aa98ab50a572924) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 44 0x7927a992ad4561d4118c54747a8652033) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 44 0x6b6aecb08796a1118db46189ae679498e)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 45 0x3360c3613015c4b69023260acb19621466)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 44 0x99861eaa119da859654f56d6a0e8a9d29) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 43 0x1982a9d150ac7b4cb30364e54aac4272e)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 44 0xd96c6656c8146092e3208aaac13c436e9) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 45 0x64a9b4434d12b370c189a9785cec521352)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 40 0x28b514a8ece144b4562f2926400253) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 44 0xb50628ad4b840e96c8d2bd8e22827600b) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 45 0x1081410c6d441813ab1715871516962389)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 45 0x581429db880816b3ac905a2ca30d648156)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 42 0x10cb30e954d116a40af51b1a93d36899) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 45 0x593605476a0018d472e2f68d4029a087aa)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 43 0x527a14f488e2d8a0c0a188e568b89863) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 45 0x435d39d0231817935b418bcde35b230174)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 44 0x8a40a3103322399b806c8c4845a662c40) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 43 0x15059454e71a19b208d6ed91360184a41) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 45 0x12ced558b4043a1d0e08d348465b8a5103)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 44 0xb1d54148831a1220c1893b71cad2727a9)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 44 0x252c6c6f08628aecf46a274d165aa50d0) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 45 0x361ad655ab4321466ce8110c5a7529015c)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 43 0x15031d21a50dd9c1758518753a3d6dc4a) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 45 0x29147b50432aacb3c4dc020ac442819c0d)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 44 0x5917430023ad45e4b18750ced5ea6a0e2) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 44 0x58e485280daa04a98e4955a99ae5562c9) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 45 0x508135dac33b4944b0964c30c71323315a)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 45 0x2753881a63cb461805dc3440a8a688b5ad)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 44 0x2c20d34ec0dcc62794d9a0a449aac4962) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 45 0x23a6112cc0819175689c2d713d2e306499)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 44 0x40c64d0d800d96d79ad9e516db1720bb0) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 45 0x3b11b15b5992260d4cd98072d29219e51c)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 44 0x8420740f6a7091c2983921610d53026ca) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 44 0x736cb132808192dcc90db5a5daad52305) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 45 0x64d8a438a0609a9913146ad1c0a6a41ce5)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 45 0x5ae8c04c2ec122608dc29e82b97004196a)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 44 0x92dc758aa5110296d457058ba6bd2a329) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 44 0x8ec0409ab8d52030a56f66c9ce6b18c22)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 44 0x842d202d30e970208862c0906eb199c61) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 44 0x452d4baa6753652c6a70b341c7491ec1d)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 42 0x15cd24a9b222dd5b54d5028396d9eba3) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 43 0xce7a41714305699728a39216a95062c6) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 45 0x3c4456e0296c6428d3658e7b0aa0998c30)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 45 0x484d0314281b385641c9058169aac99ae0)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 44 0x333a9332974221ad25bb2a6472c9a0c42) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 45 0x681d99349450d80b8e30c6b36cedd4d4d2)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 44 0x61a2f56a9a9364419d5615ad95b34ed26) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 45 0x466e72bb0caf1a2b0ca7702e94e40c96a5)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 3 44 0x2330e344e640830808258b158f237081b) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 44 0x6550a0cecd66c46740daa05222075acb2) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 45 0x38666208d694211bc626a321cc2abac746)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 45 0x5d15530d94a4a19d6d9858134a4b430725)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 44 0x4e650ecad666369b984a118c998890b59) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 45 0x4b71b45baa52a7aeb6e56660b08b450d30)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 44 0x20dba460c2aa42a193298d430640a2c28) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 44 0x658d4b18e953ad6d0c9344861264e9869)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 44 0x41a9a1d998c288ed4ca7499b065524293) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 43 0x90b240eaca09b2c9c5b2c0b6325b5194) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 45 0x606564d50975a38032e2e66c00998801a1)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 45 0x56b045dd897763a1a351a500ac1c96eaf6)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 44 0x542855a6ad2a00278a6c8c16483132a91) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 45 0x52ed0023ab8335b4b14472a280e00b5780)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 44 0x28d1445939660a566d01413305d5a829c) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 45 0x5ce5865258ad372142551d105b74ba5aa8)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 44 0x82bb2b2a6ba4515d6cb0044451eaca508) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 44 0x3233926a18cbd24b524e44b3d096c6c83) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 45 0x4b728aea880c0b1988823116484ccd65b0)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 45 0x471db637b2599c5266c5023ae21849a74e)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 44 0x25a54458c036d0eb913a36b08723a0229) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 45 0x422eb83aac62c30659a955768410013431)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 44 0x62a19888cc3172a6258e8c12c1b25864e) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 45 0x5084d0c48aced0e3655169131649ad4a1e)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 44 0x4e8babae1a73c96823511d368cd3aac71) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 44 0x4b5989793128d8398ec6da3143688d30b) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 44 0x9492b398b033ab4211ab06da0ac7b0a21)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 45 0x366c70e756ba0cdbd23ce6861792d885aa)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 44 0x41aa8caed28200cc62a2bace9ae45dc1e) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 43 0x688b1145268d4891241bc257322cbc34)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 44 0xb108c488670a053259a150e92e0520ac5) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 44 0x5432d024940bb9d1aec8e276829463545)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 3 40 0x32c96c605aa2528192795ab48a2d32) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 43 0x58273d95aec9218141b2471705875003) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 45 0x20965ad4e94cd349c2aa8b32ba8a615ccd)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 45 0x6ad876c74e4555b3944c2c8e520e5290a9)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 42 0x10cac0d9d2e725856100ae662949b128) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 45 0x1404ae2bb22f24a28d59202c598864141e)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 43 0xe36eb5765ab21c054a2a4b4ab2cb3709) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 45 0x106bb22359624cd994a0444e9653909c59)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 44 0x3710762435225432cbb06aaadae1825b0) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 43 0x112c03b1449ed52c754f40d5073aa6c45) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 45 0x601d4b3b0659130d905c5dc09d5391268d)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 45 0x368b5b1d925a672da515134592280428f3)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 44 0x901659bb20e946479ac2070c520c1418c) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 44 0x84812dc4b56a8316c534a1291a8713228)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 44 0xd6038021a166c24a2842ab0e6e662db34) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 45 0x6793771d158c468979a0181a166d3a12a0)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 42 0x13d7339e38962a40645ba4b82a165768) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 44 0xb33c0ab8364c6c82d4b0980e501b8d421) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 45 0x3808d2b50ec40a4c2c2504d35241c004de)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 45 0x14d26f3a0058096acf671098e59b53485e)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 44 0x26ed194f5cda5218b0976453009310916) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 44 0x5025ab32627301e6b4444a562b48f1280)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 44 0xd24a9609d026ad265cba8c753956de469) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 45 0x339a403c4eba2265db6d2ed00c310dc7aa)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 42 0x26740b514a66916b251891e442a4b4de) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 44 0x8f1ade120904d950c35aa49e85d2e998a) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 45 0x2d98369b0021954a68528ba80c8a20d628)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 45 0x394e11a6b54c05194c2c6308b709a59a20)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 44 0x54dc76d3619db18a6ba51861d2c56350c) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 45 0x10f319c92c4f4b9b503b9aa64101014436)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 44 0x555091b884b1046385b86488a5868db4c) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 45 0x644b39051d7ad7653a946dae6076331cf1)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 44 0x26241b4e0c3363302069d498b6b755ce8) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 44 0x9adcc626360ad234c046a6eb905762823) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 45 0x4031122cb264246ea4b1056e1062125256)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 45 0x4c81a3639a4706028d9702d234198b6cb2)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 44 0x834d4365a29aa5ba26819910299691076) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 45 0x639259ac26a950f0b6e1062e1dad09aba9)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 44 0x281b808dac74b224964b08c2032c6b303) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 45 0x56a6cf494ec9a0031aa918cb38f0b166c2)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 44 0x3b6209000970a8c05b122db4d21740d33) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 44 0x72e16ea76143201d130296b603650cd5c) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 44 0x91b4748ed8402026369ae584b92d9a4c5)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 45 0x32140dccd1b034eb0dab52212c0bc65d0d)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 44 0x49a448c0e942d5510e5147158d16637ad) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 45 0x31883b496eb6e25e84bc5a7965033a5623)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 44 0xa89c6cd324358242db1a860185d2a4b03) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 45 0x5721d41a4b9991092565646501103a9dab)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 44 0x4a30de69ab002483a3468ab3b3414cb03) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 44 0xd1548464db189906de2f302178308ad6b) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (encodedSized 8 3 45 0x489558659ba1c963cd8649411342058ba8)
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 45 0x6a96cc2c420086ee342c05469d8b146650)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 3 42 0x16ba1ce08c531ad341322a8da04c5312) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 45 0x3889b2abb43ac414734761c09222a7528a)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 43 0xe823534bb6a55a4dd8d29214604ea31e) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 45 0x3c1ec88602c1832888571e083b34c0d094)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 44 0x5752db79e9269246cd02029c18cbac748) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 3 43 0x173868d32610726974135cf1b56ad6203) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
def R37 : Digits := (encodedSized 8 3 45 0x618984206b382d14156b2a485a44284081)
theorem u37 : PowerClaim 7 F R36 1 R36 := powOneStep 7 _ _
def r37_2 : Digits := (encodedSized 8 3 45 0x6d863aac0c699b3474195039ba1c84894e)
theorem p37_2 : PowerClaim 7 F R36 2 r37_2 := by
  exact mulStep 7 F R36 R36 r37_2 (encodedSized 8 3 44 0x5a3372658ccca80c8b62acf2773463814) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 8 3 45 0x27346036602f0d1e8cc30e12585564d704)
theorem p37_3 : PowerClaim 7 F R36 3 r37_3 := by
  exact mulStep 7 F r37_2 R36 r37_3 (encodedSized 8 3 44 0x6a68d8772d8d8191a1d9d6e5c9e38446d) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 8 3 45 0x151a0c397320550d89eb9c39609b28b68b)
theorem p37_6 : PowerClaim 7 F R36 6 r37_6 := by
  exact mulStep 7 F r37_3 r37_3 r37_6 (encodedSized 8 3 44 0x88e836a9bb4a66a1140ad695ce94ad7a3) R36 7 3 3 6 (by decide) p37_3 p37_3 (by decide)
theorem p37_7 : PowerClaim 7 F R36 7 R37 := by
  exact mulStep 7 F r37_6 R36 R37 (encodedSized 8 3 44 0x890c700b6460131cc6d4d38c7819464eb) R36 7 6 1 7 (by decide) p37_6 u37 (by decide)
theorem frob37 : FrobClaim 7 F 37 R37 :=
  powerStepAt 7 F R36 R37 36 37 (by decide) frob36 p37_7
def R38 : Digits := (encodedSized 8 3 45 0x3d8292aa2bb985aed896160b119dd96270)
theorem u38 : PowerClaim 7 F R37 1 R37 := powOneStep 7 _ _
def r38_2 : Digits := (encodedSized 8 3 45 0x236e89870310c616af50683868c818dc4a)
theorem p38_2 : PowerClaim 7 F R37 2 r38_2 := by
  exact mulStep 7 F R37 R37 r38_2 (encodedSized 8 3 44 0x24528002471c7548de1860eac85655ce3) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 8 3 45 0x66e152635dd940e6508ab04cacaa8b5c16)
theorem p38_3 : PowerClaim 7 F R37 3 r38_3 := by
  exact mulStep 7 F r38_2 R37 r38_3 (encodedSized 8 3 44 0xb1a5868f2d650f60285636e0b59a8b885) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 8 3 45 0x114cb4e0d3b76a1c271111982a03960386)
theorem p38_6 : PowerClaim 7 F R37 6 r38_6 := by
  exact mulStep 7 F r38_3 r38_3 r38_6 (encodedSized 8 3 44 0x292ce8db1b2ed41aeed75c23710035c99) R37 7 3 3 6 (by decide) p38_3 p38_3 (by decide)
theorem p38_7 : PowerClaim 7 F R37 7 R38 := by
  exact mulStep 7 F r38_6 R37 R38 (encodedSized 8 3 44 0xd9b670320031b9a6a339b1a1384b2526b) R37 7 6 1 7 (by decide) p38_6 u38 (by decide)
theorem frob38 : FrobClaim 7 F 38 R38 :=
  powerStepAt 7 F R37 R38 37 38 (by decide) frob37 p38_7
def R39 : Digits := (encodedSized 8 3 45 0x614b11dc8c0e6c728f166472d25c89656b)
theorem u39 : PowerClaim 7 F R38 1 R38 := powOneStep 7 _ _
def r39_2 : Digits := (encodedSized 8 3 45 0x116cb4c0e02320a5530a28d5d144370656)
theorem p39_2 : PowerClaim 7 F R38 2 r39_2 := by
  exact mulStep 7 F R38 R38 r39_2 (encodedSized 8 3 44 0x4f58f391635d224c8318ea1c45835036c) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 8 3 44 0x6d24d356ac98b216ca8a2040da248ea76)
theorem p39_3 : PowerClaim 7 F R38 3 r39_3 := by
  exact mulStep 7 F r39_2 R38 r39_3 (encodedSized 8 3 44 0x686b2559359d6f385cb11355a03213784) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 8 3 45 0x4c14913a2ad96cd49ae718d02d24241159)
theorem p39_6 : PowerClaim 7 F R38 6 r39_6 := by
  exact mulStep 7 F r39_3 r39_3 r39_6 (encodedSized 8 3 42 0x1616662eac024878b954475dac205958) R38 7 3 3 6 (by decide) p39_3 p39_3 (by decide)
theorem p39_7 : PowerClaim 7 F R38 7 R39 := by
  exact mulStep 7 F r39_6 R38 R39 (encodedSized 8 3 44 0xb493088dacd49ae69534b130115341302) R38 7 6 1 7 (by decide) p39_6 u39 (by decide)
theorem frob39 : FrobClaim 7 F 39 R39 :=
  powerStepAt 7 F R38 R39 38 39 (by decide) frob38 p39_7
def R40 : Digits := (encodedSized 8 3 44 0xcd532059b3561015950c61446300843b6)
theorem u40 : PowerClaim 7 F R39 1 R39 := powOneStep 7 _ _
def r40_2 : Digits := (encodedSized 8 3 45 0x28447a9b1205d8c2846652a53143771c12)
theorem p40_2 : PowerClaim 7 F R39 2 r40_2 := by
  exact mulStep 7 F R39 R39 r40_2 (encodedSized 8 3 44 0x2506ce35ad5d0ce0a536c24668d6f22c0) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 8 3 45 0x30ca66548d54d51d2400196d8c228b1322)
theorem p40_3 : PowerClaim 7 F R39 3 r40_3 := by
  exact mulStep 7 F r40_2 R39 r40_3 (encodedSized 8 3 44 0xa51182cb1889a75a0620474e7b2613052) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 8 3 45 0x311e2e5d8c92b2a569814535c88a1ad6de)
theorem p40_6 : PowerClaim 7 F R39 6 r40_6 := by
  exact mulStep 7 F r40_3 r40_3 r40_6 (encodedSized 8 3 44 0x4860992f23b191c55578aaca74b7869ae) R39 7 3 3 6 (by decide) p40_3 p40_3 (by decide)
theorem p40_7 : PowerClaim 7 F R39 7 R40 := by
  exact mulStep 7 F r40_6 R39 R40 (encodedSized 8 3 44 0x91ba4e4d878930d710c22d8e5218d838e) R39 7 6 1 7 (by decide) p40_6 u40 (by decide)
theorem frob40 : FrobClaim 7 F 40 R40 :=
  powerStepAt 7 F R39 R40 39 40 (by decide) frob39 p40_7
def R41 : Digits := (encodedSized 8 3 45 0x314dac0953b5adb0252ceb76023506420a)
theorem u41 : PowerClaim 7 F R40 1 R40 := powOneStep 7 _ _
def r41_2 : Digits := (encodedSized 8 3 45 0x2c2b3234eca815722911714f449921344a)
theorem p41_2 : PowerClaim 7 F R40 2 r41_2 := by
  exact mulStep 7 F R40 R40 r41_2 (encodedSized 8 3 42 0xa8d189a6589980cb54082d0884ac32b) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 8 3 45 0x51592436a536429e40162562b09ed0346b)
theorem p41_3 : PowerClaim 7 F R40 3 r41_3 := by
  exact mulStep 7 F r41_2 R40 r41_3 (encodedSized 8 3 43 0x16d245a5e66b90c31c875c0dd6541da49) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 8 3 45 0x4a482ad81c65b0a3d89a94289995028089)
theorem p41_6 : PowerClaim 7 F R40 6 r41_6 := by
  exact mulStep 7 F r41_3 r41_3 r41_6 (encodedSized 8 3 44 0x90289052cb0eb68af274a5238db018b9c) R40 7 3 3 6 (by decide) p41_3 p41_3 (by decide)
theorem p41_7 : PowerClaim 7 F R40 7 R41 := by
  exact mulStep 7 F r41_6 R40 R41 (encodedSized 8 3 43 0xdad334f5d0e625c46a8c55cc6dd561aa) R40 7 6 1 7 (by decide) p41_6 u41 (by decide)
theorem frob41 : FrobClaim 7 F 41 R41 :=
  powerStepAt 7 F R40 R41 40 41 (by decide) frob40 p41_7
def R42 : Digits := (encodedSized 8 3 45 0x2aa24acd89d4e6c2a9cac0630101c8310a)
theorem u42 : PowerClaim 7 F R41 1 R41 := powOneStep 7 _ _
def r42_2 : Digits := (encodedSized 8 3 45 0x4c904530d5ba1a745366a914496810d981)
theorem p42_2 : PowerClaim 7 F R41 2 r42_2 := by
  exact mulStep 7 F R41 R41 r42_2 (encodedSized 8 3 44 0x4ac63266ed2e8a266bcd380ba525831b5) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 8 3 42 0x2e79d442c0d7a8c5d68c4a019926801e)
theorem p42_3 : PowerClaim 7 F R41 3 r42_3 := by
  exact mulStep 7 F r42_2 R41 r42_3 (encodedSized 8 3 44 0xab61b432e333adbae954392a761d628dd) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 8 3 45 0x4cb461c691680a597b562a30595b570d42)
theorem p42_6 : PowerClaim 7 F R41 6 r42_6 := by
  exact mulStep 7 F r42_3 r42_3 r42_6 (encodedSized 8 3 38 0x21d883896cc40202975a4e146e96b) R41 7 3 3 6 (by decide) p42_3 p42_3 (by decide)
theorem p42_7 : PowerClaim 7 F R41 7 R42 := by
  exact mulStep 7 F r42_6 R41 R42 (encodedSized 8 3 44 0xab46d6aa415a822565b69b6b1606e9251) R41 7 6 1 7 (by decide) p42_6 u42 (by decide)
theorem frob42 : FrobClaim 7 F 42 R42 :=
  powerStepAt 7 F R41 R42 41 42 (by decide) frob41 p42_7
def R43 : Digits := (encodedSized 8 3 45 0x6010c36b89d8178ccec565d6ed96880d09)
theorem u43 : PowerClaim 7 F R42 1 R42 := powOneStep 7 _ _
def r43_2 : Digits := (encodedSized 8 3 45 0x578c8e50d380c5507a020648c66a256963)
theorem p43_2 : PowerClaim 7 F R42 2 r43_2 := by
  exact mulStep 7 F R42 R42 r43_2 (encodedSized 8 3 44 0x8d8095c607ac52c4540198c65ab5ad6b4) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_3 : Digits := (encodedSized 8 3 45 0x1b410c6c7158822a321d412dc6b6b55126)
theorem p43_3 : PowerClaim 7 F R42 3 r43_3 := by
  exact mulStep 7 F r43_2 R42 r43_3 (encodedSized 8 3 44 0x7b611b58c5184f15ae206149ad8b09700) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
def r43_6 : Digits := (encodedSized 8 3 43 0x196aa86cd664251019402815c04ce2426)
theorem p43_6 : PowerClaim 7 F R42 6 r43_6 := by
  exact mulStep 7 F r43_3 r43_3 r43_6 (encodedSized 8 3 44 0x3084801a15092b5cec92288cc23a6a871) R42 7 3 3 6 (by decide) p43_3 p43_3 (by decide)
theorem p43_7 : PowerClaim 7 F R42 7 R43 := by
  exact mulStep 7 F r43_6 R42 R43 (encodedSized 8 3 42 0x2c4edb496090c26423b204c394643932) R42 7 6 1 7 (by decide) p43_6 u43 (by decide)
theorem frob43 : FrobClaim 7 F 43 R43 :=
  powerStepAt 7 F R42 R43 42 43 (by decide) frob42 p43_7
def R44 : Digits := (encodedSized 8 3 44 0xce925d60d440adb158ab2cc4adc10489a)
theorem u44 : PowerClaim 7 F R43 1 R43 := powOneStep 7 _ _
def r44_2 : Digits := (encodedSized 8 3 45 0x650ecb080ab4dca064a3aa4c66e6074393)
theorem p44_2 : PowerClaim 7 F R43 2 r44_2 := by
  exact mulStep 7 F R43 R43 r44_2 (encodedSized 8 3 44 0x2698ab19140268c155c838e564e509b96) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_3 : Digits := (encodedSized 8 3 45 0x10600ad56b3a435e300975440c5d49c5a1)
theorem p44_3 : PowerClaim 7 F R43 3 r44_3 := by
  exact mulStep 7 F r44_2 R43 r44_3 (encodedSized 8 3 44 0x3b234281cba531db816d815081e065d51) R43 7 2 1 3 (by decide) p44_2 u44 (by decide)
def r44_6 : Digits := (encodedSized 8 3 45 0x690a240c3414194181b1502748cc88a188)
theorem p44_6 : PowerClaim 7 F R43 6 r44_6 := by
  exact mulStep 7 F r44_3 r44_3 r44_6 (encodedSized 8 3 44 0x241c9a17574edb091d52b8580dc795634) R43 7 3 3 6 (by decide) p44_3 p44_3 (by decide)
theorem p44_7 : PowerClaim 7 F R43 7 R44 := by
  exact mulStep 7 F r44_6 R43 R44 (encodedSized 8 3 44 0x326ca52682c36b4291cb1766ae68b328e) R43 7 6 1 7 (by decide) p44_6 u44 (by decide)
theorem frob44 : FrobClaim 7 F 44 R44 :=
  powerStepAt 7 F R43 R44 43 44 (by decide) frob43 p44_7
def R45 : Digits := (Digits.leaf [0, 1])
theorem u45 : PowerClaim 7 F R44 1 R44 := powOneStep 7 _ _
def r45_2 : Digits := (encodedSized 8 3 45 0x54433aa29db7322592888124a59a282010)
theorem p45_2 : PowerClaim 7 F R44 2 r45_2 := by
  exact mulStep 7 F R44 R44 r45_2 (encodedSized 8 3 42 0xaa93b4ab6486658e37540629601940a) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_3 : Digits := (encodedSized 8 3 45 0x4d5c74b65aa6b0ccb936c10a3ae6a03659)
theorem p45_3 : PowerClaim 7 F R44 3 r45_3 := by
  exact mulStep 7 F r45_2 R44 r45_3 (encodedSized 8 3 43 0x8c99db88699b6442150c17052855b6ab) R44 7 2 1 3 (by decide) p45_2 u45 (by decide)
def r45_6 : Digits := (encodedSized 8 3 44 0x471d184d5904b0bdb622a91349389b369)
theorem p45_6 : PowerClaim 7 F R44 6 r45_6 := by
  exact mulStep 7 F r45_3 r45_3 r45_6 (encodedSized 8 3 44 0x44c353ce0af6a2d1136ce35b568693ca0) R44 7 3 3 6 (by decide) p45_3 p45_3 (by decide)
theorem p45_7 : PowerClaim 7 F R44 7 R45 := by
  exact mulStep 7 F r45_6 R44 R45 (encodedSized 8 3 42 0x2b5030d8b0374b46aa0085ca10c31b21) R44 7 6 1 7 (by decide) p45_6 u45 (by decide)
theorem frob45 : FrobClaim 7 F 45 R45 :=
  powerStepAt 7 F R44 R45 44 45 (by decide) frob44 p45_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 45 0x1085545c4a7a4d743ab313349b4678b405) (encoded 4 0 0x142b) (encoded 8 3 0x492d550108028004800c0000030901010c04c1) (encoded 4 3 0xce008100508482048008) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 7 F 3 := by
  refine ⟨coprimeStep 7 3 F R3 (encodedSized 8 3 44 0xa9ec41755c3455a22e5b3b1b2017ae6b6) (encodedSized 8 3 44 0x22c61d518612781c1dad0d6e16b79e74d) (encoded 8 3 0x28c648062850cb6012e426d01ca0ad1c) (encoded 8 4 0x20699258010000006000000000000000000000000000000000000000000000000) (encoded 64 4 0x10000000000020870030431841061c01451c41cc2875573d33c74cc51741561172055d41381861659648f6d43944d261d61030c48b2491cd1c830e207102083) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 7 F 5 := by
  refine ⟨coprimeStep 7 5 F R5 (encodedSized 8 3 45 0x39122d399605e485c6cd0b43430e833936) (encodedSized 8 3 45 0x4844a64ae97229443b48b56e350c61b08c) (encoded 8 3 0xb64480c033a2a1b8f666a5b24c15ae031) (encoded 16 4 0x1258630000000000000004020000000000000000000000000000000000000000000000000300000005000000) (encoded 32 4 0x100000000030a0e33088710824280004288f528ea4a90f1b1016056d53995aba0e5510b480c531cae7158d32d07100c4008450806410443) frob5 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 7 F 9 := by
  refine ⟨coprimeStep 7 9 F R9 (encodedSized 8 3 45 0x639065c6dc4533910e90a3b44168ccaa1a) (encodedSized 8 3 45 0x25a1331c816728c4b2039070a6d242c94e) (encoded 8 3 0xb6a20028c25385c919798a9a3419ac6b2) (encoded 16 4 0x303442000000000000102413000000000100340b143034000000094293b97811910110032040310212000300) (encoded 16 4 0x100000046b6542682650100005127233230250000000d00106a06000000000000006004400100001000013001) frob9 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 7 F 15 := by
  refine ⟨coprimeStep 7 15 F R15 (encodedSized 8 3 45 0x1b1b55ed0e363d4a894b8ea1a88819b68e) (encodedSized 8 3 45 0x663210665baa84406daac14ae01019e459) (encoded 8 3 0xd24d52246155b1a52615827202a82b74e) (encoded 32 4 0x8485418820000000000000a50b04b0942000000004e840c85015239804000062024202a18c3c04018020010020a140410a40804008c21) (encoded 16 4 0x46284472330000000002925460000000500007053600600000000003020280300003000002010000) frob15 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 45 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 45 (by decide) (by decide) (by decide) R45 frob45 (by rfl)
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
end Factor118

namespace Factor119
def F : Digits := (encodedSized 2 4 70 0x3b0000003b003b383b)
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
def R7 : Digits := (encodedSized 2 4 67 0x6d9c352296a432911)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 60 0xd48bece17d9ce17) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 69 0x1576fd6a48440c4966)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 64 0xe221a7d919c0d915) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 66 0x3f7f0cdeb9378ebb5)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 68 0xd91919f85f6738507) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 68 0xc2dacc5875e641c54)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 62 0x3bd464b3bef52c3b) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 69 0x1ce34e68bd81971d97)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 66 0x38692f517da7003b5) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 66 0x2ba74e9d08b150315)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 68 0xecda92f6a738b0e00) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 68 0xa996a65a30fc6ac50)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 62 0x364bd92f52f67da7) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 68 0x8b2841ed39acd49e5)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 66 0x3645170352145145b) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 69 0x19ca001165117475af)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 66 0x35145c00385c3867a) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 68 0x9a0000008b6d3d365)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 68 0xe145c000e145f5f90) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 68 0xd4514514851485cfc)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 66 0x35c0000035c035f63) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 69 0x1c59c59c459c458180)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 66 0x38b38b388b388b030) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 65 0x15152035003500202)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 4 68 0xecec00ec00ec000ce) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 66 0x2a385138113811004)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 60 0xd91700d700d7000) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 68 0xb8b06c8a6ce044010)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 62 0x3645cd485145c000) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 69 0x1f78d48ac1a841eda1)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 66 0x36914b3852f645c07) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 69 0x17b4e89a873efe5649)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 68 0xef69f648885145cf8) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 63 0x5e1a5441aa0aaaa8)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 68 0xda735f5cda4645cff) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 65 0x16e802aa8e4004440)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 56 0xda70daa45c0000) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 64 0xbbfd57d966607116)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 60 0xdaaa70d45222222) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 65 0x1ae71160076716000)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 58 0x3692c0ec0e22cec) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 65 0x12115202000000002)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 60 0xe2c00ece2c00ece) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 66 0x382a3811000000004)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 60 0xd7d917000000000) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 68 0xc48a4440000000010)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 62 0x3b385c0000000000) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 69 0x1d80ca449700d7d9d7)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 66 0x3867385c000000005) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 69 0x134000ca57ca921257)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 68 0xec000038b0388be0e) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 33 0x18a008a80)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 68 0xd7000000d7388be0b) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 65 0x14044000040444000)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (Digits.leaf []) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 69 0x18a45e1be445efb10e)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 60 0xd9c35f6a9c35f6a) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 69 0x130bfcda2a379dbb7d)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 68 0xe19f6a48b0e2f51bf) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 68 0xb3c7278ee0ce2ee9a)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 68 0xd70d7e2192c3519d1) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 69 0x16d22f97e99a870de9)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 4 66 0x36a7e1a7ec3851aa3) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 69 0x16a4005bb71be917e9)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 4 68 0xdaa9c003b35fb0d58) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 69 0x1790000016ffe917e9)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 68 0xdaa70000daaa70d58) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 69 0x1b5555554e001b4fe6)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 68 0xda700000da70daa55) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 69 0x157777776200156322)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 68 0xe2222222c000e2cc2) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 68 0x8a7a7a7af0008afaf)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 68 0xd9191919c000d9cf1) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 69 0x18cdb7cdaf0018d5af)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 66 0x35148514b00035226) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 69 0x1e78f2cf21001f6721)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 68 0xe1914514b000e17cc) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 69 0x1b3d6ad7b5cf245f46)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 68 0xefbd7da73514becf5) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 69 0x14057b36f1d659c366)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 68 0xe22c0d92fbd70d49e) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 69 0x120e5c7c61fcabaaf7)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 68 0xd9c35fbda7da9f509) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 67 0x7a5cb972872e3e391)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 68 0xd7d9f867367ecec1c) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 68 0xd9f867e1467ec0d6c)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 3 64 0xef867e1917e170e3) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 65 0x1c4581d9d81d801d8)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 66 0x388b03b3b03b003b8) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 3 61 0x1352114150020002)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 3 60 0xececec00ec0000e) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 65 0x113840282a0040004)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 3 52 0xd700d7d9c0000) 7 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 67 0x7cf0388a901000010)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 3 60 0xd45cd4867000000) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 67 0x6b8908ae610767176)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 3 64 0xef64b38670000002) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 3 48 0xe0a8e0452022)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 3 64 0xe2c0035f869ce2c2) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 3 33 0x1c08a4044)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 2 26 0x3b385c0) 7 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 65 0x15000404410001010)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (Digits.leaf []) 7 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 69 0x17a286a449a8010100)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 3 60 0xd917d9c38670000) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 69 0x1a0ce01e4e16f1e7e6)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 68 0xda7385c38670000f2) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 68 0xcd41090873ab4866c)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 68 0xe2fb003bda9148668) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 65 0x124ec4440c044c08a)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 4 66 0x3852f6703867385c6) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 66 0x383c95340d0898114)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 3 60 0xd7d4b0ec3b388b0) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 68 0xd5de6fe80f0a4a454)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 3 62 0x3b3851aa735f5f5c) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 68 0xe5eeba8d8ce1919d7)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 66 0x38b36aaa736464675) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 3 64 0xf17c1c001d9d9d80)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 66 0x3b35cd738b03b3b0b) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 3 64 0xd700d7d917000000)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 3 58 0x3bec3bd4b0ec000) 7 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 65 0x1d800000000000000)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 3 58 0x38b000000000000) 7 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (Digits.leaf [0, 1])
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 3 60 0xec000000ec00ece) 8 68 69 (by decide) frob68 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 68 0xb7ffffff4800b740b) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x4ffffffc00004c004) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 4 67 0x7b870e1c43f79425b) (encoded 2 0 0x25) (encoded 2 4 0x6000000060002d2069) (encoded 2 3 0x70e1c00078000000) frob3 (by decide) (by decide)⟩
theorem coprime23 : FrobCoprime 2 F 23 := by
  refine ⟨coprimeStep 2 23 F R23 (encodedSized 2 4 69 0x17b4e89a873efe564b) (encodedSized 2 4 66 0x2a2bd9c1980600019) (encoded 2 4 0x1844111efa7efd1ae) (encoded 8 5 0x10000000000000000000000000000000000000000000000000000002000024510524d59acb5929b6d34938d2449202248040) (encoded 8 5 0x80492124d46d37144d328929b6ca49a71a50a71b89a45a2a591a049048000000000000000000000000000000000000000) frob23 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 69 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 69 (by decide) (by decide) (by decide) R69 frob69 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 34 at hle
  change d ∣ 69 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he23 : d = 23
  · subst d; exact coprime23
  interval_cases d <;> norm_num at *
end Factor119

namespace Factor120
def F : Digits := (encodedSized 2 3 47 0x403cc0003fc3)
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
def R6 : Digits := (encodedSized 2 3 45 0x15393f5d6a97)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 19 0x403cd) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 44 0xb5821769c20)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 43 0x447e744d0d3) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 45 0x131d3ca13665)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 41 0x114ba92c9e3) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 46 0x30a38eca907f)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 43 0x417c4ebc75a) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 46 0x32f478f9f56f)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 45 0x140de8eeeb96) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 45 0x18097ae410b0)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 45 0x141da3b1c463) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 45 0x1e998fc33575)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 43 0x5033f054413) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 45 0x1c9642a68760)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 43 0x552081496ef) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 44 0xcc54ec81352)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 43 0x5420674474e) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 46 0x207c3131aced)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 41 0x1418f0b8667) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 46 0x219744845171)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 45 0x100f6023a4e0) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 40 0x9614480908)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 45 0x100a323aeec7) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 45 0x160d8ce9df86)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 33 0x104a0afc2) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 46 0x3e75fa303f63)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 43 0x453fff1076d) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 46 0x2af449371670)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 45 0x155c6cc7ea13) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 45 0x101f87ef9740)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 45 0x111e9db031c0) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 44 0xa06f4ff8186)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 43 0x403c802da02) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 32 0xffae00a2)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 41 0x110fc310112) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 46 0x2ab2b313e63e)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 17 0x15596) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 46 0x20bebf379816)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 45 0x111edddd82be) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 44 0xa868cff8186)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 45 0x100e20fd2a0e) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 46 0x3f186afbc06d)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 41 0x111fcc20117) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 46 0x333abb11e63e)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 45 0x15583e7c9665) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 45 0x1d103db7acb4)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 45 0x1418e1e290a0) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 45 0x1b65b100632d)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 43 0x547051a202b) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 46 0x2770540161e2)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 43 0x517628f2dd1) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 43 0x517628a2baf)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 45 0x105b514e71d9) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 45 0x1cdae3de365c)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 39 0x443b4fb4c7) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 44 0xd5b030b4c9d)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 43 0x54247094d7b) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 46 0x234152d7def3)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 41 0x1448966cb1e) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 44 0xe8ed70edd9b)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 45 0x101b7993c70a) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 46 0x3c5284bb3725)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 41 0x151c117fa20) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 45 0x1f6c9e0b8d73)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 45 0x154c73a9e95e) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 46 0x201f0ce0db6b)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 43 0x5575f5e815a) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 46 0x3af5b37582d4)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 3 45 0x100f30045d4f) 7 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 3 45 0x19dbfd4e486a)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 45 0x151d50e1b356) 7 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 3 45 0x1ad5a8c668cc)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 43 0x50678155278) 7 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 3 46 0x33244391d8c3)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 3 43 0x51275bdd131) 7 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 3 33 0x1c960a9c0)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 45 0x1418e4b0c883) 7 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 3 45 0x1d0a0b01968a)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 2 19 0x54206) 7 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (Digits.leaf [0, 1])
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 43 0x54700090542) 7 45 46 (by decide) frob45 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 45 0x1ff5dffff55f) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x3fc33fffc03c) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 46 0x293d849251de) (Digits.leaf [1, 1, 0, 1]) (encoded 2 3 0x2480007e03) (encoded 2 3 0x120009240020) frob2 (by decide) (by decide)⟩
theorem coprime23 : FrobCoprime 2 F 23 := by
  refine ⟨coprimeStep 2 23 F R23 (encodedSized 2 2 32 0xffae00a0) (encodedSized 2 3 44 0xaac8abed31d) (encoded 2 2 0x1991ffdf) (encoded 8 3 0x80000000024934dc9246d2241249) (encoded 4 4 0x156aa66125657277550066550000000000000) frob23 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 46 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 46 (by decide) (by decide) (by decide) R46 frob46 (by rfl)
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
end Factor120
