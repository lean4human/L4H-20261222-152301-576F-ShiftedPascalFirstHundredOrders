import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor25
def F : Digits := (encodedSized 8 2 32 0x346da3d40cb1cb1118a28954)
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
def R2 : Digits := (encodedSized 8 2 31 0xc490a6d32a08e272ab29b20)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 2 22 0x200000)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf []) R1 5 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 8 2 31 0xea1a5cd52b0c7057562b75a)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (encodedSized 8 1 12 0x2a202331b) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [0, 6, 3, 2, 3, 4, 3]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 2 31 0x93a2036b16958baaecded4a)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 2 31 0x5c9a0281ca9b6992564e823)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 2 30 0x149934c420a51e21c540011) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 2 30 0x20d31c0b00856b2dcb9a6ee)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 2 30 0x1993040c4de213c31a02bb2) R2 6 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 2 29 0x68d1882a66a512c8472a59)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 2 28 0x50682a524716a1db56810) R2 6 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 2 28 0x998473d5019094c24c48b) R2 6 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 2 31 0x4c664272ac945ece3d6b281)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 2 30 0x1423335eca9c285a16f324d)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 2 30 0x22dad1312c6254882a29705) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 2 31 0x112b12251505a039828b67a5)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 2 29 0x4c03a1e3a8c085b04566cb) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 2 31 0x5914d005723404413c70915)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 2 30 0x168ac0f102a310d20d09ac5) R3 6 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 2 30 0x1510a56240b0588c170cd14) R3 6 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 2 31 0x45dac84d28944554a1a971b)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 2 31 0x9d68c6b3204a9b66dd42a5d)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 2 30 0xc60aa4d4f44e1b1dc5c6ee) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 2 31 0x18892922886c690011d34a51)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 2 30 0x12d4c9224d25945094ab929) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 2 31 0x5274a94b1b6ba23151b4041)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 2 30 0x82ab31a653a2470921e388) R4 6 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 2 30 0xd9126e271d15b10c6d2d5b) R4 6 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 2 31 0x630a18749516e3636919c9b)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 2 31 0x88a48815c30a51602d35a35)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 2 30 0xa19a08c27409da6c4c9931) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 2 31 0x1b15302c018390282c70c6d0)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 2 30 0x15c46355d8d43111d1730aa) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 2 31 0x5e70c79562ece3da145011a)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 2 30 0xc0ae0326847915aa375a1b) R5 6 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 2 30 0xd111c198e5434869732646) R5 6 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 2 31 0x1ae8948c5ce06350a45430e6)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 2 31 0xde000863c6584184279d158)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 2 30 0xb12148056cab199e842b84) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 2 31 0x7322e7abd56455836814d8c)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 2 30 0x18da0da560d7884ac4d5476) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 2 31 0x94a90b4c04bc03db60ea31c)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 2 30 0x81107732f12e265267576b) R6 6 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 2 30 0x10895acc8536314b4c23085) R6 6 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 2 31 0x111c4b03134032b498b344c6)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 2 31 0x1738e024d49a1aed2b026930)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 2 30 0xe96941bb63d650ad4532f2) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 2 31 0xcbc2bad1259525128592975)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 2 30 0x12a818c2925a4aaf50e84d4) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 2 31 0x13248b094b2231885a0dad2e)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 2 30 0x138e634b99c774da19a1c43) R7 6 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 2 30 0x1e290516286a6cc59d4d50c) R7 6 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 2 31 0x16d07290c76282242172d496)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 2 31 0x4a4135498e4a25746682a92)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 2 30 0x1670036d5b0206aedb66ca5) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 2 31 0x1261458c2ae3906b626aa7a1)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 2 30 0x208d1d066115054c9900a69) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 2 31 0x5249a38c9962e156c92c222)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 2 30 0x11611136951956572cb6b55) R8 6 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 2 30 0x240f4d49801cdb00ba4b89d) R8 6 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 2 31 0x15bc49c51271a15c68b62b64)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 2 31 0x10e8148f614e8a5a82810130)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 2 30 0x224986462dc04e301961c02) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 2 31 0x10052097235bb82b5588a6a3)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 2 30 0x32703cc03ab08e01c694021) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 2 29 0x6c405900a364520a6110f4)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 2 30 0x1438eaae95893327230c65b) R9 6 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 2 28 0x463c4419a19e64c499825) R9 6 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 2 31 0x15a90d4f405a773500d009ae)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 2 29 0x16eb25977673402a316d26)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 2 30 0x23706386cf288ad5c9b4826) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 2 31 0x12199d28a6f0c6269b455a04)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 2 28 0xa33d14da124a026646aa5) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 2 31 0xde3036c90908b362120a61e)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 2 30 0x11af2dae190d11b1b50a52e) R10 6 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 2 30 0xd599070ad64da4c6436551) R10 6 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 2 31 0xaaa6350d49a3303688557b0)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 2 31 0x59b2bc455820dc935981d8a)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 2 30 0x2302cc9dd9d2c2c9c196185) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 2 31 0xe2a8c06d42cd89c5695624b)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 2 30 0x2856c591cd852c96ea1e644) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 2 31 0x53461b658b3210b502f2cf2)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 2 30 0x101828735735b5b68c41040) R11 6 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 2 30 0x2aca96e997018c38e30d8ab) R11 6 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 2 31 0xd1854b540e3a34db2d32954)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 2 31 0x4b90440c826319330316acc)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 2 30 0x20b538999286ed2702d1956) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 2 31 0x684b0d6d6d28768ce8f695b)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 2 30 0x14129c74359244cb66eaa19) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 2 30 0x1b21921e92b2c4a12595a58)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 2 30 0xd16eacd16a18ac63d00c44) R12 6 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 2 29 0x6b422841980124cb88d446) R12 6 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 2 31 0x130051290851734450a75ad5)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 2 31 0x1abb76c2a710d462da494616)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 2 30 0x1209e5316e552a345591966) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 2 31 0xadb6202a8da4d601b9309b3)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 2 30 0x2098043012153098e8e0000) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 2 31 0x73960d820a3d8e40a6a3303)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 2 30 0x206c44f12f34b49994d4d1d) R13 6 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 2 30 0x1d923d9e5ad49ed54b2b4c8) R13 6 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 2 31 0x98cdad92a88722b6c82e52c)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 2 31 0x106535d2908611595ec1a529)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 2 30 0x1309c52438d56baa8c55736) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 2 31 0x1127007913adae3130d9a41c)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 2 30 0x106e978d045a5ecd228416a) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 2 31 0x1664957a892e6c982ad960c2)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 2 30 0x1680555854990635d891cb0) R14 6 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 2 30 0x3262e48b76d8cab6bb128b5) R14 6 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 2 31 0x5288d96a05e504375440602)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 2 31 0x11ca7678d09d0c94d654a66e)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 2 30 0x260120ddcb4d9b16921b066) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 2 31 0x110db40a0c2204c2e88407a2)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 2 30 0xe229691b80c928c2aa6902) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 2 31 0x92810269cce6ad96c813094)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 2 30 0x16573b1b4eb043098496b80) R15 6 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 2 30 0x248d269538d7618f2b8db40) R15 6 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 2 31 0x109d45b9bcb14c806d9b5569)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 2 31 0x5ba267083292302c336d348)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 2 30 0xec68a63caa69a0b065c509) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 2 30 0x2c41115069e79d992184411)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 2 30 0x88830b320b61d2894e644d) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 2 31 0x9b640aaa2501a4c6acc3ca8)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 2 28 0x9b4014612013b36548ae2) R16 6 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 2 30 0x141090c3bb54de5600a84a5) R16 6 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 2 31 0x189b818c232a97316512d0b2)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 2 31 0x7500548d43671c576548605)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 2 30 0x15b934c60cbb1a695cae95e) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 2 31 0x1866d954cc43b731a2a966e1)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 2 30 0x25501b01944b1ec102abc59) R17 6 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 2 31 0x58971c29d20baa6e8712d94)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 2 30 0xac28b3594e130adb3ab109) R17 6 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 2 30 0x208b5434b2e09eb96798994) R17 6 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 2 31 0x1244d370d54556b313b2586a)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 2 29 0x696880d0a47742d03ab935)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 2 30 0x8d5808801b74bc55118855) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 2 31 0x19559905039d142113112cda)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 2 28 0x3359a285b660b70503b42) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 2 31 0xdc76e4a50cc1116f1014d18)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 2 30 0xd9068aca9c0890180506c1) R18 6 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 2 30 0x218e218c59a09b769aab723) R18 6 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 2 28 0x26e671c0062ad81c4d35a)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 2 31 0x68b74099a5a486bb0025a75)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 2 30 0x112d18f62709008366f1a8d) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 2 31 0x9a5a0d4c99b2de7a3a2dd2a)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 2 30 0x2494c8d1735b32a6dadb702) R19 6 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 2 31 0x1542236ae5402ee8a465e619)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 2 30 0x26362681676ad44d8b158de) R19 6 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 2 30 0x35b65d1d8e32a9986c14810) R19 6 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 2 31 0xdcad1b1669086b049b6a856)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 2 31 0x802f1cf0b2592a0f408574b)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 2 24 0x32d55136a8652e6802) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 2 31 0x19c4a6b046f2d460692b2733)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 2 27 0xb16de16d783b02758686) R20 6 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 2 31 0x152d232d448e8005307b311e)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 2 30 0xb0035b0756b1496c0d84c6) R20 6 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 2 27 0x1588327648b01038cb29d) R20 6 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 2 29 0x2c95d0b6436620d5503611)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 2 31 0xe5c19a58ce816581b8900dd)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 2 30 0x11024aa50626c6c2c561da6) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 2 30 0x25cad1950e3205a9e18584e)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 2 30 0x14b8d39c255b1b89ecd3496) R21 6 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 2 30 0x2c8a935884934888419d183)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 2 28 0x481821bb25861183b65ab) R21 6 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 2 29 0x1328964d9c12e8ee0a536e) R21 6 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 2 31 0x115a0418c986d89b69595740)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 2 31 0x1425b64ee015c256167a8846)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 2 26 0x246052db924ae435e974) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 2 31 0x590a926b78c57564d2a0d23)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 2 28 0x65589cd2d676906bac276) R22 6 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 2 31 0xb0c88cb5b8ad8aaca68a14c)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 2 30 0x9d59944701456983a5e4b3) R22 6 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 2 28 0x9329a34124da45d4a9a41) R22 6 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 2 31 0x1987502d5cce4c1a71bb30b2)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 2 31 0x18d8e288ea9e69bb01396b43)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 2 30 0x16196613d8669c4b1a306d9) R23 6 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 2 31 0xc971a903c19ae0210762c28)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 2 30 0x19b3499e2f68c9d639ad220) R23 6 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 2 31 0x103541d12425829a4ca122b3)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 2 30 0x13db6b60b564ee46384e4a9) R23 6 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 2 30 0x150751306d2216c8b90d663) R23 6 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 2 31 0x171b6404c90b88072c148550)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 2 31 0x1488f6a0a4b336219272822d)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 2 30 0xb331c5ccc94a98088a2865) R24 6 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 2 31 0x16335014c21259b0b5d50d1b)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 2 30 0x1480a5a842c54404d903020) R24 6 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 2 31 0x8dc91c059ab032630426546)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 2 30 0x26401c1534e32e28daac52e) R24 6 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 2 30 0x291aac2c03565550c2b3703) R24 6 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 2 31 0x11d5b27a2705b965abd5a561)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 2 31 0x9634e159b29a60364b6bc03)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 2 30 0x250c07982988b58d172e819) R25 6 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 2 31 0xea8750e53930b6d71c93c0c)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 2 30 0x185299328b6aaac28212546) R25 6 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 2 31 0x1481028d822a1accec865b5a)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 2 30 0x1611ebad6aca698ed3a2658) R25 6 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 2 30 0x21c32b8308e050259692ccd) R25 6 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 2 31 0x18561064aae2009d21b414f1)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 2 31 0x1a16f45807928a9b609b2373)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 2 30 0x1018b32d0250902758102b3) R26 6 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 2 31 0xed68b99aade94c514565771)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 2 30 0x1d05d6e5aa2283d5808e18c) R26 6 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 2 31 0x16c76a309675189349daed03)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 2 30 0x1684509d248753c5bb4d3ab) R26 6 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 2 30 0x35660a4514d64335d61e05c) R26 6 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 2 31 0x1a40ea22a55cccac4808aa71)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 2 31 0xcec6e2a564956b3a6cc4c34)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 2 30 0xa30cc1a673921031059209) R27 6 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 2 31 0xc4070050c70cc4b18dabb0c)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 2 30 0x204aa9201b1ba1a92c182d0) R27 6 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 2 31 0x8a4db6e4a61c9e636400454)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 2 30 0x148f23a4a967303948d4583) R27 6 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 2 30 0x2aad5c92c766a9709108856) R27 6 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 2 31 0xeb5aa69b8569494b4ad1131)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 2 31 0x1b225e704214b1b259da4c28)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 2 30 0x973312c3a2b348120b1732) R28 6 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 2 31 0xb6a665a38ab5ab31b645a43)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 2 30 0xe45d6369030ee6f249e4f1) R28 6 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 2 31 0x11e416590b65030a5e06191e)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 2 30 0x24a6e64525b623bb5558c6e) R28 6 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 2 30 0x1d8d2ac9671a336d410e16b) R28 6 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 2 31 0x916891844de7514e9741b58)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 2 31 0x1458b1328a717484824e40ee)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 2 30 0x16c1b04d340c462de26966c) R29 6 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 2 31 0x19c6ee628284c68904ca9055)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 2 30 0xe1b3641824ceb321a8c042) R29 6 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 2 31 0x17079bb9ca1914d7a2d72781)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 2 30 0xb1412e576c82acce443516) R29 6 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 2 30 0xb410b2b7758d52e16d076a) R29 6 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (Digits.leaf [0, 1])
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 2 31 0x12ca1b469b8ab938365208ac)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 2 30 0x22a9804369025aa34ae9b8e) R30 6 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 2 31 0x1888f028e4c6aa5d8bd2b21e)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 2 30 0xed8192158115d834b900da) R30 6 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 2 27 0x14661d1a880d8da975b5d)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 2 30 0x8283b16990cae14e2cbd06) R30 6 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 2 26 0x1a04cc45aead83a34d40) R30 6 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 2 31 0x59373cd66a10b464906c398) (encoded 8 0 0x6c6cd) (encoded 16 3 0x1447abcafa6648a36b7b692544866b3851323) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 31 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 31 (by decide) (by decide) (by decide) R31 frob31 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 15 at hle
  change d ∣ 31 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor25

namespace Factor26
def F : Digits := (encodedSized 16 2 18 0x1a626b4a6555194a13)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 13 F 0 R0 := rootStep 13 _
def R1 : Digits := (encodedSized 2 1 14 0x2000)
theorem u1 : PowerClaim 13 F R0 1 R0 := powOneStep 13 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 13 F R0 2 r1_2 := by
  exact mulStep 13 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 13 F R0 3 r1_3 := by
  exact mulStep 13 F r1_2 R0 r1_3 (Digits.leaf []) R0 5 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 13 F R0 6 r1_6 := by
  exact mulStep 13 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 5 3 3 6 (by decide) p1_3 p1_3 (by decide)
def r1_12 : Digits := (encodedSized 2 1 13 0x1000)
theorem p1_12 : PowerClaim 13 F R0 12 r1_12 := by
  exact mulStep 13 F r1_6 r1_6 r1_12 (Digits.leaf []) R0 5 6 6 12 (by decide) p1_6 p1_6 (by decide)
theorem p1_13 : PowerClaim 13 F R0 13 R1 := by
  exact mulStep 13 F r1_12 R0 R1 (Digits.leaf []) R0 5 12 1 13 (by decide) p1_12 u1 (by decide)
theorem frob1 : FrobClaim 13 F 1 R1 :=
  powerStepAt 13 F R0 R1 0 1 (by decide) frob0 p1_13
def R2 : Digits := (encodedSized 16 2 17 0xa577c0976b87b3787)
theorem u2 : PowerClaim 13 F R1 1 R1 := powOneStep 13 _ _
def r2_2 : Digits := (encodedSized 16 2 17 0x4a97c18045574871a)
theorem p2_2 : PowerClaim 13 F R1 2 r2_2 := by
  exact mulStep 13 F R1 R1 r2_2 (encodedSized 16 1 10 0x13322b1981) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 16 2 17 0xc36acb3866006037a)
theorem p2_3 : PowerClaim 13 F R1 3 r2_3 := by
  exact mulStep 13 F r2_2 R1 r2_3 (encodedSized 16 1 13 0x49c7aab221b61) R1 5 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 16 2 17 0x121892374bc5180a6)
theorem p2_6 : PowerClaim 13 F R1 6 r2_6 := by
  exact mulStep 13 F r2_3 r2_3 r2_6 (encodedSized 16 1 16 0x1a84ab3506492a41) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
def r2_12 : Digits := (encodedSized 16 2 17 0x22c7b89a95b553671)
theorem p2_12 : PowerClaim 13 F R1 12 r2_12 := by
  exact mulStep 13 F r2_6 r2_6 r2_12 (encodedSized 16 1 16 0x178091766210cc23) R1 6 6 6 12 (by decide) p2_6 p2_6 (by decide)
theorem p2_13 : PowerClaim 13 F R1 13 R2 := by
  exact mulStep 13 F r2_12 R1 R2 (encodedSized 16 1 13 0x28b1b8b26c812) R1 5 12 1 13 (by decide) p2_12 u2 (by decide)
theorem frob2 : FrobClaim 13 F 2 R2 :=
  powerStepAt 13 F R1 R2 1 2 (by decide) frob1 p2_13
def R3 : Digits := (encodedSized 16 2 17 0x2910c27a9acc04304)
theorem u3 : PowerClaim 13 F R2 1 R2 := powOneStep 13 _ _
def r3_2 : Digits := (encodedSized 16 2 17 0x1c6001543810b3402)
theorem p3_2 : PowerClaim 13 F R2 2 r3_2 := by
  exact mulStep 13 F R2 R2 r3_2 (encodedSized 16 1 16 0x9ab9c698aa8a8997) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 16 2 17 0x6349044325b8b3b72)
theorem p3_3 : PowerClaim 13 F R2 3 r3_3 := by
  exact mulStep 13 F r3_2 R2 r3_3 (encodedSized 16 1 16 0xacc0813bc1168864) R2 6 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 16 2 17 0x8b00aca7aa42b3151)
theorem p3_6 : PowerClaim 13 F R2 6 r3_6 := by
  exact mulStep 13 F r3_3 r3_3 r3_6 (encodedSized 16 1 16 0xa10218c128621931) R2 6 3 3 6 (by decide) p3_3 p3_3 (by decide)
def r3_12 : Digits := (encodedSized 16 2 17 0x2b36678cc34547788)
theorem p3_12 : PowerClaim 13 F R2 12 r3_12 := by
  exact mulStep 13 F r3_6 r3_6 r3_12 (encodedSized 16 1 16 0xc4952614bbb39002) R2 6 6 6 12 (by decide) p3_6 p3_6 (by decide)
theorem p3_13 : PowerClaim 13 F R2 13 R3 := by
  exact mulStep 13 F r3_12 R2 R3 (encodedSized 16 1 16 0x7bc50740bb344310) R2 6 12 1 13 (by decide) p3_12 u3 (by decide)
theorem frob3 : FrobClaim 13 F 3 R3 :=
  powerStepAt 13 F R2 R3 2 3 (by decide) frob2 p3_13
def R4 : Digits := (encodedSized 16 2 17 0xba61a09246122c12c)
theorem u4 : PowerClaim 13 F R3 1 R3 := powOneStep 13 _ _
def r4_2 : Digits := (encodedSized 16 2 17 0xa3252a8395a734977)
theorem p4_2 : PowerClaim 13 F R3 2 r4_2 := by
  exact mulStep 13 F R3 R3 r4_2 (encodedSized 16 1 16 0x49ac995b6670bc13) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 16 2 17 0x59643c31a690573b8)
theorem p4_3 : PowerClaim 13 F R3 3 r4_3 := by
  exact mulStep 13 F r4_2 R3 r4_3 (encodedSized 16 1 16 0x70c1832b91c83b2b) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 16 2 17 0x20786b15732c52216)
theorem p4_6 : PowerClaim 13 F R3 6 r4_6 := by
  exact mulStep 13 F r4_3 r4_3 r4_6 (encodedSized 16 1 16 0xc9570a7552646ba2) R3 6 3 3 6 (by decide) p4_3 p4_3 (by decide)
def r4_12 : Digits := (encodedSized 16 2 17 0x83b8b4824bc8c4104)
theorem p4_12 : PowerClaim 13 F R3 12 r4_12 := by
  exact mulStep 13 F r4_6 r4_6 r4_12 (encodedSized 16 1 16 0x4c171c16bc5cb6c2) R3 6 6 6 12 (by decide) p4_6 p4_6 (by decide)
theorem p4_13 : PowerClaim 13 F R3 13 R4 := by
  exact mulStep 13 F r4_12 R3 R4 (encodedSized 16 1 16 0x39194ab3a56a7c9a) R3 6 12 1 13 (by decide) p4_12 u4 (by decide)
theorem frob4 : FrobClaim 13 F 4 R4 :=
  powerStepAt 13 F R3 R4 3 4 (by decide) frob3 p4_13
def R5 : Digits := (encodedSized 16 2 17 0x26351c59a4b476906)
theorem u5 : PowerClaim 13 F R4 1 R4 := powOneStep 13 _ _
def r5_2 : Digits := (encodedSized 16 2 17 0xac3161319928735ca)
theorem p5_2 : PowerClaim 13 F R4 2 r5_2 := by
  exact mulStep 13 F R4 R4 r5_2 (encodedSized 16 1 16 0x4b7b09288b54290a) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 16 2 17 0x704373aa4ccb3a12c)
theorem p5_3 : PowerClaim 13 F R4 3 r5_3 := by
  exact mulStep 13 F r5_2 R4 r5_3 (encodedSized 16 1 16 0x63410b7bcc84213a) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 16 2 17 0x512c11c360a7b7b10)
theorem p5_6 : PowerClaim 13 F R4 6 r5_6 := by
  exact mulStep 13 F r5_3 r5_3 r5_6 (encodedSized 16 1 16 0xa489c22923713949) R4 6 3 3 6 (by decide) p5_3 p5_3 (by decide)
def r5_12 : Digits := (encodedSized 16 2 17 0x580116241bc5c242a)
theorem p5_12 : PowerClaim 13 F R4 12 r5_12 := by
  exact mulStep 13 F r5_6 r5_6 r5_12 (encodedSized 16 1 16 0xc797ac13b386a9c1) R4 6 6 6 12 (by decide) p5_6 p5_6 (by decide)
theorem p5_13 : PowerClaim 13 F R4 13 R5 := by
  exact mulStep 13 F r5_12 R4 R5 (encodedSized 16 1 16 0x3408c29c5bb0432c) R4 6 12 1 13 (by decide) p5_12 u5 (by decide)
theorem frob5 : FrobClaim 13 F 5 R5 :=
  powerStepAt 13 F R4 R5 4 5 (by decide) frob4 p5_13
def R6 : Digits := (encodedSized 16 2 17 0xa47228304a053c13b)
theorem u6 : PowerClaim 13 F R5 1 R5 := powOneStep 13 _ _
def r6_2 : Digits := (encodedSized 16 2 17 0x55067749a0caca735)
theorem p6_2 : PowerClaim 13 F R5 2 r6_2 := by
  exact mulStep 13 F R5 R5 r6_2 (encodedSized 16 1 16 0x4a27c23748c0c6a6) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 16 2 17 0xa58592ccb13010537)
theorem p6_3 : PowerClaim 13 F R5 3 r6_3 := by
  exact mulStep 13 F r6_2 R5 r6_3 (encodedSized 16 1 16 0xa502395aa5b4b01c) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 16 2 17 0x1983943b75c7a7045)
theorem p6_6 : PowerClaim 13 F R5 6 r6_6 := by
  exact mulStep 13 F r6_3 r6_3 r6_6 (encodedSized 16 1 16 0x9a5080aca4b17a26) R5 6 3 3 6 (by decide) p6_3 p6_3 (by decide)
def r6_12 : Digits := (encodedSized 16 2 17 0xa5606ca8814b72b27)
theorem p6_12 : PowerClaim 13 F R5 12 r6_12 := by
  exact mulStep 13 F r6_6 r6_6 r6_12 (encodedSized 16 1 16 0x18b354a91c5ba726) R5 6 6 6 12 (by decide) p6_6 p6_6 (by decide)
theorem p6_13 : PowerClaim 13 F R5 13 R6 := by
  exact mulStep 13 F r6_12 R5 R6 (encodedSized 16 1 16 0x7048a85a95527516) R5 6 12 1 13 (by decide) p6_12 u6 (by decide)
theorem frob6 : FrobClaim 13 F 6 R6 :=
  powerStepAt 13 F R5 R6 5 6 (by decide) frob5 p6_13
def R7 : Digits := (encodedSized 16 2 17 0x42ab885068aa8c953)
theorem u7 : PowerClaim 13 F R6 1 R6 := powOneStep 13 _ _
def r7_2 : Digits := (encodedSized 16 2 17 0xa0992167334184a3b)
theorem p7_2 : PowerClaim 13 F R6 2 r7_2 := by
  exact mulStep 13 F R6 R6 r7_2 (encodedSized 16 1 16 0x9373c066169a4832) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 16 2 17 0xb19739315212ac985)
theorem p7_3 : PowerClaim 13 F R6 3 r7_3 := by
  exact mulStep 13 F r7_2 R6 r7_3 (encodedSized 16 1 16 0x928abc1113c62854) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 16 2 17 0x6a78a081b5b5725b7)
theorem p7_6 : PowerClaim 13 F R6 6 r7_6 := by
  exact mulStep 13 F r7_3 r7_3 r7_6 (encodedSized 16 1 16 0x484b0893c7599186) R6 6 3 3 6 (by decide) p7_3 p7_3 (by decide)
def r7_12 : Digits := (encodedSized 16 2 17 0x1c842709a82a74238)
theorem p7_12 : PowerClaim 13 F R6 12 r7_12 := by
  exact mulStep 13 F r7_6 r7_6 r7_12 (encodedSized 16 1 16 0xa72b38c77a102715) R6 6 6 6 12 (by decide) p7_6 p7_6 (by decide)
theorem p7_13 : PowerClaim 13 F R6 13 R7 := by
  exact mulStep 13 F r7_12 R6 R7 (encodedSized 16 1 16 0xab464b315954525b) R6 6 12 1 13 (by decide) p7_12 u7 (by decide)
theorem frob7 : FrobClaim 13 F 7 R7 :=
  powerStepAt 13 F R6 R7 6 7 (by decide) frob6 p7_13
def R8 : Digits := (encodedSized 16 1 16 0x4595504090190b12)
theorem u8 : PowerClaim 13 F R7 1 R7 := powOneStep 13 _ _
def r8_2 : Digits := (encodedSized 16 2 17 0xa89a9972b427b833c)
theorem p8_2 : PowerClaim 13 F R7 2 r8_2 := by
  exact mulStep 13 F R7 R7 r8_2 (encodedSized 16 1 16 0x3cb5ba6baa87115c) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 16 2 17 0x1c698c5b2a4788b3c)
theorem p8_3 : PowerClaim 13 F R7 3 r8_3 := by
  exact mulStep 13 F r8_2 R7 r8_3 (encodedSized 16 1 16 0x13c486c19251b028) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 16 2 17 0xbb899981835c3a0a3)
theorem p8_6 : PowerClaim 13 F R7 6 r8_6 := by
  exact mulStep 13 F r8_3 r8_3 r8_6 (encodedSized 16 1 16 0x11a2b96208367258) R7 6 3 3 6 (by decide) p8_3 p8_3 (by decide)
def r8_12 : Digits := (encodedSized 16 2 17 0x6b6a4849779395981)
theorem p8_12 : PowerClaim 13 F R7 12 r8_12 := by
  exact mulStep 13 F r8_6 r8_6 r8_12 (encodedSized 16 1 16 0x478a142861176227) R7 6 6 6 12 (by decide) p8_6 p8_6 (by decide)
theorem p8_13 : PowerClaim 13 F R7 13 R8 := by
  exact mulStep 13 F r8_12 R7 R8 (encodedSized 16 1 16 0xbb88a46955b22429) R7 6 12 1 13 (by decide) p8_12 u8 (by decide)
theorem frob8 : FrobClaim 13 F 8 R8 :=
  powerStepAt 13 F R7 R8 7 8 (by decide) frob7 p8_13
def R9 : Digits := (encodedSized 16 2 17 0x56aa99928275a5194)
theorem u9 : PowerClaim 13 F R8 1 R8 := powOneStep 13 _ _
def r9_2 : Digits := (encodedSized 16 1 16 0x832c862a59834581)
theorem p9_2 : PowerClaim 13 F R8 2 r9_2 := by
  exact mulStep 13 F R8 R8 r9_2 (encodedSized 16 1 14 0x3a512b1978cc71) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 16 2 17 0x529714a953b356c28)
theorem p9_3 : PowerClaim 13 F R8 3 r9_3 := by
  exact mulStep 13 F r9_2 R8 r9_3 (encodedSized 16 1 14 0x65965a2278b9ab) R8 5 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 16 2 17 0xa4666906c76a56cc2)
theorem p9_6 : PowerClaim 13 F R8 6 r9_6 := by
  exact mulStep 13 F r9_3 r9_3 r9_6 (encodedSized 16 1 16 0xc48439517734967c) R8 6 3 3 6 (by decide) p9_3 p9_3 (by decide)
def r9_12 : Digits := (encodedSized 16 2 17 0x4a29877b7b100c6c7)
theorem p9_12 : PowerClaim 13 F R8 12 r9_12 := by
  exact mulStep 13 F r9_6 r9_6 r9_12 (encodedSized 16 1 16 0x93027a471553928c) R8 6 6 6 12 (by decide) p9_6 p9_6 (by decide)
theorem p9_13 : PowerClaim 13 F R8 13 R9 := by
  exact mulStep 13 F r9_12 R8 R9 (encodedSized 16 1 15 0x34a0158c938abcc) R8 6 12 1 13 (by decide) p9_12 u9 (by decide)
theorem frob9 : FrobClaim 13 F 9 R9 :=
  powerStepAt 13 F R8 R9 8 9 (by decide) frob8 p9_13
def R10 : Digits := (encodedSized 16 2 17 0x68278b83263c1787a)
theorem u10 : PowerClaim 13 F R9 1 R9 := powOneStep 13 _ _
def r10_2 : Digits := (encodedSized 16 2 17 0xc26c66c73c7bcb554)
theorem p10_2 : PowerClaim 13 F R9 2 r10_2 := by
  exact mulStep 13 F R9 R9 r10_2 (encodedSized 16 1 16 0xc51013834970ac84) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 16 2 17 0x1a7681c0bc6b68aa0)
theorem p10_3 : PowerClaim 13 F R9 3 r10_3 := by
  exact mulStep 13 F r10_2 R9 r10_3 (encodedSized 16 1 16 0x82390411c677c721) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 16 2 17 0x4ab7b625157092897)
theorem p10_6 : PowerClaim 13 F R9 6 r10_6 := by
  exact mulStep 13 F r10_3 r10_3 r10_6 (encodedSized 16 1 16 0x1a8ab22792996552) R9 6 3 3 6 (by decide) p10_3 p10_3 (by decide)
def r10_12 : Digits := (encodedSized 16 2 17 0x2971b9993952a94c2)
theorem p10_12 : PowerClaim 13 F R9 12 r10_12 := by
  exact mulStep 13 F r10_6 r10_6 r10_12 (encodedSized 16 1 16 0x3b87961740714917) R9 6 6 6 12 (by decide) p10_6 p10_6 (by decide)
theorem p10_13 : PowerClaim 13 F R9 13 R10 := by
  exact mulStep 13 F r10_12 R9 R10 (encodedSized 16 1 16 0xa9bc194540407748) R9 6 12 1 13 (by decide) p10_12 u10 (by decide)
theorem frob10 : FrobClaim 13 F 10 R10 :=
  powerStepAt 13 F R9 R10 9 10 (by decide) frob9 p10_13
def R11 : Digits := (encodedSized 16 2 17 0x818ba66479c46a5a2)
theorem u11 : PowerClaim 13 F R10 1 R10 := powOneStep 13 _ _
def r11_2 : Digits := (encodedSized 16 2 17 0xc0a864c699bb20392)
theorem p11_2 : PowerClaim 13 F R10 2 r11_2 := by
  exact mulStep 13 F R10 R10 r11_2 (encodedSized 16 1 16 0xa93c98ca7c292a1b) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 16 2 17 0x326024109cb7b7a46)
theorem p11_3 : PowerClaim 13 F R10 3 r11_3 := by
  exact mulStep 13 F r11_2 R10 r11_3 (encodedSized 16 1 16 0x703ca9b77aac3309) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 16 2 17 0x9c1701838a00bbc2c)
theorem p11_6 : PowerClaim 13 F R10 6 r11_6 := by
  exact mulStep 13 F r11_3 r11_3 r11_6 (encodedSized 16 1 16 0x90c399917c2cb948) R10 6 3 3 6 (by decide) p11_3 p11_3 (by decide)
def r11_12 : Digits := (encodedSized 16 2 17 0x8324432c89b51793a)
theorem p11_12 : PowerClaim 13 F R10 12 r11_12 := by
  exact mulStep 13 F r11_6 r11_6 r11_12 (encodedSized 16 1 16 0x34039a15cb7b283a) R10 6 6 6 12 (by decide) p11_6 p11_6 (by decide)
theorem p11_13 : PowerClaim 13 F R10 13 R11 := by
  exact mulStep 13 F r11_12 R10 R11 (encodedSized 16 1 16 0x950295cc865c059b) R10 6 12 1 13 (by decide) p11_12 u11 (by decide)
theorem frob11 : FrobClaim 13 F 11 R11 :=
  powerStepAt 13 F R10 R11 10 11 (by decide) frob10 p11_13
def R12 : Digits := (encodedSized 16 2 17 0xb52040a423653961b)
theorem u12 : PowerClaim 13 F R11 1 R11 := powOneStep 13 _ _
def r12_2 : Digits := (encodedSized 16 2 17 0x8c256634bc1c16664)
theorem p12_2 : PowerClaim 13 F R11 2 r12_2 := by
  exact mulStep 13 F R11 R11 r12_2 (encodedSized 16 1 16 0xc05140c5419b8170) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 16 2 17 0x9aa888a23b47712c6)
theorem p12_3 : PowerClaim 13 F R11 3 r12_3 := by
  exact mulStep 13 F r12_2 R11 r12_3 (encodedSized 16 1 16 0xcab6b23c23206835) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 16 2 17 0x6c446a6b4051a9cc6)
theorem p12_6 : PowerClaim 13 F R11 6 r12_6 := by
  exact mulStep 13 F r12_3 r12_3 r12_6 (encodedSized 16 1 16 0x37a138361666786a) R11 6 3 3 6 (by decide) p12_3 p12_3 (by decide)
def r12_12 : Digits := (encodedSized 16 2 17 0x9a8975532a0535434)
theorem p12_12 : PowerClaim 13 F R11 12 r12_12 := by
  exact mulStep 13 F r12_6 r12_6 r12_12 (encodedSized 16 1 16 0xa5425801c8aa2932) R11 6 6 6 12 (by decide) p12_6 p12_6 (by decide)
theorem p12_13 : PowerClaim 13 F R11 13 R12 := by
  exact mulStep 13 F r12_12 R11 R12 (encodedSized 16 1 16 0x76537792001344bc) R11 6 12 1 13 (by decide) p12_12 u12 (by decide)
theorem frob12 : FrobClaim 13 F 12 R12 :=
  powerStepAt 13 F R11 R12 11 12 (by decide) frob11 p12_13
def R13 : Digits := (encodedSized 16 2 17 0xc30779c6b73111147)
theorem u13 : PowerClaim 13 F R12 1 R12 := powOneStep 13 _ _
def r13_2 : Digits := (encodedSized 16 2 17 0x8b344b6c7006c7c74)
theorem p13_2 : PowerClaim 13 F R12 2 r13_2 := by
  exact mulStep 13 F R12 R12 r13_2 (encodedSized 16 1 16 0x45862b90a23b2450) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 16 2 17 0x4c5cb62c7b405bc74)
theorem p13_3 : PowerClaim 13 F R12 3 r13_3 := by
  exact mulStep 13 F r13_2 R12 r13_3 (encodedSized 16 1 16 0xa96cb47414690309) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 16 2 17 0x553c1b4402b198037)
theorem p13_6 : PowerClaim 13 F R12 6 r13_6 := by
  exact mulStep 13 F r13_3 r13_3 r13_6 (encodedSized 16 1 16 0x3109531449134183) R12 6 3 3 6 (by decide) p13_3 p13_3 (by decide)
def r13_12 : Digits := (encodedSized 16 2 17 0x14b335634c62880b1)
theorem p13_12 : PowerClaim 13 F R12 12 r13_12 := by
  exact mulStep 13 F r13_6 r13_6 r13_12 (encodedSized 16 1 16 0xc8787a3ab3491053) R12 6 6 6 12 (by decide) p13_6 p13_6 (by decide)
theorem p13_13 : PowerClaim 13 F R12 13 R13 := by
  exact mulStep 13 F r13_12 R12 R13 (encodedSized 16 1 16 0xb4b512074110ccaa) R12 6 12 1 13 (by decide) p13_12 u13 (by decide)
theorem frob13 : FrobClaim 13 F 13 R13 :=
  powerStepAt 13 F R12 R13 12 13 (by decide) frob12 p13_13
def R14 : Digits := (encodedSized 16 2 17 0x437a5b0727042869c)
theorem u14 : PowerClaim 13 F R13 1 R13 := powOneStep 13 _ _
def r14_2 : Digits := (encodedSized 16 2 17 0xb68b3212715869023)
theorem p14_2 : PowerClaim 13 F R13 2 r14_2 := by
  exact mulStep 13 F R13 R13 r14_2 (encodedSized 16 1 16 0x1a7a354c7a6719ab) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 16 2 17 0xb2006951511300036)
theorem p14_3 : PowerClaim 13 F R13 3 r14_3 := by
  exact mulStep 13 F r14_2 R13 r14_3 (encodedSized 16 1 16 0x276a03a4c52b1b65) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 16 2 17 0x782762878b074bcba)
theorem p14_6 : PowerClaim 13 F R13 6 r14_6 := by
  exact mulStep 13 F r14_3 r14_3 r14_6 (encodedSized 16 1 16 0x4459641084174240) R13 6 3 3 6 (by decide) p14_3 p14_3 (by decide)
def r14_12 : Digits := (encodedSized 16 2 17 0x2c7b4632661678332)
theorem p14_12 : PowerClaim 13 F R13 12 r14_12 := by
  exact mulStep 13 F r14_6 r14_6 r14_12 (encodedSized 16 1 16 0xac38598a0c86428b) R13 6 6 6 12 (by decide) p14_6 p14_6 (by decide)
theorem p14_13 : PowerClaim 13 F R13 13 R14 := by
  exact mulStep 13 F r14_12 R13 R14 (encodedSized 16 1 16 0xb15baa68c4357055) R13 6 12 1 13 (by decide) p14_12 u14 (by decide)
theorem frob14 : FrobClaim 13 F 14 R14 :=
  powerStepAt 13 F R13 R14 13 14 (by decide) frob13 p14_13
def R15 : Digits := (encodedSized 16 2 17 0x92a930b7645ba5154)
theorem u15 : PowerClaim 13 F R14 1 R14 := powOneStep 13 _ _
def r15_2 : Digits := (encodedSized 16 2 17 0xa6ca920824b66b945)
theorem p15_2 : PowerClaim 13 F R14 2 r15_2 := by
  exact mulStep 13 F R14 R14 r15_2 (encodedSized 16 1 16 0x3735a85682118793) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 16 1 16 0xb05201c900509b31)
theorem p15_3 : PowerClaim 13 F R14 3 r15_3 := by
  exact mulStep 13 F r15_2 R14 r15_3 (encodedSized 16 1 16 0x152a26285734869b) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 16 2 17 0x9004702805a3c2997)
theorem p15_6 : PowerClaim 13 F R14 6 r15_6 := by
  exact mulStep 13 F r15_3 r15_3 r15_6 (encodedSized 16 1 14 0x4c551610bcb44b) R14 5 3 3 6 (by decide) p15_3 p15_3 (by decide)
def r15_12 : Digits := (encodedSized 16 2 17 0x59aa70219b6298146)
theorem p15_12 : PowerClaim 13 F R14 12 r15_12 := by
  exact mulStep 13 F r15_6 r15_6 r15_12 (encodedSized 16 1 16 0x3990a35c10cc077a) R14 6 6 6 12 (by decide) p15_6 p15_6 (by decide)
theorem p15_13 : PowerClaim 13 F R14 13 R15 := by
  exact mulStep 13 F r15_12 R14 R15 (encodedSized 16 1 16 0x7736524750914561) R14 6 12 1 13 (by decide) p15_12 u15 (by decide)
theorem frob15 : FrobClaim 13 F 15 R15 :=
  powerStepAt 13 F R14 R15 14 15 (by decide) frob14 p15_13
def R16 : Digits := (encodedSized 16 2 17 0xaa018aa018085a90c)
theorem u16 : PowerClaim 13 F R15 1 R15 := powOneStep 13 _ _
def r16_2 : Digits := (encodedSized 16 2 17 0x1c05b61a75a098899)
theorem p16_2 : PowerClaim 13 F R15 2 r16_2 := by
  exact mulStep 13 F R15 R15 r16_2 (encodedSized 16 1 16 0x362a9848810687bb) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 16 2 17 0x65620c4ba8cba62c9)
theorem p16_3 : PowerClaim 13 F R15 3 r16_3 := by
  exact mulStep 13 F r16_2 R15 r16_3 (encodedSized 16 1 16 0x9710324a94609079) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 16 2 17 0xb21a089856b9a971a)
theorem p16_6 : PowerClaim 13 F R15 6 r16_6 := by
  exact mulStep 13 F r16_3 r16_3 r16_6 (encodedSized 16 1 16 0xac83bb4c588caa62) R15 6 3 3 6 (by decide) p16_3 p16_3 (by decide)
def r16_12 : Digits := (encodedSized 16 2 17 0x73995190ca5bba36a)
theorem p16_12 : PowerClaim 13 F R15 12 r16_12 := by
  exact mulStep 13 F r16_6 r16_6 r16_12 (encodedSized 16 1 16 0x4410351b462257c4) R15 6 6 6 12 (by decide) p16_6 p16_6 (by decide)
theorem p16_13 : PowerClaim 13 F R15 13 R16 := by
  exact mulStep 13 F r16_12 R15 R16 (encodedSized 16 1 16 0xb9120a052042a3a5) R15 6 12 1 13 (by decide) p16_12 u16 (by decide)
theorem frob16 : FrobClaim 13 F 16 R16 :=
  powerStepAt 13 F R15 R16 15 16 (by decide) frob15 p16_13
def R17 : Digits := (Digits.leaf [0, 1])
theorem u17 : PowerClaim 13 F R16 1 R16 := powOneStep 13 _ _
def r17_2 : Digits := (encodedSized 16 2 17 0x5a999391c912a8acc)
theorem p17_2 : PowerClaim 13 F R16 2 r17_2 := by
  exact mulStep 13 F R16 R16 r17_2 (encodedSized 16 1 16 0x96c298b316469c35) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 16 1 16 0x454b76b5423322a1)
theorem p17_3 : PowerClaim 13 F R16 3 r17_3 := by
  exact mulStep 13 F r17_2 R16 r17_3 (encodedSized 16 1 16 0xb1a504418552b7a0) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 16 2 17 0x974c057408aac703b)
theorem p17_6 : PowerClaim 13 F R16 6 r17_6 := by
  exact mulStep 13 F r17_3 r17_3 r17_6 (encodedSized 16 1 14 0x3a494b19276511) R16 5 3 3 6 (by decide) p17_3 p17_3 (by decide)
def r17_12 : Digits := (encodedSized 16 2 17 0x652c0379262bca874)
theorem p17_12 : PowerClaim 13 F R16 12 r17_12 := by
  exact mulStep 13 F r17_6 r17_6 r17_12 (encodedSized 16 1 16 0x351591bb3737b1b0) R16 6 6 6 12 (by decide) p17_6 p17_6 (by decide)
theorem p17_13 : PowerClaim 13 F R16 13 R17 := by
  exact mulStep 13 F r17_12 R16 R17 (encodedSized 16 1 16 0x8480438a02ba1253) R16 6 12 1 13 (by decide) p17_12 u17 (by decide)
theorem frob17 : FrobClaim 13 F 17 R17 :=
  powerStepAt 13 F R16 R17 16 17 (by decide) frob16 p17_13
theorem coprime1 : FrobCoprime 13 F 1 := by
  refine ⟨coprimeStep 13 1 F R1 (encodedSized 16 1 14 0x100000000000c0) (encodedSized 16 2 17 0xc3747ba6905381876) (encoded 16 1 0xc006511677a14) (encoded 32 2 0x9289503ba54b6d5baf2126350f5388c00001) (Digits.leaf [0, 5, 1, 3]) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 13 F.flat).Monic ∧ Irreducible (asPoly 13 F.flat) ∧
    (asPoly 13 F.flat).natDegree = 17 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  apply certifyPackedFactor 13 F 17 (by decide) (by decide) (by decide) R17 frob17 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 8 at hle
  change d ∣ 17 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor26

namespace Factor27
def F : Digits := (encodedSized 16 2 20 0x1706073c21b9972227a7)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 13 F 0 R0 := rootStep 13 _
def R1 : Digits := (encodedSized 2 1 14 0x2000)
theorem u1 : PowerClaim 13 F R0 1 R0 := powOneStep 13 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 13 F R0 2 r1_2 := by
  exact mulStep 13 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 13 F R0 3 r1_3 := by
  exact mulStep 13 F r1_2 R0 r1_3 (Digits.leaf []) R0 5 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 13 F R0 6 r1_6 := by
  exact mulStep 13 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 5 3 3 6 (by decide) p1_3 p1_3 (by decide)
def r1_12 : Digits := (encodedSized 2 1 13 0x1000)
theorem p1_12 : PowerClaim 13 F R0 12 r1_12 := by
  exact mulStep 13 F r1_6 r1_6 r1_12 (Digits.leaf []) R0 5 6 6 12 (by decide) p1_6 p1_6 (by decide)
theorem p1_13 : PowerClaim 13 F R0 13 R1 := by
  exact mulStep 13 F r1_12 R0 R1 (Digits.leaf []) R0 5 12 1 13 (by decide) p1_12 u1 (by decide)
theorem frob1 : FrobClaim 13 F 1 R1 :=
  powerStepAt 13 F R0 R1 0 1 (by decide) frob0 p1_13
def R2 : Digits := (encodedSized 16 2 19 0xc6a6878a50655319ac6)
theorem u2 : PowerClaim 13 F R1 1 R1 := powOneStep 13 _ _
def r2_2 : Digits := (encodedSized 16 2 19 0xcbb5cc27926a4601c98)
theorem p2_2 : PowerClaim 13 F R1 2 r2_2 := by
  exact mulStep 13 F R1 R1 r2_2 (Digits.leaf [10, 3, 10, 2, 2, 10, 6, 1]) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 16 2 19 0xb660bb86418007497a5)
theorem p2_3 : PowerClaim 13 F R1 3 r2_3 := by
  exact mulStep 13 F r2_2 R1 r2_3 (encodedSized 16 1 13 0xc52a3c8716ab3) R1 6 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 16 2 19 0x3a817bc96c463084c65)
theorem p2_6 : PowerClaim 13 F R1 6 r2_6 := by
  exact mulStep 13 F r2_3 r2_3 r2_6 (encodedSized 16 2 18 0x40c3a9914a0b142ac1) R1 6 3 3 6 (by decide) p2_3 p2_3 (by decide)
def r2_12 : Digits := (encodedSized 16 2 19 0x68659770296c77553c7)
theorem p2_12 : PowerClaim 13 F R1 12 r2_12 := by
  exact mulStep 13 F r2_6 r2_6 r2_12 (encodedSized 16 2 18 0x9a08ab168450591a0a) R1 6 6 6 12 (by decide) p2_6 p2_6 (by decide)
theorem p2_13 : PowerClaim 13 F R1 13 R2 := by
  exact mulStep 13 F r2_12 R1 R2 (encodedSized 16 1 13 0x65a3a4cbc2181) R1 6 12 1 13 (by decide) p2_12 u2 (by decide)
theorem frob2 : FrobClaim 13 F 2 R2 :=
  powerStepAt 13 F R1 R2 1 2 (by decide) frob1 p2_13
def R3 : Digits := (encodedSized 16 2 19 0xa3a1b4c26545c105c07)
theorem u3 : PowerClaim 13 F R2 1 R2 := powOneStep 13 _ _
def r3_2 : Digits := (encodedSized 16 2 19 0x6306900003921047a65)
theorem p3_2 : PowerClaim 13 F R2 2 r3_2 := by
  exact mulStep 13 F R2 R2 r3_2 (encodedSized 16 2 18 0x17686082a27a71b5ba) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 16 2 19 0x1c01240729590257701)
theorem p3_3 : PowerClaim 13 F R2 3 r3_3 := by
  exact mulStep 13 F r3_2 R2 r3_3 (encodedSized 16 2 18 0x7a8105b4319ba3a976) R2 6 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 16 2 19 0x4aaa97516b10c8a7616)
theorem p3_6 : PowerClaim 13 F R2 6 r3_6 := by
  exact mulStep 13 F r3_3 r3_3 r3_6 (encodedSized 16 2 18 0x14c3950c2c22093533) R2 6 3 3 6 (by decide) p3_3 p3_3 (by decide)
def r3_12 : Digits := (encodedSized 16 2 19 0x7350a168c6a1229c113)
theorem p3_12 : PowerClaim 13 F R2 12 r3_12 := by
  exact mulStep 13 F r3_6 r3_6 r3_12 (encodedSized 16 2 18 0x37181ca2ba545c0c21) R2 6 6 6 12 (by decide) p3_6 p3_6 (by decide)
theorem p3_13 : PowerClaim 13 F R2 13 R3 := by
  exact mulStep 13 F r3_12 R2 R3 (encodedSized 16 2 18 0x6a018c0c5a6a039789) R2 6 12 1 13 (by decide) p3_12 u3 (by decide)
theorem frob3 : FrobClaim 13 F 3 R3 :=
  powerStepAt 13 F R2 R3 2 3 (by decide) frob2 p3_13
def R4 : Digits := (encodedSized 16 2 19 0xa7291805cb048b96b94)
theorem u4 : PowerClaim 13 F R3 1 R3 := powOneStep 13 _ _
def r4_2 : Digits := (encodedSized 16 2 19 0x936788abb6504073817)
theorem p4_2 : PowerClaim 13 F R3 2 r4_2 := by
  exact mulStep 13 F R3 R3 r4_2 (encodedSized 16 2 18 0x9a9251504033a6cb86) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 16 2 19 0x226473a7b32aa910314)
theorem p4_3 : PowerClaim 13 F R3 3 r4_3 := by
  exact mulStep 13 F r4_2 R3 r4_3 (encodedSized 16 2 18 0xccaba95c840c77bc6c) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 16 2 19 0x23a117c190b7b967713)
theorem p4_6 : PowerClaim 13 F R3 6 r4_6 := by
  exact mulStep 13 F r4_3 r4_3 r4_6 (encodedSized 16 2 18 0x46ca0151199b112310) R3 6 3 3 6 (by decide) p4_3 p4_3 (by decide)
def r4_12 : Digits := (encodedSized 16 2 18 0x975c7444c416095094)
theorem p4_12 : PowerClaim 13 F R3 12 r4_12 := by
  exact mulStep 13 F r4_6 r4_6 r4_12 (encodedSized 16 2 18 0x4a55288b7655ba3a2a) R3 6 6 6 12 (by decide) p4_6 p4_6 (by decide)
theorem p4_13 : PowerClaim 13 F R3 13 R4 := by
  exact mulStep 13 F r4_12 R3 R4 (encodedSized 16 2 17 0xc053768b9ac517a69) R3 6 12 1 13 (by decide) p4_12 u4 (by decide)
theorem frob4 : FrobClaim 13 F 4 R4 :=
  powerStepAt 13 F R3 R4 3 4 (by decide) frob3 p4_13
def R5 : Digits := (encodedSized 16 2 18 0x729927b2b1699b3649)
theorem u5 : PowerClaim 13 F R4 1 R4 := powOneStep 13 _ _
def r5_2 : Digits := (encodedSized 16 2 19 0x818703cb5a64963b158)
theorem p5_2 : PowerClaim 13 F R4 2 r5_2 := by
  exact mulStep 13 F R4 R4 r5_2 (encodedSized 16 2 18 0x9c52c7ca9207a42a93) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 16 2 19 0x628a170131aa4cabb4a)
theorem p5_3 : PowerClaim 13 F R4 3 r5_3 := by
  exact mulStep 13 F r5_2 R4 r5_3 (encodedSized 16 2 18 0x20c04251317ca351b5) R4 6 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 16 2 19 0x90a2664ab859327c0b5)
theorem p5_6 : PowerClaim 13 F R4 6 r5_6 := by
  exact mulStep 13 F r5_3 r5_3 r5_6 (encodedSized 16 2 18 0xa66b3449b076080748) R4 6 3 3 6 (by decide) p5_3 p5_3 (by decide)
def r5_12 : Digits := (encodedSized 16 2 19 0x2a0448bc0a99c290965)
theorem p5_12 : PowerClaim 13 F R4 12 r5_12 := by
  exact mulStep 13 F r5_6 r5_6 r5_12 (encodedSized 16 2 18 0x3524714714c3343c61) R4 6 6 6 12 (by decide) p5_6 p5_6 (by decide)
theorem p5_13 : PowerClaim 13 F R4 13 R5 := by
  exact mulStep 13 F r5_12 R4 R5 (encodedSized 16 2 18 0x709cb1874a4a8a7829) R4 6 12 1 13 (by decide) p5_12 u5 (by decide)
theorem frob5 : FrobClaim 13 F 5 R5 :=
  powerStepAt 13 F R4 R5 4 5 (by decide) frob4 p5_13
def R6 : Digits := (encodedSized 16 2 19 0x68a218ba60887b92744)
theorem u6 : PowerClaim 13 F R5 1 R5 := powOneStep 13 _ _
def r6_2 : Digits := (encodedSized 16 2 19 0x2645ba378a706651b9a)
theorem p6_2 : PowerClaim 13 F R5 2 r6_2 := by
  exact mulStep 13 F R5 R5 r6_2 (encodedSized 16 1 16 0xaa87a20788189b3c) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 16 2 19 0x8283c21913351537009)
theorem p6_3 : PowerClaim 13 F R5 3 r6_3 := by
  exact mulStep 13 F r6_2 R5 r6_3 (encodedSized 16 2 17 0x1062b1147bc02bb56) R5 6 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 16 2 17 0xc7cbb32232a150aaa)
theorem p6_6 : PowerClaim 13 F R5 6 r6_6 := by
  exact mulStep 13 F r6_3 r6_3 r6_6 (encodedSized 16 2 18 0xc027b77531120bc70c) R5 6 3 3 6 (by decide) p6_3 p6_3 (by decide)
def r6_12 : Digits := (encodedSized 16 2 19 0x2318172996c3157aa5c)
theorem p6_12 : PowerClaim 13 F R5 12 r6_12 := by
  exact mulStep 13 F r6_6 r6_6 r6_12 (encodedSized 16 1 14 0x1532bbab3b8637) R5 6 6 6 12 (by decide) p6_6 p6_6 (by decide)
theorem p6_13 : PowerClaim 13 F R5 13 R6 := by
  exact mulStep 13 F r6_12 R5 R6 (encodedSized 16 2 17 0x15983573b95928190) R5 6 12 1 13 (by decide) p6_12 u6 (by decide)
theorem frob6 : FrobClaim 13 F 6 R6 :=
  powerStepAt 13 F R5 R6 5 6 (by decide) frob5 p6_13
def R7 : Digits := (encodedSized 16 2 19 0xcbb971b276b19a36521)
theorem u7 : PowerClaim 13 F R6 1 R6 := powOneStep 13 _ _
def r7_2 : Digits := (encodedSized 16 2 19 0x4599a885628ba824b40)
theorem p7_2 : PowerClaim 13 F R6 2 r7_2 := by
  exact mulStep 13 F R6 R6 r7_2 (encodedSized 16 2 18 0xa026b673952804b516) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 16 2 19 0x95388b49aaa489291a7)
theorem p7_3 : PowerClaim 13 F R6 3 r7_3 := by
  exact mulStep 13 F r7_2 R6 r7_3 (encodedSized 16 2 18 0xbb5551709301837c6c) R6 6 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 16 2 19 0xb290a09064379a15192)
theorem p7_6 : PowerClaim 13 F R6 6 r7_6 := by
  exact mulStep 13 F r7_3 r7_3 r7_6 (encodedSized 16 2 18 0x34c74a2510923a7573) R6 6 3 3 6 (by decide) p7_3 p7_3 (by decide)
def r7_12 : Digits := (encodedSized 16 2 18 0x9400127c0719b476c3)
theorem p7_12 : PowerClaim 13 F R6 12 r7_12 := by
  exact mulStep 13 F r7_6 r7_6 r7_12 (encodedSized 16 2 18 0x43c678660bb9759982) R6 6 6 6 12 (by decide) p7_6 p7_6 (by decide)
theorem p7_13 : PowerClaim 13 F R6 13 R7 := by
  exact mulStep 13 F r7_12 R6 R7 (encodedSized 16 2 17 0x243c69474862ac419) R6 6 12 1 13 (by decide) p7_12 u7 (by decide)
theorem frob7 : FrobClaim 13 F 7 R7 :=
  powerStepAt 13 F R6 R7 6 7 (by decide) frob6 p7_13
def R8 : Digits := (encodedSized 16 2 19 0x3943249c5a2b16a4309)
theorem u8 : PowerClaim 13 F R7 1 R7 := powOneStep 13 _ _
def r8_2 : Digits := (encodedSized 16 2 18 0x95515338556a45a8c0)
theorem p8_2 : PowerClaim 13 F R7 2 r8_2 := by
  exact mulStep 13 F R7 R7 r8_2 (encodedSized 16 2 18 0x1a32a838c703418c92) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 16 2 19 0x9215924021ac9cc54a4)
theorem p8_3 : PowerClaim 13 F R7 3 r8_3 := by
  exact mulStep 13 F r8_2 R7 r8_3 (encodedSized 16 2 17 0x41c45467768280885) R7 6 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 16 2 19 0x3a557c79144a09b9754)
theorem p8_6 : PowerClaim 13 F R7 6 r8_6 := by
  exact mulStep 13 F r8_3 r8_3 r8_6 (encodedSized 16 2 18 0x32875446290723718b) R7 6 3 3 6 (by decide) p8_3 p8_3 (by decide)
def r8_12 : Digits := (encodedSized 16 2 19 0x80249caccc52ba9c6c0)
theorem p8_12 : PowerClaim 13 F R7 12 r8_12 := by
  exact mulStep 13 F r8_6 r8_6 r8_12 (encodedSized 16 2 18 0x9a8765875a7a594716) R7 6 6 6 12 (by decide) p8_6 p8_6 (by decide)
theorem p8_13 : PowerClaim 13 F R7 13 R8 := by
  exact mulStep 13 F r8_12 R7 R8 (encodedSized 16 2 18 0x511191c60a6355ca78) R7 6 12 1 13 (by decide) p8_12 u8 (by decide)
theorem frob8 : FrobClaim 13 F 8 R8 :=
  powerStepAt 13 F R7 R8 7 8 (by decide) frob7 p8_13
def R9 : Digits := (encodedSized 16 2 19 0xc97c4b90a8022179c42)
theorem u9 : PowerClaim 13 F R8 1 R8 := powOneStep 13 _ _
def r9_2 : Digits := (encodedSized 16 2 19 0x19293c419b9a77a2326)
theorem p9_2 : PowerClaim 13 F R8 2 r9_2 := by
  exact mulStep 13 F R8 R8 r9_2 (encodedSized 16 2 18 0x94c44c14cc3306abc7) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 16 2 19 0x61b244bb4b688290acb)
theorem p9_3 : PowerClaim 13 F R8 3 r9_3 := by
  exact mulStep 13 F r9_2 R8 r9_3 (encodedSized 16 2 18 0x32c87b846c66351688) R8 6 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 16 2 19 0x70451c896764898b80a)
theorem p9_6 : PowerClaim 13 F R8 6 r9_6 := by
  exact mulStep 13 F r9_3 r9_3 r9_6 (encodedSized 16 2 18 0xa7693c2476c956a211) R8 6 3 3 6 (by decide) p9_3 p9_3 (by decide)
def r9_12 : Digits := (encodedSized 16 2 19 0xa65cb64351193523ccb)
theorem p9_12 : PowerClaim 13 F R8 12 r9_12 := by
  exact mulStep 13 F r9_6 r9_6 r9_12 (encodedSized 16 2 18 0xa80a30ccc2a044bc49) R8 6 6 6 12 (by decide) p9_6 p9_6 (by decide)
theorem p9_13 : PowerClaim 13 F R8 13 R9 := by
  exact mulStep 13 F r9_12 R8 R9 (encodedSized 16 2 18 0x4245906c7c70b2a27c) R8 6 12 1 13 (by decide) p9_12 u9 (by decide)
theorem frob9 : FrobClaim 13 F 9 R9 :=
  powerStepAt 13 F R8 R9 8 9 (by decide) frob8 p9_13
def R10 : Digits := (encodedSized 16 2 19 0x3a08108aa6727b146a5)
theorem u10 : PowerClaim 13 F R9 1 R9 := powOneStep 13 _ _
def r10_2 : Digits := (encodedSized 16 2 19 0xa65759394714933b288)
theorem p10_2 : PowerClaim 13 F R9 2 r10_2 := by
  exact mulStep 13 F R9 R9 r10_2 (encodedSized 16 2 18 0x1181a2c2380251b575) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 16 2 18 0x913836510244797039)
theorem p10_3 : PowerClaim 13 F R9 3 r10_3 := by
  exact mulStep 13 F r10_2 R9 r10_3 (encodedSized 16 2 18 0x3b350679b69cabc751) R9 6 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 16 2 19 0x967003366679a6ba2b0)
theorem p10_6 : PowerClaim 13 F R9 6 r10_6 := by
  exact mulStep 13 F r10_3 r10_3 r10_6 (encodedSized 16 1 16 0x3ab3bba273542c56) R9 6 3 3 6 (by decide) p10_3 p10_3 (by decide)
def r10_12 : Digits := (encodedSized 16 2 19 0xb70b8a06ac572369930)
theorem p10_12 : PowerClaim 13 F R9 12 r10_12 := by
  exact mulStep 13 F r10_6 r10_6 r10_12 (encodedSized 16 2 18 0x398a3329b761088670) R9 6 6 6 12 (by decide) p10_6 p10_6 (by decide)
theorem p10_13 : PowerClaim 13 F R9 13 R10 := by
  exact mulStep 13 F r10_12 R9 R10 (encodedSized 16 2 18 0x20aa633c07546c01a3) R9 6 12 1 13 (by decide) p10_12 u10 (by decide)
theorem frob10 : FrobClaim 13 F 10 R10 :=
  powerStepAt 13 F R9 R10 9 10 (by decide) frob9 p10_13
def R11 : Digits := (encodedSized 16 2 19 0xb109882829c8a178821)
theorem u11 : PowerClaim 13 F R10 1 R10 := powOneStep 13 _ _
def r11_2 : Digits := (encodedSized 16 2 19 0x30a133616ac40ab5881)
theorem p11_2 : PowerClaim 13 F R10 2 r11_2 := by
  exact mulStep 13 F R10 R10 r11_2 (encodedSized 16 2 18 0x9a45687b3b95820749) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 16 2 19 0x50602c771425c4a2867)
theorem p11_3 : PowerClaim 13 F R10 3 r11_3 := by
  exact mulStep 13 F r11_2 R10 r11_3 (encodedSized 16 2 18 0x9611521011771720c9) R10 6 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 16 2 19 0xb20b9a746293219202b)
theorem p11_6 : PowerClaim 13 F R10 6 r11_6 := by
  exact mulStep 13 F r11_3 r11_3 r11_6 (encodedSized 16 2 18 0xc7b747928b4675219b) R10 6 3 3 6 (by decide) p11_3 p11_3 (by decide)
def r11_12 : Digits := (encodedSized 16 2 19 0x290b874470a2bb747b7)
theorem p11_12 : PowerClaim 13 F R10 12 r11_12 := by
  exact mulStep 13 F r11_6 r11_6 r11_12 (encodedSized 16 2 18 0x439ca0230ab390ab47) R10 6 6 6 12 (by decide) p11_6 p11_6 (by decide)
theorem p11_13 : PowerClaim 13 F R10 13 R11 := by
  exact mulStep 13 F r11_12 R10 R11 (encodedSized 16 2 18 0x65350b07492071a243) R10 6 12 1 13 (by decide) p11_12 u11 (by decide)
theorem frob11 : FrobClaim 13 F 11 R11 :=
  powerStepAt 13 F R10 R11 10 11 (by decide) frob10 p11_13
def R12 : Digits := (encodedSized 16 2 19 0x19a54062742a0c70077)
theorem u12 : PowerClaim 13 F R11 1 R11 := powOneStep 13 _ _
def r12_2 : Digits := (encodedSized 16 2 19 0x295c713823b2021ac0a)
theorem p12_2 : PowerClaim 13 F R11 2 r12_2 := by
  exact mulStep 13 F R11 R11 r12_2 (encodedSized 16 2 18 0x4743132c2b78a9b648) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 16 2 19 0x61c0bb937050a309477)
theorem p12_3 : PowerClaim 13 F R11 3 r12_3 := by
  exact mulStep 13 F r12_2 R11 r12_3 (encodedSized 16 2 18 0x9c670011225c3499a6) R11 6 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 16 2 19 0x14b9393759c23075ab0)
theorem p12_6 : PowerClaim 13 F R11 6 r12_6 := by
  exact mulStep 13 F r12_3 r12_3 r12_6 (encodedSized 16 2 18 0xa757373c371bbb1a87) R11 6 3 3 6 (by decide) p12_3 p12_3 (by decide)
def r12_12 : Digits := (encodedSized 16 2 18 0x4118ba42573498475c)
theorem p12_12 : PowerClaim 13 F R11 12 r12_12 := by
  exact mulStep 13 F r12_6 r12_6 r12_12 (encodedSized 16 2 18 0x1150b9972877354422) R11 6 6 6 12 (by decide) p12_6 p12_6 (by decide)
theorem p12_13 : PowerClaim 13 F R11 13 R12 := by
  exact mulStep 13 F r12_12 R11 R12 (encodedSized 16 2 17 0x56961979a8143480a) R11 6 12 1 13 (by decide) p12_12 u12 (by decide)
theorem frob12 : FrobClaim 13 F 12 R12 :=
  powerStepAt 13 F R11 R12 11 12 (by decide) frob11 p12_13
def R13 : Digits := (encodedSized 16 2 19 0x2891744832732a00344)
theorem u13 : PowerClaim 13 F R12 1 R12 := powOneStep 13 _ _
def r13_2 : Digits := (encodedSized 16 2 19 0x46828c643303a164240)
theorem p13_2 : PowerClaim 13 F R12 2 r13_2 := by
  exact mulStep 13 F R12 R12 r13_2 (encodedSized 16 2 18 0x1bb37b7481ac418b97) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 16 2 19 0x9c47687354c23a01b85)
theorem p13_3 : PowerClaim 13 F R12 3 r13_3 := by
  exact mulStep 13 F r13_2 R12 r13_3 (encodedSized 16 2 18 0x414b4a14475754a463) R12 6 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 16 2 18 0x552bcbb358b0b43a43)
theorem p13_6 : PowerClaim 13 F R12 6 r13_6 := by
  exact mulStep 13 F r13_3 r13_3 r13_6 (encodedSized 16 2 18 0x3085aa7075c9b39b05) R12 6 3 3 6 (by decide) p13_3 p13_3 (by decide)
def r13_12 : Digits := (encodedSized 16 2 19 0x134631541c433492189)
theorem p13_12 : PowerClaim 13 F R12 12 r13_12 := by
  exact mulStep 13 F r13_6 r13_6 r13_12 (encodedSized 16 1 16 0xc5a12c7243522460) R12 6 6 6 12 (by decide) p13_6 p13_6 (by decide)
theorem p13_13 : PowerClaim 13 F R12 13 R13 := by
  exact mulStep 13 F r13_12 R12 R13 (encodedSized 16 2 18 0x15630c86449bac3121) R12 6 12 1 13 (by decide) p13_12 u13 (by decide)
theorem frob13 : FrobClaim 13 F 13 R13 :=
  powerStepAt 13 F R12 R13 12 13 (by decide) frob12 p13_13
def R14 : Digits := (encodedSized 16 2 19 0x6b92bc8632bb1620a67)
theorem u14 : PowerClaim 13 F R13 1 R13 := powOneStep 13 _ _
def r14_2 : Digits := (encodedSized 16 2 19 0xc2312161931ba70b779)
theorem p14_2 : PowerClaim 13 F R13 2 r14_2 := by
  exact mulStep 13 F R13 R13 r14_2 (encodedSized 16 2 18 0x447a5223b1596a6b41) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 16 2 19 0x31353bb8cc7a2c8a36b)
theorem p14_3 : PowerClaim 13 F R13 3 r14_3 := by
  exact mulStep 13 F r14_2 R13 r14_3 (encodedSized 16 2 18 0xba8c798b32701b260b) R13 6 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 16 2 19 0x48413618ba7153b7843)
theorem p14_6 : PowerClaim 13 F R13 6 r14_6 := by
  exact mulStep 13 F r14_3 r14_3 r14_6 (encodedSized 16 2 18 0x982755aba767981082) R13 6 3 3 6 (by decide) p14_3 p14_3 (by decide)
def r14_12 : Digits := (encodedSized 16 2 19 0x4a88978666c3679a09b)
theorem p14_12 : PowerClaim 13 F R13 12 r14_12 := by
  exact mulStep 13 F r14_6 r14_6 r14_12 (encodedSized 16 2 18 0x343792a61404021c69) R13 6 6 6 12 (by decide) p14_6 p14_6 (by decide)
theorem p14_13 : PowerClaim 13 F R13 13 R14 := by
  exact mulStep 13 F r14_12 R13 R14 (encodedSized 16 2 18 0x8947b4c79816509879) R13 6 12 1 13 (by decide) p14_12 u14 (by decide)
theorem frob14 : FrobClaim 13 F 14 R14 :=
  powerStepAt 13 F R13 R14 13 14 (by decide) frob13 p14_13
def R15 : Digits := (encodedSized 16 2 19 0x4cbaa97813772537075)
theorem u15 : PowerClaim 13 F R14 1 R14 := powOneStep 13 _ _
def r15_2 : Digits := (encodedSized 16 2 18 0x8152a1ac3aa68b4172)
theorem p15_2 : PowerClaim 13 F R14 2 r15_2 := by
  exact mulStep 13 F R14 R14 r15_2 (encodedSized 16 2 18 0xaa3b31c18c2b102133) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 16 2 19 0x8897594a94c2c6bb427)
theorem p15_3 : PowerClaim 13 F R14 3 r15_3 := by
  exact mulStep 13 F r15_2 R14 r15_3 (encodedSized 16 2 17 0x950cc0687b1995271) R14 6 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 16 2 19 0x4094c69bb47b8aca604)
theorem p15_6 : PowerClaim 13 F R14 6 r15_6 := by
  exact mulStep 13 F r15_3 r15_3 r15_6 (encodedSized 16 2 18 0xc5409ab832b088b6bc) R14 6 3 3 6 (by decide) p15_3 p15_3 (by decide)
def r15_12 : Digits := (encodedSized 16 2 19 0xbb2b998c062ba0915a9)
theorem p15_12 : PowerClaim 13 F R14 12 r15_12 := by
  exact mulStep 13 F r15_6 r15_6 r15_12 (encodedSized 16 2 18 0x35b23c8c43c10251c1) R14 6 6 6 12 (by decide) p15_6 p15_6 (by decide)
theorem p15_13 : PowerClaim 13 F R14 13 R15 := by
  exact mulStep 13 F r15_12 R14 R15 (encodedSized 16 2 18 0x1bc2932aa966045a7c) R14 6 12 1 13 (by decide) p15_12 u15 (by decide)
theorem frob15 : FrobClaim 13 F 15 R15 :=
  powerStepAt 13 F R14 R15 14 15 (by decide) frob14 p15_13
def R16 : Digits := (encodedSized 16 2 19 0xacab3b83442b7219049)
theorem u16 : PowerClaim 13 F R15 1 R15 := powOneStep 13 _ _
def r16_2 : Digits := (encodedSized 16 2 19 0x4c3c1b84a4c29b48543)
theorem p16_2 : PowerClaim 13 F R15 2 r16_2 := by
  exact mulStep 13 F R15 R15 r16_2 (encodedSized 16 2 18 0x3a6b5b685ba1b46265) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 16 2 19 0xc4808b4679c3553932c)
theorem p16_3 : PowerClaim 13 F R15 3 r16_3 := by
  exact mulStep 13 F r16_2 R15 r16_3 (encodedSized 16 2 18 0x3a046c173470a3bba6) R15 6 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 16 2 19 0x4b924b374ba82c2c412)
theorem p16_6 : PowerClaim 13 F R15 6 r16_6 := by
  exact mulStep 13 F r16_3 r16_3 r16_6 (encodedSized 16 2 18 0x1b1c2237a712b0014b) R15 6 3 3 6 (by decide) p16_3 p16_3 (by decide)
def r16_12 : Digits := (encodedSized 16 2 19 0xa62664332599b9408b5)
theorem p16_12 : PowerClaim 13 F R15 12 r16_12 := by
  exact mulStep 13 F r16_6 r16_6 r16_12 (encodedSized 16 2 18 0x32a94ccc818b18670b) R15 6 6 6 12 (by decide) p16_6 p16_6 (by decide)
theorem p16_13 : PowerClaim 13 F R15 13 R16 := by
  exact mulStep 13 F r16_12 R15 R16 (encodedSized 16 2 18 0x17b180c65852890706) R15 6 12 1 13 (by decide) p16_12 u16 (by decide)
theorem frob16 : FrobClaim 13 F 16 R16 :=
  powerStepAt 13 F R15 R16 15 16 (by decide) frob15 p16_13
def R17 : Digits := (encodedSized 16 2 19 0x18245561252bc669624)
theorem u17 : PowerClaim 13 F R16 1 R16 := powOneStep 13 _ _
def r17_2 : Digits := (encodedSized 16 2 19 0x3b4a7ca5cb9019a1c14)
theorem p17_2 : PowerClaim 13 F R16 2 r17_2 := by
  exact mulStep 13 F R16 R16 r17_2 (encodedSized 16 2 18 0x9822b9552302b20a0b) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 16 2 19 0x7a78a88ca4c54a70c0b)
theorem p17_3 : PowerClaim 13 F R16 3 r17_3 := by
  exact mulStep 13 F r17_2 R16 r17_3 (encodedSized 16 2 18 0x410766a46acb3061cb) R16 6 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 16 2 18 0x4281a11b2729053cca)
theorem p17_6 : PowerClaim 13 F R16 6 r17_6 := by
  exact mulStep 13 F r17_3 r17_3 r17_6 (encodedSized 16 2 18 0xa570730ab17156c581) R16 6 3 3 6 (by decide) p17_3 p17_3 (by decide)
def r17_12 : Digits := (encodedSized 16 2 19 0x90480239671a09b3149)
theorem p17_12 : PowerClaim 13 F R16 12 r17_12 := by
  exact mulStep 13 F r17_6 r17_6 r17_12 (encodedSized 16 1 16 0x38c3134207b35a40) R16 6 6 6 12 (by decide) p17_6 p17_6 (by decide)
theorem p17_13 : PowerClaim 13 F R16 13 R17 := by
  exact mulStep 13 F r17_12 R16 R17 (encodedSized 16 2 18 0xcb15a59c38946572bb) R16 6 12 1 13 (by decide) p17_12 u17 (by decide)
theorem frob17 : FrobClaim 13 F 17 R17 :=
  powerStepAt 13 F R16 R17 16 17 (by decide) frob16 p17_13
def R18 : Digits := (encodedSized 16 2 19 0x1ca3c916659cac1a500)
theorem u18 : PowerClaim 13 F R17 1 R17 := powOneStep 13 _ _
def r18_2 : Digits := (encodedSized 16 2 18 0x92c02a0559208605b1)
theorem p18_2 : PowerClaim 13 F R17 2 r18_2 := by
  exact mulStep 13 F R17 R17 r18_2 (encodedSized 16 2 18 0x195c58c9a8ca3c8884) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 16 2 19 0x8731039950c46828c75)
theorem p18_3 : PowerClaim 13 F R17 3 r18_3 := by
  exact mulStep 13 F r18_2 R17 r18_3 (encodedSized 16 2 17 0x9b800546608b2421b) R17 6 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 16 2 19 0x7c08c95773459440950)
theorem p18_6 : PowerClaim 13 F R17 6 r18_6 := by
  exact mulStep 13 F r18_3 r18_3 r18_6 (encodedSized 16 2 18 0xc2533aa2404625131b) R17 6 3 3 6 (by decide) p18_3 p18_3 (by decide)
def r18_12 : Digits := (encodedSized 16 2 19 0x92cb115a2b58cc95a16)
theorem p18_12 : PowerClaim 13 F R17 12 r18_12 := by
  exact mulStep 13 F r18_6 r18_6 r18_12 (encodedSized 16 2 18 0xa74b7bb5004470c141) R17 6 6 6 12 (by decide) p18_6 p18_6 (by decide)
theorem p18_13 : PowerClaim 13 F R17 13 R18 := by
  exact mulStep 13 F r18_12 R17 R18 (encodedSized 16 2 18 0x9b8ba54b757259b389) R17 6 12 1 13 (by decide) p18_12 u18 (by decide)
theorem frob18 : FrobClaim 13 F 18 R18 :=
  powerStepAt 13 F R17 R18 17 18 (by decide) frob17 p18_13
def R19 : Digits := (Digits.leaf [0, 1])
theorem u19 : PowerClaim 13 F R18 1 R18 := powOneStep 13 _ _
def r19_2 : Digits := (encodedSized 16 2 19 0xb7522b94b6aa883bb66)
theorem p19_2 : PowerClaim 13 F R18 2 r19_2 := by
  exact mulStep 13 F R18 R18 r19_2 (encodedSized 16 2 18 0x14638759b9309b3671) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 16 2 19 0x7781aa14a20b678b438)
theorem p19_3 : PowerClaim 13 F R18 3 r19_3 := by
  exact mulStep 13 F r19_2 R18 r19_3 (encodedSized 16 2 18 0xbac2c7734655b8b22a) R18 6 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 16 2 19 0xc42291606497c99a5b4)
theorem p19_6 : PowerClaim 13 F R18 6 r19_6 := by
  exact mulStep 13 F r19_3 r19_3 r19_6 (encodedSized 16 2 18 0xa24c5b550b91345913) R18 6 3 3 6 (by decide) p19_3 p19_3 (by decide)
def r19_12 : Digits := (encodedSized 16 2 19 0xc42693b4ca8a7b4c9cb)
theorem p19_12 : PowerClaim 13 F R18 12 r19_12 := by
  exact mulStep 13 F r19_6 r19_6 r19_12 (encodedSized 16 2 18 0x1b06b719bb9440a64a) R18 6 6 6 12 (by decide) p19_6 p19_6 (by decide)
theorem p19_13 : PowerClaim 13 F R18 13 R19 := by
  exact mulStep 13 F r19_12 R18 R19 (encodedSized 16 2 18 0xcc841cc775b96577b0) R18 6 12 1 13 (by decide) p19_12 u19 (by decide)
theorem frob19 : FrobClaim 13 F 19 R19 :=
  powerStepAt 13 F R18 R19 18 19 (by decide) frob18 p19_13
theorem coprime1 : FrobCoprime 13 F 1 := by
  refine ⟨coprimeStep 13 1 F R1 (encodedSized 16 1 14 0x100000000000c0) (encodedSized 16 2 19 0x45200b5c39866ac006b) (encoded 16 1 0x4375c0764675b) (encoded 64 2 0x208614b1512d449b51c7e079961b71871640a08d348046) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 13 F.flat).Monic ∧ Irreducible (asPoly 13 F.flat) ∧
    (asPoly 13 F.flat).natDegree = 19 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  apply certifyPackedFactor 13 F 19 (by decide) (by decide) (by decide) R19 frob19 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 9 at hle
  change d ∣ 19 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor27
