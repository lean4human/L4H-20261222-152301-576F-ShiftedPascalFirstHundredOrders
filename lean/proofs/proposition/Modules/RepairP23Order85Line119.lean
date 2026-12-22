import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP23Order85Line119
def F : Digits := (encodedSized 32 1 14 0x28511066888721d56)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 23 F 0 R0 := rootStep 23 _
def R1 : Digits := (encodedSized 32 1 13 0x5a16297a8d5a382e)
theorem u1 : PowerClaim 23 F R0 1 R0 := powOneStep 23 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 23 F R0 2 r1_2 := by
  exact mulStep 23 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 23 F R0 4 r1_4 := by
  exact mulStep 23 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 4 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 23 F R0 5 r1_5 := by
  exact mulStep 23 F r1_4 R0 r1_5 (Digits.leaf []) R0 4 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 23 F R0 10 r1_10 := by
  exact mulStep 23 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 4 5 5 10 (by decide) p1_5 p1_5 (by decide)
def r1_11 : Digits := (encodedSized 2 1 12 0x800)
theorem p1_11 : PowerClaim 23 F R0 11 r1_11 := by
  exact mulStep 23 F r1_10 R0 r1_11 (Digits.leaf []) R0 4 10 1 11 (by decide) p1_10 u1 (by decide)
def r1_22 : Digits := (encodedSized 32 1 13 0xe159ee0b5f021e83)
theorem p1_22 : PowerClaim 23 F R0 22 r1_22 := by
  exact mulStep 23 F r1_11 r1_11 r1_22 (encodedSized 32 1 10 0x2f431325d883) R0 5 11 11 22 (by decide) p1_11 p1_11 (by decide)
theorem p1_23 : PowerClaim 23 F R0 23 R1 := by
  exact mulStep 23 F r1_22 R0 R1 (Digits.leaf [14]) R0 4 22 1 23 (by decide) p1_22 u1 (by decide)
theorem frob1 : FrobClaim 23 F 1 R1 :=
  powerStepAt 23 F R0 R1 0 1 (by decide) frob0 p1_23
def R2 : Digits := (encodedSized 32 1 13 0xb248e45a10093545)
theorem u2 : PowerClaim 23 F R1 1 R1 := powOneStep 23 _ _
def r2_2 : Digits := (encodedSized 32 1 12 0x285e52d8f392092)
theorem p2_2 : PowerClaim 23 F R1 2 r2_2 := by
  exact mulStep 23 F R1 R1 r2_2 (encodedSized 32 1 12 0x1020462188745a6) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 32 1 13 0x13629e9736459968d)
theorem p2_4 : PowerClaim 23 F R1 4 r2_4 := by
  exact mulStep 23 F r2_2 r2_2 r2_4 (encodedSized 32 1 10 0x5192c4b1992b) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 32 1 13 0xfa39e5b01ea52503)
theorem p2_5 : PowerClaim 23 F R1 5 r2_5 := by
  exact mulStep 23 F r2_4 R1 r2_5 (encodedSized 32 1 12 0x18a27306337d645) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 32 1 13 0xc58d445061498215)
theorem p2_10 : PowerClaim 23 F R1 10 r2_10 := by
  exact mulStep 23 F r2_5 r2_5 r2_10 (encodedSized 32 1 12 0x94cb21bad17ca6c) R1 5 5 5 10 (by decide) p2_5 p2_5 (by decide)
def r2_11 : Digits := (encodedSized 32 1 13 0x12628ac8bc085c970)
theorem p2_11 : PowerClaim 23 F R1 11 r2_11 := by
  exact mulStep 23 F r2_10 R1 r2_11 (encodedSized 32 1 12 0x7584882ca0a1ad5) R1 5 10 1 11 (by decide) p2_10 u2 (by decide)
def r2_22 : Digits := (encodedSized 32 1 13 0x8532654a549730c5)
theorem p2_22 : PowerClaim 23 F R1 22 r2_22 := by
  exact mulStep 23 F r2_11 r2_11 r2_22 (encodedSized 32 1 12 0x109068a04110a62) R1 5 11 11 22 (by decide) p2_11 p2_11 (by decide)
theorem p2_23 : PowerClaim 23 F R1 23 R2 := by
  exact mulStep 23 F r2_22 R1 R2 (encodedSized 32 1 12 0x896a514624894e4) R1 5 22 1 23 (by decide) p2_22 u2 (by decide)
theorem frob2 : FrobClaim 23 F 2 R2 :=
  powerStepAt 23 F R1 R2 1 2 (by decide) frob1 p2_23
def R3 : Digits := (encodedSized 32 1 13 0x7045948ac4a11596)
theorem u3 : PowerClaim 23 F R2 1 R2 := powOneStep 23 _ _
def r3_2 : Digits := (encodedSized 32 1 12 0x59c43a416035673)
theorem p3_2 : PowerClaim 23 F R2 2 r3_2 := by
  exact mulStep 23 F R2 R2 r3_2 (encodedSized 32 1 12 0x3452934c6304a91) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 32 1 13 0x785a092a08952468)
theorem p3_4 : PowerClaim 23 F R2 4 r3_4 := by
  exact mulStep 23 F r3_2 r3_2 r3_4 (encodedSized 16 1 10 0x6edab3046f) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 32 1 13 0xf425637a5eb79626)
theorem p3_5 : PowerClaim 23 F R2 5 r3_5 := by
  exact mulStep 23 F r3_4 R2 r3_5 (encodedSized 32 1 12 0x409c0240f0b226c) R2 5 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 32 1 13 0x101860cb1ad380084)
theorem p3_10 : PowerClaim 23 F R2 10 r3_10 := by
  exact mulStep 23 F r3_5 r3_5 r3_10 (encodedSized 32 1 12 0x910e77c2647812e) R2 5 5 5 10 (by decide) p3_5 p3_5 (by decide)
def r3_11 : Digits := (encodedSized 32 1 13 0xd53a4e14c84aa431)
theorem p3_11 : PowerClaim 23 F R2 11 r3_11 := by
  exact mulStep 23 F r3_10 R2 r3_11 (encodedSized 32 1 12 0x7800a3d5af34874) R2 5 10 1 11 (by decide) p3_10 u3 (by decide)
def r3_22 : Digits := (encodedSized 32 1 13 0x1154ac2b1e4a9d1c6)
theorem p3_22 : PowerClaim 23 F R2 22 r3_22 := by
  exact mulStep 23 F r3_11 r3_11 r3_22 (encodedSized 32 1 12 0x4319103a0501850) R2 5 11 11 22 (by decide) p3_11 p3_11 (by decide)
theorem p3_23 : PowerClaim 23 F R2 23 R3 := by
  exact mulStep 23 F r3_22 R2 R3 (encodedSized 32 1 12 0x1c255ab0958512f) R2 5 22 1 23 (by decide) p3_22 u3 (by decide)
theorem frob3 : FrobClaim 23 F 3 R3 :=
  powerStepAt 23 F R2 R3 2 3 (by decide) frob2 p3_23
def R4 : Digits := (encodedSized 32 1 13 0x170631709254d8a5)
theorem u4 : PowerClaim 23 F R3 1 R3 := powOneStep 23 _ _
def r4_2 : Digits := (encodedSized 32 1 13 0xba9d48535465590d)
theorem p4_2 : PowerClaim 23 F R3 2 r4_2 := by
  exact mulStep 23 F R3 R3 r4_2 (encodedSized 32 1 12 0x1d92230ecb551cc) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 32 1 13 0x4aaa606cd277ce56)
theorem p4_4 : PowerClaim 23 F R3 4 r4_4 := by
  exact mulStep 23 F r4_2 r4_2 r4_4 (encodedSized 32 1 12 0x300c5739c32c26e) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 32 1 13 0x77069481c4791e66)
theorem p4_5 : PowerClaim 23 F R3 5 r4_5 := by
  exact mulStep 23 F r4_4 R3 r4_5 (encodedSized 32 1 12 0x2bdc342441ab0e5) R3 5 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 32 1 13 0x15842827b6102b654)
theorem p4_10 : PowerClaim 23 F R3 10 r4_10 := by
  exact mulStep 23 F r4_5 r4_5 r4_10 (encodedSized 32 1 12 0x1ac02a85737aea7) R3 5 5 5 10 (by decide) p4_5 p4_5 (by decide)
def r4_11 : Digits := (encodedSized 32 1 13 0x1490db14ce8041a27)
theorem p4_11 : PowerClaim 23 F R3 11 r4_11 := by
  exact mulStep 23 F r4_10 R3 r4_11 (encodedSized 32 1 12 0x4c5a921e8233664) R3 5 10 1 11 (by decide) p4_10 u4 (by decide)
def r4_22 : Digits := (encodedSized 32 1 13 0x7b242e258a76b5d6)
theorem p4_22 : PowerClaim 23 F R3 22 r4_22 := by
  exact mulStep 23 F r4_11 r4_11 r4_22 (encodedSized 32 1 12 0x49000588f332193) R3 5 11 11 22 (by decide) p4_11 p4_11 (by decide)
theorem p4_23 : PowerClaim 23 F R3 23 R4 := by
  exact mulStep 23 F r4_22 R3 R4 (encodedSized 32 1 12 0x1bd216aad18b044) R3 5 22 1 23 (by decide) p4_22 u4 (by decide)
theorem frob4 : FrobClaim 23 F 4 R4 :=
  powerStepAt 23 F R3 R4 3 4 (by decide) frob3 p4_23
def R5 : Digits := (encodedSized 32 1 13 0x6a90aa6a9a44b6d4)
theorem u5 : PowerClaim 23 F R4 1 R4 := powOneStep 23 _ _
def r5_2 : Digits := (encodedSized 32 1 13 0x802de604a806b64e)
theorem p5_2 : PowerClaim 23 F R4 2 r5_2 := by
  exact mulStep 23 F R4 R4 r5_2 (encodedSized 32 1 12 0xd0a2618522ce6c) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 32 1 13 0x28126b9b636b20f2)
theorem p5_4 : PowerClaim 23 F R4 4 r5_4 := by
  exact mulStep 23 F r5_2 r5_2 r5_4 (encodedSized 32 1 12 0x946ae2994651806) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 32 1 13 0x9b31f20c6d2a24a8)
theorem p5_5 : PowerClaim 23 F R4 5 r5_5 := by
  exact mulStep 23 F r5_4 R4 r5_5 (encodedSized 32 1 12 0x1153292980a186a) R4 5 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 32 1 13 0x14114a48250bb3c87)
theorem p5_10 : PowerClaim 23 F R4 10 r5_10 := by
  exact mulStep 23 F r5_5 r5_5 r5_10 (encodedSized 32 1 12 0x6068533c4a58aac) R4 5 5 5 10 (by decide) p5_5 p5_5 (by decide)
def r5_11 : Digits := (encodedSized 32 1 13 0xb3053220db014810)
theorem p5_11 : PowerClaim 23 F R4 11 r5_11 := by
  exact mulStep 23 F r5_10 R4 r5_11 (encodedSized 32 1 12 0xa1c850ccad1bd04) R4 5 10 1 11 (by decide) p5_10 u5 (by decide)
def r5_22 : Digits := (encodedSized 32 1 13 0x109a96230c32a2a03)
theorem p5_22 : PowerClaim 23 F R4 22 r5_22 := by
  exact mulStep 23 F r5_11 r5_11 r5_22 (encodedSized 32 1 12 0x33e003806052200) R4 5 11 11 22 (by decide) p5_11 p5_11 (by decide)
theorem p5_23 : PowerClaim 23 F R4 23 R5 := by
  exact mulStep 23 F r5_22 R4 R5 (encodedSized 32 1 12 0x8022cb0e01ab405) R4 5 22 1 23 (by decide) p5_22 u5 (by decide)
theorem frob5 : FrobClaim 23 F 5 R5 :=
  powerStepAt 23 F R4 R5 4 5 (by decide) frob4 p5_23
def R6 : Digits := (encodedSized 32 1 13 0x10062aa300f91666)
theorem u6 : PowerClaim 23 F R5 1 R5 := powOneStep 23 _ _
def r6_2 : Digits := (encodedSized 32 1 13 0x1063116118e9a254c)
theorem p6_2 : PowerClaim 23 F R5 2 r6_2 := by
  exact mulStep 23 F R5 R5 r6_2 (encodedSized 16 1 12 0xda369f89dab3) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 32 1 13 0x137994e6964e32629)
theorem p6_4 : PowerClaim 23 F R5 4 r6_4 := by
  exact mulStep 23 F r6_2 r6_2 r6_4 (encodedSized 32 1 12 0x1bd4323dd5a3dc3) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 32 1 13 0xc12095389c424034)
theorem p6_5 : PowerClaim 23 F R5 5 r6_5 := by
  exact mulStep 23 F r6_4 R5 r6_5 (encodedSized 32 1 12 0xb387403ce1b4041) R5 5 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 32 1 13 0xc2ca4d1b893022b2)
theorem p6_10 : PowerClaim 23 F R5 10 r6_10 := by
  exact mulStep 23 F r6_5 r6_5 r6_10 (encodedSized 32 1 12 0x302a55522180849) R5 5 5 5 10 (by decide) p6_5 p6_5 (by decide)
def r6_11 : Digits := (encodedSized 32 1 13 0xcb5440b0a24b06b0)
theorem p6_11 : PowerClaim 23 F R5 11 r6_11 := by
  exact mulStep 23 F r6_10 R5 r6_11 (encodedSized 32 1 12 0x194eb59e8bace81) R5 5 10 1 11 (by decide) p6_10 u6 (by decide)
def r6_22 : Digits := (encodedSized 32 1 13 0x89808c7aa6378dcb)
theorem p6_22 : PowerClaim 23 F R5 22 r6_22 := by
  exact mulStep 23 F r6_11 r6_11 r6_22 (encodedSized 32 1 12 0x351294acef7c288) R5 5 11 11 22 (by decide) p6_11 p6_11 (by decide)
theorem p6_23 : PowerClaim 23 F R5 23 R6 := by
  exact mulStep 23 F r6_22 R5 R6 (encodedSized 32 1 12 0x135076408854450) R5 5 22 1 23 (by decide) p6_22 u6 (by decide)
theorem frob6 : FrobClaim 23 F 6 R6 :=
  powerStepAt 23 F R5 R6 5 6 (by decide) frob5 p6_23
def R7 : Digits := (encodedSized 32 1 13 0xf6854f1360f1592e)
theorem u7 : PowerClaim 23 F R6 1 R6 := powOneStep 23 _ _
def r7_2 : Digits := (encodedSized 32 1 13 0x147114192cb6aa6a4)
theorem p7_2 : PowerClaim 23 F R6 2 r7_2 := by
  exact mulStep 23 F R6 R6 r7_2 (encodedSized 16 1 12 0x1fa74d15b52e) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 32 1 13 0x631e74909313bdf6)
theorem p7_4 : PowerClaim 23 F R6 4 r7_4 := by
  exact mulStep 23 F r7_2 r7_2 r7_4 (encodedSized 32 1 12 0x4967508dc0846c6) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 32 1 13 0x22a46f509b4b4668)
theorem p7_5 : PowerClaim 23 F R6 5 r7_5 := by
  exact mulStep 23 F r7_4 R6 r7_5 (encodedSized 32 1 12 0x311a50d0862926e) R6 5 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 32 1 13 0x156b890898a3a2d26)
theorem p7_10 : PowerClaim 23 F R6 10 r7_10 := by
  exact mulStep 23 F r7_5 r7_5 r7_10 (encodedSized 32 1 12 0x22c4622449952cb) R6 5 5 5 10 (by decide) p7_5 p7_5 (by decide)
def r7_11 : Digits := (encodedSized 32 1 13 0x433c5531de643520)
theorem p7_11 : PowerClaim 23 F R6 11 r7_11 := by
  exact mulStep 23 F r7_10 R6 r7_11 (encodedSized 32 1 12 0xa98ed1c0c87a14a) R6 5 10 1 11 (by decide) p7_10 u7 (by decide)
def r7_22 : Digits := (encodedSized 32 1 13 0x2a5871029914812e)
theorem p7_22 : PowerClaim 23 F R6 22 r7_22 := by
  exact mulStep 23 F r7_11 r7_11 r7_22 (encodedSized 32 1 12 0x831e762d632b16e) R6 5 11 11 22 (by decide) p7_11 p7_11 (by decide)
theorem p7_23 : PowerClaim 23 F R6 23 R7 := by
  exact mulStep 23 F r7_22 R6 R7 (encodedSized 32 1 12 0x11243148e40b836) R6 5 22 1 23 (by decide) p7_22 u7 (by decide)
theorem frob7 : FrobClaim 23 F 7 R7 :=
  powerStepAt 23 F R6 R7 6 7 (by decide) frob6 p7_23
def R8 : Digits := (encodedSized 32 1 13 0xd518e6a1d718a486)
theorem u8 : PowerClaim 23 F R7 1 R7 := powOneStep 23 _ _
def r8_2 : Digits := (encodedSized 32 1 13 0x93a6853aeadaa1a4)
theorem p8_2 : PowerClaim 23 F R7 2 r8_2 := by
  exact mulStep 23 F R7 R7 r8_2 (encodedSized 32 1 12 0x940c030567ad46f) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 32 1 13 0x12215ef7d107515eb)
theorem p8_4 : PowerClaim 23 F R7 4 r8_4 := by
  exact mulStep 23 F r8_2 r8_2 r8_4 (encodedSized 32 1 12 0x61d9348c6f28ed2) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 32 1 13 0x431643019e11d943)
theorem p8_5 : PowerClaim 23 F R7 5 r8_5 := by
  exact mulStep 23 F r8_4 R7 r8_5 (encodedSized 32 1 12 0x8d2c76ace64850a) R7 5 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 32 1 13 0xa528b2aac2f580c8)
theorem p8_10 : PowerClaim 23 F R7 10 r8_10 := by
  exact mulStep 23 F r8_5 r8_5 r8_10 (encodedSized 32 1 12 0x8308b38ea48c8b6) R7 5 5 5 10 (by decide) p8_5 p8_5 (by decide)
def r8_11 : Digits := (encodedSized 32 1 13 0x1064586301830d207)
theorem p8_11 : PowerClaim 23 F R7 11 r8_11 := by
  exact mulStep 23 F r8_10 R7 r8_11 (encodedSized 32 1 12 0x6012bb404f830ca) R7 5 10 1 11 (by decide) p8_10 u8 (by decide)
def r8_22 : Digits := (encodedSized 32 1 13 0x15025b0a02828a643)
theorem p8_22 : PowerClaim 23 F R7 22 r8_22 := by
  exact mulStep 23 F r8_11 r8_11 r8_22 (encodedSized 32 1 12 0x1bd269556d9b020) R7 5 11 11 22 (by decide) p8_11 p8_11 (by decide)
theorem p8_23 : PowerClaim 23 F R7 23 R8 := by
  exact mulStep 23 F r8_22 R7 R8 (encodedSized 32 1 12 0x81d31346a95592a) R7 5 22 1 23 (by decide) p8_22 u8 (by decide)
theorem frob8 : FrobClaim 23 F 8 R8 :=
  powerStepAt 23 F R7 R8 7 8 (by decide) frob7 p8_23
def R9 : Digits := (encodedSized 32 1 13 0x1450e09aa4e400c65)
theorem u9 : PowerClaim 23 F R8 1 R8 := powOneStep 23 _ _
def r9_2 : Digits := (encodedSized 32 1 13 0x3a4d516880e8852b)
theorem p9_2 : PowerClaim 23 F R8 2 r9_2 := by
  exact mulStep 23 F R8 R8 r9_2 (encodedSized 32 1 12 0x431702b8cf42555) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 32 1 13 0xd9d420b5ac38b853)
theorem p9_4 : PowerClaim 23 F R8 4 r9_4 := by
  exact mulStep 23 F r9_2 r9_2 r9_4 (encodedSized 32 1 12 0x48a272c04a9246d) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 32 1 13 0x91c40a948813a287)
theorem p9_5 : PowerClaim 23 F R8 5 r9_5 := by
  exact mulStep 23 F r9_4 R8 r9_5 (encodedSized 32 1 12 0x438912b4333b588) R8 5 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 32 1 13 0x53ce8ca360b8d0f5)
theorem p9_10 : PowerClaim 23 F R8 10 r9_10 := by
  exact mulStep 23 F r9_5 r9_5 r9_10 (encodedSized 32 1 12 0x61055455d5abed2) R8 5 5 5 10 (by decide) p9_5 p9_5 (by decide)
def r9_11 : Digits := (encodedSized 32 1 13 0x3b2141231acb1c8b)
theorem p9_11 : PowerClaim 23 F R8 11 r9_11 := by
  exact mulStep 23 F r9_10 R8 r9_11 (encodedSized 32 1 12 0x9b1e430d2e8ba00) R8 5 10 1 11 (by decide) p9_10 u9 (by decide)
def r9_22 : Digits := (encodedSized 32 1 13 0x84cd24118ca3a1c0)
theorem p9_22 : PowerClaim 23 F R8 22 r9_22 := by
  exact mulStep 23 F r9_11 r9_11 r9_22 (encodedSized 32 1 12 0x4b90b389e285091) R8 5 11 11 22 (by decide) p9_11 p9_11 (by decide)
theorem p9_23 : PowerClaim 23 F R8 23 R9 := by
  exact mulStep 23 F r9_22 R8 R9 (encodedSized 16 1 12 0xc99071e46ff5) R8 5 22 1 23 (by decide) p9_22 u9 (by decide)
theorem frob9 : FrobClaim 23 F 9 R9 :=
  powerStepAt 23 F R8 R9 8 9 (by decide) frob8 p9_23
def R10 : Digits := (encodedSized 32 1 13 0x70d0e18182274404)
theorem u10 : PowerClaim 23 F R9 1 R9 := powOneStep 23 _ _
def r10_2 : Digits := (encodedSized 32 1 13 0x2009f32b5b6094c0)
theorem p10_2 : PowerClaim 23 F R9 2 r10_2 := by
  exact mulStep 23 F R9 R9 r10_2 (encodedSized 32 1 12 0x499b12c18c44855) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 32 1 13 0x90cc2e851ad8ae52)
theorem p10_4 : PowerClaim 23 F R9 4 r10_4 := by
  exact mulStep 23 F r10_2 r10_2 r10_4 (encodedSized 32 1 12 0x23a35b4e063add2) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 32 1 13 0xe9a992311e1b5148)
theorem p10_5 : PowerClaim 23 F R9 5 r10_5 := by
  exact mulStep 23 F r10_4 R9 r10_5 (encodedSized 32 1 12 0x9916f010753858a) R9 5 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 32 1 13 0x7a088b28db59c411)
theorem p10_10 : PowerClaim 23 F R9 10 r10_10 := by
  exact mulStep 23 F r10_5 r10_5 r10_10 (encodedSized 32 1 12 0x6580b34c35999d6) R9 5 5 5 10 (by decide) p10_5 p10_5 (by decide)
def r10_11 : Digits := (encodedSized 32 1 13 0xf50aaa88cb693227)
theorem p10_11 : PowerClaim 23 F R9 11 r10_11 := by
  exact mulStep 23 F r10_10 R9 r10_11 (encodedSized 32 1 12 0x145ad4c8c2859ce) R9 5 10 1 11 (by decide) p10_10 u10 (by decide)
def r10_22 : Digits := (encodedSized 32 1 13 0x143110d8d8ae23ea0)
theorem p10_22 : PowerClaim 23 F R9 22 r10_22 := by
  exact mulStep 23 F r10_11 r10_11 r10_22 (encodedSized 32 1 12 0x94a857c26b6acd4) R9 5 11 11 22 (by decide) p10_11 p10_11 (by decide)
theorem p10_23 : PowerClaim 23 F R9 23 R10 := by
  exact mulStep 23 F r10_22 R9 R10 (encodedSized 32 1 12 0x4c9932926bac084) R9 5 22 1 23 (by decide) p10_22 u10 (by decide)
theorem frob10 : FrobClaim 23 F 10 R10 :=
  powerStepAt 23 F R9 R10 9 10 (by decide) frob9 p10_23
def R11 : Digits := (encodedSized 32 1 13 0x5ab469114511ae88)
theorem u11 : PowerClaim 23 F R10 1 R10 := powOneStep 23 _ _
def r11_2 : Digits := (encodedSized 32 1 13 0x13998106308aaac8d)
theorem p11_2 : PowerClaim 23 F R10 2 r11_2 := by
  exact mulStep 23 F R10 R10 r11_2 (encodedSized 32 1 12 0x1b5309b46112294) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 32 1 13 0x472a658ba6f9d08f)
theorem p11_4 : PowerClaim 23 F R10 4 r11_4 := by
  exact mulStep 23 F r11_2 r11_2 r11_4 (encodedSized 32 1 12 0x84c2c6542d74e07) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 32 1 13 0x97a1a001e0589ad5)
theorem p11_5 : PowerClaim 23 F R10 5 r11_5 := by
  exact mulStep 23 F r11_4 R10 r11_5 (encodedSized 32 1 12 0x2c12f9c84a4d0e7) R10 5 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 32 1 13 0x102a4156d28401e80)
theorem p11_10 : PowerClaim 23 F R10 10 r11_10 := by
  exact mulStep 23 F r11_5 r11_5 r11_10 (encodedSized 32 1 12 0x634ea9346303ed3) R10 5 5 5 10 (by decide) p11_5 p11_5 (by decide)
def r11_11 : Digits := (encodedSized 32 1 13 0x1540e929bd43aca70)
theorem p11_11 : PowerClaim 23 F R10 11 r11_11 := by
  exact mulStep 23 F r11_10 R10 r11_11 (encodedSized 32 1 12 0xa1853b25329acf0) R10 5 10 1 11 (by decide) p11_10 u11 (by decide)
def r11_22 : Digits := (encodedSized 32 1 13 0x90d16b19dca08575)
theorem p11_22 : PowerClaim 23 F R10 22 r11_22 := by
  exact mulStep 23 F r11_11 r11_11 r11_22 (encodedSized 32 1 12 0x2164b33c6f12e92) R10 5 11 11 22 (by decide) p11_11 p11_11 (by decide)
theorem p11_23 : PowerClaim 23 F R10 23 R11 := by
  exact mulStep 23 F r11_22 R10 R11 (encodedSized 32 1 12 0x8c8eeb42440cab0) R10 5 22 1 23 (by decide) p11_22 u11 (by decide)
theorem frob11 : FrobClaim 23 F 11 R11 :=
  powerStepAt 23 F R10 R11 10 11 (by decide) frob10 p11_23
def R12 : Digits := (encodedSized 32 1 13 0x108e8555a2519135)
theorem u12 : PowerClaim 23 F R11 1 R11 := powOneStep 23 _ _
def r12_2 : Digits := (encodedSized 32 1 13 0x137a532738c591584)
theorem p12_2 : PowerClaim 23 F R11 2 r12_2 := by
  exact mulStep 23 F R11 R11 r12_2 (encodedSized 32 1 12 0x1296c4480c10d89) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 32 1 13 0x13220a82c12018493)
theorem p12_4 : PowerClaim 23 F R11 4 r12_4 := by
  exact mulStep 23 F r12_2 r12_2 r12_4 (encodedSized 32 1 12 0x816c00560d380e3) R11 5 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 32 1 13 0xc19e073992d4ba42)
theorem p12_5 : PowerClaim 23 F R11 5 r12_5 := by
  exact mulStep 23 F r12_4 R11 r12_5 (encodedSized 16 1 12 0x34a9d3805dfb) R11 5 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 32 1 13 0x62326842e054250d)
theorem p12_10 : PowerClaim 23 F R11 10 r12_10 := by
  exact mulStep 23 F r12_5 r12_5 r12_10 (encodedSized 32 1 12 0x30623aa4725d469) R11 5 5 5 10 (by decide) p12_5 p12_5 (by decide)
def r12_11 : Digits := (encodedSized 32 1 13 0xf2d48c4148d8326b)
theorem p12_11 : PowerClaim 23 F R11 11 r12_11 := by
  exact mulStep 23 F r12_10 R11 r12_11 (encodedSized 32 1 12 0x3d4e898189158f6) R11 5 10 1 11 (by decide) p12_10 u12 (by decide)
def r12_22 : Digits := (encodedSized 32 1 13 0x159320b60c6c828c0)
theorem p12_22 : PowerClaim 23 F R11 22 r12_22 := by
  exact mulStep 23 F r12_11 r12_11 r12_22 (encodedSized 32 1 12 0x919a2ac6ca09571) R11 5 11 11 22 (by decide) p12_11 p12_11 (by decide)
theorem p12_23 : PowerClaim 23 F R11 23 R12 := by
  exact mulStep 23 F r12_22 R11 R12 (encodedSized 32 1 12 0x6b62c005f5a1555) R11 5 22 1 23 (by decide) p12_22 u12 (by decide)
theorem frob12 : FrobClaim 23 F 12 R12 :=
  powerStepAt 23 F R11 R12 11 12 (by decide) frob11 p12_23
def R13 : Digits := (Digits.leaf [0, 1])
theorem u13 : PowerClaim 23 F R12 1 R12 := powOneStep 23 _ _
def r13_2 : Digits := (encodedSized 32 1 13 0x87143248172909c1)
theorem p13_2 : PowerClaim 23 F R12 2 r13_2 := by
  exact mulStep 23 F R12 R12 r13_2 (encodedSized 32 1 12 0xc6d2515c520694) R12 5 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 32 1 13 0x12542ca225e2859e2)
theorem p13_4 : PowerClaim 23 F R12 4 r13_4 := by
  exact mulStep 23 F r13_2 r13_2 r13_4 (encodedSized 32 1 12 0x92d025829069a81) R12 5 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 32 1 13 0x7abd726ba8171582)
theorem p13_5 : PowerClaim 23 F R12 5 r13_5 := by
  exact mulStep 23 F r13_4 R12 r13_5 (encodedSized 32 1 12 0x9581582229899e6) R12 5 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 32 1 13 0xf996315a0310bc4d)
theorem p13_10 : PowerClaim 23 F R12 10 r13_10 := by
  exact mulStep 23 F r13_5 r13_5 r13_10 (encodedSized 32 1 12 0x1c44b19a8e326a9) R12 5 5 5 10 (by decide) p13_5 p13_5 (by decide)
def r13_11 : Digits := (encodedSized 32 1 13 0xd302c90bc415908c)
theorem p13_11 : PowerClaim 23 F R12 11 r13_11 := by
  exact mulStep 23 F r13_10 R12 r13_11 (encodedSized 32 1 12 0x799238029504e4f) R12 5 10 1 11 (by decide) p13_10 u13 (by decide)
def r13_22 : Digits := (encodedSized 32 1 13 0xa110d120d4ab1eb5)
theorem p13_22 : PowerClaim 23 F R12 22 r13_22 := by
  exact mulStep 23 F r13_11 r13_11 r13_22 (encodedSized 32 1 12 0x400528bdb3738cf) R12 5 11 11 22 (by decide) p13_11 p13_11 (by decide)
theorem p13_23 : PowerClaim 23 F R12 23 R13 := by
  exact mulStep 23 F r13_22 R12 R13 (encodedSized 32 1 12 0x506860567103eb3) R12 5 22 1 23 (by decide) p13_22 u13 (by decide)
theorem frob13 : FrobClaim 23 F 13 R13 :=
  powerStepAt 23 F R12 R13 12 13 (by decide) frob12 p13_23
theorem coprime1 : FrobCoprime 23 F 1 := by
  refine ⟨coprimeStep 23 1 F R1 (encodedSized 32 1 13 0x5a16297a8d5a380e) (encodedSized 32 1 13 0x76290c28ec60d5e9) (encoded 32 1 0x6322080a6c5d58d) (Digits.leaf [7, 8, 11, 8]) (encoded 32 2 0x1210a971171a4f767993c0a18900000) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 23 F.flat).Monic ∧ Irreducible (asPoly 23 F.flat) ∧
    (asPoly 23 F.flat).natDegree = 13 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  apply certifyPackedFactor 23 F 13 (by decide) (by decide) (by decide) R13 frob13 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 6 at hle
  change d ∣ 13 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  all_goals interval_cases d <;> norm_num at *
end RepairP23Order85Line119
