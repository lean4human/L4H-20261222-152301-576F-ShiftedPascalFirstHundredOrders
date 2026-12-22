import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP17Order55Line57
def F : Digits := (encodedSized 16 1 15 0x148faad991989bc)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 17 F 0 R0 := rootStep 17 _
def R1 : Digits := (encodedSized 16 1 14 0xcd2b55720bca1a)
theorem u1 : PowerClaim 17 F R0 1 R0 := powOneStep 17 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 17 F R0 2 r1_2 := by
  exact mulStep 17 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 17 F R0 4 r1_4 := by
  exact mulStep 17 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 4 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_8 : Digits := (encodedSized 2 1 9 0x100)
theorem p1_8 : PowerClaim 17 F R0 8 r1_8 := by
  exact mulStep 17 F r1_4 r1_4 r1_8 (Digits.leaf []) R0 4 4 4 8 (by decide) p1_4 p1_4 (by decide)
def r1_16 : Digits := (encodedSized 16 1 14 0x23cfe8e832cbb6)
theorem p1_16 : PowerClaim 17 F R0 16 r1_16 := by
  exact mulStep 17 F r1_8 r1_8 r1_16 (Digits.leaf [8, 13, 1]) R0 5 8 8 16 (by decide) p1_8 p1_8 (by decide)
theorem p1_17 : PowerClaim 17 F R0 17 R1 := by
  exact mulStep 17 F r1_16 R0 R1 (Digits.leaf [2]) R0 4 16 1 17 (by decide) p1_16 u1 (by decide)
theorem frob1 : FrobClaim 17 F 1 R1 :=
  powerStepAt 17 F R0 R1 0 1 (by decide) frob0 p1_17
def R2 : Digits := (encodedSized 16 1 14 0xbf391fea223bb4)
theorem u2 : PowerClaim 17 F R1 1 R1 := powOneStep 17 _ _
def r2_2 : Digits := (encodedSized 32 1 14 0x142441a45252c58882)
theorem p2_2 : PowerClaim 17 F R1 2 r2_2 := by
  exact mulStep 17 F R1 R1 r2_2 (encodedSized 32 1 13 0x8408a4711690408b) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 1 14 0xa9ab0d23f4cc81)
theorem p2_4 : PowerClaim 17 F R1 4 r2_4 := by
  exact mulStep 17 F r2_2 r2_2 r2_4 (encodedSized 16 1 13 0xfe5c8ec17f9ad) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_8 : Digits := (encodedSized 16 1 14 0x37bb5d3ea3672c)
theorem p2_8 : PowerClaim 17 F R1 8 r2_8 := by
  exact mulStep 17 F r2_4 r2_4 r2_8 (encodedSized 32 1 13 0xf091e7540e918009) R1 5 4 4 8 (by decide) p2_4 p2_4 (by decide)
def r2_16 : Digits := (encodedSized 32 1 14 0x18c699ce1416431cef)
theorem p2_16 : PowerClaim 17 F R1 16 r2_16 := by
  exact mulStep 17 F r2_8 r2_8 r2_16 (encodedSized 16 1 13 0x962ca6142631f) R1 5 8 8 16 (by decide) p2_8 p2_8 (by decide)
theorem p2_17 : PowerClaim 17 F R1 17 R2 := by
  exact mulStep 17 F r2_16 R1 R2 (encodedSized 32 1 13 0x86c0f0208a763d0f) R1 5 16 1 17 (by decide) p2_16 u2 (by decide)
theorem frob2 : FrobClaim 17 F 2 R2 :=
  powerStepAt 17 F R1 R2 1 2 (by decide) frob1 p2_17
def R3 : Digits := (encodedSized 32 1 14 0x160024a83104c83423)
theorem u3 : PowerClaim 17 F R2 1 R2 := powOneStep 17 _ _
def r3_2 : Digits := (encodedSized 32 1 14 0x10d531096c20931d2f)
theorem p3_2 : PowerClaim 17 F R2 2 r3_2 := by
  exact mulStep 17 F R2 R2 r3_2 (encodedSized 32 1 13 0x281c021120b835aa) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 1 14 0xf57d2ea69f70c5)
theorem p3_4 : PowerClaim 17 F R2 4 r3_4 := by
  exact mulStep 17 F r3_2 r3_2 r3_4 (encodedSized 16 1 13 0xd39af412dd687) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_8 : Digits := (encodedSized 16 1 14 0x20db9bee4e95f4)
theorem p3_8 : PowerClaim 17 F R2 8 r3_8 := by
  exact mulStep 17 F r3_4 r3_4 r3_8 (encodedSized 32 1 13 0x479dcf129401a206) R2 5 4 4 8 (by decide) p3_4 p3_4 (by decide)
def r3_16 : Digits := (encodedSized 32 1 14 0x4c4008e59cc84be0a)
theorem p3_16 : PowerClaim 17 F R2 16 r3_16 := by
  exact mulStep 17 F r3_8 r3_8 r3_16 (encodedSized 32 1 13 0x40c1c06b0b01be09) R2 5 8 8 16 (by decide) p3_8 p3_8 (by decide)
theorem p3_17 : PowerClaim 17 F R2 17 R3 := by
  exact mulStep 17 F r3_16 R2 R3 (encodedSized 16 1 13 0x566a1a65e9fbd) R2 5 16 1 17 (by decide) p3_16 u3 (by decide)
theorem frob3 : FrobClaim 17 F 3 R3 :=
  powerStepAt 17 F R2 R3 2 3 (by decide) frob2 p3_17
def R4 : Digits := (encodedSized 16 1 14 0xc47c8f2f52c140)
theorem u4 : PowerClaim 17 F R3 1 R3 := powOneStep 17 _ _
def r4_2 : Digits := (encodedSized 16 1 14 0x4d8607914322a0)
theorem p4_2 : PowerClaim 17 F R3 2 r4_2 := by
  exact mulStep 17 F R3 R3 r4_2 (encodedSized 32 1 13 0x24c1e54a8af720a5) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 1 14 0x58da38ff4ac6a0)
theorem p4_4 : PowerClaim 17 F R3 4 r4_4 := by
  exact mulStep 17 F r4_2 r4_2 r4_4 (encodedSized 32 1 13 0x103342f4a98609840) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_8 : Digits := (encodedSized 32 1 14 0x16830920539498256f)
theorem p4_8 : PowerClaim 17 F R3 8 r4_8 := by
  exact mulStep 17 F r4_4 r4_4 r4_8 (encodedSized 16 1 13 0x8e6102a6bec23) R3 5 4 4 8 (by decide) p4_4 p4_4 (by decide)
def r4_16 : Digits := (encodedSized 16 1 14 0xd38369663901e5)
theorem p4_16 : PowerClaim 17 F R3 16 r4_16 := by
  exact mulStep 17 F r4_8 r4_8 r4_16 (encodedSized 16 1 13 0x2f13161eddba7) R3 5 8 8 16 (by decide) p4_8 p4_8 (by decide)
theorem p4_17 : PowerClaim 17 F R3 17 R4 := by
  exact mulStep 17 F r4_16 R3 R4 (encodedSized 16 1 13 0x75c84cc903fce) R3 5 16 1 17 (by decide) p4_16 u4 (by decide)
theorem frob4 : FrobClaim 17 F 4 R4 :=
  powerStepAt 17 F R3 R4 3 4 (by decide) frob3 p4_17
def R5 : Digits := (encodedSized 16 1 14 0x4aa9b1a0d9abf6)
theorem u5 : PowerClaim 17 F R4 1 R4 := powOneStep 17 _ _
def r5_2 : Digits := (encodedSized 16 1 14 0x31d036517f21ee)
theorem p5_2 : PowerClaim 17 F R4 2 r5_2 := by
  exact mulStep 17 F R4 R4 r5_2 (encodedSized 16 1 13 0x8d0176ab59ebd) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 1 14 0xd2fdfe4c7cb3a8)
theorem p5_4 : PowerClaim 17 F R4 4 r5_4 := by
  exact mulStep 17 F r5_2 r5_2 r5_4 (encodedSized 32 1 13 0x9221c2602003840a) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_8 : Digits := (encodedSized 32 1 14 0xec810a92b56822e01)
theorem p5_8 : PowerClaim 17 F R4 8 r5_8 := by
  exact mulStep 17 F r5_4 r5_4 r5_8 (encodedSized 32 1 13 0x102a02731a0729c81) R4 5 4 4 8 (by decide) p5_4 p5_4 (by decide)
def r5_16 : Digits := (encodedSized 32 1 14 0x150424ac1a8cc130ae)
theorem p5_16 : PowerClaim 17 F R4 16 r5_16 := by
  exact mulStep 17 F r5_8 r5_8 r5_16 (encodedSized 16 1 13 0xf632ed02d3416) R4 5 8 8 16 (by decide) p5_8 p5_8 (by decide)
theorem p5_17 : PowerClaim 17 F R4 17 R5 := by
  exact mulStep 17 F r5_16 R4 R5 (encodedSized 16 1 13 0x1771b7ceef668) R4 5 16 1 17 (by decide) p5_16 u5 (by decide)
theorem frob5 : FrobClaim 17 F 5 R5 :=
  powerStepAt 17 F R4 R5 4 5 (by decide) frob4 p5_17
def R6 : Digits := (encodedSized 32 1 14 0x1ea439a95c0a263d00)
theorem u6 : PowerClaim 17 F R5 1 R5 := powOneStep 17 _ _
def r6_2 : Digits := (encodedSized 32 1 14 0x1850848f2a0e92bd10)
theorem p6_2 : PowerClaim 17 F R5 2 r6_2 := by
  exact mulStep 17 F R5 R5 r6_2 (encodedSized 32 1 13 0x108146111d8123c2d) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 1 14 0x6cf2ad5d545a5a)
theorem p6_4 : PowerClaim 17 F R5 4 r6_4 := by
  exact mulStep 17 F r6_2 r6_2 r6_4 (encodedSized 16 1 13 0x837f2861a3a0c) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_8 : Digits := (encodedSized 32 1 14 0xb0494cf030c832562)
theorem p6_8 : PowerClaim 17 F R5 8 r6_8 := by
  exact mulStep 17 F r6_4 r6_4 r6_8 (encodedSized 16 1 13 0x2026ac46d373b) R5 5 4 4 8 (by decide) p6_4 p6_4 (by decide)
def r6_16 : Digits := (encodedSized 16 1 14 0xac8c1461be78ab)
theorem p6_16 : PowerClaim 17 F R5 16 r6_16 := by
  exact mulStep 17 F r6_8 r6_8 r6_16 (encodedSized 32 1 13 0x84a188715a74b20f) R5 5 8 8 16 (by decide) p6_8 p6_8 (by decide)
theorem p6_17 : PowerClaim 17 F R5 17 R6 := by
  exact mulStep 17 F r6_16 R5 R6 (encodedSized 32 1 13 0x62ba09625425102e) R5 5 16 1 17 (by decide) p6_16 u6 (by decide)
theorem frob6 : FrobClaim 17 F 6 R6 :=
  powerStepAt 17 F R5 R6 5 6 (by decide) frob5 p6_17
def R7 : Digits := (encodedSized 32 1 14 0x18b28d2658d505c0c6)
theorem u7 : PowerClaim 17 F R6 1 R6 := powOneStep 17 _ _
def r7_2 : Digits := (encodedSized 16 1 14 0x6d11039edd18b9)
theorem p7_2 : PowerClaim 17 F R6 2 r7_2 := by
  exact mulStep 17 F R6 R6 r7_2 (encodedSized 16 1 13 0x4c5de233cf6fc) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 32 1 14 0x2d724ce8180e51944)
theorem p7_4 : PowerClaim 17 F R6 4 r7_4 := by
  exact mulStep 17 F r7_2 r7_2 r7_4 (encodedSized 16 1 13 0x2cf5a14d89045) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_8 : Digits := (encodedSized 32 1 14 0x4c5bc4d511652920b)
theorem p7_8 : PowerClaim 17 F R6 8 r7_8 := by
  exact mulStep 17 F r7_4 r7_4 r7_8 (encodedSized 32 1 13 0x12c10a7a44930450) R6 5 4 4 8 (by decide) p7_4 p7_4 (by decide)
def r7_16 : Digits := (encodedSized 32 1 14 0x851260968500209e0)
theorem p7_16 : PowerClaim 17 F R6 16 r7_16 := by
  exact mulStep 17 F r7_8 r7_8 r7_16 (encodedSized 16 1 13 0x4fbf8859edce3) R6 5 8 8 16 (by decide) p7_8 p7_8 (by decide)
theorem p7_17 : PowerClaim 17 F R6 17 R7 := by
  exact mulStep 17 F r7_16 R6 R7 (encodedSized 16 1 13 0x9bda103aac3c8) R6 5 16 1 17 (by decide) p7_16 u7 (by decide)
theorem frob7 : FrobClaim 17 F 7 R7 :=
  powerStepAt 17 F R6 R7 6 7 (by decide) frob6 p7_17
def R8 : Digits := (encodedSized 16 1 14 0xad7b5a28744494)
theorem u8 : PowerClaim 17 F R7 1 R7 := powOneStep 17 _ _
def r8_2 : Digits := (encodedSized 32 1 14 0x12e0400833c0d209ec)
theorem p8_2 : PowerClaim 17 F R7 2 r8_2 := by
  exact mulStep 17 F R7 R7 r8_2 (encodedSized 16 1 13 0x8be369c30cba2) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 32 1 14 0x20011d2f73144288cd)
theorem p8_4 : PowerClaim 17 F R7 4 r8_4 := by
  exact mulStep 17 F r8_2 r8_2 r8_4 (encodedSized 32 1 13 0xd69a0b68985281a1) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_8 : Digits := (encodedSized 16 1 14 0x604f64e36483ca)
theorem p8_8 : PowerClaim 17 F R7 8 r8_8 := by
  exact mulStep 17 F r8_4 r8_4 r8_8 (encodedSized 16 1 13 0x1d44518a88a89) R7 5 4 4 8 (by decide) p8_4 p8_4 (by decide)
def r8_16 : Digits := (encodedSized 32 1 14 0xe33006b18183838a3)
theorem p8_16 : PowerClaim 17 F R7 16 r8_16 := by
  exact mulStep 17 F r8_8 r8_8 r8_16 (encodedSized 16 1 13 0x29d9e75fbc6d1) R7 5 8 8 16 (by decide) p8_8 p8_8 (by decide)
theorem p8_17 : PowerClaim 17 F R7 17 R8 := by
  exact mulStep 17 F r8_16 R7 R8 (encodedSized 32 1 13 0x1078c4a5804849424) R7 5 16 1 17 (by decide) p8_16 u8 (by decide)
theorem frob8 : FrobClaim 17 F 8 R8 :=
  powerStepAt 17 F R7 R8 7 8 (by decide) frob7 p8_17
def R9 : Digits := (encodedSized 16 1 14 0x945369518366e2)
theorem u9 : PowerClaim 17 F R8 1 R8 := powOneStep 17 _ _
def r9_2 : Digits := (encodedSized 32 1 14 0xea4386131a0d31444)
theorem p9_2 : PowerClaim 17 F R8 2 r9_2 := by
  exact mulStep 17 F R8 R8 r9_2 (encodedSized 16 1 13 0xfd11a575acac1) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 32 1 14 0x1ca735f05800768c45)
theorem p9_4 : PowerClaim 17 F R8 4 r9_4 := by
  exact mulStep 17 F r9_2 r9_2 r9_4 (encodedSized 16 1 13 0xfcacd2ff16088) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_8 : Digits := (encodedSized 32 1 14 0x1a722d306c0a6618ab)
theorem p9_8 : PowerClaim 17 F R8 8 r9_8 := by
  exact mulStep 17 F r9_4 r9_4 r9_8 (encodedSized 32 1 13 0x93160e309eb73604) R8 5 4 4 8 (by decide) p9_4 p9_4 (by decide)
def r9_16 : Digits := (encodedSized 16 1 14 0xa6283044bdae0f)
theorem p9_16 : PowerClaim 17 F R8 16 r9_16 := by
  exact mulStep 17 F r9_8 r9_8 r9_16 (encodedSized 32 1 13 0x1083160409e5615e6) R8 5 8 8 16 (by decide) p9_8 p9_8 (by decide)
theorem p9_17 : PowerClaim 17 F R8 17 R9 := by
  exact mulStep 17 F r9_16 R8 R9 (encodedSized 32 1 13 0xf591ce724af81082) R8 5 16 1 17 (by decide) p9_16 u9 (by decide)
theorem frob9 : FrobClaim 17 F 9 R9 :=
  powerStepAt 17 F R8 R9 8 9 (by decide) frob8 p9_17
def R10 : Digits := (encodedSized 32 1 14 0x180640cd024493b528)
theorem u10 : PowerClaim 17 F R9 1 R9 := powOneStep 17 _ _
def r10_2 : Digits := (encodedSized 32 1 14 0x1211984681d4764042)
theorem p10_2 : PowerClaim 17 F R9 2 r10_2 := by
  exact mulStep 17 F R9 R9 r10_2 (encodedSized 32 1 13 0xd19c0b83803594c3) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 32 1 14 0x2a4156d00c277ae0a)
theorem p10_4 : PowerClaim 17 F R9 4 r10_4 := by
  exact mulStep 17 F r10_2 r10_2 r10_4 (encodedSized 32 1 13 0xd009ac338ef24128) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_8 : Digits := (encodedSized 32 1 14 0x1af5a860715d05a42a)
theorem p10_8 : PowerClaim 17 F R9 8 r10_8 := by
  exact mulStep 17 F r10_4 r10_4 r10_8 (encodedSized 32 1 13 0x18288a119e760450) R9 5 4 4 8 (by decide) p10_4 p10_4 (by decide)
def r10_16 : Digits := (encodedSized 32 1 14 0xc56bc8d80da72b485)
theorem p10_16 : PowerClaim 17 F R9 16 r10_16 := by
  exact mulStep 17 F r10_8 r10_8 r10_16 (encodedSized 32 1 13 0x101b9e3825a2028cf) R9 5 8 8 16 (by decide) p10_8 p10_8 (by decide)
theorem p10_17 : PowerClaim 17 F R9 17 R10 := by
  exact mulStep 17 F r10_16 R9 R10 (encodedSized 32 1 13 0x3300230112d0c063) R9 5 16 1 17 (by decide) p10_16 u10 (by decide)
theorem frob10 : FrobClaim 17 F 10 R10 :=
  powerStepAt 17 F R9 R10 9 10 (by decide) frob9 p10_17
def R11 : Digits := (encodedSized 32 1 14 0xa7388878150c419ad)
theorem u11 : PowerClaim 17 F R10 1 R10 := powOneStep 17 _ _
def r11_2 : Digits := (encodedSized 16 1 14 0xd6fc1612e61930)
theorem p11_2 : PowerClaim 17 F R10 2 r11_2 := by
  exact mulStep 17 F R10 R10 r11_2 (encodedSized 16 1 13 0x82cdd577596db) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 1 14 0xed9af4b9340a38)
theorem p11_4 : PowerClaim 17 F R10 4 r11_4 := by
  exact mulStep 17 F r11_2 r11_2 r11_4 (encodedSized 32 1 13 0x103bc0a818c46bde5) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_8 : Digits := (encodedSized 32 1 14 0x14b310c778dc533204)
theorem p11_8 : PowerClaim 17 F R10 8 r11_8 := by
  exact mulStep 17 F r11_4 r11_4 r11_8 (encodedSized 32 1 13 0x929922790c580905) R10 5 4 4 8 (by decide) p11_4 p11_4 (by decide)
def r11_16 : Digits := (encodedSized 16 1 14 0x89c7d0d0728659)
theorem p11_16 : PowerClaim 17 F R10 16 r11_16 := by
  exact mulStep 17 F r11_8 r11_8 r11_16 (encodedSized 32 1 13 0xf3a026809c26ace2) R10 5 8 8 16 (by decide) p11_8 p11_8 (by decide)
theorem p11_17 : PowerClaim 17 F R10 17 R11 := by
  exact mulStep 17 F r11_16 R10 R11 (encodedSized 32 1 13 0xb6bd011c1a171dec) R10 5 16 1 17 (by decide) p11_16 u11 (by decide)
theorem frob11 : FrobClaim 17 F 11 R11 :=
  powerStepAt 17 F R10 R11 10 11 (by decide) frob10 p11_17
def R12 : Digits := (encodedSized 16 1 14 0x41dcabce6cb9b5)
theorem u12 : PowerClaim 17 F R11 1 R11 := powOneStep 17 _ _
def r12_2 : Digits := (encodedSized 16 1 14 0x602cece20e267d)
theorem p12_2 : PowerClaim 17 F R11 2 r12_2 := by
  exact mulStep 17 F R11 R11 r12_2 (encodedSized 32 1 13 0x8215c0041457894d) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 32 1 14 0x43415c10a60b104e9)
theorem p12_4 : PowerClaim 17 F R11 4 r12_4 := by
  exact mulStep 17 F r12_2 r12_2 r12_4 (encodedSized 32 1 13 0x2498302b16c11c02) R11 5 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_8 : Digits := (encodedSized 32 1 14 0x1853404d40c0543e04)
theorem p12_8 : PowerClaim 17 F R11 8 r12_8 := by
  exact mulStep 17 F r12_4 r12_4 r12_8 (encodedSized 32 1 13 0x46a106598b0094c5) R11 5 4 4 8 (by decide) p12_4 p12_4 (by decide)
def r12_16 : Digits := (encodedSized 16 1 14 0x8cdde06f37d2fd)
theorem p12_16 : PowerClaim 17 F R11 16 r12_16 := by
  exact mulStep 17 F r12_8 r12_8 r12_16 (encodedSized 16 1 13 0x838d3816ea66d) R11 5 8 8 16 (by decide) p12_8 p12_8 (by decide)
theorem p12_17 : PowerClaim 17 F R11 17 R12 := by
  exact mulStep 17 F r12_16 R11 R12 (encodedSized 16 1 13 0x67a247c67f3f8) R11 5 16 1 17 (by decide) p12_16 u12 (by decide)
theorem frob12 : FrobClaim 17 F 12 R12 :=
  powerStepAt 17 F R11 R12 11 12 (by decide) frob11 p12_17
def R13 : Digits := (encodedSized 32 1 14 0x4e3204a33c0839203)
theorem u13 : PowerClaim 17 F R12 1 R12 := powOneStep 17 _ _
def r13_2 : Digits := (encodedSized 32 1 14 0x10d590e810410799e1)
theorem p13_2 : PowerClaim 17 F R12 2 r13_2 := by
  exact mulStep 17 F R12 R12 r13_2 (encodedSized 32 1 13 0x106384082da342202) R12 5 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 1 14 0x27bfed2ac4e8ab)
theorem p13_4 : PowerClaim 17 F R12 4 r13_4 := by
  exact mulStep 17 F r13_2 r13_2 r13_4 (encodedSized 16 1 13 0xd38e88cf099e2) R12 5 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_8 : Digits := (encodedSized 32 1 14 0x16e43d0a69c8064066)
theorem p13_8 : PowerClaim 17 F R12 8 r13_8 := by
  exact mulStep 17 F r13_4 r13_4 r13_8 (encodedSized 32 1 13 0x4634c512c4e5410b) R12 5 4 4 8 (by decide) p13_4 p13_4 (by decide)
def r13_16 : Digits := (encodedSized 32 1 14 0x2021a9eb20e027c0ed)
theorem p13_16 : PowerClaim 17 F R12 16 r13_16 := by
  exact mulStep 17 F r13_8 r13_8 r13_16 (encodedSized 16 1 13 0x2b643cd5f3ae9) R12 5 8 8 16 (by decide) p13_8 p13_8 (by decide)
theorem p13_17 : PowerClaim 17 F R12 17 R13 := by
  exact mulStep 17 F r13_16 R12 R13 (encodedSized 32 1 13 0xd32605820cf49128) R12 5 16 1 17 (by decide) p13_16 u13 (by decide)
theorem frob13 : FrobClaim 17 F 13 R13 :=
  powerStepAt 17 F R12 R13 12 13 (by decide) frob12 p13_17
def R14 : Digits := (Digits.leaf [0, 1])
theorem u14 : PowerClaim 17 F R13 1 R13 := powOneStep 17 _ _
def r14_2 : Digits := (encodedSized 16 1 14 0x7b52d06366152e)
theorem p14_2 : PowerClaim 17 F R13 2 r14_2 := by
  exact mulStep 17 F R13 R13 r14_2 (encodedSized 16 1 13 0x46beb96a19fe1) R13 5 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 1 14 0x3aa65fb435dd35)
theorem p14_4 : PowerClaim 17 F R13 4 r14_4 := by
  exact mulStep 17 F r14_2 r14_2 r14_4 (encodedSized 16 1 13 0xf917f3900e866) R13 5 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_8 : Digits := (encodedSized 32 1 14 0xec701e702ce283580)
theorem p14_8 : PowerClaim 17 F R13 8 r14_8 := by
  exact mulStep 17 F r14_4 r14_4 r14_8 (encodedSized 32 1 13 0x93a52f135412860c) R13 5 4 4 8 (by decide) p14_4 p14_4 (by decide)
def r14_16 : Digits := (encodedSized 16 1 14 0xb2bc7e1b92cf51)
theorem p14_16 : PowerClaim 17 F R13 16 r14_16 := by
  exact mulStep 17 F r14_8 r14_8 r14_16 (encodedSized 16 1 13 0xf69a342ff1cd7) R13 5 8 8 16 (by decide) p14_8 p14_8 (by decide)
theorem p14_17 : PowerClaim 17 F R13 17 R14 := by
  exact mulStep 17 F r14_16 R13 R14 (encodedSized 32 1 13 0x51000281d237392d) R13 5 16 1 17 (by decide) p14_16 u14 (by decide)
theorem frob14 : FrobClaim 17 F 14 R14 :=
  powerStepAt 17 F R13 R14 13 14 (by decide) frob13 p14_17
theorem coprime1 : FrobCoprime 17 F 1 := by
  refine ⟨coprimeStep 17 1 F R1 (encodedSized 16 1 14 0xcd2b55720bca0a) (encodedSized 32 1 14 0x20b00d0e5852c5200c) (encoded 16 1 0x5eb3abce46b00) (encoded 32 2 0x82085cc11620581d6801c8000000) (encoded 32 2 0x2e44000020000000000000001800719007) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 17 F 2 := by
  refine ⟨coprimeStep 17 2 F R2 (encodedSized 16 1 14 0xbf391fea223ba4) (encodedSized 16 1 14 0xac8e821a846680) (encoded 32 1 0x86402e8310a4bd27) (encoded 64 2 0x1842cb3556dd6a39687a26174d338e245) (encoded 16 2 0x6ea720000000000000000000000) frob2 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 17 F 7 := by
  refine ⟨coprimeStep 17 7 F R7 (encodedSized 32 1 14 0x18b28d2658d505c0a6) (encodedSized 32 1 14 0x1ab090af039c14c024) (encoded 32 1 0x34186f7c00284029) (encoded 32 2 0x51800028c7918e80040379ca5) (encoded 16 2 0x9f812800020b000000020900000) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 17 F.flat).Monic ∧ Irreducible (asPoly 17 F.flat) ∧
    (asPoly 17 F.flat).natDegree = 14 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  apply certifyPackedFactor 17 F 14 (by decide) (by decide) (by decide) R14 frob14 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 7 at hle
  change d ∣ 14 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he7 : d = 7
  · subst d; exact coprime7
  all_goals interval_cases d <;> norm_num at *
end RepairP17Order55Line57
