import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP13Order22Line102
def F : Digits := (encodedSized 16 1 13 0x10a975111c4b5)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 13 F 0 R0 := rootStep 13 _
def R1 : Digits := (encodedSized 16 1 12 0x3468ccc19280)
theorem u1 : PowerClaim 13 F R0 1 R0 := powOneStep 13 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 13 F R0 2 r1_2 := by
  exact mulStep 13 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 13 F R0 3 r1_3 := by
  exact mulStep 13 F r1_2 R0 r1_3 (Digits.leaf []) R0 4 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 13 F R0 6 r1_6 := by
  exact mulStep 13 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 4 3 3 6 (by decide) p1_3 p1_3 (by decide)
def r1_12 : Digits := (encodedSized 16 1 11 0x3468ccc1928)
theorem p1_12 : PowerClaim 13 F R0 12 r1_12 := by
  exact mulStep 13 F r1_6 r1_6 r1_12 (Digits.leaf [1]) R0 4 6 6 12 (by decide) p1_6 p1_6 (by decide)
theorem p1_13 : PowerClaim 13 F R0 13 R1 := by
  exact mulStep 13 F r1_12 R0 R1 (Digits.leaf []) R0 4 12 1 13 (by decide) p1_12 u1 (by decide)
theorem frob1 : FrobClaim 13 F 1 R1 :=
  powerStepAt 13 F R0 R1 0 1 (by decide) frob0 p1_13
def R2 : Digits := (encodedSized 16 1 12 0x270486546a94)
theorem u2 : PowerClaim 13 F R1 1 R1 := powOneStep 13 _ _
def r2_2 : Digits := (encodedSized 16 1 12 0x1a861a78533a)
theorem p2_2 : PowerClaim 13 F R1 2 r2_2 := by
  exact mulStep 13 F R1 R1 r2_2 (encodedSized 16 1 11 0x9b19043b79b) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 16 1 12 0x91330a373c50)
theorem p2_3 : PowerClaim 13 F R1 3 r2_3 := by
  exact mulStep 13 F r2_2 R1 r2_3 (encodedSized 16 1 11 0x381bcb97220) R1 5 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 16 1 12 0x755002581911)
theorem p2_6 : PowerClaim 13 F R1 6 r2_6 := by
  exact mulStep 13 F r2_3 r2_3 r2_6 (encodedSized 16 1 11 0x35c9b217275) R1 5 3 3 6 (by decide) p2_3 p2_3 (by decide)
def r2_12 : Digits := (encodedSized 16 1 12 0x97a5885c1528)
theorem p2_12 : PowerClaim 13 F R1 12 r2_12 := by
  exact mulStep 13 F r2_6 r2_6 r2_12 (encodedSized 16 1 11 0xa581c40b919) R1 5 6 6 12 (by decide) p2_6 p2_6 (by decide)
theorem p2_13 : PowerClaim 13 F R1 13 R2 := by
  exact mulStep 13 F r2_12 R1 R2 (encodedSized 16 1 11 0x15b623a4967) R1 5 12 1 13 (by decide) p2_12 u2 (by decide)
theorem frob2 : FrobClaim 13 F 2 R2 :=
  powerStepAt 13 F R1 R2 1 2 (by decide) frob1 p2_13
def R3 : Digits := (encodedSized 16 1 12 0xa98490272326)
theorem u3 : PowerClaim 13 F R2 1 R2 := powOneStep 13 _ _
def r3_2 : Digits := (encodedSized 16 1 12 0x4c55c90ab3a6)
theorem p3_2 : PowerClaim 13 F R2 2 r3_2 := by
  exact mulStep 13 F R2 R2 r3_2 (encodedSized 16 1 11 0x429c45c7282) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 16 1 12 0x605876909881)
theorem p3_3 : PowerClaim 13 F R2 3 r3_3 := by
  exact mulStep 13 F r3_2 R2 r3_3 (encodedSized 16 1 11 0x801284ba052) R2 5 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 16 1 12 0x91a59ac84056)
theorem p3_6 : PowerClaim 13 F R2 6 r3_6 := by
  exact mulStep 13 F r3_3 r3_3 r3_6 (encodedSized 16 1 11 0xa0c6ac7647c) R2 5 3 3 6 (by decide) p3_3 p3_3 (by decide)
def r3_12 : Digits := (encodedSized 16 1 12 0x6236b03bc47c)
theorem p3_12 : PowerClaim 13 F R2 12 r3_12 := by
  exact mulStep 13 F r3_6 r3_6 r3_12 (encodedSized 16 1 11 0x358792901ca) R2 5 6 6 12 (by decide) p3_6 p3_6 (by decide)
theorem p3_13 : PowerClaim 13 F R2 13 R3 := by
  exact mulStep 13 F r3_12 R2 R3 (encodedSized 16 1 11 0xc749bac370b) R2 5 12 1 13 (by decide) p3_12 u3 (by decide)
theorem frob3 : FrobClaim 13 F 3 R3 :=
  powerStepAt 13 F R2 R3 2 3 (by decide) frob2 p3_13
def R4 : Digits := (encodedSized 16 1 12 0x9c49673b0b74)
theorem u4 : PowerClaim 13 F R3 1 R3 := powOneStep 13 _ _
def r4_2 : Digits := (encodedSized 16 1 12 0x91c6abb606cb)
theorem p4_2 : PowerClaim 13 F R3 2 r4_2 := by
  exact mulStep 13 F R3 R3 r4_2 (encodedSized 16 1 11 0x9b879159375) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 16 1 12 0x9b85ca757842)
theorem p4_3 : PowerClaim 13 F R3 3 r4_3 := by
  exact mulStep 13 F r4_2 R3 r4_3 (encodedSized 16 1 11 0xc0300a36875) R3 5 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 16 1 12 0x5a7505778c2b)
theorem p4_6 : PowerClaim 13 F R3 6 r4_6 := by
  exact mulStep 13 F r4_3 r4_3 r4_6 (encodedSized 16 1 11 0x33117144199) R3 5 3 3 6 (by decide) p4_3 p4_3 (by decide)
def r4_12 : Digits := (encodedSized 16 1 12 0x624450a2ac96)
theorem p4_12 : PowerClaim 13 F R3 12 r4_12 := by
  exact mulStep 13 F r4_6 r4_6 r4_12 (encodedSized 16 1 11 0xc9b544226ba) R3 5 6 6 12 (by decide) p4_6 p4_6 (by decide)
theorem p4_13 : PowerClaim 13 F R3 13 R4 := by
  exact mulStep 13 F r4_12 R3 R4 (encodedSized 16 1 11 0x89064050959) R3 5 12 1 13 (by decide) p4_12 u4 (by decide)
theorem frob4 : FrobClaim 13 F 4 R4 :=
  powerStepAt 13 F R3 R4 3 4 (by decide) frob3 p4_13
def R5 : Digits := (encodedSized 16 1 12 0x3c943827b342)
theorem u5 : PowerClaim 13 F R4 1 R4 := powOneStep 13 _ _
def r5_2 : Digits := (encodedSized 16 1 12 0x72754a28b663)
theorem p5_2 : PowerClaim 13 F R4 2 r5_2 := by
  exact mulStep 13 F R4 R4 r5_2 (encodedSized 16 1 11 0x3848cca2ca0) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 16 1 11 0x1a0594289c6)
theorem p5_3 : PowerClaim 13 F R4 3 r5_3 := by
  exact mulStep 13 F r5_2 R4 r5_3 (encodedSized 16 1 11 0xbb54a000559) R4 5 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 16 1 12 0xa1086b9944ca)
theorem p5_6 : PowerClaim 13 F R4 6 r5_6 := by
  exact mulStep 13 F r5_3 r5_3 r5_6 (encodedSized 16 1 9 0x17c961430) R4 5 3 3 6 (by decide) p5_3 p5_3 (by decide)
def r5_12 : Digits := (encodedSized 16 1 12 0x4624a90cb04c)
theorem p5_12 : PowerClaim 13 F R4 12 r5_12 := by
  exact mulStep 13 F r5_6 r5_6 r5_12 (encodedSized 16 1 11 0x97293468092) R4 5 6 6 12 (by decide) p5_6 p5_6 (by decide)
theorem p5_13 : PowerClaim 13 F R4 13 R5 := by
  exact mulStep 13 F r5_12 R4 R5 (encodedSized 16 1 11 0xab6b8832a04) R4 5 12 1 13 (by decide) p5_12 u5 (by decide)
theorem frob5 : FrobClaim 13 F 5 R5 :=
  powerStepAt 13 F R4 R5 4 5 (by decide) frob4 p5_13
def R6 : Digits := (encodedSized 16 1 12 0xc24a00b93c42)
theorem u6 : PowerClaim 13 F R5 1 R5 := powOneStep 13 _ _
def r6_2 : Digits := (encodedSized 16 1 12 0x919902a21708)
theorem p6_2 : PowerClaim 13 F R5 2 r6_2 := by
  exact mulStep 13 F R5 R5 r6_2 (encodedSized 16 1 11 0x974b3480167) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 16 1 12 0x6089443053b6)
theorem p6_3 : PowerClaim 13 F R5 3 r6_3 := by
  exact mulStep 13 F r6_2 R5 r6_3 (encodedSized 16 1 11 0x176ac3baa52) R5 5 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 16 1 12 0x643280755378)
theorem p6_6 : PowerClaim 13 F R5 6 r6_6 := by
  exact mulStep 13 F r6_3 r6_3 r6_6 (encodedSized 16 1 11 0xa0954ba4383) R5 5 3 3 6 (by decide) p6_3 p6_3 (by decide)
def r6_12 : Digits := (encodedSized 16 1 12 0x90c44a8545a7)
theorem p6_12 : PowerClaim 13 F R5 12 r6_12 := by
  exact mulStep 13 F r6_6 r6_6 r6_12 (encodedSized 16 1 11 0xa94b8c49201) R5 5 6 6 12 (by decide) p6_6 p6_6 (by decide)
theorem p6_13 : PowerClaim 13 F R5 13 R6 := by
  exact mulStep 13 F r6_12 R5 R6 (encodedSized 16 1 11 0x14305520935) R5 5 12 1 13 (by decide) p6_12 u6 (by decide)
theorem frob6 : FrobClaim 13 F 6 R6 :=
  powerStepAt 13 F R5 R6 5 6 (by decide) frob5 p6_13
def R7 : Digits := (encodedSized 16 1 12 0x753138a3567b)
theorem u7 : PowerClaim 13 F R6 1 R6 := powOneStep 13 _ _
def r7_2 : Digits := (encodedSized 16 1 12 0x548b122457c7)
theorem p7_2 : PowerClaim 13 F R6 2 r7_2 := by
  exact mulStep 13 F R6 R6 r7_2 (encodedSized 16 1 11 0x19c14b3bcc2) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 16 1 12 0x6b705c520b8b)
theorem p7_3 : PowerClaim 13 F R6 3 r7_3 := by
  exact mulStep 13 F r7_2 R6 r7_3 (encodedSized 16 1 11 0x8654b947b8b) R6 5 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 16 1 12 0xc62a0b566686)
theorem p7_6 : PowerClaim 13 F R6 6 r7_6 := by
  exact mulStep 13 F r7_3 r7_3 r7_6 (encodedSized 16 1 11 0xa215b14b19a) R6 5 3 3 6 (by decide) p7_3 p7_3 (by decide)
def r7_12 : Digits := (encodedSized 16 1 12 0x851a1555b4ca)
theorem p7_12 : PowerClaim 13 F R6 12 r7_12 := by
  exact mulStep 13 F r7_6 r7_6 r7_12 (encodedSized 16 1 11 0x119b5a45490) R6 5 6 6 12 (by decide) p7_6 p7_6 (by decide)
theorem p7_13 : PowerClaim 13 F R6 13 R7 := by
  exact mulStep 13 F r7_12 R6 R7 (encodedSized 16 1 11 0x5b42369c697) R6 5 12 1 13 (by decide) p7_12 u7 (by decide)
theorem frob7 : FrobClaim 13 F 7 R7 :=
  powerStepAt 13 F R6 R7 6 7 (by decide) frob6 p7_13
def R8 : Digits := (encodedSized 16 1 12 0x3795aa625a04)
theorem u8 : PowerClaim 13 F R7 1 R7 := powOneStep 13 _ _
def r8_2 : Digits := (encodedSized 16 1 12 0x2020c6cbc673)
theorem p8_2 : PowerClaim 13 F R7 2 r8_2 := by
  exact mulStep 13 F R7 R7 r8_2 (encodedSized 16 1 11 0xa568378bc48) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 16 1 12 0x47842bc318b3)
theorem p8_3 : PowerClaim 13 F R7 3 r8_3 := by
  exact mulStep 13 F r8_2 R7 r8_3 (encodedSized 16 1 11 0x1aa73216cc6) R7 5 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 16 1 12 0xc6ca960bc796)
theorem p8_6 : PowerClaim 13 F R7 6 r8_6 := by
  exact mulStep 13 F r8_3 r8_3 r8_6 (encodedSized 16 1 11 0x345c3bb168b) R7 5 3 3 6 (by decide) p8_3 p8_3 (by decide)
def r8_12 : Digits := (encodedSized 16 1 12 0xb87721a41c69)
theorem p8_12 : PowerClaim 13 F R7 12 r8_12 := by
  exact mulStep 13 F r8_6 r8_6 r8_12 (encodedSized 16 1 11 0x11212a19488) R7 5 6 6 12 (by decide) p8_6 p8_6 (by decide)
theorem p8_13 : PowerClaim 13 F R7 13 R8 := by
  exact mulStep 13 F r8_12 R7 R8 (encodedSized 16 1 11 0xc72699059a6) R7 5 12 1 13 (by decide) p8_12 u8 (by decide)
theorem frob8 : FrobClaim 13 F 8 R8 :=
  powerStepAt 13 F R7 R8 7 8 (by decide) frob7 p8_13
def R9 : Digits := (encodedSized 16 1 12 0x76a4b9237079)
theorem u9 : PowerClaim 13 F R8 1 R8 := powOneStep 13 _ _
def r9_2 : Digits := (encodedSized 16 1 12 0x9808428b6199)
theorem p9_2 : PowerClaim 13 F R8 2 r9_2 := by
  exact mulStep 13 F R8 R8 r9_2 (encodedSized 16 1 11 0x9306483bc54) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 16 1 12 0xcbbb8c971314)
theorem p9_3 : PowerClaim 13 F R8 3 r9_3 := by
  exact mulStep 13 F r9_2 R8 r9_3 (encodedSized 16 1 11 0x19a3aa52989) R8 5 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 16 1 12 0xc45a0630b05a)
theorem p9_6 : PowerClaim 13 F R8 6 r9_6 := by
  exact mulStep 13 F r9_3 r9_3 r9_6 (encodedSized 16 1 11 0x14b2c88b0c9) R8 5 3 3 6 (by decide) p9_3 p9_3 (by decide)
def r9_12 : Digits := (encodedSized 16 1 12 0x372cb229abc9)
theorem p9_12 : PowerClaim 13 F R8 12 r9_12 := by
  exact mulStep 13 F r9_6 r9_6 r9_12 (encodedSized 16 1 11 0x15902677120) R8 5 6 6 12 (by decide) p9_6 p9_6 (by decide)
theorem p9_13 : PowerClaim 13 F R8 13 R9 := by
  exact mulStep 13 F r9_12 R8 R9 (encodedSized 16 1 11 0x93548784018) R8 5 12 1 13 (by decide) p9_12 u9 (by decide)
theorem frob9 : FrobClaim 13 F 9 R9 :=
  powerStepAt 13 F R8 R9 8 9 (by decide) frob8 p9_13
def R10 : Digits := (encodedSized 16 1 11 0xb9b2310c95c)
theorem u10 : PowerClaim 13 F R9 1 R9 := powOneStep 13 _ _
def r10_2 : Digits := (encodedSized 16 1 12 0x6c32c17cb765)
theorem p10_2 : PowerClaim 13 F R9 2 r10_2 := by
  exact mulStep 13 F R9 R9 r10_2 (encodedSized 16 1 11 0xa6b0344192a) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 16 1 12 0x2bb106752710)
theorem p10_3 : PowerClaim 13 F R9 3 r10_3 := by
  exact mulStep 13 F r10_2 R9 r10_3 (encodedSized 16 1 11 0x33622541b39) R9 5 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 16 1 12 0x668660c70628)
theorem p10_6 : PowerClaim 13 F R9 6 r10_6 := by
  exact mulStep 13 F r10_3 r10_3 r10_6 (encodedSized 16 1 11 0x458439a8601) R9 5 3 3 6 (by decide) p10_3 p10_3 (by decide)
def r10_12 : Digits := (encodedSized 16 1 12 0x809139123550)
theorem p10_12 : PowerClaim 13 F R9 12 r10_12 := by
  exact mulStep 13 F r10_6 r10_6 r10_12 (encodedSized 16 1 11 0xa768206a6a5) R9 5 6 6 12 (by decide) p10_6 p10_6 (by decide)
theorem p10_13 : PowerClaim 13 F R9 13 R10 := by
  exact mulStep 13 F r10_12 R9 R10 (encodedSized 16 1 11 0x49c62031568) R9 5 12 1 13 (by decide) p10_12 u10 (by decide)
theorem frob10 : FrobClaim 13 F 10 R10 :=
  powerStepAt 13 F R9 R10 9 10 (by decide) frob9 p10_13
def R11 : Digits := (encodedSized 16 1 12 0x933512b55cbb)
theorem u11 : PowerClaim 13 F R10 1 R10 := powOneStep 13 _ _
def r11_2 : Digits := (encodedSized 16 1 11 0x4c231425360)
theorem p11_2 : PowerClaim 13 F R10 2 r11_2 := by
  exact mulStep 13 F R10 R10 r11_2 (encodedSized 16 1 9 0x43a73aa08) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 16 1 12 0x60809805b270)
theorem p11_3 : PowerClaim 13 F R10 3 r11_3 := by
  exact mulStep 13 F r11_2 R10 r11_3 (encodedSized 16 1 9 0x5c700a500) R10 5 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 16 1 12 0x480513c9943b)
theorem p11_6 : PowerClaim 13 F R10 6 r11_6 := by
  exact mulStep 13 F r11_3 r11_3 r11_6 (encodedSized 16 1 11 0xa091c770bb3) R10 5 3 3 6 (by decide) p11_3 p11_3 (by decide)
def r11_12 : Digits := (encodedSized 16 1 12 0xc1b5cc95170c)
theorem p11_12 : PowerClaim 13 F R10 12 r11_12 := by
  exact mulStep 13 F r11_6 r11_6 r11_12 (encodedSized 16 1 11 0x3c8a930c6b1) R10 5 6 6 12 (by decide) p11_6 p11_6 (by decide)
theorem p11_13 : PowerClaim 13 F R10 13 R11 := by
  exact mulStep 13 F r11_12 R10 R11 (encodedSized 16 1 10 0x2288305a9b) R10 5 12 1 13 (by decide) p11_12 u11 (by decide)
theorem frob11 : FrobClaim 13 F 11 R11 :=
  powerStepAt 13 F R10 R11 10 11 (by decide) frob10 p11_13
def R12 : Digits := (Digits.leaf [0, 1])
theorem u12 : PowerClaim 13 F R11 1 R11 := powOneStep 13 _ _
def r12_2 : Digits := (encodedSized 16 1 11 0xbcb6b24b279)
theorem p12_2 : PowerClaim 13 F R11 2 r12_2 := by
  exact mulStep 13 F R11 R11 r12_2 (encodedSized 16 1 11 0x3279077545c) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 16 1 12 0x5ccb036347a5)
theorem p12_3 : PowerClaim 13 F R11 3 r12_3 := by
  exact mulStep 13 F r12_2 R11 r12_3 (encodedSized 16 1 10 0x8ba954a19b) R11 5 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 16 1 12 0x81040a6851ba)
theorem p12_6 : PowerClaim 13 F R11 6 r12_6 := by
  exact mulStep 13 F r12_3 r12_3 r12_6 (encodedSized 16 1 11 0xc310191a063) R11 5 3 3 6 (by decide) p12_3 p12_3 (by decide)
def r12_12 : Digits := (encodedSized 16 1 12 0x2b013a0c0493)
theorem p12_12 : PowerClaim 13 F R11 12 r12_12 := by
  exact mulStep 13 F r12_6 r12_6 r12_12 (encodedSized 16 1 11 0xc3b4853bcc9) R11 5 6 6 12 (by decide) p12_6 p12_6 (by decide)
theorem p12_13 : PowerClaim 13 F R11 13 R12 := by
  exact mulStep 13 F r12_12 R11 R12 (encodedSized 16 1 11 0x512aa64ac74) R11 5 12 1 13 (by decide) p12_12 u12 (by decide)
theorem frob12 : FrobClaim 13 F 12 R12 :=
  powerStepAt 13 F R11 R12 11 12 (by decide) frob11 p12_13
theorem coprime1 : FrobCoprime 13 F 1 := by
  refine ⟨coprimeStep 13 1 F R1 (encodedSized 16 1 12 0x3468ccc19270) (encodedSized 16 1 12 0xc28a03569010) (encoded 16 1 0xa248340a625) (encoded 16 1 0x2042467e552) (encoded 32 2 0x880225315e069180a00000000000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 13 F 2 := by
  refine ⟨coprimeStep 13 2 F R2 (encodedSized 16 1 12 0x270486546a84) (encodedSized 16 1 12 0x6c43080aab64) (encoded 16 1 0xc1b55004423) (encoded 8 2 0x3be0000000000000) (encoded 32 2 0xa000001030f11186b7422f41820) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 13 F 3 := by
  refine ⟨coprimeStep 13 3 F R3 (encodedSized 16 1 12 0xa98490272316) (encodedSized 16 1 12 0x33a281b06823) (encoded 16 1 0x45789688586) (encoded 32 2 0x60280615c5535b50f598e1) (encoded 16 2 0x24845030100000000000000) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 13 F 4 := by
  refine ⟨coprimeStep 13 4 F R4 (encodedSized 16 1 12 0x9c49673b0b64) (encodedSized 16 1 12 0x63a67258c587) (encoded 16 1 0x280c9cab958) (encoded 16 1 0x40549238031) (encoded 32 2 0x10ea52cc030d60a00a00000000400) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 13 F 6 := by
  refine ⟨coprimeStep 13 6 F R6 (encodedSized 16 1 12 0xc24a00b93c32) (encodedSized 16 1 12 0x98aac7665373) (encoded 16 1 0x4a293bb8651) (encoded 16 1 0x10155792210) (encoded 16 2 0x88a9b3bd69ab0d000000000) frob6 (by decide) (by decide)⟩
theorem certified : (asPoly 13 F.flat).Monic ∧ Irreducible (asPoly 13 F.flat) ∧
    (asPoly 13 F.flat).natDegree = 12 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  apply certifyPackedFactor 13 F 12 (by decide) (by decide) (by decide) R12 frob12 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 6 at hle
  change d ∣ 12 at hdiv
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
  all_goals interval_cases d <;> norm_num at *
end RepairP13Order22Line102
