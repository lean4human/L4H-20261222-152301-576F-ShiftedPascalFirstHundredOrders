import Encoded
open Polynomial ShiftedPascal.Dense
namespace RepairP41Order49Line80
def F : Digits := (encodedSized 64 1 11 0x176075005a020a18)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 41 F 0 R0 := rootStep 41 _
def R1 : Digits := (encodedSized 64 1 10 0x4a49475434846e1)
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
def r1_10 : Digits := (encodedSized 64 1 10 0x309319a0f009051)
theorem p1_10 : PowerClaim 41 F R0 10 r1_10 := by
  exact mulStep 41 F r1_5 r1_5 r1_10 (Digits.leaf [1]) R0 4 5 5 10 (by decide) p1_5 p1_5 (by decide)
def r1_20 : Digits := (encodedSized 32 1 10 0x3b2ee62f97f72)
theorem p1_20 : PowerClaim 41 F R0 20 r1_20 := by
  exact mulStep 41 F r1_10 r1_10 r1_20 (encodedSized 64 1 9 0x1545885944b8cd) R0 5 10 10 20 (by decide) p1_10 p1_10 (by decide)
def r1_40 : Digits := (encodedSized 64 1 10 0x38e8616a39d204d)
theorem p1_40 : PowerClaim 41 F R0 40 r1_40 := by
  exact mulStep 41 F r1_20 r1_20 r1_40 (encodedSized 64 1 9 0x15663761549501) R0 5 20 20 40 (by decide) p1_20 p1_20 (by decide)
theorem p1_41 : PowerClaim 41 F R0 41 R1 := by
  exact mulStep 41 F r1_40 R0 R1 (Digits.leaf [14]) R0 4 40 1 41 (by decide) p1_40 u1 (by decide)
theorem frob1 : FrobClaim 41 F 1 R1 :=
  powerStepAt 41 F R0 R1 0 1 (by decide) frob0 p1_41
def R2 : Digits := (encodedSized 64 1 10 0x9e4c84e26545a6)
theorem u2 : PowerClaim 41 F R1 1 R1 := powOneStep 41 _ _
def r2_2 : Digits := (encodedSized 64 1 10 0x31a9d88c7924250)
theorem p2_2 : PowerClaim 41 F R1 2 r2_2 := by
  exact mulStep 41 F R1 R1 r2_2 (encodedSized 64 1 9 0x254947d18d5542) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 64 1 10 0x6182272de2c080e)
theorem p2_4 : PowerClaim 41 F R1 4 r2_4 := by
  exact mulStep 41 F r2_2 r2_2 r2_4 (encodedSized 64 1 9 0x153cd7c61a8922) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 32 1 10 0x7c0eb8718ebf)
theorem p2_5 : PowerClaim 41 F R1 5 r2_5 := by
  exact mulStep 41 F r2_4 R1 r2_5 (encodedSized 64 1 9 0x1609b721880346) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 64 1 10 0x8a395270c8602de)
theorem p2_10 : PowerClaim 41 F R1 10 r2_10 := by
  exact mulStep 41 F r2_5 r2_5 r2_10 (encodedSized 64 1 9 0x978170d8cd754) R1 5 5 5 10 (by decide) p2_5 p2_5 (by decide)
def r2_20 : Digits := (encodedSized 64 1 10 0x35e2e074e1204a3)
theorem p2_20 : PowerClaim 41 F R1 20 r2_20 := by
  exact mulStep 41 F r2_10 r2_10 r2_20 (encodedSized 64 1 9 0x841c0c63e39c7) R1 5 10 10 20 (by decide) p2_10 p2_10 (by decide)
def r2_40 : Digits := (encodedSized 64 1 10 0x55092110b28365b)
theorem p2_40 : PowerClaim 41 F R1 40 r2_40 := by
  exact mulStep 41 F r2_20 r2_20 r2_40 (encodedSized 64 1 9 0x552480e2660da) R1 5 20 20 40 (by decide) p2_20 p2_20 (by decide)
theorem p2_41 : PowerClaim 41 F R1 41 R2 := by
  exact mulStep 41 F r2_40 R1 R2 (encodedSized 64 1 9 0x912709526631b) R1 5 40 1 41 (by decide) p2_40 u2 (by decide)
theorem frob2 : FrobClaim 41 F 2 R2 :=
  powerStepAt 41 F R1 R2 1 2 (by decide) frob1 p2_41
def R3 : Digits := (encodedSized 64 1 10 0xd711880f0623d9)
theorem u3 : PowerClaim 41 F R2 1 R2 := powOneStep 41 _ _
def r3_2 : Digits := (encodedSized 64 1 10 0x2dd08d1e33cd599)
theorem p3_2 : PowerClaim 41 F R2 2 r3_2 := by
  exact mulStep 41 F R2 R2 r3_2 (encodedSized 64 1 9 0x41239083df78d) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 64 1 10 0x9dc162025613847)
theorem p3_4 : PowerClaim 41 F R2 4 r3_4 := by
  exact mulStep 41 F r3_2 r3_2 r3_4 (encodedSized 64 1 9 0x27a2328e9858a4) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 64 1 10 0x9655c998a295309)
theorem p3_5 : PowerClaim 41 F R2 5 r3_5 := by
  exact mulStep 41 F r3_4 R2 r3_5 (encodedSized 64 1 9 0x2579d8441a8249) R2 5 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 64 1 10 0x7590038211975a7)
theorem p3_10 : PowerClaim 41 F R2 10 r3_10 := by
  exact mulStep 41 F r3_5 r3_5 r3_10 (encodedSized 64 1 9 0x104e835a10730c) R2 5 5 5 10 (by decide) p3_5 p3_5 (by decide)
def r3_20 : Digits := (encodedSized 32 1 10 0x3e7ba42c07552)
theorem p3_20 : PowerClaim 41 F R2 20 r3_20 := by
  exact mulStep 41 F r3_10 r3_10 r3_20 (encodedSized 64 1 9 0x155400245931a5) R2 5 10 10 20 (by decide) p3_10 p3_10 (by decide)
def r3_40 : Digits := (encodedSized 64 1 10 0x8997251892958e6)
theorem p3_40 : PowerClaim 41 F R2 40 r3_40 := by
  exact mulStep 41 F r3_20 r3_20 r3_40 (encodedSized 64 1 9 0x128c74e13d065d) R2 5 20 20 40 (by decide) p3_20 p3_20 (by decide)
theorem p3_41 : PowerClaim 41 F R2 41 R3 := by
  exact mulStep 41 F r3_40 R2 R3 (encodedSized 32 1 9 0x1b03abb389ed) R2 5 40 1 41 (by decide) p3_40 u3 (by decide)
theorem frob3 : FrobClaim 41 F 3 R3 :=
  powerStepAt 41 F R2 R3 2 3 (by decide) frob2 p3_41
def R4 : Digits := (encodedSized 64 1 10 0x1938596607a1115)
theorem u4 : PowerClaim 41 F R3 1 R3 := powOneStep 41 _ _
def r4_2 : Digits := (encodedSized 64 1 10 0x7c988964c98271c)
theorem p4_2 : PowerClaim 41 F R3 2 r4_2 := by
  exact mulStep 41 F R3 R3 r4_2 (encodedSized 64 1 9 0x901320090111e) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 64 1 10 0x80065089125c51a)
theorem p4_4 : PowerClaim 41 F R3 4 r4_4 := by
  exact mulStep 41 F r4_2 r4_2 r4_4 (encodedSized 64 1 9 0x1292428c842363) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 64 1 10 0x21c4dd6620263e0)
theorem p4_5 : PowerClaim 41 F R3 5 r4_5 := by
  exact mulStep 41 F r4_4 R3 r4_5 (encodedSized 64 1 9 0xe09982371e6a4) R3 5 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 64 1 10 0xa239d320c614682)
theorem p4_10 : PowerClaim 41 F R3 10 r4_10 := by
  exact mulStep 41 F r4_5 r4_5 r4_10 (encodedSized 64 1 9 0x176d4823366885) R3 5 5 5 10 (by decide) p4_5 p4_5 (by decide)
def r4_20 : Digits := (encodedSized 64 1 10 0x2455e54cd8a8310)
theorem p4_20 : PowerClaim 41 F R3 20 r4_20 := by
  exact mulStep 41 F r4_10 r4_10 r4_20 (encodedSized 64 1 9 0x16098c0199814) R3 5 10 10 20 (by decide) p4_10 p4_10 (by decide)
def r4_40 : Digits := (encodedSized 64 1 10 0x4685278c00408cb)
theorem p4_40 : PowerClaim 41 F R3 40 r4_40 := by
  exact mulStep 41 F r4_20 r4_20 r4_40 (encodedSized 64 1 9 0x2894d508a2069d) R3 5 20 20 40 (by decide) p4_20 p4_20 (by decide)
theorem p4_41 : PowerClaim 41 F R3 41 R4 := by
  exact mulStep 41 F r4_40 R3 R4 (encodedSized 32 1 9 0xa84b51119ae) R3 5 40 1 41 (by decide) p4_40 u4 (by decide)
theorem frob4 : FrobClaim 41 F 4 R4 :=
  powerStepAt 41 F R3 R4 3 4 (by decide) frob3 p4_41
def R5 : Digits := (encodedSized 64 1 10 0x825a2445e9875db)
theorem u5 : PowerClaim 41 F R4 1 R4 := powOneStep 41 _ _
def r5_2 : Digits := (encodedSized 64 1 10 0x8213df4d7241454)
theorem p5_2 : PowerClaim 41 F R4 2 r5_2 := by
  exact mulStep 41 F R4 R4 r5_2 (encodedSized 64 1 9 0x241167c34dd889) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 64 1 10 0x7445007ca5c94a3)
theorem p5_4 : PowerClaim 41 F R4 4 r5_4 := by
  exact mulStep 41 F r5_2 r5_2 r5_4 (encodedSized 64 1 9 0x282509514dd762) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 64 1 10 0x85885514d80f819)
theorem p5_5 : PowerClaim 41 F R4 5 r5_5 := by
  exact mulStep 41 F r5_4 R4 r5_5 (encodedSized 64 1 9 0xa9de4858a1961) R4 5 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 64 1 10 0x58572320e7272c0)
theorem p5_10 : PowerClaim 41 F R4 10 r5_10 := by
  exact mulStep 41 F r5_5 r5_5 r5_10 (encodedSized 64 1 9 0x173d98130ca226) R4 5 5 5 10 (by decide) p5_5 p5_5 (by decide)
def r5_20 : Digits := (encodedSized 64 1 10 0x3811d9548890a09)
theorem p5_20 : PowerClaim 41 F R4 20 r5_20 := by
  exact mulStep 41 F r5_10 r5_10 r5_20 (encodedSized 64 1 9 0x2104865e21270f) R4 5 10 10 20 (by decide) p5_10 p5_10 (by decide)
def r5_40 : Digits := (encodedSized 64 1 10 0x80430c01c94d21c)
theorem p5_40 : PowerClaim 41 F R4 40 r5_40 := by
  exact mulStep 41 F r5_20 r5_20 r5_40 (encodedSized 64 1 9 0x20091226356595) R4 5 20 20 40 (by decide) p5_20 p5_20 (by decide)
theorem p5_41 : PowerClaim 41 F R4 41 R5 := by
  exact mulStep 41 F r5_40 R4 R5 (encodedSized 64 1 9 0x1c6627098135c8) R4 5 40 1 41 (by decide) p5_40 u5 (by decide)
theorem frob5 : FrobClaim 41 F 5 R5 :=
  powerStepAt 41 F R4 R5 4 5 (by decide) frob4 p5_41
def R6 : Digits := (encodedSized 64 1 10 0x5de79385b50b401)
theorem u6 : PowerClaim 41 F R5 1 R5 := powOneStep 41 _ _
def r6_2 : Digits := (encodedSized 64 1 10 0x2608288802e4693)
theorem p6_2 : PowerClaim 41 F R5 2 r6_2 := by
  exact mulStep 41 F R5 R5 r6_2 (encodedSized 64 1 9 0x284c73622585e1) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 64 1 10 0x75195c40290209e)
theorem p6_4 : PowerClaim 41 F R5 4 r6_4 := by
  exact mulStep 41 F r6_2 r6_2 r6_4 (encodedSized 64 1 9 0x287e45d2327164) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 64 1 10 0x6804670cb7c15d7)
theorem p6_5 : PowerClaim 41 F R5 5 r6_5 := by
  exact mulStep 41 F r6_4 R5 r6_5 (encodedSized 64 1 9 0x1a0a10141e014e) R5 5 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 64 1 10 0x2cc3e368b5214cb)
theorem p6_10 : PowerClaim 41 F R5 10 r6_10 := by
  exact mulStep 41 F r6_5 r6_5 r6_10 (encodedSized 64 1 9 0x148c8386353459) R5 5 5 5 10 (by decide) p6_5 p6_5 (by decide)
def r6_20 : Digits := (encodedSized 32 1 10 0x29e21fc4fa807)
theorem p6_20 : PowerClaim 41 F R5 20 r6_20 := by
  exact mulStep 41 F r6_10 r6_10 r6_20 (encodedSized 64 1 9 0x278cf0a295578f) R5 5 10 10 20 (by decide) p6_10 p6_10 (by decide)
def r6_40 : Digits := (encodedSized 64 1 10 0x565860984351588)
theorem p6_40 : PowerClaim 41 F R5 40 r6_40 := by
  exact mulStep 41 F r6_20 r6_20 r6_40 (encodedSized 64 1 9 0x1f39f95661e5c0) R5 5 20 20 40 (by decide) p6_20 p6_20 (by decide)
theorem p6_41 : PowerClaim 41 F R5 41 R6 := by
  exact mulStep 41 F r6_40 R5 R6 (encodedSized 64 1 9 0x1054c11a7931a6) R5 5 40 1 41 (by decide) p6_40 u6 (by decide)
theorem frob6 : FrobClaim 41 F 6 R6 :=
  powerStepAt 41 F R5 R6 5 6 (by decide) frob5 p6_41
def R7 : Digits := (encodedSized 64 1 10 0x3132961a10ca6a1)
theorem u7 : PowerClaim 41 F R6 1 R6 := powOneStep 41 _ _
def r7_2 : Digits := (encodedSized 64 1 9 0x29495d931784b)
theorem p7_2 : PowerClaim 41 F R6 2 r7_2 := by
  exact mulStep 41 F R6 R6 r7_2 (encodedSized 64 1 9 0x255184c11d7603) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 64 1 10 0x59098d252218496)
theorem p7_4 : PowerClaim 41 F R6 4 r7_4 := by
  exact mulStep 41 F r7_2 r7_2 r7_4 (Digits.leaf [40, 38, 12, 34, 21, 32, 4]) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 64 1 10 0x38261f3c31415a1)
theorem p7_5 : PowerClaim 41 F R6 5 r7_5 := by
  exact mulStep 41 F r7_4 R6 r7_5 (encodedSized 64 1 9 0xe1ca5c00e0260) R6 5 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 64 1 10 0x92548f25f39e34c)
theorem p7_10 : PowerClaim 41 F R6 10 r7_10 := by
  exact mulStep 41 F r7_5 r7_5 r7_10 (encodedSized 64 1 9 0x2078ca27057849) R6 5 5 5 10 (by decide) p7_5 p7_5 (by decide)
def r7_20 : Digits := (encodedSized 64 1 10 0x8ce50441f883258)
theorem p7_20 : PowerClaim 41 F R6 20 r7_20 := by
  exact mulStep 41 F r7_10 r7_10 r7_20 (encodedSized 64 1 9 0x1930082544a185) R6 5 10 10 20 (by decide) p7_10 p7_10 (by decide)
def r7_40 : Digits := (encodedSized 64 1 10 0x7860e0051897650)
theorem p7_40 : PowerClaim 41 F R6 40 r7_40 := by
  exact mulStep 41 F r7_20 r7_20 r7_40 (encodedSized 64 1 9 0x2448419b2809e5) R6 5 20 20 40 (by decide) p7_20 p7_20 (by decide)
theorem p7_41 : PowerClaim 41 F R6 41 R7 := by
  exact mulStep 41 F r7_40 R6 R7 (encodedSized 64 1 9 0x222dd326806981) R6 5 40 1 41 (by decide) p7_40 u7 (by decide)
theorem frob7 : FrobClaim 41 F 7 R7 :=
  powerStepAt 41 F R6 R7 6 7 (by decide) frob6 p7_41
def R8 : Digits := (encodedSized 64 1 10 0x3102055a44d06e3)
theorem u8 : PowerClaim 41 F R7 1 R7 := powOneStep 41 _ _
def r8_2 : Digits := (encodedSized 64 1 10 0xc251b95d2a839d)
theorem p8_2 : PowerClaim 41 F R7 2 r8_2 := by
  exact mulStep 41 F R7 R7 r8_2 (encodedSized 32 1 9 0x155d2f4bd86a) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 64 1 10 0x845a211914d8944)
theorem p8_4 : PowerClaim 41 F R7 4 r8_4 := by
  exact mulStep 41 F r8_2 r8_2 r8_4 (encodedSized 64 1 9 0x99853990075a8) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 32 1 9 0x13d31ae8783f)
theorem p8_5 : PowerClaim 41 F R7 5 r8_5 := by
  exact mulStep 41 F r8_4 R7 r8_5 (encodedSized 64 1 9 0x1b6e58072e1297) R7 5 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 64 1 10 0x61e81380d4d1452)
theorem p8_10 : PowerClaim 41 F R7 10 r8_10 := by
  exact mulStep 41 F r8_5 r8_5 r8_10 (Digits.leaf [0, 7, 31, 35, 38, 31, 33]) R7 5 5 5 10 (by decide) p8_5 p8_5 (by decide)
def r8_20 : Digits := (encodedSized 64 1 10 0x9421728281c181)
theorem p8_20 : PowerClaim 41 F R7 20 r8_20 := by
  exact mulStep 41 F r8_10 r8_10 r8_20 (encodedSized 64 1 9 0x274e154405856) R7 5 10 10 20 (by decide) p8_10 p8_10 (by decide)
def r8_40 : Digits := (encodedSized 64 1 10 0x908345a054114c9)
theorem p8_40 : PowerClaim 41 F R7 40 r8_40 := by
  exact mulStep 41 F r8_20 r8_20 r8_40 (encodedSized 64 1 9 0x41648c140d8db) R7 5 20 20 40 (by decide) p8_20 p8_20 (by decide)
theorem p8_41 : PowerClaim 41 F R7 41 R8 := by
  exact mulStep 41 F r8_40 R7 R8 (encodedSized 64 1 9 0x164dc5d99dd31c) R7 5 40 1 41 (by decide) p8_40 u8 (by decide)
theorem frob8 : FrobClaim 41 F 8 R8 :=
  powerStepAt 41 F R7 R8 7 8 (by decide) frob7 p8_41
def R9 : Digits := (encodedSized 64 1 10 0x3e46127a429d0c4)
theorem u9 : PowerClaim 41 F R8 1 R8 := powOneStep 41 _ _
def r9_2 : Digits := (encodedSized 64 1 10 0x79586748d84c5ce)
theorem p9_2 : PowerClaim 41 F R8 2 r9_2 := by
  exact mulStep 41 F R8 R8 r9_2 (encodedSized 64 1 9 0x1555c165657752) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 64 1 10 0x914a11051548d9)
theorem p9_4 : PowerClaim 41 F R8 4 r9_4 := by
  exact mulStep 41 F r9_2 r9_2 r9_4 (encodedSized 64 1 9 0x2718f01c596882) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 64 1 10 0x7961df21d58d764)
theorem p9_5 : PowerClaim 41 F R8 5 r9_5 := by
  exact mulStep 41 F r9_4 R8 r9_5 (encodedSized 64 1 9 0x18826441651397) R8 5 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 64 1 10 0x2a624f99d824959)
theorem p9_10 : PowerClaim 41 F R8 10 r9_10 := by
  exact mulStep 41 F r9_5 r9_5 r9_10 (encodedSized 64 1 9 0x27666952443300) R8 5 5 5 10 (by decide) p9_5 p9_5 (by decide)
def r9_20 : Digits := (encodedSized 64 1 10 0x40e2e30d620164d)
theorem p9_20 : PowerClaim 41 F R8 20 r9_20 := by
  exact mulStep 41 F r9_10 r9_10 r9_20 (encodedSized 64 1 9 0x1284919c01d645) R8 5 10 10 20 (by decide) p9_10 p9_10 (by decide)
def r9_40 : Digits := (encodedSized 64 1 10 0x8cc3157d231a10e)
theorem p9_40 : PowerClaim 41 F R8 40 r9_40 := by
  exact mulStep 41 F r9_20 r9_20 r9_40 (encodedSized 64 1 9 0xa8e11270804cf) R8 5 20 20 40 (by decide) p9_20 p9_20 (by decide)
theorem p9_41 : PowerClaim 41 F R8 41 R9 := by
  exact mulStep 41 F r9_40 R8 R9 (encodedSized 64 1 9 0xa11099f40b6ca) R8 5 40 1 41 (by decide) p9_40 u9 (by decide)
theorem frob9 : FrobClaim 41 F 9 R9 :=
  powerStepAt 41 F R8 R9 8 9 (by decide) frob8 p9_41
def R10 : Digits := (Digits.leaf [0, 1])
theorem u10 : PowerClaim 41 F R9 1 R9 := powOneStep 41 _ _
def r10_2 : Digits := (encodedSized 64 1 10 0x90a88d1d4000840)
theorem p10_2 : PowerClaim 41 F R9 2 r10_2 := by
  exact mulStep 41 F R9 R9 r10_2 (encodedSized 64 1 9 0x142257ce2415dc) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 64 1 10 0x90c38931b76629b)
theorem p10_4 : PowerClaim 41 F R9 4 r10_4 := by
  exact mulStep 41 F r10_2 r10_2 r10_4 (encodedSized 64 1 9 0x1990770e783284) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 32 1 10 0x1a471f8220528)
theorem p10_5 : PowerClaim 41 F R9 5 r10_5 := by
  exact mulStep 41 F r10_4 R9 r10_5 (encodedSized 64 1 9 0x70a319054500b) R9 5 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 64 1 10 0x7143d56637471c7)
theorem p10_10 : PowerClaim 41 F R9 10 r10_10 := by
  exact mulStep 41 F r10_5 r10_5 r10_10 (encodedSized 32 1 9 0x503c369659c) R9 5 5 5 10 (by decide) p10_5 p10_5 (by decide)
def r10_20 : Digits := (encodedSized 64 1 10 0x91970848228f449)
theorem p10_20 : PowerClaim 41 F R9 20 r10_20 := by
  exact mulStep 41 F r10_10 r10_10 r10_20 (encodedSized 64 1 9 0x581d31108f21d) R9 5 10 10 20 (by decide) p10_10 p10_10 (by decide)
def r10_40 : Digits := (encodedSized 64 1 10 0x1823c262585a7d7)
theorem p10_40 : PowerClaim 41 F R9 40 r10_40 := by
  exact mulStep 41 F r10_20 r10_20 r10_40 (encodedSized 64 1 9 0x1925698d8dd228) R9 5 20 20 40 (by decide) p10_20 p10_20 (by decide)
theorem p10_41 : PowerClaim 41 F R9 41 R10 := by
  exact mulStep 41 F r10_40 R9 R10 (encodedSized 64 1 9 0x839948d560366) R9 5 40 1 41 (by decide) p10_40 u10 (by decide)
theorem frob10 : FrobClaim 41 F 10 R10 :=
  powerStepAt 41 F R9 R10 9 10 (by decide) frob9 p10_41
theorem coprime1 : FrobCoprime 41 F 1 := by
  refine ⟨coprimeStep 41 1 F R1 (encodedSized 64 1 10 0x4a49475434846a1) (encodedSized 64 1 10 0x2923606ca143547) (encoded 64 1 0x103d26e468294d) (encoded 64 1 0x1e5e572098ef238df342) (encoded 16 2 0x4577930000000000000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 41 F 2 := by
  refine ⟨coprimeStep 41 2 F R2 (encodedSized 64 1 10 0x9e4c84e2654566) (encodedSized 64 1 10 0x5e139b65310e350) (encoded 64 1 0x59519403ce89b) (encoded 64 1 0x3970000002809c00005a3681) (encoded 32 2 0x5c5001bf66401010c500000) frob2 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 41 F 5 := by
  refine ⟨coprimeStep 41 5 F R5 (encodedSized 64 1 10 0x825a2445e98759b) (encodedSized 32 1 10 0x3c1e5f2deedd4) (encoded 64 1 0x1189d4c688051f) (encoded 32 0 0x1800003ec5) (encoded 128 2 0x5c78e1639836731d60b00c07802600000) frob5 (by decide) (by decide)⟩
theorem certified : (asPoly 41 F.flat).Monic ∧ Irreducible (asPoly 41 F.flat) ∧
    (asPoly 41 F.flat).natDegree = 10 := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  apply certifyPackedFactor 41 F 10 (by decide) (by decide) (by decide) R10 frob10 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 5 at hle
  change d ∣ 10 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he5 : d = 5
  · subst d; exact coprime5
  interval_cases d <;> norm_num at *
end RepairP41Order49Line80
