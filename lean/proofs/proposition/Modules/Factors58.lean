import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor172
def F : Digits := (encodedSized 4 3 37 0x1089192612152616985)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 3 F 0 R0 := rootStep 3 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem u1 : PowerClaim 3 F R0 1 R0 := powOneStep 3 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 3 F R0 2 r1_2 := by
  exact mulStep 3 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
theorem p1_3 : PowerClaim 3 F R0 3 R1 := by
  exact mulStep 3 F r1_2 R0 R1 (Digits.leaf []) R0 6 2 1 3 (by decide) p1_2 u1 (by decide)
theorem frob1 : FrobClaim 3 F 1 R1 :=
  powerStepAt 3 F R0 R1 0 1 (by decide) frob0 p1_3
def R2 : Digits := (encodedSized 2 1 10 0x200)
theorem u2 : PowerClaim 3 F R1 1 R1 := powOneStep 3 _ _
def r2_2 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p2_2 : PowerClaim 3 F R1 2 r2_2 := by
  exact mulStep 3 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
theorem p2_3 : PowerClaim 3 F R1 3 R2 := by
  exact mulStep 3 F r2_2 R1 R2 (Digits.leaf []) R1 6 2 1 3 (by decide) p2_2 u2 (by decide)
theorem frob2 : FrobClaim 3 F 2 R2 :=
  powerStepAt 3 F R1 R2 1 2 (by decide) frob1 p2_3
def R3 : Digits := (encodedSized 2 2 28 0x8000000)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 6 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf []) R2 6 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 3 36 0xa8104a20a090412192)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 3 35 0x269a61515254512940)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 2 19 0x104410a480) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 26 0x9989921586589) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 3 34 0x80180855181896011)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 3 36 0x6a4059442aa0244294)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 35 0x180aa85a95a951a9a5) R4 7 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 3 35 0x2195619621195a4212) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 36 0x8a820a8065629a121a)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 3 36 0x9559140a986809440a)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 2 31 0x104a29910101128a) R5 7 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 3 33 0x1a15124a460105850) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 34 0x926099661655251a9)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 3 36 0x69596824a22058415a)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 3 35 0x120a08040411418686) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 3 35 0x24584a02a8a4992140) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 35 0x1869095554a1105662)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 34 0x58a116a8959050056)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 31 0x15024a0846195446) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 31 0x2219525524880888) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 36 0xa8504945196202a612)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 35 0x12914985a6a4510896)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 33 0x150aa40a8a4480912) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 3 33 0x1a8208652258691a2) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 3 36 0x6a524a08aa92598291)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 2 30 0x691a59864a0a2a2)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 35 0x1810118a89a6214996) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 2 29 0x21161419a62a620) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 36 0x508666688462810200)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 36 0x4491519a49a5694812)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 3 35 0x1649484a6462a18906) R10 7 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 3 35 0x18910105626aa15166) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 36 0x84a616624004992212)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 36 0x621921155a0a0819a4)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 35 0x19418846491841aaa8) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 3 35 0x1218a022aa6a268149) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 3 36 0x5144099221a6a91506)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 35 0x242521662659600588)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 35 0x11464086a520548451) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 34 0x6a692889681a94a19) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 36 0x5490691591a0298505)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 35 0x25a268255608069025)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 3 35 0x190509a8191094a860) R13 7 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 3 34 0x896296041540a6595) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 34 0x8a96915a884a11106)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 36 0x910625698a41aa1189)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 35 0x1815498081986a6510) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 35 0x2065445126144652a2) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 35 0x2502909a6164666a04)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 3 36 0x9205a81a6980a14092)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 2 31 0x120061004a8a269a) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 33 0x19a40564900990461) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 36 0x401a804664026a9a08)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 3 36 0x54452a644451286295)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 33 0x162205a642a480602) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 3 34 0x85161059a4624aaa8) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 34 0xa26654268622950a6)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 3 36 0x641a09655466a20400)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 35 0x1041559981986aa590) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 35 0x19666a12a01a5a4985) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 35 0x16648a446808a06859)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 3 35 0x14aa65268420015294)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 2 31 0x192a842240249a89) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 2 32 0x9a05a10610192256) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 3 36 0x999622248655682885)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 36 0x8611544845a964a5a9)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 33 0x1a4501201a06605a8) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 3 34 0xa9418258841416810) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 3 36 0x85000992a22a1aa294)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 36 0x49942a0266a4949528)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 35 0x1404a5a56004289289) R20 7 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 35 0x244968049a52264464) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 36 0x88a59091a0a608a101)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 36 0x4a98281108a96089a1)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 35 0x11969a889112442256) R21 7 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 35 0x22459aaa895881496a) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 36 0x954242552006850408)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 3 35 0x18458502a15242a91a)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 35 0x124896014195918a8a) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 3 34 0x9a2888a6a6240a486) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 3 36 0x589696012681292444)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 35 0x245455804200585659)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 35 0x166569528a0285191a) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 34 0x50409162520448644) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 36 0x8664a8188a86946551)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 36 0x441524951246a40846)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 35 0x1a9086088586540a05) R24 7 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 35 0x14a194864592421602) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 35 0x2a81aaa054428a6985)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 36 0x6a41598844925019a9)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 35 0x11289444a24848a664) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 35 0x265898925a11186264) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 35 0x2194a8a1940019aa19)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 36 0x56868121a484a82922)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 3 33 0x18a209102a8462262) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 3 34 0x904544246882094a9) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 3 36 0x6060a5a66a01866508)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 36 0x6809004a0666898051)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 33 0x112684a6146909994) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 3 34 0x98a410660aa988149) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 3 34 0x40202562a02942818)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 34 0x6a94105a06426a64a)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 35 0x1544221a9591a48591) R28 7 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 33 0x1465099156910a598) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 36 0x5a640a642aa2511021)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 36 0x50a6949645a2524919)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 2 31 0x104825621152859a) R29 7 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 3 33 0x144956aa120682602) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 3 35 0x2829969600a299a891)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 36 0x564461180892446465)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 35 0x1a0885681242006988) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 35 0x1992801a28922608a4) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 3 34 0x84828865652592980)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 35 0x2401018902209a9809)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 3 33 0x19520954626014614) R31 7 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 3 33 0x125064920a2a4a805) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 36 0x851850921529909940)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 36 0x805409101821696908)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 2 31 0x114918884860a264) R32 7 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 3 33 0x1248596a565620980) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 3 34 0x89965a92448666266)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 3 36 0x945155a4456582a518)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 35 0x119940048522294594) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 35 0x19461544662241a005) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 3 36 0xaa56206a55948088a0)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 3 35 0x2a0148a46a15068895)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 2 31 0x128a060a88020560) R34 7 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 2 32 0x59a945a988458026) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (Digits.leaf [0, 1])
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 3 36 0x504100459945081586)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 35 0x188929886004994025) R35 7 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 3 35 0x250442845015605868) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 3 34 0x89a60826261904241) (Digits.leaf [2]) (encoded 2 3 0x200440449) (encoded 4 3 0x221800088844000000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 3 36 0x96811991009a9844a8) (encoded 4 1 0x25406) (encoded 4 3 0x4a555f795a2b99adaa805) (Digits.leaf [0, 0, 1]) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 2 28 0x40000000000008) (encodedSized 4 3 36 0xa851aa560506009a20) (encoded 4 2 0x2a8a6896980166) (encoded 16 3 0x21342444665977988a9899aab7d9cccacbaca98978677636343232221111) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 3 36 0xa8104a20a09041219a) (encodedSized 4 3 35 0x254114a95909250262) (encoded 4 3 0x495002912160894a4) (encoded 8 4 0x1040000000010000002243059308008008218453011400000) (encoded 8 4 0xa44800028d20a30168101002880000100128004000000000a449) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 3 F 6 := by
  refine ⟨coprimeStep 3 6 F R6 (encodedSized 4 3 36 0x8a820a8065629a1216) (encodedSized 4 3 36 0x5954628691a150504a) (encoded 4 3 0x28801655951019a610) (encoded 4 3 0x105000000200419254000) (encoded 8 4 0x20904486ca2c2893a94908500aa3241052600280400000001251) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 3 F 9 := by
  refine ⟨coprimeStep 3 9 F R9 (encodedSized 4 3 36 0xa8504945196202a61a) (encodedSized 4 3 34 0x9841591a4a2842165) (encoded 4 3 0x11665029a81852851) (encoded 8 3 0x8200201240002140080010089000048000000200000000) (encoded 8 4 0x14ca0000890480182200012212000000c92018c1248041442288) frob9 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 3 F 12 := by
  refine ⟨coprimeStep 3 12 F R12 (encodedSized 4 3 36 0x84a61662400499221a) (encodedSized 4 3 35 0x128255014195069049) (encoded 4 3 0x8864a210494192489) (encoded 8 4 0x20000406104112c804960a0d92ca8194512804104000c1000) (encoded 4 4 0x44a0423020000020400010000000004014) frob12 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 3 F 18 := by
  refine ⟨coprimeStep 3 18 F R18 (encodedSized 4 3 34 0xa26654268622950a2) (encodedSized 4 3 36 0x9528106152a29889a8) (encoded 4 3 0x11065a1142aa652aa) (encoded 4 2 0x12a141226917b001) (encoded 8 4 0x145251a48060421b88b91285060a218000060400000000000000) frob18 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 36 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 36 (by decide) (by decide) (by decide) R36 frob36 (by rfl)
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
end Factor172

namespace Factor173
def F : Digits := (encodedSized 8 4 77 0x145081a2c92647246a14484631009139009046902026d281261350061b)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 7 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 7 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 7 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 2 2 26 0x2000000)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 7 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 7 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf []) R1 7 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 4 76 0x9184591136a249330a2c040a80351068c51c6198536a172281c2a448b)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 2 3 51 0x4000000000000)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (Digits.leaf []) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 4 76 0x6e111c0800cb29b8d28cb2a345911b0494082136cc64b421900302448)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 25 0x16e30812d94418da218) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x34a14a32a40c40930a4) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 4 76 0x4d249b2a10a48637120038a229c8e12a04ca45b2484533186988a34e0)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 4 76 0x4988c92416a371365b9024984cc28389a0e228971889345970044c4cb)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 4 75 0x448d46c16c89228488e10096cb10b52285b08b11311370928a65489a) R3 8 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 4 76 0x40012360c0805241212c34140c421b6a388200964c21120c89c698514)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 4 75 0x1020d344952210a25461342081a4080c29142d01181104a2108219098) R3 8 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 4 75 0xd48db4192a07146a10508006444004d882186280464a65370985021c) R3 8 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 4 76 0x2240548a16e048b6db0e24120628080900822e344c89a0043220a0681)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 4 74 0xa70362132409c0c804c0220226cb86425422469260108460481b612)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 4 75 0x12062170a05c29c62129188320b0d890330a4e37093020544540a0881) R4 8 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 4 75 0x4c2610508dc68c8d98e40144e02122e28520994da64280a0d89012da)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 4 71 0x503110dc29844c51a5104100e04184d131a32031b4914d946344c) R4 8 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 4 74 0x1180a50a61c2084c40c880168b8d02908e40614025018a430129851b) R4 8 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 4 76 0x8448c02628034106e290388205b22300386300245488b883249051641)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 4 76 0x49b09a7127046c961031a6948012602920e38db08051b708419808114)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 4 75 0x5929b2424038606dc4c12012da8890c80800542946034d97042210d4) R5 8 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 4 76 0x66350c42131940931c88c8e18988a030b4a42c30896110094a0619824)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 4 75 0x1024228584d92115084208c109a2946110a16e44db2490e442388a684) R5 8 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 4 75 0xc34044980520024c38d972224b0900016d490c1032c34e171c083891) R5 8 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 4 76 0x5198c482281b0448ca00c3188d10db60a6d885b4620e088c614288404)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 4 76 0x64312200340b65a45141324492348041348420446348b89364a06309a)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 4 75 0x4b7092480438cc8548095137028e004b6e46a33186e32420c206410b) R6 8 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 4 76 0x4a46c84125136528433030414cb20268a68832482150b0018d44a025b)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 4 75 0x11911c04300230c88225a01810c2c428b89b51412046461a29071284a) R6 8 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 4 75 0xe291370921c9025040848d80818d46248591192986a405048841c81b) R6 8 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 4 76 0x8624da2218e105c0220622630848484838614e091405a2e3452250460)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 4 75 0xe46110426a405b2c012491362029891352240a4d40896cb45b4940a2)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 4 75 0x11b29a49c6e42d05021092c168051481329369b6118598a12c12614a3) R7 8 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 4 76 0x2984146a38498444424c94086982d232440885324c10429a8508d9204)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 4 73 0x431b69c90402400c4cc80b6403012128c24dc49c6c86db48b90a850) R7 8 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 4 75 0xa241a0626a10014c020365a8918d49192e10593217148812025130c2) R7 8 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 4 75 0xe300b6e40e24da8123113032840190ca0c429440485b8e108c2c3680)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 4 76 0x30a0080d24900844938dc28301161340a0cc60b2916208e14d80d9694)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 4 75 0x4828262330c6044d061b84b64a31361a8c04d106424405024a024922) R8 8 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 4 76 0x6e331b61b2cc2a24d801a4c90a28236a19112136c204a4e2058601254)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 4 75 0x488936e240311b69a9096432930120822c12806db6a10d144391b924) R8 8 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 4 75 0x8a0590c28c18826207005114a225371872228c6a07236542440498d0) R8 8 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 4 75 0x9410346200c01a2048a22d06d06445041110e030a7118244c02d4722)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 4 76 0x2108248e04e34c051b9098c36580818da6c372225a88c2525004614c4)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 4 73 0x42e168065890341229c8520092908928dc09b20221868281984065a) R9 8 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 4 76 0x8530a12830c38da6d81038007100198e309a0048830d48cb69a859288)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 4 75 0x5a29465a90051892088b0c265285a2037006814c24d288b7016190ca) R9 8 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 4 74 0x1004b8e268944391b6596406c82128102846220db8a490b22371c249) R9 8 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 4 76 0x30401b4d08082e06422d04088c225148c8c05210d96e39094a12db20b)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 4 76 0x7198e125a1102440186214426c380269a04c5094042406d470272224c)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 4 73 0x404c81306391b00080c4a44db0144c26d490444361081a2028a4880) R10 8 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 4 75 0x9c44845206465401812322109b0d23206d08a06c260468b10010c10c)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 4 75 0x10b0546138846a330151a05904a49350472241a08b4182d8461904204) R10 8 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 4 73 0x450881029c90928b0e244164a2c46da0e30c84a18c26e34db8010a0) R10 8 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 4 75 0x11a2947002608d909b8514226cb4610da2107030c18a04e400c31a4c1)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 4 76 0x2092898cb49424a06348089100a65b8620a252180c4c32136a1084881)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 4 75 0x4b9188d98c40126537084c332029328a6536401214c052420c648289) R11 8 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 4 76 0x5112da10a5180223244116c024a2e18ca6429234e04da86345165024b)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 4 75 0x584e388b01229288090331a0424cc4482d328169b85a2484d868b911) R11 8 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 4 75 0x980140494db2c908931a6235136c904a32172106249930085b054649) R11 8 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 4 75 0xc91116c49005236588581126810c160344b6db71320169085951b222)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 4 76 0x50b20c81991a0d049a82025b91085a0d29032d86a26d91221086516c0)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 4 73 0x14085104c92cc0d460a22025b51a4146931000a32c491304a2c44da) R12 8 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 4 76 0x51b6224510828938844826d26594100c870884284b6506846c0441090)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 4 75 0x1188220cb6106cc8e46932e18a048b10004264b001104322711488008) R12 8 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 4 74 0x196e121040c2d96a308390241a06200c40b6940832522608e0081101) R12 8 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 4 76 0x2c18046c168b10311c88849a4c060392185165190c28061044a0d9909)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 4 75 0xda31190181920c4dc4434525186d30a250200949c30c860449261322)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 4 73 0x46934094a221b8613016942cc80320b41b88140a7108c348b800704) R13 8 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 4 76 0x4d90c88a48136e02c32d84dc11a8812e20110007198432a2022311808)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 4 73 0x40888130018c901a6cc2e46a004a4a18e280b28101291b0d2103893) R13 8 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 4 74 0xc0db0614120e031b2138438416d10d35128409032e30c80c3613863) R13 8 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 4 76 0x45000362349c8039220820da8592c82020886944117134c431a041040)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 4 76 0x2548c268a7246601120884cb44490c7203098d36886488a24e23234e4)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 4 75 0x6030a1144e14944d211a0e120489b6130e00891142112136ca250814) R14 8 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 4 76 0x6592092904204ca2488ca44c4a150325020b64060229a2805122a3003)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 4 75 0x4449350081a2532d110b21a0c44da31244b6188a002409a24b322499) R14 8 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 4 75 0xe06e108a4c361a05c6ca0214849128d30e18c82996cb0c069b48c281) R14 8 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 4 76 0x24022405a0947046608426226813014ca7148914504509224d969c44b)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 4 75 0x546438c43212c801a12000869884891968b2820c326304009b0402a4)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 4 75 0x10b8536e26600008808cb0d829945b44081b44c92191824430a312042) R15 8 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 4 76 0x90b88804351a1236d465a08868469985261a2c86c181b28051c4c224a)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 4 73 0x14a18d92533102127048610524526c20538d005b20b0e36a37210e3) R15 8 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 4 75 0xcc08130b4524206200982e148964130a8518930d86448e02612532e4) R15 8 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 4 76 0x81920a0940888640496d28d165922224110326489b0d070a60948a440)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 4 73 0x48a30000c80492834490106003084040ca4190d191885830a0838da)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 4 75 0x406586da00425901045202060961420c71b88b2cc80020441c220054) R16 8 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 4 73 0x10ca6986196598811248814920a428481984c41a5126d326428b049)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 4 69 0x10616c80ca4044239218924d891c91a65a652659063053458709) R16 8 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 4 72 0x32050948908968351025b2002988496db8a10d020c1184ca25c451) R16 8 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 4 76 0x51251864b49905b00084341c88169450320026064291489b10b92150c)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 4 76 0x50c4214d11046a145b8486dc6e06e23002e28d94928144c141a31301c)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 4 75 0x5a85060165448030072128a88070351184126408a0410914040140d2) R17 8 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 4 76 0x9126030144a05180522e361371a40982340c09c6589146d38a4312314)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 4 75 0x11871000951b7224221140010e46498c109b8934c4651023440220804) R17 8 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 4 75 0x612048d84c44184828626d464069c4c88d18942a448a6cc00369c10a) R17 8 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 4 76 0x4408d34920d05046992893248cc10469465b8a02038618c88087110e1)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 4 76 0x4196584a36140020a31230086926808e411405989461324371b248059)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 4 75 0x11c0c14a046109c11909b3219145188c372212261c85b292200452900) R18 8 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 4 76 0x2a00134248c32a30a00c28984914c12a005c2a090c91a1005128cb00a)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 4 75 0x11425c29848c4936526a30448d928390909440109b714800402810813) R18 8 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 4 75 0xa368425048b0210d34c38248412d209911b8811036a168c7084c8084) R18 8 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 4 76 0x5108594e02935085142080dc49a8594d12414c20531028da2810c2089)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 4 76 0x52005c2836cc05840442191344a4d19234507028c28502d37220e110c)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 4 75 0x1082a311810c70b2a260468024c44381005861c71c40a89a01325a644) R19 8 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 4 75 0x6044c3009198e08cc02082000188841a92481b08c4d06e088426185a)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 4 75 0x11a52245b8da0147015128888e34da68169c4430e22cb4116a4311693) R19 8 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 4 74 0x104610a106480a8916c181822171a8824d168c6098d32d16d981125a) R19 8 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 4 76 0x4d448a65060470809329131b8186da01820441968b6140a451072230c)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 4 76 0x51a6d84608c14a465190b4998d182024884360a0a365a0597242880d4)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 4 75 0x11c45b71330c2414a42132e225985269944c0994021138d01020a42cc) R20 8 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 4 76 0x40b3140922000820596cb48c8190190c068a1204c38634612084214e1)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 4 75 0x11b0c365c8e010b89320a0db8d94221116c07204126a01140a06a3860) R20 8 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 4 75 0x10264042330c4a341872400120a8638a46142926d428c0d36d3440864) R20 8 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 4 76 0x71209491406051c28b1112991245136cb4232ca42368a8d451811a6dc)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 4 76 0x69830401311a70c3028e028988148890351c6c305961b89a64b900119)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 4 75 0x1202526a22d86c905c66144411c21c8a206240c4534c885488164c8c0) R21 8 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 4 76 0x32405a28c84a40271308405c70a80a2980e208a2d32894094c80536a4)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 4 75 0x12009b6a48cb09901a21251a2647009191090ca5140e489901b85b604) R21 8 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 4 75 0x9181229408a0c88928622992034404640d128a60a52350a69b4a3604) R21 8 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 4 75 0x9821012441c28886490968926466431a41a48a2cb2987114a3619464)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 4 76 0x91b2588dc48448360280084200c62328b8e211c2da104481444651423)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 4 75 0x10a0592935086dc21960b2128c08628540594185216944d93104634a1) R22 8 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 4 76 0x28b2440e488b4d902220b09b6489102e04c924465391b801642620450)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 4 75 0x446512600104448814494541028224a44142204d10492db82149870b) R22 8 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 4 75 0xe20634117022d24d48d490048801111a4540226233242ca68a86128a) R22 8 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 4 76 0x44b2cc6a04920410646a082180b00a2200c24d47200d064a6db89c8a4)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 4 76 0x2d341c10b0a325c4188844824908c35044240c20517022988a1020243)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 4 73 0x48980590e00981140926593140084a46640916804d449a1193084d9) R23 8 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 4 76 0x8638902883114995104530d20930c169c50a2581124d94d2618820319)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 4 75 0x6484991b10131a68b84305a8826035046888840004d1012118111659) R23 8 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 4 74 0x1b5140cc8530d088128264931821a40121949a08b05260c491041420) R23 8 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 4 75 0xa441168161800051b8530e40240a381229b2c86188997188188e0108)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 4 75 0x9189a08b6005110cc41280921c8588546128c07243184090e049a4d3)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 4 75 0x10c45345224a05b8985134402d00c845a4140434036dc3202d8299521) R24 8 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 4 76 0x4c18e44420e00088620da84248b68a6044dc2a485088a60a0e269c84b)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 4 73 0x412384220361251211949a88b6cb06008a9103208ca49489a824282) R24 8 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 4 75 0x10129112329229b2622934e012225a61100b88400946109121064410c) R24 8 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 4 76 0x4640136c12912906a10c440c6c94200411007090db20b8a40020124a3)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 4 76 0x2d040b4238e19130486848d92540c30e46546438540508110e290b323)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 4 73 0x46842438928092528214d38ca61a4e40220a36504dc3016e311c85c) R25 8 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 4 75 0xca9208cb0d30c81044e231b0122428930420a40d44d46e12e2242210)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 4 75 0x6461461304c6404c94e48904a005a6520184c04026820c48d104250b) R25 8 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 4 73 0x14114d84a409c8d44e42626a38db8006080c34880d984c12369429c) R25 8 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 4 76 0x44a0c246328b2984900508d01184032806618d821828924b2492124a4)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 4 76 0x8818645235044a011c8c389b2894440492236c00828433201224e280b)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 4 75 0x10960a08a30b51a45a6542c285c4a48e20238809227134c98642028a2) R26 8 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 4 76 0x50a85a5030c226484144812344911991c80031864864b2e0501041101)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 4 75 0x605038926cb84a9240e084c05c1230846996c884931964a4906038c9) R26 8 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 4 75 0x11144850082290849160451c8492132028a1421709240283261863493) R26 8 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 4 74 0x210d40e40630545011038934cc6524a228c89a2211230d3903494314)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 4 76 0x6d965b24c4833226e180890422311240a0030a46c989165011a3240c0)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 4 75 0x10c6d91144a46021204184906a08442148e152269165088351c041252) R27 8 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 4 76 0x4d06408e468109b0518080e001345020a28c84b8222a081389c0822a3)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 4 75 0x10301a4d211a3220cc2d221a6613228c901a0c30808d00194899102dc) R27 8 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 4 75 0x1002a11202444944894ca6c44d20040890029090942210c26d891b649) R27 8 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 4 76 0x42204852081891421a29c0936a04ca6034103034946d044189a4014c0)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 4 76 0x4e40483245246406da84b8e42142e108b2240d385a61430b522048402)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 4 71 0x4b0922c48502232e16ca48128981421486331308024b64b69a6e3) R28 8 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 4 76 0x6c08db86001a4d152204485241225009030b11b6896848ca4630d0810)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 4 75 0x1234128c228988885b45c2642d19018d08542902434083242cc01c69b) R28 8 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 4 73 0x230b2434998c01210234d060848a0a365826011c902013318264648) R28 8 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 4 73 0x38dc6da8dc45808c2232ca8410a011145b65181325b00950b493518)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 4 75 0xd364c81429a1012c326404811868c4620d429c2c844071088a6a4899)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 4 75 0x11340c08c28304a00a01c8d14208822e44a329b92384868124008880b) R29 8 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 4 76 0x60370a05c28b90b2a446044a2da61b0e40a00105201214494032c004b)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 4 73 0x481b69330c22186190165948364131a50b0e00dc8d8682291014821) R29 8 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 4 75 0x584418d21100846884e10940246181180222900a10d32d921829b660) R29 8 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 4 76 0x2cb4615100982014922180532502116200e22d26084d88db2db25b102)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 4 76 0x9026120244a34940e18db64c8138a211268112322060b6d040a70c294)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 4 69 0x42d36c04a330046011308c51348c69b62330922304c054648822) R30 8 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 4 76 0x8c811b4e48c025202380849221b4412888138196c284840284c0d9513)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 4 75 0x4089165352401832071c11a62200b81a2e10a48838cb72224030c411) R30 8 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 4 72 0x45c0492cc50a81c4e325a4246d04206d28e485c48365b6d901a051) R30 8 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (encodedSized 8 4 76 0x3026a402060c04a10960a44889b0d044444924825340984929c85b11c)
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 4 76 0x64866381c44106371840044264842321b65a2023044510146904e12e4)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 4 75 0x6251425905b2db6580900e42214498922a041b40c60c0008d32a3910) R31 8 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 4 76 0x20b28945389b28c8616a172170488b72330469064a68b70c2da89a314)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 4 75 0x11a48a81b88a69b49248844971b3149037098c19216d82c341325344c) R31 8 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 4 75 0x4c64241c51b12350b6234dc4e18db2ca26026285381081c48840b263) R31 8 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
def R33 : Digits := (encodedSized 8 4 76 0x3140234cb8d84c82cb00365250290a6d369170885c11181000349a60c)
theorem u33 : PowerClaim 5 F R32 1 R32 := powOneStep 5 _ _
def r33_2 : Digits := (encodedSized 8 4 75 0xd80c24224d240b8124a250c61945a2528424d891084331b80904a2c2)
theorem p33_2 : PowerClaim 5 F R32 2 r33_2 := by
  exact mulStep 5 F R32 R32 r33_2 (encodedSized 8 4 75 0x4b0a42215198884c40041242906d230088401c89b281884523614443) R32 8 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 8 4 76 0x8520928d089370b2d265180124c8cc51285232180226428b88952070b)
theorem p33_4 : PowerClaim 5 F R32 4 r33_4 := by
  exact mulStep 5 F r33_2 r33_2 r33_4 (encodedSized 8 4 73 0x40144126226422cb09230124c69c1222504480dc2214e382426300a) R32 8 2 2 4 (by decide) p33_2 p33_2 (by decide)
theorem p33_5 : PowerClaim 5 F R32 5 R33 := by
  exact mulStep 5 F r33_4 R32 R33 (encodedSized 8 4 75 0x1247132496814d209309c44146025031202031b00280a65a084261119) R32 8 4 1 5 (by decide) p33_4 u33 (by decide)
theorem frob33 : FrobClaim 5 F 33 R33 :=
  powerStepAt 5 F R32 R33 32 33 (by decide) frob32 p33_5
def R34 : Digits := (encodedSized 8 4 76 0x2902036836e170a0db0d96434645132448cb65c2c30086904800638c1)
theorem u34 : PowerClaim 5 F R33 1 R33 := powOneStep 5 _ _
def r34_2 : Digits := (encodedSized 8 4 76 0x7116c431b6424514e40924d92800080c46c16888220e468b0c846085c)
theorem p34_2 : PowerClaim 5 F R33 2 r34_2 := by
  exact mulStep 5 F R33 R33 r34_2 (encodedSized 8 4 75 0x4a4c30d84094412d824a6e051465b32472244b6128148d12084d950c) R33 8 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 8 4 76 0x69391c2806897115092104092187118c06c96ca71b00c71051851b048)
theorem p34_4 : PowerClaim 5 F R33 4 r34_4 := by
  exact mulStep 5 F r34_2 r34_2 r34_4 (encodedSized 8 4 75 0x10a8c81218437196dc04c85289c64a00a2d02d165b0614920187142e2) R33 8 2 2 4 (by decide) p34_2 p34_2 (by decide)
theorem p34_5 : PowerClaim 5 F R33 5 R34 := by
  exact mulStep 5 F r34_4 R33 R34 (encodedSized 8 4 75 0xda8846d32440932030504d128b2a220a8508046d94102e08da90a503) R33 8 4 1 5 (by decide) p34_4 u34 (by decide)
theorem frob34 : FrobClaim 5 F 34 R34 :=
  powerStepAt 5 F R33 R34 33 34 (by decide) frob33 p34_5
def R35 : Digits := (encodedSized 8 4 76 0x4d980a4c96646c240c11040884b8e005086269200b2d105332229061b)
theorem u35 : PowerClaim 5 F R34 1 R34 := powOneStep 5 _ _
def r35_2 : Digits := (encodedSized 8 4 76 0x2d260c2da2cc6446040e42218803094a480b91c49040411480005a8c3)
theorem p35_2 : PowerClaim 5 F R34 2 r35_2 := by
  exact mulStep 5 F R34 R34 r35_2 (encodedSized 8 4 75 0x536c22144888588206db6c16492035046984e17188104e001a0e20a1) R34 8 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 8 4 72 0x8994cc65150845209b4e251448091889a21068b00370c2cb45190c)
theorem p35_4 : PowerClaim 5 F R34 4 r35_4 := by
  exact mulStep 5 F r35_2 r35_2 r35_4 (encodedSized 8 4 75 0x644422ca8c20984a32e34881111106d05092e44030e00e44820da018) R34 8 2 2 4 (by decide) p35_2 p35_2 (by decide)
theorem p35_5 : PowerClaim 5 F R34 5 R35 := by
  exact mulStep 5 F r35_4 R34 R35 (encodedSized 8 4 71 0x11250980185b2dc68c8215234e045211264b8422e38d88536d40e2) R34 8 4 1 5 (by decide) p35_4 u35 (by decide)
theorem frob35 : FrobClaim 5 F 35 R35 :=
  powerStepAt 5 F R34 R35 34 35 (by decide) frob34 p35_5
def R36 : Digits := (encodedSized 8 4 76 0x2e031841408904c2636142d100b6a46c44594548203088502ca04b082)
theorem u36 : PowerClaim 5 F R35 1 R35 := powOneStep 5 _ _
def r36_2 : Digits := (encodedSized 8 4 76 0x4913224db6925125046a22244d12932e262191c6ca7120919180d14d8)
theorem p36_2 : PowerClaim 5 F R35 2 r36_2 := by
  exact mulStep 5 F R35 R35 r36_2 (encodedSized 8 4 75 0x12442170b0440612192920446e12e38a430a4588e34486084d2013813) R35 8 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 8 4 76 0x2406a428901468a61a00070108020c8582082501184036d1024241323)
theorem p36_4 : PowerClaim 5 F R35 4 r36_4 := by
  exact mulStep 5 F r36_2 r36_2 r36_4 (encodedSized 8 4 75 0x1036da0e029a2a028b1032006a36d12d405984a81105372145408469c) R35 8 2 2 4 (by decide) p36_2 p36_2 (by decide)
theorem p36_5 : PowerClaim 5 F R35 5 R36 := by
  exact mulStep 5 F r36_4 R35 R36 (encodedSized 8 4 75 0x8a08928a4890592136098c228222180a4832e204400965b2438c465c) R35 8 4 1 5 (by decide) p36_4 u36 (by decide)
theorem frob36 : FrobClaim 5 F 36 R36 :=
  powerStepAt 5 F R35 R36 35 36 (by decide) frob35 p36_5
def R37 : Digits := (encodedSized 8 4 76 0x50885b89b6820947145090cb6dc0914040c39028944d82c98613006c4)
theorem u37 : PowerClaim 5 F R36 1 R36 := powOneStep 5 _ _
def r37_2 : Digits := (encodedSized 8 4 76 0x69191140205c28a00b4547104c40d10ca12390a2916c425110350204b)
theorem p37_2 : PowerClaim 5 F R36 2 r37_2 := by
  exact mulStep 5 F R36 R36 r37_2 (encodedSized 8 4 75 0x634cb4c826326469408b29201384985108b49922128c90141221a0ca) R36 8 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 8 4 76 0x4122004a311901825b00151464369b20861a66209360291922329a092)
theorem p37_4 : PowerClaim 5 F R36 4 r37_4 := by
  exact mulStep 5 F r37_2 r37_2 r37_4 (encodedSized 8 4 75 0x12489081148b2a34824c149a01c8d30144143201132a244a6d0514864) R36 8 2 2 4 (by decide) p37_2 p37_2 (by decide)
theorem p37_5 : PowerClaim 5 F R36 5 R37 := by
  exact mulStep 5 F r37_4 R36 R37 (encodedSized 8 4 75 0x9485144310c84022069c80308045260110a6622832812d100a288098) R36 8 4 1 5 (by decide) p37_4 u37 (by decide)
theorem frob37 : FrobClaim 5 F 37 R37 :=
  powerStepAt 5 F R36 R37 36 37 (by decide) frob36 p37_5
def R38 : Digits := (encodedSized 8 4 76 0x61348b5082da0a00412230202c36d891a71a44349c7040e240a88008c)
theorem u38 : PowerClaim 5 F R37 1 R37 := powOneStep 5 _ _
def r38_2 : Digits := (encodedSized 8 4 76 0x2447086480e381b4e029809330840b60051928361188271b490864899)
theorem p38_2 : PowerClaim 5 F R37 2 r38_2 := by
  exact mulStep 5 F R37 R37 r38_2 (encodedSized 8 4 75 0x1184a29024820d32125128c90580d84044d16c37092642a10644d1020) R37 8 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 8 4 76 0x2046c22c20243010c068202010b6d45080c05183236947010a0619012)
theorem p38_4 : PowerClaim 5 F R37 4 r38_4 := by
  exact mulStep 5 F r38_2 r38_2 r38_4 (encodedSized 8 4 75 0x4028212389229980270409b85841240810a2e180c24c8e4810244243) R37 8 2 2 4 (by decide) p38_2 p38_2 (by decide)
theorem p38_5 : PowerClaim 5 F R37 5 R38 := by
  exact mulStep 5 F r38_4 R37 R38 (encodedSized 8 4 75 0x8420c0542c930c0597214149014c868b9045199128596418504d088b) R37 8 4 1 5 (by decide) p38_4 u38 (by decide)
theorem frob38 : FrobClaim 5 F 38 R38 :=
  powerStepAt 5 F R37 R38 37 38 (by decide) frob37 p38_5
def R39 : Digits := (encodedSized 8 4 76 0x49929c01892130944a8118c36c96c17218140a02c230a8a12d22d9683)
theorem u39 : PowerClaim 5 F R38 1 R38 := powOneStep 5 _ _
def r39_2 : Digits := (encodedSized 8 4 76 0x6e10508888230433018006d36242c18c32128538534200180c4303462)
theorem p39_2 : PowerClaim 5 F R38 2 r39_2 := by
  exact mulStep 5 F R38 R38 r39_2 (encodedSized 8 4 75 0x1140e44a32c22448db2e130a49840b0512d386241c21a0524c3843883) R38 8 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 8 4 76 0x5146824840d02cb00b1001088636a161370166321b441924882648460)
theorem p39_4 : PowerClaim 5 F R38 4 r39_4 := by
  exact mulStep 5 F r39_2 r39_2 r39_4 (encodedSized 8 4 75 0x10480c6494cb65266105a6d925a1114a40c470a72044b9124a121c68b) R38 8 2 2 4 (by decide) p39_2 p39_2 (by decide)
theorem p39_5 : PowerClaim 5 F R38 5 R39 := by
  exact mulStep 5 F r39_4 R38 R39 (encodedSized 8 4 75 0x442d930429b8c345244910864c66321b66144229231030470051b11c) R38 8 4 1 5 (by decide) p39_4 u39 (by decide)
theorem frob39 : FrobClaim 5 F 39 R39 :=
  powerStepAt 5 F R38 R39 38 39 (by decide) frob38 p39_5
def R40 : Digits := (encodedSized 8 4 76 0x2d48987113244d40118142cc01a0122c42d84c06630d182191a48a062)
theorem u40 : PowerClaim 5 F R39 1 R39 := powOneStep 5 _ _
def r40_2 : Digits := (encodedSized 8 4 75 0xd400a04830830168c06210411981469080881092000b20930284c914)
theorem p40_2 : PowerClaim 5 F R39 2 r40_2 := by
  exact mulStep 5 F R39 R39 r40_2 (encodedSized 8 4 75 0x10288281b05a88860c0505180010a42d865369a08830b090491483608) R39 8 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 8 4 75 0xca8c041c88170a2da41828c2a24e440804b8e488352460a064400101)
theorem p40_4 : PowerClaim 5 F R39 4 r40_4 := by
  exact mulStep 5 F r40_2 r40_2 r40_4 (encodedSized 8 4 73 0x48530d88140e00102c208120a62290c3194c88595100919194da890) R39 8 2 2 4 (by decide) p40_2 p40_2 (by decide)
theorem p40_5 : PowerClaim 5 F R39 5 R40 := by
  exact mulStep 5 F r40_4 R39 R40 (encodedSized 8 4 74 0x945a62320c00b4406134130638c870902060b5246cb218882009642) R39 8 4 1 5 (by decide) p40_4 u40 (by decide)
theorem frob40 : FrobClaim 5 F 40 R40 :=
  powerStepAt 5 F R39 R40 39 40 (by decide) frob39 p40_5
def R41 : Digits := (encodedSized 8 4 76 0x80881c24105c6cc0612602da05b4d480266091220861a6d94d3924619)
theorem u41 : PowerClaim 5 F R40 1 R40 := powOneStep 5 _ _
def r41_2 : Digits := (encodedSized 8 4 75 0x917080c108a1188538990e20c94880180dc0617036cb72128429a899)
theorem p41_2 : PowerClaim 5 F R40 2 r41_2 := by
  exact mulStep 5 F R40 R40 r41_2 (encodedSized 8 4 75 0x642912228522024616c94e12595146848922e38ca492449519283241) R40 8 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 8 4 74 0x144123112502842e28ca0624047090994d08e432348a10365a800908)
theorem p41_4 : PowerClaim 5 F R40 4 r41_4 := by
  exact mulStep 5 F r41_2 r41_2 r41_4 (encodedSized 8 4 73 0x410049124c29470442464b3094511120a40dc45c91000830191101a) R40 8 2 2 4 (by decide) p41_2 p41_2 (by decide)
theorem p41_5 : PowerClaim 5 F R40 5 R41 := by
  exact mulStep 5 F r41_4 R40 R41 (encodedSized 8 4 73 0x232189888110200946209945811a4e07129224841022a291a100503) R40 8 4 1 5 (by decide) p41_4 u41 (by decide)
theorem frob41 : FrobClaim 5 F 41 R41 :=
  powerStepAt 5 F R40 R41 40 41 (by decide) frob40 p41_5
def R42 : Digits := (encodedSized 8 4 76 0x6d96012628ca42010b85c82220200484192442448331c02452045969c)
theorem u42 : PowerClaim 5 F R41 1 R41 := powOneStep 5 _ _
def r42_2 : Digits := (encodedSized 8 4 76 0x2538d98db3020e421345966044b8e400805371070a0645130140cc493)
theorem p42_2 : PowerClaim 5 F R41 2 r42_2 := by
  exact mulStep 5 F R41 R41 r42_2 (encodedSized 8 4 75 0x5960a0c80a404361a0211196c86998a064309a6e102271362401a091) R41 8 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 8 4 74 0x2380412170a08901c4184d96ca50891a52470220b4044c4718484083)
theorem p42_4 : PowerClaim 5 F R41 4 r42_4 := by
  exact mulStep 5 F r42_2 r42_2 r42_4 (encodedSized 8 4 75 0x441098e34008240cb6904508807096106c34c28812cc4994026e0452) R41 8 2 2 4 (by decide) p42_2 p42_2 (by decide)
theorem p42_5 : PowerClaim 5 F R41 5 R42 := by
  exact mulStep 5 F r42_4 R41 R42 (encodedSized 8 4 73 0x111864981180c8a07216d24905128504a410a3110cb0812c4051063) R41 8 4 1 5 (by decide) p42_4 u42 (by decide)
theorem frob42 : FrobClaim 5 F 42 R42 :=
  powerStepAt 5 F R41 R42 41 42 (by decide) frob41 p42_5
def R43 : Digits := (encodedSized 8 4 76 0x82345851c4540c34896a36d98631086c08ca8904c451880081a2a28d1)
theorem u43 : PowerClaim 5 F R42 1 R42 := powOneStep 5 _ _
def r43_2 : Digits := (encodedSized 8 4 76 0x5214e28db28c2cb45c0232d38d10180e46441120492528196ca311652)
theorem p43_2 : PowerClaim 5 F R42 2 r43_2 := by
  exact mulStep 5 F R42 R42 r43_2 (encodedSized 8 4 75 0x10301028365a9206e44e44d322242204225c24089490000409a8d128b) R42 8 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 8 4 76 0x66311c81c48210c2e331a0c36598d16242dc2e38db6e188406345a624)
theorem p43_4 : PowerClaim 5 F R42 4 r43_4 := by
  exact mulStep 5 F r43_2 r43_2 r43_4 (encodedSized 8 4 75 0x11a28c0a122484a80928b86384921b05b7103204dc22300970029c6d8) R42 8 2 2 4 (by decide) p43_2 p43_2 (by decide)
theorem p43_5 : PowerClaim 5 F R42 5 R43 := by
  exact mulStep 5 F r43_4 R42 R43 (encodedSized 8 4 75 0x1223212592cb4a40c33121204ca2188140c80026e431140124c0a1890) R42 8 4 1 5 (by decide) p43_4 u43 (by decide)
theorem frob43 : FrobClaim 5 F 43 R43 :=
  powerStepAt 5 F R42 R43 42 43 (by decide) frob42 p43_5
def R44 : Digits := (encodedSized 8 4 76 0x64440a46248312221112421c8c904870241b6dc02050886031a919060)
theorem u44 : PowerClaim 5 F R43 1 R43 := powOneStep 5 _ _
def r44_2 : Digits := (encodedSized 8 4 76 0x80800c4248c945b6c98136d024140451a40265911109880361b6a261a)
theorem p44_2 : PowerClaim 5 F R43 2 r44_2 := by
  exact mulStep 5 F R43 R43 r44_2 (encodedSized 8 4 75 0x588d86412c460225c6896880c9841703018488411094860448688063) R43 8 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 8 4 76 0x46350404085031b89388b9084d84d16a00c22cc88c2893112492c8058)
theorem p44_4 : PowerClaim 5 F R43 4 r44_4 := by
  exact mulStep 5 F r44_2 r44_2 r44_4 (encodedSized 8 4 75 0x596c20cc6d96833238da8516d40821118d02cb2c904990864204a043) R43 8 2 2 4 (by decide) p44_2 p44_2 (by decide)
theorem p44_5 : PowerClaim 5 F R43 5 R44 := by
  exact mulStep 5 F r44_4 R43 R44 (encodedSized 8 4 75 0xd870b51941984a9245044cc5026528d28e185372440a05b2d8882718) R43 8 4 1 5 (by decide) p44_4 u44 (by decide)
theorem frob44 : FrobClaim 5 F 44 R44 :=
  powerStepAt 5 F R43 R44 43 44 (by decide) frob43 p44_5
def R45 : Digits := (encodedSized 8 4 76 0x69044b8d00d80c26604801000c19130016146246622841028c1491640)
theorem u45 : PowerClaim 5 F R44 1 R44 := powOneStep 5 _ _
def r45_2 : Digits := (encodedSized 8 4 75 0xe031128a1230442848e20008816840548a069401a66406385a0d38d0)
theorem p45_2 : PowerClaim 5 F R44 2 r45_2 := by
  exact mulStep 5 F R44 R44 r45_2 (encodedSized 8 4 75 0x1192594c88d860b1148d04c261851045b0cb5094239099134c16c2608) R44 8 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 8 4 76 0x50168489300464a6d96ca12228480c91360846031b8c245b2940cb519)
theorem p45_4 : PowerClaim 5 F R44 4 r45_4 := by
  exact mulStep 5 F r45_2 r45_2 r45_4 (encodedSized 8 4 73 0x42118530a392270129446340429229b09c82001225c4026e220870b) R44 8 2 2 4 (by decide) p45_2 p45_2 (by decide)
theorem p45_5 : PowerClaim 5 F R44 5 R45 := by
  exact mulStep 5 F r45_4 R44 R45 (encodedSized 8 4 75 0x5491a01b4c309b5104a041a2514e15106c480b2c00e440029a0c0258) R44 8 4 1 5 (by decide) p45_4 u45 (by decide)
theorem frob45 : FrobClaim 5 F 45 R45 :=
  powerStepAt 5 F R44 R45 44 45 (by decide) frob44 p45_5
def R46 : Digits := (encodedSized 8 4 76 0x2e140c0242200042230c26d865c26470c28271c31251a8188a409b844)
theorem u46 : PowerClaim 5 F R45 1 R45 := powOneStep 5 _ _
def r46_2 : Digits := (encodedSized 8 4 74 0x1a4c065c8504632c08da0241216487136da08c41b30a4e451b2e30d0)
theorem p46_2 : PowerClaim 5 F R45 2 r46_2 := by
  exact mulStep 5 F R45 R45 r46_2 (encodedSized 8 4 75 0x1246c984a6db1130e11010530a161c29864b0010612896146d925b4c8) R45 8 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 8 4 75 0xa009b89860b8099082cb6996db0042634080098632528642c12e32c4)
theorem p46_4 : PowerClaim 5 F R45 4 r46_4 := by
  exact mulStep 5 F r46_2 r46_2 r46_4 (encodedSized 8 4 71 0x12429924c60904361b8a02c871048a61a6190c00416e209186331a) R45 8 2 2 4 (by decide) p46_2 p46_2 (by decide)
theorem p46_5 : PowerClaim 5 F R45 5 R46 := by
  exact mulStep 5 F r46_4 R45 R46 (encodedSized 8 4 74 0xc65391a89865489b80400a66322391109888270c70c44060901c2da) R45 8 4 1 5 (by decide) p46_4 u46 (by decide)
theorem frob46 : FrobClaim 5 F 46 R46 :=
  powerStepAt 5 F R45 R46 45 46 (by decide) frob45 p46_5
def R47 : Digits := (encodedSized 8 4 76 0x65c6443185226d96884e32110232c18c06416494dc11a6824a3880708)
theorem u47 : PowerClaim 5 F R46 1 R46 := powOneStep 5 _ _
def r47_2 : Digits := (encodedSized 8 4 75 0x8408440a2a06640018014912a11180c28912d02934d312009b29c201)
theorem p47_2 : PowerClaim 5 F R46 2 r47_2 := by
  exact mulStep 5 F R46 R46 r47_2 (encodedSized 8 4 75 0x6389480a48c2d080171388a2622149036512c821428a8c44d9409240) R46 8 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 8 4 76 0x3240ca7040e40d88924d308821b4820da0032914c145008885b211709)
theorem p47_4 : PowerClaim 5 F R46 4 r47_4 := by
  exact mulStep 5 F r47_2 r47_2 r47_4 (encodedSized 8 4 73 0x44e42048582ca01b7124c80db00a0190c84436943080da2c9712918) R46 8 2 2 4 (by decide) p47_2 p47_2 (by decide)
theorem p47_5 : PowerClaim 5 F R46 5 R47 := by
  exact mulStep 5 F r47_4 R46 R47 (encodedSized 8 4 75 0x4471a86409c2193244888440d488150160144b71c41c8846600984db) R46 8 4 1 5 (by decide) p47_4 u47 (by decide)
theorem frob47 : FrobClaim 5 F 47 R47 :=
  powerStepAt 5 F R46 R47 46 47 (by decide) frob46 p47_5
def R48 : Digits := (encodedSized 8 4 75 0x8061944c6430d28482642214d441100b8a289200b2920588e48db882)
theorem u48 : PowerClaim 5 F R47 1 R47 := powOneStep 5 _ _
def r48_2 : Digits := (encodedSized 8 4 76 0x2d164c1132db4c12e209a6424d904341421b00264430b8548996c08e2)
theorem p48_2 : PowerClaim 5 F R47 2 r48_2 := by
  exact mulStep 5 F R47 R47 r48_2 (encodedSized 8 4 75 0x11c2c449a40008811a6a444b06224384a8d88414e445825a258811409) R47 8 1 1 2 (by decide) u48 u48 (by decide)
def r48_4 : Digits := (encodedSized 8 4 76 0x70c00b86120301a80450462324a0e27230980136e04e350890a50b904)
theorem p48_4 : PowerClaim 5 F R47 4 r48_4 := by
  exact mulStep 5 F r48_2 r48_2 r48_4 (encodedSized 8 4 75 0x641234149037128080914596534912e309a2e44804542c12d1813250) R47 8 2 2 4 (by decide) p48_2 p48_2 (by decide)
theorem p48_5 : PowerClaim 5 F R47 5 R48 := by
  exact mulStep 5 F r48_4 R47 R48 (encodedSized 8 4 75 0x1132d401862345b91006349066061a8c930412405104849848c600451) R47 8 4 1 5 (by decide) p48_4 u48 (by decide)
theorem frob48 : FrobClaim 5 F 48 R48 :=
  powerStepAt 5 F R47 R48 47 48 (by decide) frob47 p48_5
def R49 : Digits := (encodedSized 8 4 76 0x40c40c21445042248850b00425165060c51c00308804330900010130a)
theorem u49 : PowerClaim 5 F R48 1 R48 := powOneStep 5 _ _
def r49_2 : Digits := (encodedSized 8 4 75 0x620d40644194430c14900536d10db05241c66061c00149108042340c)
theorem p49_2 : PowerClaim 5 F R48 2 r49_2 := by
  exact mulStep 5 F R48 R48 r49_2 (encodedSized 8 4 73 0x449b62224411420964944c68b25b69b6da2d061a8d408360c0d30d8) R48 8 1 1 2 (by decide) u49 u49 (by decide)
def r49_4 : Digits := (encodedSized 8 4 76 0x2036e30d320c30960049231421080871931c4c16da0d04c4914819493)
theorem p49_4 : PowerClaim 5 F R48 4 r49_4 := by
  exact mulStep 5 F r49_2 r49_2 r49_4 (encodedSized 8 4 73 0x12a304b6402d330a68c8a04a16106c40206210d932170a89a443089) R48 8 2 2 4 (by decide) p49_2 p49_2 (by decide)
theorem p49_5 : PowerClaim 5 F R48 5 R49 := by
  exact mulStep 5 F r49_4 R48 R49 (encodedSized 8 4 74 0x112a47030434092d344a8139028dc6888db2148506808e431369031b) R48 8 4 1 5 (by decide) p49_4 u49 (by decide)
theorem frob49 : FrobClaim 5 F 49 R49 :=
  powerStepAt 5 F R48 R49 48 49 (by decide) frob48 p49_5
def R50 : Digits := (encodedSized 8 4 75 0x632d461205960a45928b8188218db21a05331a61329888a6e2824900)
theorem u50 : PowerClaim 5 F R49 1 R49 := powOneStep 5 _ _
def r50_2 : Digits := (encodedSized 8 4 76 0x3224e240b71271828030a69225c3006644916421138430c489110b660)
theorem p50_2 : PowerClaim 5 F R49 2 r50_2 := by
  exact mulStep 5 F R49 R49 r50_2 (encodedSized 8 4 75 0x11186451b0da2e44828cb21231a71821828029404a24a6c2609051013) R49 8 1 1 2 (by decide) u50 u50 (by decide)
def r50_4 : Digits := (encodedSized 8 4 76 0x8c86594c30a00236440626d381120a90969491925a4c3853919508488)
theorem p50_4 : PowerClaim 5 F R49 4 r50_4 := by
  exact mulStep 5 F r50_2 r50_2 r50_4 (encodedSized 8 4 75 0x4926228824c91a44a08b0493142636120d272081c90c2a00d16d8418) R49 8 2 2 4 (by decide) p50_2 p50_2 (by decide)
theorem p50_5 : PowerClaim 5 F R49 5 R50 := by
  exact mulStep 5 F r50_4 R49 R50 (encodedSized 8 4 75 0xc341240184a2c18933215148634e005830971129c0186448a34e18e0) R49 8 4 1 5 (by decide) p50_4 u50 (by decide)
theorem frob50 : FrobClaim 5 F 50 R50 :=
  powerStepAt 5 F R49 R50 49 50 (by decide) frob49 p50_5
def R51 : Digits := (encodedSized 8 4 76 0x45c4e12894a08c82516c86481240d34849032416914834612808908a2)
theorem u51 : PowerClaim 5 F R50 1 R50 := powOneStep 5 _ _
def r51_2 : Digits := (encodedSized 8 4 76 0x70070190b1110e20c82445136c27196c451221344c2508e16526e10db)
theorem p51_2 : PowerClaim 5 F R50 2 r51_2 := by
  exact mulStep 5 F R50 R50 r51_2 (encodedSized 8 4 73 0x130265b6016406532844523198618a26e28028c105c65b2592a3504) R50 8 1 1 2 (by decide) u51 u51 (by decide)
def r51_4 : Digits := (encodedSized 8 4 76 0x6044942d991005965181905930b6404828d805c48242025a099508700)
theorem p51_4 : PowerClaim 5 F R50 4 r51_4 := by
  exact mulStep 5 F r51_2 r51_2 r51_4 (encodedSized 8 4 75 0x1083192884d851385b0822e20626d12c33200e21082602d48098d38db) R50 8 2 2 4 (by decide) p51_2 p51_2 (by decide)
theorem p51_5 : PowerClaim 5 F R50 5 R51 := by
  exact mulStep 5 F r51_4 R50 R51 (encodedSized 8 4 74 0x198927146916a330165121821a24c91b50c101699084822304650209) R50 8 4 1 5 (by decide) p51_4 u51 (by decide)
theorem frob51 : FrobClaim 5 F 51 R51 :=
  powerStepAt 5 F R50 R51 50 51 (by decide) frob50 p51_5
def R52 : Digits := (encodedSized 8 4 76 0x71865104c10a2e000b2e120a2832e12e27096200896d965325800a921)
theorem u52 : PowerClaim 5 F R51 1 R51 := powOneStep 5 _ _
def r52_2 : Digits := (encodedSized 8 4 76 0x6614a45002044c100940c48a2a30d35085040506da00280b2044804d1)
theorem p52_2 : PowerClaim 5 F R51 2 r52_2 := by
  exact mulStep 5 F R51 R51 r52_2 (encodedSized 8 4 75 0x10a8c006488a01048c26492480a28a8193002116202998cb120691811) R51 8 1 1 2 (by decide) u52 u52 (by decide)
def r52_4 : Digits := (encodedSized 8 4 76 0x30c8400489240d965930a2547080888910836088928c86642608242a4)
theorem p52_4 : PowerClaim 5 F R51 4 r52_4 := by
  exact mulStep 5 F r52_2 r52_2 r52_4 (encodedSized 8 4 75 0x1186e165112251169a0a100b0206c161125404268849c6cb46445420c) R51 8 2 2 4 (by decide) p52_2 p52_2 (by decide)
theorem p52_5 : PowerClaim 5 F R51 5 R52 := by
  exact mulStep 5 F r52_4 R51 R52 (encodedSized 8 4 75 0x824814518138a00e36084409100624014116e41232db2008d888088c) R51 8 4 1 5 (by decide) p52_4 u52 (by decide)
theorem frob52 : FrobClaim 5 F 52 R52 :=
  powerStepAt 5 F R51 R52 51 52 (by decide) frob51 p52_5
def R53 : Digits := (encodedSized 8 4 76 0x6d84ca65410870c49309268a8132da68b8c88405190cb86266061c053)
theorem u53 : PowerClaim 5 F R52 1 R52 := powOneStep 5 _ _
def r53_2 : Digits := (encodedSized 8 4 76 0x71a2c08a232145b26209129890009a2c33104094db24245b48b094664)
theorem p53_2 : PowerClaim 5 F R52 2 r53_2 := by
  exact mulStep 5 F R52 R52 r53_2 (encodedSized 8 4 75 0x10b9080130c16a16818c280886301385288a24b92292352321a0446a4) R52 8 1 1 2 (by decide) u53 u53 (by decide)
def r53_4 : Digits := (encodedSized 8 4 76 0x2e448a8e39210180006a32c98594105126222c025b02145c022619880)
theorem p53_4 : PowerClaim 5 F R52 4 r53_4 := by
  exact mulStep 5 F r53_2 r53_2 r53_4 (encodedSized 8 4 75 0x10b3106910506808a40d304c51049965a66431a2d344c2187134d3492) R52 8 2 2 4 (by decide) p53_2 p53_2 (by decide)
theorem p53_5 : PowerClaim 5 F R52 5 R53 := by
  exact mulStep 5 F r53_4 R52 R53 (encodedSized 8 4 75 0xd08038020906ca0e12234d17194141026e286408221170b810308014) R52 8 4 1 5 (by decide) p53_4 u53 (by decide)
theorem frob53 : FrobClaim 5 F 53 R53 :=
  powerStepAt 5 F R52 R53 52 53 (by decide) frob52 p53_5
def R54 : Digits := (encodedSized 8 4 76 0x64430865a50c3198980832110e30d961a5192d289088b5222da8dc6c4)
theorem u54 : PowerClaim 5 F R53 1 R53 := powOneStep 5 _ _
def r54_2 : Digits := (encodedSized 8 4 76 0x2c40dc3194d161c65c82445301284430465a9188640ca2587106c9814)
theorem p54_2 : PowerClaim 5 F R53 2 r54_2 := by
  exact mulStep 5 F R53 R53 r54_2 (encodedSized 8 4 75 0x10382069c2e08a089b0080910c04146d229b6da4480a36d051865b000) R53 8 1 1 2 (by decide) u54 u54 (by decide)
def r54_4 : Digits := (encodedSized 8 4 76 0x48800389304989805321965321465964410b2900943200d405c2d1043)
theorem p54_4 : PowerClaim 5 F R53 4 r54_4 := by
  exact mulStep 5 F r54_2 r54_2 r54_4 (encodedSized 8 4 75 0x604892d026321a05c8e30c068b24470090144a2041104cb2228da609) R53 8 2 2 4 (by decide) p54_2 p54_2 (by decide)
theorem p54_5 : PowerClaim 5 F R53 5 R54 := by
  exact mulStep 5 F r54_4 R53 R54 (encodedSized 8 4 75 0x448244d90ca05b65c81191105b21c20a89081c88a0981212a380b910) R53 8 4 1 5 (by decide) p54_4 u54 (by decide)
theorem frob54 : FrobClaim 5 F 54 R54 :=
  powerStepAt 5 F R53 R54 53 54 (by decide) frob53 p54_5
def R55 : Digits := (encodedSized 8 4 76 0x25b40124485080911b8a34187084200cc6d249b2444446231038416c3)
theorem u55 : PowerClaim 5 F R54 1 R54 := powOneStep 5 _ _
def r55_2 : Digits := (encodedSized 8 4 75 0x10b6c841309151362008a1138091244047220c380308069c2e428b4c4)
theorem p55_2 : PowerClaim 5 F R54 2 r55_2 := by
  exact mulStep 5 F R54 R54 r55_2 (encodedSized 8 4 75 0x1192126d28c87043032a28d130402300202210c0d888428c90050184c) R54 8 1 1 2 (by decide) u55 u55 (by decide)
def r55_4 : Digits := (encodedSized 8 4 76 0x6914e16642c42d941864220269a0c38836e250004289b80c65a059409)
theorem p55_4 : PowerClaim 5 F R54 4 r55_4 := by
  exact mulStep 5 F r55_2 r55_2 r55_4 (encodedSized 8 4 73 0x129c70245344a6482590980642444e01180d012205a06486200b618) R54 8 2 2 4 (by decide) p55_2 p55_2 (by decide)
theorem p55_5 : PowerClaim 5 F R54 5 R55 := by
  exact mulStep 5 F r55_4 R54 R55 (encodedSized 8 4 75 0x10a85051390c20a08b4a02da7090c02900020428c971b44146425b30a) R54 8 4 1 5 (by decide) p55_4 u55 (by decide)
theorem frob55 : FrobClaim 5 F 55 R55 :=
  powerStepAt 5 F R54 R55 54 55 (by decide) frob54 p55_5
def R56 : Digits := (encodedSized 8 4 76 0x8246d462120c28b80401b0d26534001101208d311c5042d909246420c)
theorem u56 : PowerClaim 5 F R55 1 R55 := powOneStep 5 _ _
def r56_2 : Digits := (encodedSized 8 4 76 0x3122983194e06c36a44190c326224a06288941204072002231489b321)
theorem p56_2 : PowerClaim 5 F R55 2 r56_2 := by
  exact mulStep 5 F R55 R55 r56_2 (encodedSized 8 4 75 0x416a08da4246434a251b2c06404d00a141904800b65c2e48100ca289) R55 8 1 1 2 (by decide) u56 u56 (by decide)
def r56_4 : Digits := (encodedSized 8 4 76 0x62161a20170c09970164420c29071151b28c5228e10c46433018c0018)
theorem p56_4 : PowerClaim 5 F R55 4 r56_4 := by
  exact mulStep 5 F r56_2 r56_2 r56_4 (encodedSized 8 4 75 0x4a6830d940264181481945481a84811411b4584a30842e48ca8c121a) R55 8 2 2 4 (by decide) p56_2 p56_2 (by decide)
theorem p56_5 : PowerClaim 5 F R55 5 R56 := by
  exact mulStep 5 F r56_4 R55 R56 (encodedSized 8 4 75 0xd191471991429425989b71c8048c34c272111220c6582dc7240e3662) R55 8 4 1 5 (by decide) p56_4 u56 (by decide)
theorem frob56 : FrobClaim 5 F 56 R56 :=
  powerStepAt 5 F R55 R56 55 56 (by decide) frob55 p56_5
def R57 : Digits := (encodedSized 8 4 76 0x30a7230a288a46420341928c20a52032391b0918cc61228a503892120)
theorem u57 : PowerClaim 5 F R56 1 R56 := powOneStep 5 _ _
def r57_2 : Digits := (encodedSized 8 4 76 0x5044d950408b64189851068c7214e36432c148b8208c249452310c64c)
theorem p57_2 : PowerClaim 5 F R56 2 r57_2 := by
  exact mulStep 5 F R56 R56 r57_2 (encodedSized 8 4 75 0x5840041484284161a8035206d044a69891c61c0447027196c9724204) R56 8 1 1 2 (by decide) u57 u57 (by decide)
def r57_4 : Digits := (encodedSized 8 4 76 0x4da89861a25a20b0405140da01328c6532c000201c24c8e4042440000)
theorem p57_4 : PowerClaim 5 F R56 4 r57_4 := by
  exact mulStep 5 F r57_2 r57_2 r57_4 (encodedSized 8 4 75 0x11969980b4634cb40a8cb8822a04c008325a29109a6cc49208a053322) R56 8 2 2 4 (by decide) p57_2 p57_2 (by decide)
theorem p57_5 : PowerClaim 5 F R56 5 R57 := by
  exact mulStep 5 F r57_4 R56 R57 (encodedSized 8 4 75 0xc828b61b88870260b45362420b8910635222ca4926844910c9694010) R56 8 4 1 5 (by decide) p57_4 u57 (by decide)
theorem frob57 : FrobClaim 5 F 57 R57 :=
  powerStepAt 5 F R56 R57 56 57 (by decide) frob56 p57_5
def R58 : Digits := (encodedSized 8 4 76 0x88865a50331970011a6208412042617236122080c364b923319090282)
theorem u58 : PowerClaim 5 F R57 1 R57 := powOneStep 5 _ _
def r58_2 : Digits := (encodedSized 8 4 74 0x2069280a30332181340084a3228812cc8cc2c490331289912160a042)
theorem p58_2 : PowerClaim 5 F R57 2 r58_2 := by
  exact mulStep 5 F R57 R57 r58_2 (encodedSized 8 4 75 0x488d104c8ca6d961a11365172324b2d304b4d40da04c69949a692461) R57 8 1 1 2 (by decide) u58 u58 (by decide)
def r58_4 : Digits := (encodedSized 8 4 75 0x631032e16900224c442221a8a36d049a8628900e162248a413908108)
theorem p58_4 : PowerClaim 5 F R57 4 r58_4 := by
  exact mulStep 5 F r58_2 r58_2 r58_4 (encodedSized 8 4 71 0x5a4d030a22382245169b4518c86402095086912e300c294701403) R57 8 2 2 4 (by decide) p58_2 p58_2 (by decide)
theorem p58_5 : PowerClaim 5 F R57 5 R58 := by
  exact mulStep 5 F r58_4 R57 R58 (encodedSized 8 4 74 0x94506520640904d10a131a0082402412e10d88e02990a240a621421) R57 8 4 1 5 (by decide) p58_4 u58 (by decide)
theorem frob58 : FrobClaim 5 F 58 R58 :=
  powerStepAt 5 F R57 R58 57 58 (by decide) frob57 p58_5
def R59 : Digits := (encodedSized 8 4 75 0x4261b6d080092206410382492045b49169a6dc8e2262910854899250)
theorem u59 : PowerClaim 5 F R58 1 R58 := powOneStep 5 _ _
def r59_2 : Digits := (encodedSized 8 4 76 0x40830b9144d885302361891345c89c71125c11a5016884096d368c0e1)
theorem p59_2 : PowerClaim 5 F R58 2 r59_2 := by
  exact mulStep 5 F R58 R58 r59_2 (encodedSized 8 4 75 0x6341b25c06305a70189a32250941c84989108c6a0723461689251709) R58 8 1 1 2 (by decide) u59 u59 (by decide)
def r59_4 : Digits := (encodedSized 8 4 76 0x89310851a70c70c6512094a112080860a62288c6622245246134c989c)
theorem p59_4 : PowerClaim 5 F R58 4 r59_4 := by
  exact mulStep 5 F r59_2 r59_2 r59_4 (encodedSized 8 4 75 0x1117142d88546215222986da4530108994014a14188c91136a211c50c) R58 8 2 2 4 (by decide) p59_2 p59_2 (by decide)
theorem p59_5 : PowerClaim 5 F R58 5 R59 := by
  exact mulStep 5 F r59_4 R58 R59 (encodedSized 8 4 75 0x627010ca9092204812645187034987006a2802084120280412319611) R58 8 4 1 5 (by decide) p59_4 u59 (by decide)
theorem frob59 : FrobClaim 5 F 59 R59 :=
  powerStepAt 5 F R58 R59 58 59 (by decide) frob58 p59_5
def R60 : Digits := (encodedSized 8 4 76 0x20361929229a1147210c302065a09b28a62341091a810891514808243)
theorem u60 : PowerClaim 5 F R59 1 R59 := powOneStep 5 _ _
def r60_2 : Digits := (encodedSized 8 4 76 0x40b4c88996da0e32432d20da00c0cc5014d86932c04a192120b203218)
theorem p60_2 : PowerClaim 5 F R59 2 r60_2 := by
  exact mulStep 5 F R59 R59 r60_2 (encodedSized 8 4 73 0x169290b65c64b0918248e38146642dc0e45118889006a02634c3520) R59 8 1 1 2 (by decide) u60 u60 (by decide)
def r60_4 : Digits := (encodedSized 8 4 76 0x82164b86100281244300820182041b2913182d942408a6c4290651809)
theorem p60_4 : PowerClaim 5 F R59 4 r60_4 := by
  exact mulStep 5 F r60_2 r60_2 r60_4 (encodedSized 8 4 75 0x1111110436196c080c0828915116dc08b2dc0d00110847092530042c3) R59 8 2 2 4 (by decide) p60_2 p60_2 (by decide)
theorem p60_5 : PowerClaim 5 F R59 5 R60 := by
  exact mulStep 5 F r60_4 R59 R60 (encodedSized 8 4 74 0x2281a4c324850366071c51205249c2101012102e1323223652319904) R59 8 4 1 5 (by decide) p60_4 u60 (by decide)
theorem frob60 : FrobClaim 5 F 60 R60 :=
  powerStepAt 5 F R59 R60 59 60 (by decide) frob59 p60_5
def R61 : Digits := (encodedSized 8 4 76 0x6835216142cc30981c4106e00c22d46238c18cb29b4023206618dc4e0)
theorem u61 : PowerClaim 5 F R60 1 R60 := powOneStep 5 _ _
def r61_2 : Digits := (encodedSized 8 4 76 0x4d02237104e091241165409820469912285269085845c45a31420b653)
theorem p61_2 : PowerClaim 5 F R60 2 r61_2 := by
  exact mulStep 5 F R60 R60 r61_2 (encodedSized 8 4 75 0x5b08c41a81b2d990240908451486460a6996c34ca8102a1242524662) R60 8 1 1 2 (by decide) u61 u61 (by decide)
def r61_4 : Digits := (encodedSized 8 4 76 0x21941220021432002420209126149984020192229405b1044c02816a3)
theorem p61_4 : PowerClaim 5 F R60 4 r61_4 := by
  exact mulStep 5 F r61_2 r61_2 r61_4 (encodedSized 8 4 75 0x12000425a68b6428c101c2822d32431027148595010e42098006228a2) R60 8 2 2 4 (by decide) p61_2 p61_2 (by decide)
theorem p61_5 : PowerClaim 5 F R60 5 R61 := by
  exact mulStep 5 F r61_4 R60 R61 (encodedSized 8 4 75 0x595194822e38c98080c14d08609002886218204a109c60940b88131b) R60 8 4 1 5 (by decide) p61_4 u61 (by decide)
theorem frob61 : FrobClaim 5 F 61 R61 :=
  powerStepAt 5 F R60 R61 60 61 (by decide) frob60 p61_5
def R62 : Digits := (encodedSized 8 4 73 0x121008329a70462369c04c68c05428a41989940491302120111980a)
theorem u62 : PowerClaim 5 F R61 1 R61 := powOneStep 5 _ _
def r62_2 : Digits := (encodedSized 8 4 76 0x6d909b6107109004e141340b20108b2e26c82609226430e22446ca848)
theorem p62_2 : PowerClaim 5 F R61 2 r62_2 := by
  exact mulStep 5 F R61 R61 r62_2 (encodedSized 8 4 75 0x12240425866060c2136a430186321b65c24144a6cb64061b8a1060698) R61 8 1 1 2 (by decide) u62 u62 (by decide)
def r62_4 : Digits := (encodedSized 8 4 76 0x85071c8a14504d38a140a6e24c94a24448e44416d385182392469b111)
theorem p62_4 : PowerClaim 5 F R61 4 r62_4 := by
  exact mulStep 5 F r62_2 r62_2 r62_4 (encodedSized 8 4 75 0x10309061a0d92428ca21130125b41465962345345410c0801208dc05b) R61 8 2 2 4 (by decide) p62_2 p62_2 (by decide)
theorem p62_5 : PowerClaim 5 F R61 5 R62 := by
  exact mulStep 5 F r62_4 R61 R62 (encodedSized 8 4 75 0x922844a29231032892980d04d06994c03128a42535238c9293859481) R61 8 4 1 5 (by decide) p62_4 u62 (by decide)
theorem frob62 : FrobClaim 5 F 62 R62 :=
  powerStepAt 5 F R61 R62 61 62 (by decide) frob61 p62_5
def R63 : Digits := (encodedSized 8 4 76 0x72321952168840b7128d84116cc2411206d94544d944c644111454060)
theorem u63 : PowerClaim 5 F R62 1 R62 := powOneStep 5 _ _
def r63_2 : Digits := (encodedSized 8 4 76 0x40c29910a05442180b09a4e27224c98d86004646034db21c8100d84d1)
theorem p63_2 : PowerClaim 5 F R62 2 r63_2 := by
  exact mulStep 5 F R62 R62 r63_2 (encodedSized 8 4 69 0x101084285b2820da4984912e03196a431862468841b00b2528d9) R62 8 1 1 2 (by decide) u63 u63 (by decide)
def r63_4 : Digits := (encodedSized 8 4 76 0x4186e424c7100dc3108ca2923048014e224425171305100150405a49a)
theorem p63_4 : PowerClaim 5 F R62 4 r63_4 := by
  exact mulStep 5 F r63_2 r63_2 r63_4 (encodedSized 8 4 75 0x1118824946db4da6824a34412501124e09248ca4c20da2c97046036a3) R62 8 2 2 4 (by decide) p63_2 p63_2 (by decide)
theorem p63_5 : PowerClaim 5 F R62 5 R63 := by
  exact mulStep 5 F r63_4 R62 R63 (encodedSized 8 4 72 0x4c041064012461b0090cb10c2814196538a12496494182ca604683) R62 8 4 1 5 (by decide) p63_4 u63 (by decide)
theorem frob63 : FrobClaim 5 F 63 R63 :=
  powerStepAt 5 F R62 R63 62 63 (by decide) frob62 p63_5
def R64 : Digits := (encodedSized 8 4 75 0x9c85151a2037232414228044948e38404d87224c46848948db320282)
theorem u64 : PowerClaim 5 F R63 1 R63 := powOneStep 5 _ _
def r64_2 : Digits := (encodedSized 8 4 76 0x29c1106816a40c46096c34502c44ca0e26008d42920638db2433202cb)
theorem p64_2 : PowerClaim 5 F R63 2 r64_2 := by
  exact mulStep 5 F R63 R63 r64_2 (encodedSized 8 4 75 0x10c7128dc00409c4da5228424dc4544e36648624886920d96646606a4) R63 8 1 1 2 (by decide) u64 u64 (by decide)
def r64_4 : Digits := (encodedSized 8 4 76 0x21866190a21a8da0a00021185036c048c08b6d34e1313318652082699)
theorem p64_4 : PowerClaim 5 F R63 4 r64_4 := by
  exact mulStep 5 F r64_2 r64_2 r64_4 (encodedSized 8 4 75 0x503248d926209248460265b8c486348a1148c42642d309465c408701) R63 8 2 2 4 (by decide) p64_2 p64_2 (by decide)
theorem p64_5 : PowerClaim 5 F R63 5 R64 := by
  exact mulStep 5 F r64_4 R63 R64 (encodedSized 8 4 75 0xdc66265b84382108382348a8900d185a26060b0d972129091c890811) R63 8 4 1 5 (by decide) p64_4 u64 (by decide)
theorem frob64 : FrobClaim 5 F 64 R64 :=
  powerStepAt 5 F R63 R64 63 64 (by decide) frob63 p64_5
def R65 : Digits := (encodedSized 8 4 76 0x6810112c229284b68048c0432a07190516d345b25a5144a42634c1318)
theorem u65 : PowerClaim 5 F R64 1 R64 := powOneStep 5 _ _
def r65_2 : Digits := (encodedSized 8 4 76 0x8e25008514c12426192096944212182402e320b8dc7244c271429309b)
theorem p65_2 : PowerClaim 5 F R64 2 r65_2 := by
  exact mulStep 5 F R64 R64 r65_2 (encodedSized 8 4 73 0x48d48ca21a50804b25329a2d244330211191388991b4a4453854212) R64 8 1 1 2 (by decide) u65 u65 (by decide)
def r65_4 : Digits := (encodedSized 8 4 75 0x443011084cb8d891941360344992450865020052101189a4d060029a)
theorem p65_4 : PowerClaim 5 F R64 4 r65_4 := by
  exact mulStep 5 F r65_2 r65_2 r65_4 (encodedSized 8 4 75 0x5185930344b65a80230c40821230a4205226000514648c96124ca28c) R64 8 2 2 4 (by decide) p65_2 p65_2 (by decide)
theorem p65_5 : PowerClaim 5 F R64 5 R65 := by
  exact mulStep 5 F r65_4 R64 R65 (encodedSized 8 4 73 0x28898035208430a03144a38438a041960b0e38092d989120908401b) R64 8 4 1 5 (by decide) p65_4 u65 (by decide)
theorem frob65 : FrobClaim 5 F 65 R65 :=
  powerStepAt 5 F R64 R65 64 65 (by decide) frob64 p65_5
def R66 : Digits := (encodedSized 8 4 76 0x2e345b10120986348484228c0230e42d30012240938c950b6a264a6da)
theorem u66 : PowerClaim 5 F R65 1 R65 := powOneStep 5 _ _
def r66_2 : Digits := (encodedSized 8 4 76 0x2836138dc4c06120124806d08516d128349b10869c499291418241298)
theorem p66_2 : PowerClaim 5 F R65 2 r66_2 := by
  exact mulStep 5 F R65 R65 r66_2 (encodedSized 8 4 75 0x12211421b8046026d489445a21481b2a304129901a28049990a10a220) R65 8 1 1 2 (by decide) u66 u66 (by decide)
def r66_4 : Digits := (encodedSized 8 4 76 0x2a28e470451a5018240d491a1110540207034a450350b88200c619442)
theorem p66_4 : PowerClaim 5 F R65 4 r66_4 := by
  exact mulStep 5 F r66_2 r66_2 r66_4 (encodedSized 8 4 75 0x548910119032cc85311312448485940b00c2d48038d17238644024a1) R65 8 2 2 4 (by decide) p66_2 p66_2 (by decide)
theorem p66_5 : PowerClaim 5 F R65 5 R66 := by
  exact mulStep 5 F r66_4 R65 R66 (encodedSized 8 4 75 0xd489b2918d432180844b06172431870c09231324b8504c8044042601) R65 8 4 1 5 (by decide) p66_4 u66 (by decide)
theorem frob66 : FrobClaim 5 F 66 R66 :=
  powerStepAt 5 F R65 R66 65 66 (by decide) frob65 p66_5
def R67 : Digits := (encodedSized 8 4 76 0x4d12936548990433104232890dc20b2242890210c07000c149c6888cb)
theorem u67 : PowerClaim 5 F R66 1 R66 := powOneStep 5 _ _
def r67_2 : Digits := (encodedSized 8 4 76 0x40351411085331c8496d96246a18488230614994413106c424829284b)
theorem p67_2 : PowerClaim 5 F R66 2 r67_2 := by
  exact mulStep 5 F R66 R66 r67_2 (encodedSized 8 4 75 0x6365b64a68429a0822d930931b25244890490b0a006330a64a519002) R66 8 1 1 2 (by decide) u67 u67 (by decide)
def r67_4 : Digits := (encodedSized 8 4 75 0xe09006834188d121a0094db40a68c8a34d02d310186028245b89c862)
theorem p67_4 : PowerClaim 5 F R66 4 r67_4 := by
  exact mulStep 5 F r67_2 r67_2 r67_4 (encodedSized 8 4 75 0x11264800b8d021c29c2d23202a00804812ca24b0d3412848441321684) R66 8 2 2 4 (by decide) p67_2 p67_2 (by decide)
theorem p67_5 : PowerClaim 5 F R66 5 R67 := by
  exact mulStep 5 F r67_4 R66 R67 (encodedSized 8 4 74 0x1a4a38e32818e052304851a4cb8820d944269889960221a71b519622) R66 8 4 1 5 (by decide) p67_4 u67 (by decide)
theorem frob67 : FrobClaim 5 F 67 R67 :=
  powerStepAt 5 F R66 R67 66 67 (by decide) frob66 p67_5
def R68 : Digits := (encodedSized 8 4 76 0x2226c068985109420891b8820c98e18594c42ca6532540a1121649410)
theorem u68 : PowerClaim 5 F R67 1 R67 := powOneStep 5 _ _
def r68_2 : Digits := (encodedSized 8 4 76 0x8026db65449909b6e36d291b10b0998c46906c830c2410926d080804a)
theorem p68_2 : PowerClaim 5 F R67 2 r68_2 := by
  exact mulStep 5 F R67 R67 r68_2 (encodedSized 8 4 75 0x1208d428084430801a6cb50805369840421345428a5004230c024a20c) R67 8 1 1 2 (by decide) u68 u68 (by decide)
def r68_4 : Digits := (encodedSized 8 4 76 0x81c4506604e22880cb88161a00a71c8228e12d08d88a28938cc508902)
theorem p68_4 : PowerClaim 5 F R67 4 r68_4 := by
  exact mulStep 5 F r68_2 r68_2 r68_4 (encodedSized 8 4 75 0x5b02325b90188024b11989a3200206508e069c51311a6438e18648e4) R67 8 2 2 4 (by decide) p68_2 p68_2 (by decide)
theorem p68_5 : PowerClaim 5 F R67 5 R68 := by
  exact mulStep 5 F r68_4 R67 R68 (encodedSized 8 4 75 0xcc2c24210000193040da9024d885a10921311a6584a429125b85b8da) R67 8 4 1 5 (by decide) p68_4 u68 (by decide)
theorem frob68 : FrobClaim 5 F 68 R68 :=
  powerStepAt 5 F R67 R68 67 68 (by decide) frob67 p68_5
def R69 : Digits := (encodedSized 8 4 76 0x24328344161a05884a8db6da69204a0d240025488a2918cb30988a614)
theorem u69 : PowerClaim 5 F R68 1 R68 := powOneStep 5 _ _
def r69_2 : Digits := (encodedSized 8 4 76 0x9091037088d46c13011230e220b6e22c94d832289c2c186491289b4db)
theorem p69_2 : PowerClaim 5 F R68 2 r69_2 := by
  exact mulStep 5 F R68 R68 r69_2 (encodedSized 8 4 75 0x594522182c245080c28890808388c65860409a4a39142e0463400084) R68 8 1 1 2 (by decide) u69 u69 (by decide)
def r69_4 : Digits := (encodedSized 8 4 74 0x1384c6426410622d14244416ca80381c00a1136438e1203004418100)
theorem p69_4 : PowerClaim 5 F R68 4 r69_4 := by
  exact mulStep 5 F r69_2 r69_2 r69_4 (encodedSized 8 4 75 0x436082c188308a4028498042502084012442108122608c86042098db) R68 8 2 2 4 (by decide) p69_2 p69_2 (by decide)
theorem p69_5 : PowerClaim 5 F R68 5 R69 := by
  exact mulStep 5 F r69_4 R68 R69 (encodedSized 8 4 73 0x28842c108a8220c40c29148a16512144e06195200c06c1702018462) R68 8 4 1 5 (by decide) p69_4 u69 (by decide)
theorem frob69 : FrobClaim 5 F 69 R69 :=
  powerStepAt 5 F R68 R69 68 69 (by decide) frob68 p69_5
def R70 : Digits := (encodedSized 8 4 76 0x6822146210e190381805a40b2d19147044c20219206108a20040a1448)
theorem u70 : PowerClaim 5 F R69 1 R69 := powOneStep 5 _ _
def r70_2 : Digits := (encodedSized 8 4 74 0x226436949234928d20082616514c94186c36417230c140989362100c)
theorem p70_2 : PowerClaim 5 F R69 2 r70_2 := by
  exact mulStep 5 F R69 R69 r70_2 (encodedSized 8 4 75 0x4081c7026434602db89a2e38c40e151330c90a45c6cb50064a0c948c) R69 8 1 1 2 (by decide) u70 u70 (by decide)
def r70_4 : Digits := (encodedSized 8 4 76 0x8602008625000d051a0487028a088951c7082a48104814d15136d2901)
theorem p70_4 : PowerClaim 5 F R69 4 r70_4 := by
  exact mulStep 5 F r70_2 r70_2 r70_4 (encodedSized 8 4 71 0x643222c42e40c026424c42062090422291810248280c0040a28c8) R69 8 2 2 4 (by decide) p70_2 p70_2 (by decide)
theorem p70_5 : PowerClaim 5 F R69 5 R70 := by
  exact mulStep 5 F r70_4 R69 R70 (encodedSized 8 4 75 0x1124e35182da30385b4c920a0e269069b6d328391265929a8d3414263) R69 8 4 1 5 (by decide) p70_4 u70 (by decide)
theorem frob70 : FrobClaim 5 F 70 R70 :=
  powerStepAt 5 F R69 R70 69 70 (by decide) frob69 p70_5
def R71 : Digits := (encodedSized 8 4 76 0x8948a101344421a2192634938cc0493116184130d84990a4409508824)
theorem u71 : PowerClaim 5 F R70 1 R70 := powOneStep 5 _ _
def r71_2 : Digits := (encodedSized 8 4 75 0x520090dc4e425960c4e408b20b50240c1114d069064212168c50c6c2)
theorem p71_2 : PowerClaim 5 F R70 2 r71_2 := by
  exact mulStep 5 F R70 R70 r71_2 (encodedSized 8 4 75 0x1222a346289331924480c4d48834813136642cc88a6d96c29244830a1) R70 8 1 1 2 (by decide) u71 u71 (by decide)
def r71_4 : Digits := (encodedSized 8 4 76 0x9186e37232205224ca91a22125a11b72088c800288498804418701883)
theorem p71_4 : PowerClaim 5 F R70 4 r71_4 := by
  exact mulStep 5 F r71_2 r71_2 r71_4 (encodedSized 8 4 73 0x14d948460830a7116d16800e070405b0000528e321b88a4a34e349a) R70 8 2 2 4 (by decide) p71_2 p71_2 (by decide)
theorem p71_5 : PowerClaim 5 F R70 5 R71 := by
  exact mulStep 5 F r71_4 R70 R71 (encodedSized 8 4 75 0x8b61b02429049b09c0d141a3148d351b85108924b06170086302120a) R70 8 4 1 5 (by decide) p71_4 u71 (by decide)
theorem frob71 : FrobClaim 5 F 71 R71 :=
  powerStepAt 5 F R70 R71 70 71 (by decide) frob70 p71_5
def R72 : Digits := (encodedSized 8 4 76 0x2912d26c45030cb0982da29a7082c38e00042994dc6234536130c00d3)
theorem u72 : PowerClaim 5 F R71 1 R71 := powOneStep 5 _ _
def r72_2 : Digits := (encodedSized 8 4 75 0x5b8110a42cb6cb6da8810114106522cc4884100818cb1224e2280453)
theorem p72_2 : PowerClaim 5 F R71 2 r72_2 := by
  exact mulStep 5 F R71 R71 r72_2 (encodedSized 8 4 75 0x615149228c44980d070c0482122e06c08cc05c8e270280331851a661) R71 8 1 1 2 (by decide) u72 u72 (by decide)
def r72_4 : Digits := (encodedSized 8 4 76 0x21920129a2c832320269821200848951b21162105960c6d2122124423)
theorem p72_4 : PowerClaim 5 F R71 4 r72_4 := by
  exact mulStep 5 F r72_2 r72_2 r72_4 (encodedSized 8 4 73 0x185b7226a14804ca6ca6186d429a2012148c341c88b491500419062) R71 8 2 2 4 (by decide) p72_2 p72_2 (by decide)
theorem p72_5 : PowerClaim 5 F R71 5 R72 := by
  exact mulStep 5 F r72_4 R71 R72 (encodedSized 8 4 75 0x12260090902084b4ca44369b89425a28090b4ca2430c88a43136110a3) R71 8 4 1 5 (by decide) p72_4 u72 (by decide)
theorem frob72 : FrobClaim 5 F 72 R72 :=
  powerStepAt 5 F R71 R72 71 72 (by decide) frob71 p72_5
def R73 : Digits := (encodedSized 8 4 76 0x31c8d88a06cc10065391c91085c2986142094c265a32324b614462220)
theorem u73 : PowerClaim 5 F R72 1 R72 := powOneStep 5 _ _
def r73_2 : Digits := (encodedSized 8 4 76 0x4548e10d38a124b9230590990124202140a40994a18230a0103688319)
theorem p73_2 : PowerClaim 5 F R72 2 r73_2 := by
  exact mulStep 5 F R72 R72 r73_2 (encodedSized 8 4 75 0x530dc8d369348c72170b1024e20e030a0c492011801c85a403484511) R72 8 1 1 2 (by decide) u73 u73 (by decide)
def r73_4 : Digits := (encodedSized 8 4 76 0x4180634814d805c6406444a491a2d36c40036214c368b09860300c812)
theorem p73_4 : PowerClaim 5 F R72 4 r73_4 := by
  exact mulStep 5 F r73_2 r73_2 r73_4 (encodedSized 8 4 75 0x10b0d92c805150a41426461b9192226d13244d1311004101423044503) R72 8 2 2 4 (by decide) p73_2 p73_2 (by decide)
theorem p73_5 : PowerClaim 5 F R72 5 R73 := by
  exact mulStep 5 F r73_4 R72 R73 (encodedSized 8 4 75 0x8081c85a21a24882389024431c6a210b24872325c800884090264402) R72 8 4 1 5 (by decide) p73_4 u73 (by decide)
theorem frob73 : FrobClaim 5 F 73 R73 :=
  powerStepAt 5 F R72 R73 72 73 (by decide) frob72 p73_5
def R74 : Digits := (encodedSized 8 4 76 0x88b46230b4122cb6993230cc8d120a0d922250960148b0634c48426e2)
theorem u74 : PowerClaim 5 F R73 1 R73 := powOneStep 5 _ _
def r74_2 : Digits := (encodedSized 8 4 76 0x46440b4c99218d04db09a40b10112422448a4e44dc08405265941025a)
theorem p74_2 : PowerClaim 5 F R73 2 r74_2 := by
  exact mulStep 5 F R73 R73 r74_2 (encodedSized 8 4 75 0x4c2546db0d408a0648206099118486e271a6a344162260980b81b099) R73 8 1 1 2 (by decide) u74 u74 (by decide)
def r74_4 : Digits := (encodedSized 8 4 76 0x20030a4d44d025140a11b84a92110a6e34ca71031380c609451513042)
theorem p74_4 : PowerClaim 5 F R73 4 r74_4 := by
  exact mulStep 5 F r74_2 r74_2 r74_4 (encodedSized 8 4 75 0x1096e08a101270c30c65250050470462088c2db0196522e29190c9504) R73 8 2 2 4 (by decide) p74_2 p74_2 (by decide)
theorem p74_5 : PowerClaim 5 F R73 5 R74 := by
  exact mulStep 5 F r74_4 R73 R74 (encodedSized 8 4 75 0x538138d082292492062010a4802126c87044016c928829845c40c691) R73 8 4 1 5 (by decide) p74_4 u74 (by decide)
theorem frob74 : FrobClaim 5 F 74 R74 :=
  powerStepAt 5 F R73 R74 73 74 (by decide) frob73 p74_5
def R75 : Digits := (encodedSized 8 4 76 0x64424192011a2d02d88d365b48902329869c8d040b80a80061990c822)
theorem u75 : PowerClaim 5 F R74 1 R74 := powOneStep 5 _ _
def r75_2 : Digits := (encodedSized 8 4 76 0x4406a12a46418cc1202504d28006a44943218629048810512a0092913)
theorem p75_2 : PowerClaim 5 F R74 2 r75_2 := by
  exact mulStep 5 F R74 R74 r75_2 (encodedSized 8 4 75 0x6326231925050292111a8d42930c128364b70200042210412080208a) R74 8 1 1 2 (by decide) u75 u75 (by decide)
def r75_4 : Digits := (encodedSized 8 4 76 0x52028a0146c940c6c325c20b86425140248831a119713903489042612)
theorem p75_4 : PowerClaim 5 F R74 4 r75_4 := by
  exact mulStep 5 F r75_2 r75_2 r75_4 (encodedSized 8 4 75 0x1082cc11b09c0102db0d38c442111c49b4e18cc10b0a37110ca90b00c) R74 8 2 2 4 (by decide) p75_2 p75_2 (by decide)
theorem p75_5 : PowerClaim 5 F R74 5 R75 := by
  exact mulStep 5 F r75_4 R74 R75 (encodedSized 8 4 75 0xe06134c26619186a06980ca0c3713203009859293700260298604654) R74 8 4 1 5 (by decide) p75_4 u75 (by decide)
theorem frob75 : FrobClaim 5 F 75 R75 :=
  powerStepAt 5 F R74 R75 74 75 (by decide) frob74 p75_5
def R76 : Digits := (Digits.leaf [0, 1])
theorem u76 : PowerClaim 5 F R75 1 R75 := powOneStep 5 _ _
def r76_2 : Digits := (encodedSized 8 4 76 0x65b4918994938d821864a8426e212301986224b1210028dc0d38110db)
theorem p76_2 : PowerClaim 5 F R75 2 r76_2 := by
  exact mulStep 5 F R75 R75 r76_2 (encodedSized 8 4 75 0x11922144006328985c2c485486084a6030e32082990594c46536a26a2) R75 8 1 1 2 (by decide) u76 u76 (by decide)
def r76_4 : Digits := (encodedSized 8 4 75 0xda8dc01b44901a9224520a07244d04cc8637013098486db22331b0e2)
theorem p76_4 : PowerClaim 5 F R75 4 r76_4 := by
  exact mulStep 5 F r76_2 r76_2 r76_4 (encodedSized 8 4 75 0x11c08985a81b2c84810994da41a48432100c2e31010a18e090b322724) R75 8 2 2 4 (by decide) p76_2 p76_2 (by decide)
theorem p76_5 : PowerClaim 5 F R75 5 R76 := by
  exact mulStep 5 F r76_4 R75 R76 (encodedSized 8 4 74 0x2441841410485c2d82e32828936db6126e050a28069201c8880cb093) R75 8 4 1 5 (by decide) p76_4 u76 (by decide)
theorem frob76 : FrobClaim 5 F 76 R76 :=
  powerStepAt 5 F R75 R76 75 76 (by decide) frob75 p76_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 4 76 0x84868269c31409009821b49a2da8999040007188ca9216cb20c2c0708) (Digits.leaf [3, 2, 1, 3, 4]) (encoded 16 4 0x2230434234311116367a769742413024234125327741480586520010133242334215552224331132) (encoded 4 4 0x100000000000000000000000002000000000000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 26 0x8000000000000000020) (encodedSized 8 4 76 0x90485b11360c0420838118508580647213219032d048c91a6a0690880) (encoded 8 2 0x431448b9046c46100d3) (encoded 32 4 0x886238d064a94a631eea4ef7be338c6334e535cbe6d4c5afad7319b6af7b7350c6b12a62b5cd673b3ab39da72b5270a46527c18b5a54548cc81886010c62) (Digits.leaf [0, 0, 0, 0, 2]) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 5 F 4 := by
  refine ⟨coprimeStep 5 4 F R4 (encodedSized 8 4 76 0x4d249b2a10a48637120038a229c8e12a04ca45b2484533186988a34d8) (encodedSized 8 4 76 0x4d424041c52480b0200987233246802dc4c02d210a91a0430da69b2a0) (encoded 8 4 0x1204544d821c8c14110592580022046196494086510dc81910b059293) (encoded 8 5 0x800000000002c100000000000000000000000000000000000000000000000000000000000000000100000000000000400000000001a) (encoded 32 5 0x110c200800000c43204e418c220000001528521876c56c4adac8c9a97b717ad1e77b1cf5c58eb560b84255dfeed8aa356ca687d2bacbced6c6947b54b747108be096a9662112041ca6280c12a0c2394661844031c472186320c4100000) frob4 (by decide) (by decide)⟩
theorem coprime19 : FrobCoprime 5 F 19 := by
  refine ⟨coprimeStep 5 19 F R19 (encodedSized 8 4 76 0x4408d34920d05046992893248cc10469465b8a02038618c88087110d9) (encodedSized 8 4 76 0x20a5180c068c6119032203248d42082c060802245881a4e16c3418498) (encoded 8 4 0x9146021901481269488191c3002c35203102488e16947104e128c51b) (encoded 32 5 0x210802100800000001002300c611980018c661186000003180c331069500201806402483698a2004021306a224875958d1b42d515902bdac2388131a0908503384e6119065216642ca4405821882431ca4289033048229c821086310862) (encoded 8 5 0x204280400000020000016c0080000000100000000208000000000000000000000000000000000000000000000000000000000000000) frob19 (by decide) (by decide)⟩
theorem coprime38 : FrobCoprime 5 F 38 := by
  refine ⟨coprimeStep 5 38 F R38 (encodedSized 8 4 76 0x61348b5082da0a00412230202c36d891a71a44349c7040e240a880084) (encodedSized 8 4 76 0x22050861b7104cc9136c82408548240e28cb6a144a884653309024513) (encoded 8 4 0xe34629094d82d131941c5190832916a251431c2d11124d130289a422) (encoded 16 5 0x20300323240310243714978975964aa6f66d71d79d7e986582824530790860850f8697c220571300752945522c302410030004011000400000100000200000000020010340101343000020) (encoded 16 5 0x10000000000000000000000000000000000000000060010000010000000000000480000000000020001602f40c0045304a221062601020202521101000002000000100201) frob38 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 76 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 76 (by decide) (by decide) (by decide) R76 frob76 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 38 at hle
  change d ∣ 76 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he19 : d = 19
  · subst d; exact coprime19
  by_cases he38 : d = 38
  · subst d; exact coprime38
  interval_cases d <;> norm_num at *
end Factor173

namespace Factor174
def F : Digits := (encodedSized 16 1 16 0x1979453724815766)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 11 F 0 R0 := rootStep 11 _
def R1 : Digits := (encodedSized 2 1 12 0x800)
theorem u1 : PowerClaim 11 F R0 1 R0 := powOneStep 11 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 11 F R0 2 r1_2 := by
  exact mulStep 11 F R0 R0 r1_2 (Digits.leaf []) R0 4 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 11 F R0 4 r1_4 := by
  exact mulStep 11 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 4 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 11 F R0 5 r1_5 := by
  exact mulStep 11 F r1_4 R0 r1_5 (Digits.leaf []) R0 4 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 11 F R0 10 r1_10 := by
  exact mulStep 11 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 4 5 5 10 (by decide) p1_5 p1_5 (by decide)
theorem p1_11 : PowerClaim 11 F R0 11 R1 := by
  exact mulStep 11 F r1_10 R0 R1 (Digits.leaf []) R0 4 10 1 11 (by decide) p1_10 u1 (by decide)
theorem frob1 : FrobClaim 11 F 1 R1 :=
  powerStepAt 11 F R0 R1 0 1 (by decide) frob0 p1_11
def R2 : Digits := (encodedSized 16 1 15 0x50111958aa64537)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 16 1 15 0x58705a24aa81489)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf [4, 2, 0, 7, 4, 8, 2, 1]) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 1 15 0x213581976141705)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 14 0x39a99506439749) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 1 14 0x1a05951a873416)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x25a55aa07aa) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 1 15 0xa58233738864160)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 8 1 12 0x228464fb6) R1 5 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0xa3aa7407288) R1 5 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 1 15 0x86a390695655232)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 1 14 0x7244a58a5a1454)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 1 14 0x36190311155662) R2 5 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 1 15 0x7415169a444557a)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 1 12 0x552782a6a3a1) R2 5 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 1 15 0x6207767675a3960)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 1 14 0x22284841a64a68) R2 5 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 1 15 0x5623617a2a53023)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 1 14 0x38aa036a670025) R2 5 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 1 14 0x3300493395aa25) R2 5 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 1 15 0x500768668930419)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 1 15 0xa056a6a30421063)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 1 14 0x949028607757a2) R3 5 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 1 15 0x433a79832a76139)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 1 14 0x12957a44047400) R3 5 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 1 15 0x914577602565842)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 1 14 0xa2523784a2284a) R3 5 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 1 15 0xa3133a076901283)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 1 14 0x4498936807a632) R3 5 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 1 14 0x32a326330672a5) R3 5 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 1 15 0x483884562585802)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 1 14 0x8102605068a082)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 1 14 0x362511169aa854) R4 5 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 1 15 0x71a199784469707)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 1 12 0x916021504745) R4 5 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 1 15 0x1628a8322473030)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 1 14 0x29a49921a62a35) R4 5 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 1 14 0x633375000477a1)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 1 14 0x13603484a8a649) R4 5 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 1 13 0x89a8240031533) R4 5 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 1 15 0x46a898916710661)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 1 15 0x102a836a0a11533)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 1 14 0x58361739728132) R5 5 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 1 15 0x73686a70686aa74)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 1 14 0x121a090587a51a) R5 5 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 1 15 0x564560822310033)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 1 14 0x63040a5987571a) R5 5 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 1 15 0x762782a2587a663)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 1 14 0x30052081749211) R5 5 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 1 14 0x64a1469538a62a) R5 5 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 1 15 0xa3877a595713213)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 1 14 0xa56120617aa5a3)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 1 14 0x53a69547a56287) R6 5 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 1 15 0x725093903497653)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 1 12 0x1318911094a1) R6 5 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 1 15 0x761629596215308)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 1 14 0x67885475a13a11) R6 5 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 1 15 0x24a755703932158)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 1 14 0x565886417861a2) R6 5 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 1 14 0x806796a868a86a) R6 5 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 8 1 14 0x344d48847ba)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 1 15 0x254553525174995)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 1 14 0x1709a368350988) R7 5 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 1 15 0x40854a096a73204)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 1 14 0x463a4227347869) R7 5 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 1 14 0x639620a36a4236)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 1 14 0x745a2947805911) R7 5 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 1 15 0x123719779673602)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 1 12 0x394097725042) R7 5 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 1 14 0xaa572372456448) R7 5 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 1 15 0x4a20492831497a8)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 1 13 0xa025596343130)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 1 12 0x3a6073441198) R8 5 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 1 15 0x8a8396586056361)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 1 10 0x1248440619) R8 5 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 1 15 0xa98715096350402)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 1 13 0x4119406631750) R8 5 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 1 15 0x683738858063727)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 1 14 0x164a1956723125) R8 5 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 1 13 0x31a8268759581) R8 5 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 1 15 0xa968517a9370240)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 1 15 0x19212a10509a947)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 1 14 0x52882648214904) R9 5 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 1 15 0x903319760781673)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 1 14 0x19843233530164) R9 5 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 1 15 0x59543599a55a850)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 1 14 0x38390701513444) R9 5 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 1 15 0x3a3820628815a17)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 1 14 0x38521739237518) R9 5 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 1 14 0x162258300a5132) R9 5 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 1 15 0x1775995701169a1)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 1 15 0xa01118080260938)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 1 14 0x168252368308a6) R10 5 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 1 15 0x58a816a33460546)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 1 14 0x12698423592956) R10 5 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 1 15 0x90865123a007373)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 1 14 0x65531739689675) R10 5 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 1 15 0x777815715636033)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 1 14 0x4805a326374a01) R10 5 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 1 14 0x490a6357056769) R10 5 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 1 15 0xa19835912302299)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 1 15 0xa7a708632245947)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 1 14 0x1509782613910a) R11 5 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 1 14 0x14959489a17506)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 1 14 0x1a9a666aa32149) R11 5 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 1 15 0x98a584560287862)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 1 13 0x1286471a31018) R11 5 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 1 15 0x509677318432535)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 1 14 0x493334a0a60009) R11 5 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 1 14 0x510933000aa783) R11 5 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 1 14 0x71584653117676)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 1 15 0x980524998874447)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 1 14 0x10902382161a35) R12 5 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 1 15 0x619627701111600)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 1 14 0x49a04a305aa03a) R12 5 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 1 15 0x6946a2654a59920)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 1 14 0x54835869024670) R12 5 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 1 15 0x1703a9157718828)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 1 14 0x34624778479616) R12 5 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 1 14 0xa374a951792110) R12 5 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 1 15 0x535358830230747)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 1 15 0x9872703a0492448)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 1 12 0x5270a8224651) R13 5 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 1 15 0x1798a3835815816)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 1 14 0x494298762006a6) R13 5 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 1 15 0x14aa27757a46006)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 1 13 0x7904509850a35) R13 5 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 1 15 0x3470a40a80a8316)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 1 14 0x1a5973229a3845) R13 5 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 1 13 0xa712a33a51383) R13 5 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (Digits.leaf [0, 1])
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 1 15 0x97a862308433261)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 1 14 0x33011905905948) R14 5 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 1 15 0xa39650910605644)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 1 14 0x42767767392905) R14 5 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 1 15 0x9a8a513a828484a)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 1 14 0x62018628a40403) R14 5 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 1 15 0x6982379202a4a64)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 1 14 0x41975280231905) R14 5 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 1 14 0x8212aa96317731) R14 5 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 1 15 0x904964197773670) (encoded 16 1 0x97a99571129) (encoded 32 2 0x8652fcdff3a9ff59c73926ad04084c5) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 11 F 3 := by
  refine ⟨coprimeStep 11 3 F R3 (encodedSized 16 1 15 0x86a390695655222) (encodedSized 16 1 15 0xa10a67086a8a57a) (encoded 16 1 0x38289a98455a85) (encoded 16 2 0x190d00001001007001147941) (encoded 16 2 0x73112001051c20000000010000000) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 11 F 5 := by
  refine ⟨coprimeStep 11 5 F R5 (encodedSized 16 1 15 0x4838845625858a2) (encodedSized 16 1 15 0x5828742774897a3) (encoded 16 1 0x9267a53843522a) (encoded 8 2 0x220b18600000000000015) (encoded 32 2 0x10000300001001498310a498c96a56e39000) frob5 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 15 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 15 (by decide) (by decide) (by decide) R15 frob15 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 7 at hle
  change d ∣ 15 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he5 : d = 5
  · subst d; exact coprime5
  interval_cases d <;> norm_num at *
end Factor174
