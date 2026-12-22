import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor121
def F : Digits := (encodedSized 4 4 69 0x149124a5604924924924924924908606199)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 3 F 0 R0 := rootStep 3 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem u1 : PowerClaim 3 F R0 1 R0 := powOneStep 3 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 3 F R0 2 r1_2 := by
  exact mulStep 3 F R0 R0 r1_2 (Digits.leaf []) R0 7 1 1 2 (by decide) u1 u1 (by decide)
theorem p1_3 : PowerClaim 3 F R0 3 R1 := by
  exact mulStep 3 F r1_2 R0 R1 (Digits.leaf []) R0 7 2 1 3 (by decide) p1_2 u1 (by decide)
theorem frob1 : FrobClaim 3 F 1 R1 :=
  powerStepAt 3 F R0 R1 0 1 (by decide) frob0 p1_3
def R2 : Digits := (encodedSized 2 1 10 0x200)
theorem u2 : PowerClaim 3 F R1 1 R1 := powOneStep 3 _ _
def r2_2 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p2_2 : PowerClaim 3 F R1 2 r2_2 := by
  exact mulStep 3 F R1 R1 r2_2 (Digits.leaf []) R1 7 1 1 2 (by decide) u2 u2 (by decide)
theorem p2_3 : PowerClaim 3 F R1 3 R2 := by
  exact mulStep 3 F r2_2 R1 R2 (Digits.leaf []) R1 7 2 1 3 (by decide) p2_2 u2 (by decide)
theorem frob2 : FrobClaim 3 F 2 R2 :=
  powerStepAt 3 F R1 R2 1 2 (by decide) frob1 p2_3
def R3 : Digits := (encodedSized 2 2 28 0x8000000)
theorem u3 : PowerClaim 3 F R2 1 R2 := powOneStep 3 _ _
def r3_2 : Digits := (encodedSized 2 2 19 0x40000)
theorem p3_2 : PowerClaim 3 F R2 2 r3_2 := by
  exact mulStep 3 F R2 R2 r3_2 (Digits.leaf []) R2 7 1 1 2 (by decide) u3 u3 (by decide)
theorem p3_3 : PowerClaim 3 F R2 3 R3 := by
  exact mulStep 3 F r3_2 R2 R3 (Digits.leaf []) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
theorem frob3 : FrobClaim 3 F 3 R3 :=
  powerStepAt 3 F R2 R3 2 3 (by decide) frob2 p3_3
def R4 : Digits := (encodedSized 4 4 68 0x6a6619a412492492492452492495285524)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 2 3 55 0x40000000000000)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (Digits.leaf []) R3 7 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 1 14 0x6452648) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 4 68 0x4495a008a10a9a4a19529929821a1a006a)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 4 67 0x19250441140004a4855551a848121a6855)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 4 67 0x12a5418282a81805812052a6a09885a926) R4 8 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 4 66 0x460604aa948440168511126995a581401) R4 8 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 4 68 0x5059465048049264426585a04a0a6459a0)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 4 68 0x46592521a881666a92292a080106099090)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 4 67 0x18664a90495856a0511aa112a156222811) R5 8 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 4 67 0x182222666a405006a925456aa446548840) R5 8 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 4 68 0x4261a5225a61a488684268a9590426a822)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 4 68 0xa6262900a05886285a660a1a0600a9aa12)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 4 67 0x145948891585986a45464452a4044006a5) R6 8 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 4 67 0x2948152212a2405a290141040598668625) R6 8 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 4 68 0x6041a502116946a8048a1a081115944542)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 4 68 0xa651a1280120006225a26112898a558662)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 4 67 0x19660262642a404581849282a98265058a) R7 8 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 4 67 0x2151998a560a2aa226690818528825022a) R7 8 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 4 67 0x2452a429590146190414581208980a0811)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 4 66 0x419051a69a9541452aa886248801198a2)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 4 67 0x111404594594461825522295660282a41a) R8 8 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 4 65 0x16259a452081425659112112108964a00) R8 8 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 4 67 0x29266012a216650a20629848546a9469a9)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 4 68 0x52582a19628662881a56541a686a41648a)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 4 65 0x11588961421250152628a96604a694a02) R9 8 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 4 66 0x91624260a66561a05294061491a140185) R9 8 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 4 68 0x60916246a5a2a91826819a999a1a9a8566)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 4 67 0x19420a6814a1292a161858488596100528)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 4 65 0x15661646894919a2a165a14a5862a4121) R10 8 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 4 65 0x24a166204856662049625100806a5a0a9) R10 8 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 4 68 0x49a4992461000954022aa029858a125214)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 4 68 0x9660a2622a204266a26052aa9428909488)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 4 67 0x1108996a10095455804508092821415121) R11 8 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 4 67 0x20155a54854914a2446919a21816906510) R11 8 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 4 68 0x94888591928462201440696a091682a888)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 4 68 0x85962222a8914a82624549884218a0852a)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 4 67 0x1a60a54962110950091182205164580a49) R12 8 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 4 67 0x2548811959a415100982868908a1028210) R12 8 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 4 68 0x90062845a9021299a55024121106254902)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 4 68 0x6a6a955aa494aa5a5126524455969aaaaa)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 4 67 0x125aa29950522116996582852691851109) R13 8 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 4 67 0x2101211465996508542599120252999429) R13 8 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 4 68 0x69899229a5a08a646495425852a1868482)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 4 68 0x46aa045050604a444429492a259404169a)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 4 67 0x11281580548a14545502a4011009612402) R14 8 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 4 67 0x2869281948868442081a424066a2109a42) R14 8 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 4 68 0x8a6a8660889969a0a086192256599a844a)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 4 65 0x22004a1202509a651a8291a1601068016)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 4 67 0x12212622481a92649a99a185060a1a4a56) R15 8 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 64 0xa54112441089998a244a5886512192aa) R15 8 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 4 68 0x598908495a24551a2218648a6a66821416)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 4 67 0x2168112815240049958260442420968291)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 4 67 0x1809a00562a084648854598492218191a8) R16 8 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 4 66 0x642412489a4520665a125682a999924a4) R16 8 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 4 68 0x9842064a965619412a82092a019a4a4826)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 4 65 0x2021aa14aa6804992880251445a061a82)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 4 67 0x15152022a1a15a1128a6684149261a0a82) R17 8 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 64 0x8465950941586028a8405a68aa800152) R17 8 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 4 67 0x244112299402aa9aa10449006688508189)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 4 68 0x5a00866454189850a98a229882419a8942)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 4 67 0x10a2101251449084098598558544a64412) R18 8 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 4 67 0x246a8510a418889822066a280264528650) R18 8 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 4 68 0x46998015980180812918a648a421529091)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 4 67 0x190196022a5166525456a12a946409926a)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 4 65 0x1144518a6846658280294a021991a2696) R19 8 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 4 65 0x210901a6a84200211962960288094a625) R19 8 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 4 68 0x96694868a89a82a4441191928041612048)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 4 68 0x60a908259a6119529a44a8896559684110)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 4 67 0x1891a04a240a8a2a021824950805511195) R20 8 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 4 67 0x14800455aaa98664621482664211a24524) R20 8 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 4 68 0x526268201015149822669145695a515590)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 4 68 0x6a0aa59090166a9425540a9a4912500091)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 4 67 0x12299551aaa08885a5465a2254454a9a4a) R21 8 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 4 67 0x21a091555890486260a280a24226421118) R21 8 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 4 68 0xa85140850192264959501518644122550a)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 4 68 0x6858218810a888a5996a94959526088401)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 4 67 0x1496428055a1542a2a455555210114090a) R22 8 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 4 67 0x1a10016890a4a285645961502046006a29) R22 8 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 4 68 0x6181049691a9a58884a45a61425064a659)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 4 67 0x25a8461851a09149299242941482492a49)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 4 67 0x16590a6989a890a1254629941281244910) R23 8 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 4 66 0x604181464220282154154a81541264859) R23 8 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 4 66 0xa04224154090149645496884885061a54)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 4 68 0xa951569962829a9890a824886989984800)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 4 67 0x11a41682142169606519aa590884665019) R24 8 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 4 67 0x26514100a90650a8aa4060264551065458) R24 8 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 4 68 0x8122084a62a586062128a5865095012588)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 4 68 0x4a606aa4a1290640a9562061654669a994)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 63 0x144012046214864a6a862414a4890228) R25 8 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 4 65 0x2129a1291a556a00aa66a968285512864) R25 8 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 4 66 0x900aa1112a91121468a1a5a1985554209)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 4 68 0x562022628444241416599a20482a020080)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 4 67 0x19462a056501024a955229a82550864090) R26 8 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 4 67 0x22822a9891a8a61614410801846a414212) R26 8 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 4 68 0x5468498168820995584959804649920a16)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 4 68 0x4606a692018240aa6888019286aa522905)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 63 0x11296986a96594461292640622119050) R27 8 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 4 65 0x2850868492a4181a9a9652a6024942146) R27 8 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 4 68 0x4489456a5a5994a14801208a659a068a59)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 4 68 0x919585a4aa249629992184528455081a1a)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 4 67 0x1668995a0259469aa846028a18a5820006) R28 8 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 4 67 0x26a8a64600a61a88021a1a0a9015246444) R28 8 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 4 68 0x9a959a8a4a2585488814096a44515a6501)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 4 67 0x252626a54466144a00a258a46154140191)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 4 67 0x18685982108a85a81251a0015464a6a404) R29 8 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 4 66 0xa6800145862495940a695001804121458) R29 8 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 4 68 0x46a8599482089614486915686880526560)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 4 68 0x664a9a592594610810a50a290a6599a226)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 4 67 0x106920a2621818029516a290006a492046) R30 8 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 4 67 0x20426105822904966a9122a28126266292) R30 8 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 4 66 0x80060995622a666246251a0459182221a)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 4 67 0x29820089842116926159946890a80a5664)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 4 67 0x189a5559a299a9896404024425861aa908) R31 8 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 4 66 0x8100099261418a0840462549a1a019649) R31 8 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 64 0x689422aaa041a62150016a0996024114)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 4 68 0x902995490a42455655908a2085aa654a44)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 3 63 0x191505aa115845085964911286112189) R32 8 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 4 65 0x169559594605500451254145054aa1664) R32 8 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 4 67 0x12a0829a8a166849809651516869888454)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 4 68 0x9aa25aa1260151614581141a54a09a58a0)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 59 0x12404114a1610680a5a149166055a0) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 63 0x229192288a65620a2450661a58008a18) R33 8 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 4 68 0x880a25416a6486440424a26292111a5264)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 4 66 0x956a4a884641196121056860091990059)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 4 65 0x1a09221a8669261890451a55a56865152) R34 8 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 3 64 0xa0002998215a500696a48aa8a61a2a50) R34 8 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (encodedSized 4 4 68 0x40a54945a64265490a9014a516a4822201)
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 4 68 0x82621015401545a086418291165a288148)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 4 67 0x1852595148504425255a91108469641664) R35 8 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 4 67 0x1a091496005249a148945245a58280222a) R35 8 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
def R37 : Digits := (encodedSized 4 4 68 0x685a109a695066a49aa2504501582a2840)
theorem u37 : PowerClaim 3 F R36 1 R36 := powOneStep 3 _ _
def r37_2 : Digits := (encodedSized 4 4 67 0x1968892281555464a99a02651581609602)
theorem p37_2 : PowerClaim 3 F R36 2 r37_2 := by
  exact mulStep 3 F R36 R36 r37_2 (encodedSized 4 4 67 0x19262a2809661a92992a14a60644a52a0a) R36 8 1 1 2 (by decide) u37 u37 (by decide)
theorem p37_3 : PowerClaim 3 F R36 3 R37 := by
  exact mulStep 3 F r37_2 R36 R37 (encodedSized 4 4 66 0x52a211aa869a94099591600289015628a) R36 8 2 1 3 (by decide) p37_2 u37 (by decide)
theorem frob37 : FrobClaim 3 F 37 R37 :=
  powerStepAt 3 F R36 R37 36 37 (by decide) frob36 p37_3
def R38 : Digits := (encodedSized 4 4 65 0x1965114461a660485021a8666159a0452)
theorem u38 : PowerClaim 3 F R37 1 R37 := powOneStep 3 _ _
def r38_2 : Digits := (encodedSized 4 4 66 0xaa2018aa22a942141021244414a524916)
theorem p38_2 : PowerClaim 3 F R37 2 r38_2 := by
  exact mulStep 3 F R37 R37 r38_2 (encodedSized 4 4 67 0x125442a880159069010629604089928a91) R37 8 1 1 2 (by decide) u38 u38 (by decide)
theorem p38_3 : PowerClaim 3 F R37 3 R38 := by
  exact mulStep 3 F r38_2 R37 R38 (encodedSized 4 4 65 0x240190520518922294549944a10a05625) R37 8 2 1 3 (by decide) p38_2 u38 (by decide)
theorem frob38 : FrobClaim 3 F 38 R38 :=
  powerStepAt 3 F R37 R38 37 38 (by decide) frob37 p38_3
def R39 : Digits := (encodedSized 4 4 68 0x654252a960141625019104905865946496)
theorem u39 : PowerClaim 3 F R38 1 R38 := powOneStep 3 _ _
def r39_2 : Digits := (encodedSized 4 4 68 0x821542561121480184266a4a2a29658528)
theorem p39_2 : PowerClaim 3 F R38 2 r39_2 := by
  exact mulStep 3 F R38 R38 r39_2 (encodedSized 4 3 61 0x10586620669a24a5152646648862509) R38 8 1 1 2 (by decide) u39 u39 (by decide)
theorem p39_3 : PowerClaim 3 F R38 3 R39 := by
  exact mulStep 3 F r39_2 R38 R39 (encodedSized 4 3 64 0xa0952500858491a1a952215229541805) R38 8 2 1 3 (by decide) p39_2 u39 (by decide)
theorem frob39 : FrobClaim 3 F 39 R39 :=
  powerStepAt 3 F R38 R39 38 39 (by decide) frob38 p39_3
def R40 : Digits := (encodedSized 4 4 67 0x190069259990645956a551a59246056615)
theorem u40 : PowerClaim 3 F R39 1 R39 := powOneStep 3 _ _
def r40_2 : Digits := (encodedSized 4 4 67 0x18619a64069288a10a821a450a86112496)
theorem p40_2 : PowerClaim 3 F R39 2 r40_2 := by
  exact mulStep 3 F R39 R39 r40_2 (encodedSized 4 4 67 0x106682120645042451106220aaa158951a) R39 8 1 1 2 (by decide) u40 u40 (by decide)
theorem p40_3 : PowerClaim 3 F R39 3 R40 := by
  exact mulStep 3 F r40_2 R39 R40 (encodedSized 4 4 66 0x480649604624698929a2281aa02951590) R39 8 2 1 3 (by decide) p40_2 u40 (by decide)
theorem frob40 : FrobClaim 3 F 40 R40 :=
  powerStepAt 3 F R39 R40 39 40 (by decide) frob39 p40_3
def R41 : Digits := (encodedSized 4 4 68 0xa892099a2a18a01aa68586240868262816)
theorem u41 : PowerClaim 3 F R40 1 R40 := powOneStep 3 _ _
def r41_2 : Digits := (encodedSized 4 4 68 0x485528558a1621499259661a9845aa2284)
theorem p41_2 : PowerClaim 3 F R40 2 r41_2 := by
  exact mulStep 3 F R40 R40 r41_2 (encodedSized 4 4 65 0x109aa18200160168892246a1112649819) R40 8 1 1 2 (by decide) u41 u41 (by decide)
theorem p41_3 : PowerClaim 3 F R40 3 R41 := by
  exact mulStep 3 F r41_2 R40 R41 (encodedSized 4 4 66 0x5811692489a6460989908080a59691505) R40 8 2 1 3 (by decide) p41_2 u41 (by decide)
theorem frob41 : FrobClaim 3 F 41 R41 :=
  powerStepAt 3 F R40 R41 40 41 (by decide) frob40 p41_3
def R42 : Digits := (encodedSized 4 4 68 0xaa259a6106a259454aa018a566aa956448)
theorem u42 : PowerClaim 3 F R41 1 R41 := powOneStep 3 _ _
def r42_2 : Digits := (encodedSized 4 4 68 0x8189004160008280040425654224282245)
theorem p42_2 : PowerClaim 3 F R41 2 r42_2 := by
  exact mulStep 3 F R41 R41 r42_2 (encodedSized 4 4 67 0x166a54122819225918068a49aa86514420) R41 8 1 1 2 (by decide) u42 u42 (by decide)
theorem p42_3 : PowerClaim 3 F R41 3 R42 := by
  exact mulStep 3 F r42_2 R41 R42 (encodedSized 4 4 67 0x119896455852001144444146a069aaa542) R41 8 2 1 3 (by decide) p42_2 u42 (by decide)
theorem frob42 : FrobClaim 3 F 42 R42 :=
  powerStepAt 3 F R41 R42 41 42 (by decide) frob41 p42_3
def R43 : Digits := (encodedSized 4 4 67 0x19111896a4a5159125184524112689052a)
theorem u43 : PowerClaim 3 F R42 1 R42 := powOneStep 3 _ _
def r43_2 : Digits := (encodedSized 4 4 68 0xa22209a0a8902626041689996849242a56)
theorem p43_2 : PowerClaim 3 F R42 2 r43_2 := by
  exact mulStep 3 F R42 R42 r43_2 (encodedSized 4 4 67 0x160a4aa2100082582994428194885929a1) R42 8 1 1 2 (by decide) u43 u43 (by decide)
theorem p43_3 : PowerClaim 3 F R42 3 R43 := by
  exact mulStep 3 F r43_2 R42 R43 (encodedSized 4 4 67 0x1526860866616a50865a26269549546461) R42 8 2 1 3 (by decide) p43_2 u43 (by decide)
theorem frob43 : FrobClaim 3 F 43 R43 :=
  powerStepAt 3 F R42 R43 42 43 (by decide) frob42 p43_3
def R44 : Digits := (encodedSized 4 4 67 0x16612241a15066944904a298891a9214a0)
theorem u44 : PowerClaim 3 F R43 1 R43 := powOneStep 3 _ _
def r44_2 : Digits := (encodedSized 4 4 68 0x5a682428010902569661192205862615a6)
theorem p44_2 : PowerClaim 3 F R43 2 r44_2 := by
  exact mulStep 3 F R43 R43 r44_2 (encodedSized 4 4 65 0x108549a5a69a0146286446a020a541162) R43 8 1 1 2 (by decide) u44 u44 (by decide)
theorem p44_3 : PowerClaim 3 F R43 3 R44 := by
  exact mulStep 3 F r44_2 R43 R44 (encodedSized 4 4 66 0x625684591584aa482849a8812602a0265) R43 8 2 1 3 (by decide) p44_2 u44 (by decide)
theorem frob44 : FrobClaim 3 F 44 R44 :=
  powerStepAt 3 F R43 R44 43 44 (by decide) frob43 p44_3
def R45 : Digits := (encodedSized 4 4 67 0x2a511a92a8981164468199554a82640041)
theorem u45 : PowerClaim 3 F R44 1 R44 := powOneStep 3 _ _
def r45_2 : Digits := (encodedSized 4 4 68 0x821962161682a6a9628618119011246694)
theorem p45_2 : PowerClaim 3 F R44 2 r45_2 := by
  exact mulStep 3 F R44 R44 r45_2 (encodedSized 4 4 65 0x151668595159414601158546461001018) R44 8 1 1 2 (by decide) u45 u45 (by decide)
theorem p45_3 : PowerClaim 3 F R44 3 R45 := by
  exact mulStep 3 F r45_2 R44 R45 (encodedSized 4 4 66 0x8699561a541994a94aaa56549848a4a4a) R44 8 2 1 3 (by decide) p45_2 u45 (by decide)
theorem frob45 : FrobClaim 3 F 45 R45 :=
  powerStepAt 3 F R44 R45 44 45 (by decide) frob44 p45_3
def R46 : Digits := (encodedSized 4 4 68 0xa1621960295145098225a06041962a4201)
theorem u46 : PowerClaim 3 F R45 1 R45 := powOneStep 3 _ _
def r46_2 : Digits := (encodedSized 4 4 68 0x94a1219a1a18494a18152a641a81849155)
theorem p46_2 : PowerClaim 3 F R45 2 r46_2 := by
  exact mulStep 3 F R45 R45 r46_2 (encodedSized 4 4 65 0x169868a1828aa46140a0462888a6a9818) R45 8 1 1 2 (by decide) u46 u46 (by decide)
theorem p46_3 : PowerClaim 3 F R45 3 R46 := by
  exact mulStep 3 F r46_2 R45 R46 (encodedSized 4 4 66 0x61202548686a2820202119168560a2624) R45 8 2 1 3 (by decide) p46_2 u46 (by decide)
theorem frob46 : FrobClaim 3 F 46 R46 :=
  powerStepAt 3 F R45 R46 45 46 (by decide) frob45 p46_3
def R47 : Digits := (encodedSized 4 4 68 0x688158a642246659694959991020115291)
theorem u47 : PowerClaim 3 F R46 1 R46 := powOneStep 3 _ _
def r47_2 : Digits := (encodedSized 4 4 67 0x12154aa2a269a100664094962005652482)
theorem p47_2 : PowerClaim 3 F R46 2 r47_2 := by
  exact mulStep 3 F R46 R46 r47_2 (encodedSized 4 4 67 0x148aa4945465050914a50949541664864a) R46 8 1 1 2 (by decide) u47 u47 (by decide)
theorem p47_3 : PowerClaim 3 F R46 3 R47 := by
  exact mulStep 3 F r47_2 R46 R47 (encodedSized 4 4 66 0x84664219945a04460a40001680526aaa5) R46 8 2 1 3 (by decide) p47_2 u47 (by decide)
theorem frob47 : FrobClaim 3 F 47 R47 :=
  powerStepAt 3 F R46 R47 46 47 (by decide) frob46 p47_3
def R48 : Digits := (encodedSized 4 4 68 0x8a616855250986056a2890102542222489)
theorem u48 : PowerClaim 3 F R47 1 R47 := powOneStep 3 _ _
def r48_2 : Digits := (encodedSized 4 4 67 0x29466629a5a4a2852a246a65055940148a)
theorem p48_2 : PowerClaim 3 F R47 2 r48_2 := by
  exact mulStep 3 F R47 R47 r48_2 (encodedSized 4 4 67 0x1246a5a8269156a64a26a565109a486142) R47 8 1 1 2 (by decide) u48 u48 (by decide)
theorem p48_3 : PowerClaim 3 F R47 3 R48 := by
  exact mulStep 3 F r48_2 R47 R48 (encodedSized 4 4 66 0x9926281220a52024554240941218166a5) R47 8 2 1 3 (by decide) p48_2 u48 (by decide)
theorem frob48 : FrobClaim 3 F 48 R48 :=
  powerStepAt 3 F R47 R48 47 48 (by decide) frob47 p48_3
def R49 : Digits := (encodedSized 4 4 67 0x2a99555814865906558815982452408245)
theorem u49 : PowerClaim 3 F R48 1 R48 := powOneStep 3 _ _
def r49_2 : Digits := (encodedSized 4 4 68 0x800a9294a6562489109605425955069466)
theorem p49_2 : PowerClaim 3 F R48 2 r49_2 := by
  exact mulStep 3 F R48 R48 r49_2 (encodedSized 4 4 67 0x180a1491a0a566160542169a90468586aa) R48 8 1 1 2 (by decide) u49 u49 (by decide)
theorem p49_3 : PowerClaim 3 F R48 3 R49 := by
  exact mulStep 3 F r49_2 R48 R49 (encodedSized 4 4 67 0x1a0449169045959440591651089a445929) R48 8 2 1 3 (by decide) p49_2 u49 (by decide)
theorem frob49 : FrobClaim 3 F 49 R49 :=
  powerStepAt 3 F R48 R49 48 49 (by decide) frob48 p49_3
def R50 : Digits := (encodedSized 4 4 68 0xa908651924a66566542582a258a0099606)
theorem u50 : PowerClaim 3 F R49 1 R49 := powOneStep 3 _ _
def r50_2 : Digits := (encodedSized 4 4 68 0x4a5650221aa18644999105441918a14244)
theorem p50_2 : PowerClaim 3 F R49 2 r50_2 := by
  exact mulStep 3 F R49 R49 r50_2 (encodedSized 4 4 65 0x16189992602a2a96255486526906996a9) R49 8 1 1 2 (by decide) u50 u50 (by decide)
theorem p50_3 : PowerClaim 3 F R49 3 R50 := by
  exact mulStep 3 F r50_2 R49 R50 (encodedSized 4 4 66 0x802286556229501590120950245460495) R49 8 2 1 3 (by decide) p50_2 u50 (by decide)
theorem frob50 : FrobClaim 3 F 50 R50 :=
  powerStepAt 3 F R49 R50 49 50 (by decide) frob49 p50_3
def R51 : Digits := (encodedSized 4 4 67 0x22a58495a115848498169a000114429851)
theorem u51 : PowerClaim 3 F R50 1 R50 := powOneStep 3 _ _
def r51_2 : Digits := (encodedSized 4 4 68 0xa9484a929a19889280169a845a64a56909)
theorem p51_2 : PowerClaim 3 F R50 2 r51_2 := by
  exact mulStep 3 F R50 R50 r51_2 (encodedSized 4 4 67 0x1688a496800498228a4515260404252548) R50 8 1 1 2 (by decide) u51 u51 (by decide)
theorem p51_3 : PowerClaim 3 F R50 3 R51 := by
  exact mulStep 3 F r51_2 R50 R51 (encodedSized 4 4 67 0x16aa2a825428a19611a61a11205489a801) R50 8 2 1 3 (by decide) p51_2 u51 (by decide)
theorem frob51 : FrobClaim 3 F 51 R51 :=
  powerStepAt 3 F R50 R51 50 51 (by decide) frob50 p51_3
def R52 : Digits := (encodedSized 4 4 68 0x51a25a0a5a684a804480509045609a4069)
theorem u52 : PowerClaim 3 F R51 1 R51 := powOneStep 3 _ _
def r52_2 : Digits := (encodedSized 4 4 67 0x2865564801992425495988510095a09226)
theorem p52_2 : PowerClaim 3 F R51 2 r52_2 := by
  exact mulStep 3 F R51 R51 r52_2 (encodedSized 4 4 65 0x181065a9a99100061424a845826a641a6) R51 8 1 1 2 (by decide) u52 u52 (by decide)
theorem p52_3 : PowerClaim 3 F R51 3 R52 := by
  exact mulStep 3 F r52_2 R51 R52 (encodedSized 4 4 65 0x11550a6818455599000a56825a1202551) R51 8 2 1 3 (by decide) p52_2 u52 (by decide)
theorem frob52 : FrobClaim 3 F 52 R52 :=
  powerStepAt 3 F R51 R52 51 52 (by decide) frob51 p52_3
def R53 : Digits := (encodedSized 4 4 68 0x89090642a2a4624061526151a888284595)
theorem u53 : PowerClaim 3 F R52 1 R52 := powOneStep 3 _ _
def r53_2 : Digits := (encodedSized 4 4 67 0x2205521266852a90918a9458506a560504)
theorem p53_2 : PowerClaim 3 F R52 2 r53_2 := by
  exact mulStep 3 F R52 R52 r53_2 (encodedSized 4 4 67 0x140448a8416a1a40428a90612a51a09225) R52 8 1 1 2 (by decide) u53 u53 (by decide)
theorem p53_3 : PowerClaim 3 F R52 3 R53 := by
  exact mulStep 3 F r53_2 R52 R53 (encodedSized 4 4 66 0x8964065820192896694610945a815455a) R52 8 2 1 3 (by decide) p53_2 u53 (by decide)
theorem frob53 : FrobClaim 3 F 53 R53 :=
  powerStepAt 3 F R52 R53 52 53 (by decide) frob52 p53_3
def R54 : Digits := (encodedSized 4 4 68 0x964292a658596119615a519a4698594a24)
theorem u54 : PowerClaim 3 F R53 1 R53 := powOneStep 3 _ _
def r54_2 : Digits := (encodedSized 4 4 65 0x280680999045660944122652862442915)
theorem p54_2 : PowerClaim 3 F R53 2 r54_2 := by
  exact mulStep 3 F R53 R53 r54_2 (encodedSized 4 4 67 0x188a5011a40811212a6452559146612084) R53 8 1 1 2 (by decide) u54 u54 (by decide)
theorem p54_3 : PowerClaim 3 F R53 3 R54 := by
  exact mulStep 3 F r54_2 R53 R54 (encodedSized 4 3 64 0x4464a61894a8161222068114a211a5a9) R53 8 2 1 3 (by decide) p54_2 u54 (by decide)
theorem frob54 : FrobClaim 3 F 54 R54 :=
  powerStepAt 3 F R53 R54 53 54 (by decide) frob53 p54_3
def R55 : Digits := (encodedSized 4 4 68 0x50816a89401441009228245a4448819555)
theorem u55 : PowerClaim 3 F R54 1 R54 := powOneStep 3 _ _
def r55_2 : Digits := (encodedSized 4 4 67 0x201a5a0856566506165a69580424646802)
theorem p55_2 : PowerClaim 3 F R54 2 r55_2 := by
  exact mulStep 3 F R54 R54 r55_2 (encodedSized 4 4 67 0x1220a1905485aa61286a0121a52a228a95) R54 8 1 1 2 (by decide) u55 u55 (by decide)
theorem p55_3 : PowerClaim 3 F R54 3 R55 := by
  exact mulStep 3 F r55_2 R54 R55 (encodedSized 4 4 66 0x55246a5a590a66992a504519895a40692) R54 8 2 1 3 (by decide) p55_2 u55 (by decide)
theorem frob55 : FrobClaim 3 F 55 R55 :=
  powerStepAt 3 F R54 R55 54 55 (by decide) frob54 p55_3
def R56 : Digits := (encodedSized 4 4 68 0x542885042a5a81581682828a8608001259)
theorem u56 : PowerClaim 3 F R55 1 R55 := powOneStep 3 _ _
def r56_2 : Digits := (encodedSized 4 4 68 0xa42125a2a099842518646926419815286a)
theorem p56_2 : PowerClaim 3 F R55 2 r56_2 := by
  exact mulStep 3 F R55 R55 r56_2 (encodedSized 4 4 67 0x14400a0129554200045024a2a62154465a) R55 8 1 1 2 (by decide) u56 u56 (by decide)
theorem p56_3 : PowerClaim 3 F R55 3 R56 := by
  exact mulStep 3 F r56_2 R55 R56 (encodedSized 4 4 67 0x29a04a9596a5100454aaa898a928916691) R55 8 2 1 3 (by decide) p56_2 u56 (by decide)
theorem frob56 : FrobClaim 3 F 56 R56 :=
  powerStepAt 3 F R55 R56 55 56 (by decide) frob55 p56_3
def R57 : Digits := (encodedSized 4 4 66 0xa9029a651559a42a59551a60992101842)
theorem u57 : PowerClaim 3 F R56 1 R56 := powOneStep 3 _ _
def r57_2 : Digits := (encodedSized 4 4 67 0x108468426868aa5aa44a90a55522981a16)
theorem p57_2 : PowerClaim 3 F R56 2 r57_2 := by
  exact mulStep 3 F R56 R56 r57_2 (encodedSized 4 4 67 0x164996526a09949682110405264208a5aa) R56 8 1 1 2 (by decide) u57 u57 (by decide)
theorem p57_3 : PowerClaim 3 F R56 3 R57 := by
  exact mulStep 3 F r57_2 R56 R57 (encodedSized 4 4 66 0x4698aa1608595195a08584a159a250018) R56 8 2 1 3 (by decide) p57_2 u57 (by decide)
theorem frob57 : FrobClaim 3 F 57 R57 :=
  powerStepAt 3 F R56 R57 56 57 (by decide) frob56 p57_3
def R58 : Digits := (encodedSized 4 4 67 0x15906099a111a604a4621029a459612aa6)
theorem u58 : PowerClaim 3 F R57 1 R57 := powOneStep 3 _ _
def r58_2 : Digits := (encodedSized 4 4 67 0x1124a0aa224064a525a516959621995a86)
theorem p58_2 : PowerClaim 3 F R57 2 r58_2 := by
  exact mulStep 3 F R57 R57 r58_2 (encodedSized 4 3 63 0x16895495094612a59408899425a4a8a6) R57 8 1 1 2 (by decide) u58 u58 (by decide)
theorem p58_3 : PowerClaim 3 F R57 3 R58 := by
  exact mulStep 3 F r58_2 R57 R58 (encodedSized 4 3 64 0x85295111a188924800595161922525a2) R57 8 2 1 3 (by decide) p58_2 u58 (by decide)
theorem frob58 : FrobClaim 3 F 58 R58 :=
  powerStepAt 3 F R57 R58 57 58 (by decide) frob57 p58_3
def R59 : Digits := (encodedSized 4 4 68 0x8014984121545280a18018950555954811)
theorem u59 : PowerClaim 3 F R58 1 R58 := powOneStep 3 _ _
def r59_2 : Digits := (encodedSized 4 4 68 0x652156988284015405655929a469515a89)
theorem p59_2 : PowerClaim 3 F R58 2 r59_2 := by
  exact mulStep 3 F R58 R58 r59_2 (encodedSized 4 4 65 0x16a896601828aa1a11162898028150868) R58 8 1 1 2 (by decide) u59 u59 (by decide)
theorem p59_3 : PowerClaim 3 F R58 3 R59 := by
  exact mulStep 3 F r59_2 R58 R59 (encodedSized 4 4 66 0x6a112426121aa82080595a152669a4561) R58 8 2 1 3 (by decide) p59_2 u59 (by decide)
theorem frob59 : FrobClaim 3 F 59 R59 :=
  powerStepAt 3 F R58 R59 58 59 (by decide) frob58 p59_3
def R60 : Digits := (encodedSized 4 4 68 0x600a86110158242926190659024461a810)
theorem u60 : PowerClaim 3 F R59 1 R59 := powOneStep 3 _ _
def r60_2 : Digits := (encodedSized 4 4 68 0xa8001a4548a2a299558aa2922666466480)
theorem p60_2 : PowerClaim 3 F R59 2 r60_2 := by
  exact mulStep 3 F R59 R59 r60_2 (encodedSized 4 4 67 0x1918994424a9116486616606a4a8409225) R59 8 1 1 2 (by decide) u60 u60 (by decide)
theorem p60_3 : PowerClaim 3 F R59 3 R60 := by
  exact mulStep 3 F r60_2 R59 R60 (encodedSized 4 4 67 0x112585219840949a6650626124266a5660) R59 8 2 1 3 (by decide) p60_2 u60 (by decide)
theorem frob60 : FrobClaim 3 F 60 R60 :=
  powerStepAt 3 F R59 R60 59 60 (by decide) frob59 p60_3
def R61 : Digits := (encodedSized 4 4 68 0x56924199562a9526450602840888a98985)
theorem u61 : PowerClaim 3 F R60 1 R60 := powOneStep 3 _ _
def r61_2 : Digits := (encodedSized 4 4 68 0x4aa28646a86618548490529020665a2961)
theorem p61_2 : PowerClaim 3 F R60 2 r61_2 := by
  exact mulStep 3 F R60 R60 r61_2 (encodedSized 4 4 67 0x11289602115815415a5a8522164aa22a1a) R60 8 1 1 2 (by decide) u61 u61 (by decide)
theorem p61_3 : PowerClaim 3 F R60 3 R61 := by
  exact mulStep 3 F r61_2 R60 R61 (encodedSized 4 4 67 0x1501909194622246522880915226156286) R60 8 2 1 3 (by decide) p61_2 u61 (by decide)
theorem frob61 : FrobClaim 3 F 61 R61 :=
  powerStepAt 3 F R60 R61 60 61 (by decide) frob60 p61_3
def R62 : Digits := (encodedSized 4 4 67 0x2a1499822998a919a0910122a166a2a544)
theorem u62 : PowerClaim 3 F R61 1 R61 := powOneStep 3 _ _
def r62_2 : Digits := (encodedSized 4 4 68 0x8a468aa624154a02566192956404a89a40)
theorem p62_2 : PowerClaim 3 F R61 2 r62_2 := by
  exact mulStep 3 F R61 R61 r62_2 (encodedSized 4 4 67 0x1696411886161802290968588840894541) R61 8 1 1 2 (by decide) u62 u62 (by decide)
theorem p62_3 : PowerClaim 3 F R61 3 R62 := by
  exact mulStep 3 F r62_2 R61 R62 (encodedSized 4 4 67 0x2111291a28294109526442216651091a28) R61 8 2 1 3 (by decide) p62_2 u62 (by decide)
theorem frob62 : FrobClaim 3 F 62 R62 :=
  powerStepAt 3 F R61 R62 61 62 (by decide) frob61 p62_3
def R63 : Digits := (encodedSized 4 4 67 0x114a21619612484089a556651828066a84)
theorem u63 : PowerClaim 3 F R62 1 R62 := powOneStep 3 _ _
def r63_2 : Digits := (encodedSized 4 4 68 0x88059456a06a996468550292a99a15111a)
theorem p63_2 : PowerClaim 3 F R62 2 r63_2 := by
  exact mulStep 3 F R62 R62 r63_2 (encodedSized 4 4 65 0x165948096921142069991a5528a500919) R62 8 1 1 2 (by decide) u63 u63 (by decide)
theorem p63_3 : PowerClaim 3 F R62 3 R63 := by
  exact mulStep 3 F r63_2 R62 R63 (encodedSized 4 4 66 0x48a99985610985aa22a4919a054456004) R62 8 2 1 3 (by decide) p63_2 u63 (by decide)
theorem frob63 : FrobClaim 3 F 63 R63 :=
  powerStepAt 3 F R62 R63 62 63 (by decide) frob62 p63_3
def R64 : Digits := (encodedSized 4 4 68 0x5965559aa52442219491959a59001986a9)
theorem u64 : PowerClaim 3 F R63 1 R63 := powOneStep 3 _ _
def r64_2 : Digits := (encodedSized 4 4 66 0x46a08516889981a1112464418a96112a6)
theorem p64_2 : PowerClaim 3 F R63 2 r64_2 := by
  exact mulStep 3 F R63 R63 r64_2 (encodedSized 4 4 65 0x182aa05611112016a8914912a06510811) R63 8 1 1 2 (by decide) u64 u64 (by decide)
theorem p64_3 : PowerClaim 3 F R63 3 R64 := by
  exact mulStep 3 F r64_2 R63 R64 (encodedSized 4 3 64 0x6126454215814256895680a69a15912a) R63 8 2 1 3 (by decide) p64_2 u64 (by decide)
theorem frob64 : FrobClaim 3 F 64 R64 :=
  powerStepAt 3 F R63 R64 63 64 (by decide) frob63 p64_3
def R65 : Digits := (encodedSized 4 4 67 0x1446248459a0050898a860261426a8a441)
theorem u65 : PowerClaim 3 F R64 1 R64 := powOneStep 3 _ _
def r65_2 : Digits := (encodedSized 4 4 68 0x6a8a5100804968290101206a1458800046)
theorem p65_2 : PowerClaim 3 F R64 2 r65_2 := by
  exact mulStep 3 F R64 R64 r65_2 (encodedSized 4 4 67 0x1529a9409956841a9624812aa022a4986a) R64 8 1 1 2 (by decide) u65 u65 (by decide)
theorem p65_3 : PowerClaim 3 F R64 3 R65 := by
  exact mulStep 3 F r65_2 R64 R65 (encodedSized 4 4 67 0x190a89a4164529a0a62202618924a11221) R64 8 2 1 3 (by decide) p65_2 u65 (by decide)
theorem frob65 : FrobClaim 3 F 65 R65 :=
  powerStepAt 3 F R64 R65 64 65 (by decide) frob64 p65_3
def R66 : Digits := (encodedSized 4 4 67 0x14124926185a908021614a858a0111141a)
theorem u66 : PowerClaim 3 F R65 1 R65 := powOneStep 3 _ _
def r66_2 : Digits := (encodedSized 4 4 68 0x461aa0a5a2114566682a68049205862542)
theorem p66_2 : PowerClaim 3 F R65 2 r66_2 := by
  exact mulStep 3 F R65 R65 r66_2 (encodedSized 4 4 65 0x14294048a204546968158a0148261144a) R65 8 1 1 2 (by decide) u66 u66 (by decide)
theorem p66_3 : PowerClaim 3 F R65 3 R66 := by
  exact mulStep 3 F r66_2 R65 R66 (encodedSized 4 4 66 0x451a49a46a9140056488a289a00941184) R65 8 2 1 3 (by decide) p66_2 u66 (by decide)
theorem frob66 : FrobClaim 3 F 66 R66 :=
  powerStepAt 3 F R65 R66 65 66 (by decide) frob65 p66_3
def R67 : Digits := (encodedSized 4 4 68 0x5625865a100089a0a82616520020295989)
theorem u67 : PowerClaim 3 F R66 1 R66 := powOneStep 3 _ _
def r67_2 : Digits := (encodedSized 4 4 68 0x4a4990242981425501a126104691a1a019)
theorem p67_2 : PowerClaim 3 F R66 2 r67_2 := by
  exact mulStep 3 F R66 R66 r67_2 (encodedSized 4 4 65 0x14516868904545558620a8968a5a21a90) R66 8 1 1 2 (by decide) u67 u67 (by decide)
theorem p67_3 : PowerClaim 3 F R66 3 R67 := by
  exact mulStep 3 F r67_2 R66 R67 (encodedSized 4 4 66 0x4800462a551204a121600225549425629) R66 8 2 1 3 (by decide) p67_2 u67 (by decide)
theorem frob67 : FrobClaim 3 F 67 R67 :=
  powerStepAt 3 F R66 R67 66 67 (by decide) frob66 p67_3
def R68 : Digits := (Digits.leaf [0, 1])
theorem u68 : PowerClaim 3 F R67 1 R67 := powOneStep 3 _ _
def r68_2 : Digits := (encodedSized 4 4 67 0x26a8015aa860609121a59699a9a2464841)
theorem p68_2 : PowerClaim 3 F R67 2 r68_2 := by
  exact mulStep 3 F R67 R67 r68_2 (encodedSized 4 4 67 0x168095a8202052686046a8591549225564) R67 8 1 1 2 (by decide) u68 u68 (by decide)
theorem p68_3 : PowerClaim 3 F R67 3 R68 := by
  exact mulStep 3 F r68_2 R67 R68 (encodedSized 4 4 66 0x9528296410100949812a4088611069019) R67 8 2 1 3 (by decide) p68_2 u68 (by decide)
theorem frob68 : FrobClaim 3 F 68 R68 :=
  powerStepAt 3 F R67 R68 67 68 (by decide) frob67 p68_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 4 68 0x4954a88224190190190190190194a24858) (Digits.leaf [2, 2, 1]) (encoded 4 4 0x444040d6105465465465465465404108599) (encoded 2 3 0x8000000010200) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 4 68 0xa22a91188a44a9501a162644a95a098004) (encoded 4 1 0x204aa) (encoded 8 4 0x908a49b2936e389221a71a6544e34cb89429a69a48949385a71c891) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 4 68 0x6a6619a412492492492452492495285520) (encodedSized 4 4 68 0x5a00a856544a8468a02121941a8a04a85a) (encoded 4 4 0x1968a11a2a40a482958629984640206a9a) (encoded 8 4 0x400000880000010000000050204c265301804080201009868365205b4510521181408c40302c0601009010242713451) (encoded 8 5 0x144900a28a60004b41040121b0d000300800024281b0e86c0a000100000000004000020000080c0009050480840000000000) frob4 (by decide) (by decide)⟩
theorem coprime17 : FrobCoprime 3 F 17 := by
  refine ⟨coprimeStep 3 17 F R17 (encodedSized 4 4 68 0x598908495a24551a2218648a6a66821412) (encodedSized 4 4 66 0x9615001aa92412202a604240a60a89a84) (encoded 4 4 0x265a21000699400166a225585954688a6) (encoded 8 4 0x221a4c10000000400800000001014420000004000080000090000000102500000004c240800800104005928c2ca489) (encoded 8 5 0x4101000000849b45140302041ba5320801049452b1893c44cb0802ca29aac20012490410080c24024d8211000000000000) frob17 (by decide) (by decide)⟩
theorem coprime34 : FrobCoprime 3 F 34 := by
  refine ⟨coprimeStep 3 34 F R34 (encodedSized 4 4 67 0x12a0829a8a166849809651516869888450) (encodedSized 4 4 68 0x62a25955266944a841624491699050a640) (encoded 4 4 0x5614aa1421618658669aaa06511aa980a) (encoded 16 4 0x10000000000000000000000000000100000030020030010000000020010481171054045144064526566357737425354555432211212212334642332122221) (encoded 16 5 0x11204202111242253354546627436817213054114003101107503201403307002000000600000000000000000000000000000000000000000000000000000000000) frob34 (by decide) (by decide)⟩
theorem certified : (asPoly 3 F.flat).Monic ∧ Irreducible (asPoly 3 F.flat) ∧
    (asPoly 3 F.flat).natDegree = 68 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply certifyPackedFactor 3 F 68 (by decide) (by decide) (by decide) R68 frob68 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 34 at hle
  change d ∣ 68 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he17 : d = 17
  · subst d; exact coprime17
  by_cases he34 : d = 34
  · subst d; exact coprime34
  interval_cases d <;> norm_num at *
end Factor121

namespace Factor122
def F : Digits := (encodedSized 8 2 22 0x88d40506a1114089)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 5 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 5 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 8 2 20 0x313601103119121)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 5 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf [4, 2, 1, 0, 1]) R1 5 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 2 21 0x40d86948c20438a2)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 2 21 0x449460a24b082514)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 2 18 0xb2a010b0440a2) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 2 21 0x368029220150c601)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 20 0x24a04389284c408) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 19 0xc39238608a38cc) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 2 20 0x2c881045c2818e1)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 2 21 0x245a6d30c8011841)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 2 20 0x20152489800471b) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 2 21 0x44198d985a44930b)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 2 20 0x8d220c6126a484b) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 2 20 0x2d84d364465b600) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 2 20 0x2c961a6018db0d0)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 2 17 0x22946e466269c)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 2 18 0x95096db0020da) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 2 21 0x402025288c66325c)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 1 12 0x91c50c262) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 2 19 0x11388340b24265c) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 2 21 0x24406d864021b0a3)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 2 21 0x460061440b48a05a)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 2 18 0x94444496632e3) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 2 21 0x18d4641089319253)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 2 20 0x3012c3621311261) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 2 19 0x5211844a89b282) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 2 21 0x381a8e470024b250)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 2 21 0x310a44122489385c)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 2 20 0x8d0324400083848) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 2 21 0x48a28632c0014053)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 2 20 0x81c71961171a863) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 2 20 0x663822444108454) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 2 21 0x329c4c20cc421684)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 2 21 0x28039018936106c3)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 2 20 0x90026428090b31a) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 2 21 0x210831c64829c4e1)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 2 20 0x84425b30c8a285b) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 2 20 0x2d81029128dc509) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 2 21 0x32a14826908c44cb)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 2 21 0x42940a272071905c)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 2 20 0x85110b6584db642) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 2 21 0x291211261b44405b)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 2 20 0x2d84806612c169b) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 2 20 0x3086d30242a4494) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 2 21 0x36c480b0e15230d3)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 2 21 0x161410b31a51c61a)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 2 20 0x8528c88c869b90a) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 2 21 0x42c84a4883849284)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 2 20 0x242012822711410) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 2 20 0x4800928d380171c) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 2 20 0x4e14e36e29196dc)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 2 21 0x369a04b5114e02e0)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 2 20 0x8cc4a04010412a4) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 2 21 0x20ca29925960881a)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 2 20 0x8c14c0813862263) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 2 20 0x24845991c89109a) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 2 21 0x18c910440b50225a)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 2 21 0x40534cb30a8c344a)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 2 18 0x228c325330c424) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 2 21 0x30c10e34a28c8459)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 2 20 0x2234a24c226341b) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 2 19 0x646204c4411242) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 2 21 0x329064b04c641894)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 2 21 0x461380230b29a098)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 2 20 0x2d92428536c44c4) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 2 21 0x451144285c6dc663)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 2 20 0x30241920b109222) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 2 20 0x8dc6543110586da) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 2 21 0x28a18422e322005b)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 2 21 0x288b8614d471951c)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 2 20 0x8508930a491204a) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 2 21 0x140841a6a000408c)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 2 20 0x85c2580c071a90a) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 2 20 0x69205a10c85100b) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 2 21 0x42831222102d261b)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 2 20 0x2186926194a0253)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 2 20 0x85950228b8d0681) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 2 21 0x149c30a24b21a119)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 2 18 0x848150b40c90b) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 2 20 0x4cc21a6200192e0) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 2 21 0x20e40c980841b2c9)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 2 20 0x80b8d910b424648)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 2 20 0x2dc06081a51449c) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 2 21 0x20d326292484b6cb)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 2 18 0x884012140c692) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 2 20 0x6a469c29350a01b) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 2 21 0x451c893120110890)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 2 21 0x264a423688024913)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 2 20 0x80c7084a28e1013) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 2 21 0x42d0213892011619)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 2 20 0x89065c66408284b) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 2 20 0x68965010104b249) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 2 21 0x3902492521042521)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 2 20 0x3112c20108018c1)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 2 20 0x2534da6a240408c) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 2 21 0x3311512600691923)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 2 18 0xb2e30e35120db) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 2 20 0x4134020048c031c) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 2 21 0x46022d425b2420e0)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 2 21 0x2721264412814642)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 2 20 0x924441643258864) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 2 21 0x271868b7144cc511)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 2 20 0x8a081121811a303) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 2 20 0x2994098db2d2209) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 2 21 0x40423236cc3106c8)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 2 21 0x349c31221348885a)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 2 20 0x30151c0a3660423) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 2 21 0x471c64409804c68b)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 2 20 0x88121a113644101) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 2 20 0x30811c2cb01c508) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (Digits.leaf [0, 1])
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 2 20 0x21a45205a919421)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 2 20 0x22290841b0a2854) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 2 21 0x46a07020010c4440)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 2 18 0x84582e2621451) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 2 20 0x29b08c461091460) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 2 21 0x38614d811891a922) (Digits.leaf [4, 4, 4, 4, 3]) (encoded 16 2 0x355694641387458446530001) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 5 F 3 := by
  refine ⟨coprimeStep 5 3 F R3 (encodedSized 8 2 21 0x40d86948c204389a) (encodedSized 8 2 21 0x10a451190049a022) (encoded 8 2 0x80280460031910b) (encoded 8 3 0x40000000000000000000280100000) (encoded 16 3 0x12142364679833051358624743000010212120) frob3 (by decide) (by decide)⟩
theorem coprime7 : FrobCoprime 5 F 7 := by
  refine ⟨coprimeStep 5 7 F R7 (encodedSized 8 2 21 0x381a8e470024b248) (encodedSized 8 2 21 0x38812946102e16e1) (encoded 8 2 0x90c40a69c4db814) (encoded 16 3 0x31200000026011032350100425578322220111) (encoded 16 3 0x14100005484000200000001023000000000000000) frob7 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 21 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 21 (by decide) (by decide) (by decide) R21 frob21 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 10 at hle
  change d ∣ 21 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he7 : d = 7
  · subst d; exact coprime7
  interval_cases d <;> norm_num at *
end Factor122

namespace Factor123
def F : Digits := (encodedSized 8 3 33 0x184872169a46165865b60c65c)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 5 F 0 R0 := rootStep 5 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 5 F R0 1 R0 := powOneStep 5 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 5 F R0 2 r1_2 := by
  exact mulStep 5 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 5 F R0 4 r1_4 := by
  exact mulStep 5 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 6 2 2 4 (by decide) p1_2 p1_2 (by decide)
theorem p1_5 : PowerClaim 5 F R0 5 R1 := by
  exact mulStep 5 F r1_4 R0 R1 (Digits.leaf []) R0 6 4 1 5 (by decide) p1_4 u1 (by decide)
theorem frob1 : FrobClaim 5 F 1 R1 :=
  powerStepAt 5 F R0 R1 0 1 (by decide) frob0 p1_5
def R2 : Digits := (encodedSized 2 2 26 0x2000000)
theorem u2 : PowerClaim 5 F R1 1 R1 := powOneStep 5 _ _
def r2_2 : Digits := (encodedSized 2 1 11 0x400)
theorem p2_2 : PowerClaim 5 F R1 2 r2_2 := by
  exact mulStep 5 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 2 21 0x100000)
theorem p2_4 : PowerClaim 5 F R1 4 r2_4 := by
  exact mulStep 5 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
theorem p2_5 : PowerClaim 5 F R1 5 R2 := by
  exact mulStep 5 F r2_4 R1 R2 (Digits.leaf []) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
theorem frob2 : FrobClaim 5 F 2 R2 :=
  powerStepAt 5 F R1 R2 1 2 (by decide) frob1 p2_5
def R3 : Digits := (encodedSized 8 2 32 0x85325c0195145111106c2443)
theorem u3 : PowerClaim 5 F R2 1 R2 := powOneStep 5 _ _
def r3_2 : Digits := (encodedSized 8 2 32 0x68c9017184590509010a36d0)
theorem p3_2 : PowerClaim 5 F R2 2 r3_2 := by
  exact mulStep 5 F R2 R2 r3_2 (encodedSized 8 2 19 0x4868c70091c510) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 8 2 32 0x6414c06c166205c7114618a0)
theorem p3_4 : PowerClaim 5 F R2 4 r3_4 := by
  exact mulStep 5 F r3_2 r3_2 r3_4 (encodedSized 8 2 31 0x10a0d00932a38610132c8220) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
theorem p3_5 : PowerClaim 5 F R2 5 R3 := by
  exact mulStep 5 F r3_4 R2 R3 (encodedSized 8 2 25 0x384210a4a2680219663) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
theorem frob3 : FrobClaim 5 F 3 R3 :=
  powerStepAt 5 F R2 R3 2 3 (by decide) frob2 p3_5
def R4 : Digits := (encodedSized 8 2 32 0x45268924364229085b89870a)
theorem u4 : PowerClaim 5 F R3 1 R3 := powOneStep 5 _ _
def r4_2 : Digits := (encodedSized 8 2 32 0x44b4082d88c824209b6d3298)
theorem p4_2 : PowerClaim 5 F R3 2 r4_2 := by
  exact mulStep 5 F R3 R3 r4_2 (encodedSized 8 2 31 0x6069985441b0c80c0821609) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 8 2 32 0x2024818e460890a2d4084489)
theorem p4_4 : PowerClaim 5 F R3 4 r4_4 := by
  exact mulStep 5 F r4_2 r4_2 r4_4 (encodedSized 8 2 31 0x11c31445a8932044c1709061) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
theorem p4_5 : PowerClaim 5 F R3 5 R4 := by
  exact mulStep 5 F r4_4 R3 R4 (encodedSized 8 2 31 0x1030dc6825009202d8421844) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
theorem frob4 : FrobClaim 5 F 4 R4 :=
  powerStepAt 5 F R3 R4 3 4 (by decide) frob3 p4_5
def R5 : Digits := (encodedSized 8 2 32 0x49140148492360929c8a0248)
theorem u5 : PowerClaim 5 F R4 1 R4 := powOneStep 5 _ _
def r5_2 : Digits := (encodedSized 8 2 32 0x4c82085097232d3891004210)
theorem p5_2 : PowerClaim 5 F R4 2 r5_2 := by
  exact mulStep 5 F R4 R4 r5_2 (encodedSized 8 2 31 0x11b68820182231469429c289) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 8 2 32 0x44350930b01b81129120064a)
theorem p5_4 : PowerClaim 5 F R4 4 r5_4 := by
  exact mulStep 5 F r5_2 r5_2 r5_4 (encodedSized 8 2 31 0x10821c403448909860723212) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
theorem p5_5 : PowerClaim 5 F R4 5 R5 := by
  exact mulStep 5 F r5_4 R4 R5 (encodedSized 8 2 31 0x11c88491a6e45134d4650041) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
theorem frob5 : FrobClaim 5 F 5 R5 :=
  powerStepAt 5 F R4 R5 4 5 (by decide) frob4 p5_5
def R6 : Digits := (encodedSized 8 2 32 0x6c26a491b0620d0304920492)
theorem u6 : PowerClaim 5 F R5 1 R5 := powOneStep 5 _ _
def r6_2 : Digits := (encodedSized 8 2 32 0x8612d40126c38ca0c3810801)
theorem p6_2 : PowerClaim 5 F R5 2 r6_2 := by
  exact mulStep 5 F R5 R5 r6_2 (encodedSized 8 2 31 0x1102200a062024a611614119) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 8 2 32 0x4522420634d47032208c16d0)
theorem p6_4 : PowerClaim 5 F R5 4 r6_4 := by
  exact mulStep 5 F r6_2 r6_2 r6_4 (encodedSized 8 2 31 0x614c92c04dc4080c8912724) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
theorem p6_5 : PowerClaim 5 F R5 5 R6 := by
  exact mulStep 5 F r6_4 R5 R6 (encodedSized 8 2 31 0x1018d86a32644830e142285a) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
theorem frob6 : FrobClaim 5 F 6 R6 :=
  powerStepAt 5 F R5 R6 5 6 (by decide) frob5 p6_5
def R7 : Digits := (encodedSized 8 2 32 0x22070b2c08c26dc0d9451120)
theorem u7 : PowerClaim 5 F R6 1 R6 := powOneStep 5 _ _
def r7_2 : Digits := (encodedSized 8 2 32 0x8195194a245126351020a021)
theorem p7_2 : PowerClaim 5 F R6 2 r7_2 := by
  exact mulStep 5 F R6 R6 r7_2 (encodedSized 8 2 31 0x1127134dc4c26dc2db000052) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 8 2 32 0x6cb8984e28c146029c02325a)
theorem p7_4 : PowerClaim 5 F R6 4 r7_4 := by
  exact mulStep 5 F r7_2 r7_2 r7_4 (encodedSized 8 2 31 0x4c00930b82428201a103419) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
theorem p7_5 : PowerClaim 5 F R6 5 R7 := by
  exact mulStep 5 F r7_4 R6 R7 (encodedSized 8 2 31 0x11045485b60b3222994a3711) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
theorem frob7 : FrobClaim 5 F 7 R7 :=
  powerStepAt 5 F R6 R7 6 7 (by decide) frob6 p7_5
def R8 : Digits := (encodedSized 8 2 30 0x90d40604438236c1683491)
theorem u8 : PowerClaim 5 F R7 1 R7 := powOneStep 5 _ _
def r8_2 : Digits := (encodedSized 8 2 31 0x9b12186281351c11c4116a4)
theorem p8_2 : PowerClaim 5 F R7 2 r8_2 := by
  exact mulStep 5 F R7 R7 r8_2 (encodedSized 8 2 31 0x4b30425b28c6228a20116cc) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 8 2 32 0x9040421046ca3040ca49a263)
theorem p8_4 : PowerClaim 5 F R7 4 r8_4 := by
  exact mulStep 5 F r8_2 r8_2 r8_4 (encodedSized 8 2 29 0x42ca24040968b42490301a) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
theorem p8_5 : PowerClaim 5 F R7 5 R8 := by
  exact mulStep 5 F r8_4 R7 R8 (encodedSized 8 2 31 0x11869289a05b8c44dc6c4119) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
theorem frob8 : FrobClaim 5 F 8 R8 :=
  powerStepAt 5 F R7 R8 7 8 (by decide) frob7 p8_5
def R9 : Digits := (encodedSized 8 2 32 0x8640a068381c2926a10c2404)
theorem u9 : PowerClaim 5 F R8 1 R8 := powOneStep 5 _ _
def r9_2 : Digits := (encodedSized 8 2 31 0x1104505040639100022db483)
theorem p9_2 : PowerClaim 5 F R8 2 r9_2 := by
  exact mulStep 5 F R8 R8 r9_2 (encodedSized 8 2 27 0x5b1000d00c20e0513892) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 8 2 32 0x2c46214921242884901248d0)
theorem p9_4 : PowerClaim 5 F R8 4 r9_4 := by
  exact mulStep 5 F r9_2 r9_2 r9_4 (encodedSized 8 2 29 0x141a2d824349911b721281) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
theorem p9_5 : PowerClaim 5 F R8 5 R9 := by
  exact mulStep 5 F r9_4 R8 R9 (encodedSized 8 2 29 0x109c8487184a30cb111284) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
theorem frob9 : FrobClaim 5 F 9 R9 :=
  powerStepAt 5 F R8 R9 8 9 (by decide) frob8 p9_5
def R10 : Digits := (encodedSized 8 2 32 0x4ca84445c2d1602880708293)
theorem u10 : PowerClaim 5 F R9 1 R9 := powOneStep 5 _ _
def r10_2 : Digits := (encodedSized 8 2 32 0x51231c21c4a30134d84c82a3)
theorem p10_2 : PowerClaim 5 F R9 2 r10_2 := by
  exact mulStep 5 F R9 R9 r10_2 (encodedSized 8 2 31 0x6121b2db30a48344b318702) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 8 2 32 0x85a2192831036106c38cc854)
theorem p10_4 : PowerClaim 5 F R9 4 r10_4 := by
  exact mulStep 5 F r10_2 r10_2 r10_4 (encodedSized 8 2 31 0x1001214c38c2502464219298) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
theorem p10_5 : PowerClaim 5 F R9 5 R10 := by
  exact mulStep 5 F r10_4 R9 R10 (encodedSized 8 2 31 0x627040846e40996cc89c602) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
theorem frob10 : FrobClaim 5 F 10 R10 :=
  powerStepAt 5 F R9 R10 9 10 (by decide) frob9 p10_5
def R11 : Digits := (encodedSized 8 2 31 0x8c46305431485c0d9222252)
theorem u11 : PowerClaim 5 F R10 1 R10 := powOneStep 5 _ _
def r11_2 : Digits := (encodedSized 8 2 32 0x2202d149025b0088d80c409b)
theorem p11_2 : PowerClaim 5 F R10 2 r11_2 := by
  exact mulStep 5 F R10 R10 r11_2 (encodedSized 8 2 31 0x1088990e180101a8a401c71c) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 8 2 32 0x8d161a8ca8c120411164a281)
theorem p11_4 : PowerClaim 5 F R10 4 r11_4 := by
  exact mulStep 5 F r11_2 r11_2 r11_4 (encodedSized 8 2 31 0x4b2236a34616a23108c889a) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
theorem p11_5 : PowerClaim 5 F R10 5 R11 := by
  exact mulStep 5 F r11_4 R10 R11 (encodedSized 8 2 31 0xc809b60011030471941b2d4) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
theorem frob11 : FrobClaim 5 F 11 R11 :=
  powerStepAt 5 F R10 R11 10 11 (by decide) frob10 p11_5
def R12 : Digits := (encodedSized 8 2 32 0x71b6249088c96d3908010244)
theorem u12 : PowerClaim 5 F R11 1 R11 := powOneStep 5 _ _
def r12_2 : Digits := (encodedSized 8 2 32 0x81a21965c11389485b09081a)
theorem p12_2 : PowerClaim 5 F R11 2 r12_2 := by
  exact mulStep 5 F R11 R11 r12_2 (encodedSized 8 2 29 0x46402dc84040281b4430a3) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 8 2 32 0x4da8e011301a0809202c14da)
theorem p12_4 : PowerClaim 5 F R11 4 r12_4 := by
  exact mulStep 5 F r12_2 r12_2 r12_4 (encodedSized 8 2 31 0x4c61125970a8d1090524283) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
theorem p12_5 : PowerClaim 5 F R11 5 R12 := by
  exact mulStep 5 F r12_4 R11 R12 (encodedSized 8 2 30 0x2208185c6c1660702302480) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
theorem frob12 : FrobClaim 5 F 12 R12 :=
  powerStepAt 5 F R11 R12 11 12 (by decide) frob11 p12_5
def R13 : Digits := (encodedSized 8 2 32 0x80b28a00241960a0c288a4e2)
theorem u13 : PowerClaim 5 F R12 1 R12 := powOneStep 5 _ _
def r13_2 : Digits := (encodedSized 8 2 32 0x81b4d029c50345c4da02264b)
theorem p13_2 : PowerClaim 5 F R12 2 r13_2 := by
  exact mulStep 5 F R12 R12 r13_2 (encodedSized 8 2 31 0x11b6d28913234016e10d4252) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 8 2 32 0x6e16c001a69c50b0c1509264)
theorem p13_4 : PowerClaim 5 F R12 4 r13_4 := by
  exact mulStep 5 F r13_2 r13_2 r13_4 (encodedSized 8 2 31 0x4c2434810dc09065b2036d8) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
theorem p13_5 : PowerClaim 5 F R12 5 R13 := by
  exact mulStep 5 F r13_4 R12 R13 (encodedSized 8 2 31 0x10445a0a03195124c464a309) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
theorem frob13 : FrobClaim 5 F 13 R13 :=
  powerStepAt 5 F R12 R13 12 13 (by decide) frob12 p13_5
def R14 : Digits := (encodedSized 8 2 31 0x4a6896c30c84db44a812442)
theorem u14 : PowerClaim 5 F R13 1 R13 := powOneStep 5 _ _
def r14_2 : Digits := (encodedSized 8 2 32 0x90464c05285c10330c049423)
theorem p14_2 : PowerClaim 5 F R13 2 r14_2 := by
  exact mulStep 5 F R13 R13 r14_2 (encodedSized 8 2 31 0x4b00b22072041c44b248044) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 8 2 32 0x8124820117128db80210989c)
theorem p14_4 : PowerClaim 5 F R13 4 r14_4 := by
  exact mulStep 5 F r14_2 r14_2 r14_4 (encodedSized 8 2 31 0x5b24b08a2538d08642e40e0) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
theorem p14_5 : PowerClaim 5 F R13 5 R14 := by
  exact mulStep 5 F r14_4 R13 R14 (encodedSized 8 2 31 0x4a04125c4d084a70a88b484) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
theorem frob14 : FrobClaim 5 F 14 R14 :=
  powerStepAt 5 F R13 R14 13 14 (by decide) frob13 p14_5
def R15 : Digits := (encodedSized 8 2 32 0x85b6d36624db489103682703)
theorem u15 : PowerClaim 5 F R14 1 R14 := powOneStep 5 _ _
def r15_2 : Digits := (encodedSized 8 2 31 0x4228a2148dc30a701614642)
theorem p15_2 : PowerClaim 5 F R14 2 r15_2 := by
  exact mulStep 5 F R14 R14 r15_2 (encodedSized 8 2 29 0x169a41a0a14ca40c6db8a3) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 8 2 32 0x2426d42106826c450b8646c8)
theorem p15_4 : PowerClaim 5 F R14 4 r15_4 := by
  exact mulStep 5 F r15_2 r15_2 r15_4 (encodedSized 8 2 29 0x132249885b8e38e431a8a1) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
theorem p15_5 : PowerClaim 5 F R14 5 R15 := by
  exact mulStep 5 F r15_4 R14 R15 (encodedSized 8 2 30 0xb0c20640e0010804103693) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
theorem frob15 : FrobClaim 5 F 15 R15 :=
  powerStepAt 5 F R14 R15 14 15 (by decide) frob14 p15_5
def R16 : Digits := (encodedSized 8 2 32 0x324001823088062693912721)
theorem u16 : PowerClaim 5 F R15 1 R15 := powOneStep 5 _ _
def r16_2 : Digits := (encodedSized 8 2 32 0x2014ca85b8cc6202a10990cc)
theorem p16_2 : PowerClaim 5 F R15 2 r16_2 := by
  exact mulStep 5 F R15 R15 r16_2 (encodedSized 8 2 31 0x636240c22c82e220a218888) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 8 2 32 0x2822098986842125140004d4)
theorem p16_4 : PowerClaim 5 F R15 4 r16_4 := by
  exact mulStep 5 F r16_2 r16_2 r16_4 (encodedSized 8 2 31 0x480cc0d25038432e180b61b) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
theorem p16_5 : PowerClaim 5 F R15 5 R16 := by
  exact mulStep 5 F r16_4 R15 R16 (encodedSized 8 2 31 0x11c89b8a04db6812610646c4) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
theorem frob16 : FrobClaim 5 F 16 R16 :=
  powerStepAt 5 F R15 R16 15 16 (by decide) frob15 p16_5
def R17 : Digits := (encodedSized 8 2 31 0x11288c2a18c0913220662091)
theorem u17 : PowerClaim 5 F R16 1 R16 := powOneStep 5 _ _
def r17_2 : Digits := (encodedSized 8 2 32 0x4a008a31c9088a4299012701)
theorem p17_2 : PowerClaim 5 F R16 2 r17_2 := by
  exact mulStep 5 F R16 R16 r17_2 (encodedSized 8 2 31 0x625233014ca042464920050) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 8 2 32 0x8199142e392305244a11c283)
theorem p17_4 : PowerClaim 5 F R16 4 r17_4 := by
  exact mulStep 5 F r17_2 r17_2 r17_4 (encodedSized 8 2 31 0x1137228045182a424c70190a) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
theorem p17_5 : PowerClaim 5 F R16 5 R17 := by
  exact mulStep 5 F r17_4 R16 R17 (encodedSized 8 2 31 0x1000218a320445a00825c8e3) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
theorem frob17 : FrobClaim 5 F 17 R17 :=
  powerStepAt 5 F R16 R17 16 17 (by decide) frob16 p17_5
def R18 : Digits := (encodedSized 8 2 32 0x81b0cc8d101341b88a448902)
theorem u18 : PowerClaim 5 F R17 1 R17 := powOneStep 5 _ _
def r18_2 : Digits := (encodedSized 8 2 32 0x2135136d46d06a008165491a)
theorem p18_2 : PowerClaim 5 F R17 2 r18_2 := by
  exact mulStep 5 F R17 R17 r18_2 (encodedSized 8 2 29 0x14592a242028a81a84c0d1) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 8 2 32 0x90890b2d86d864b91c48801a)
theorem p18_4 : PowerClaim 5 F R17 4 r18_4 := by
  exact mulStep 5 F r18_2 r18_2 r18_4 (encodedSized 8 2 31 0x4c6496c430349c64c00b6c3) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
theorem p18_5 : PowerClaim 5 F R17 5 R18 := by
  exact mulStep 5 F r18_4 R17 R18 (encodedSized 8 2 30 0x89116d18e34934c410b0d8) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
theorem frob18 : FrobClaim 5 F 18 R18 :=
  powerStepAt 5 F R17 R18 17 18 (by decide) frob17 p18_5
def R19 : Digits := (encodedSized 8 2 32 0x71228030c51250392089b249)
theorem u19 : PowerClaim 5 F R18 1 R18 := powOneStep 5 _ _
def r19_2 : Digits := (encodedSized 8 2 32 0x29269348c0c188044b444661)
theorem p19_2 : PowerClaim 5 F R18 2 r19_2 := by
  exact mulStep 5 F R18 R18 r19_2 (encodedSized 8 2 31 0x4c2239129086836e0708882) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 8 2 32 0x71826225c89309300221a4ca)
theorem p19_4 : PowerClaim 5 F R18 4 r19_4 := by
  exact mulStep 5 F r19_2 r19_2 r19_4 (encodedSized 8 2 31 0x427024da31c00231c0d2909) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
theorem p19_5 : PowerClaim 5 F R18 5 R19 := by
  exact mulStep 5 F r19_4 R18 R19 (encodedSized 8 2 31 0x9a6e026130201b699924702) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
theorem frob19 : FrobClaim 5 F 19 R19 :=
  powerStepAt 5 F R18 R19 18 19 (by decide) frob18 p19_5
def R20 : Digits := (encodedSized 8 2 32 0x6130810da22341b88330830a)
theorem u20 : PowerClaim 5 F R19 1 R19 := powOneStep 5 _ _
def r20_2 : Digits := (encodedSized 8 2 32 0x42050a4200406e17120910da)
theorem p20_2 : PowerClaim 5 F R19 2 r20_2 := by
  exact mulStep 5 F R19 R19 r20_2 (encodedSized 8 2 31 0x11a7022549018244486124e1) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 8 2 32 0x66371a0e48238e465a212898)
theorem p20_4 : PowerClaim 5 F R19 4 r20_4 := by
  exact mulStep 5 F r20_2 r20_2 r20_4 (encodedSized 8 2 31 0x12169404810a4d461c024121) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
theorem p20_5 : PowerClaim 5 F R19 5 R20 := by
  exact mulStep 5 F r20_4 R19 R20 (encodedSized 8 2 31 0x1224226900194948930002e2) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
theorem frob20 : FrobClaim 5 F 20 R20 :=
  powerStepAt 5 F R19 R20 19 20 (by decide) frob19 p20_5
def R21 : Digits := (encodedSized 8 2 32 0x4c350385a1020a464b681404)
theorem u21 : PowerClaim 5 F R20 1 R20 := powOneStep 5 _ _
def r21_2 : Digits := (encodedSized 8 2 32 0x42125066111840809a123102)
theorem p21_2 : PowerClaim 5 F R20 2 r21_2 := by
  exact mulStep 5 F R20 R20 r21_2 (encodedSized 8 2 31 0x12241a0ca2c14414a168b403) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 8 2 32 0x4a03034cb11b6d80a280b913)
theorem p21_4 : PowerClaim 5 F R20 4 r21_4 := by
  exact mulStep 5 F r21_2 r21_2 r21_4 (encodedSized 8 2 31 0x1214a46424c06992d44db524) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
theorem p21_5 : PowerClaim 5 F R20 5 R21 := by
  exact mulStep 5 F r21_4 R20 R21 (encodedSized 8 2 31 0x528891006c3821204319293) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
theorem frob21 : FrobClaim 5 F 21 R21 :=
  powerStepAt 5 F R20 R21 20 21 (by decide) frob20 p21_5
def R22 : Digits := (encodedSized 8 2 32 0x9046004440488592142a2863)
theorem u22 : PowerClaim 5 F R21 1 R21 := powOneStep 5 _ _
def r22_2 : Digits := (encodedSized 8 2 32 0x49c8e170c4d305a322122300)
theorem p22_2 : PowerClaim 5 F R21 2 r22_2 := by
  exact mulStep 5 F R21 R21 r22_2 (encodedSized 8 2 31 0x1096a368311248a2cc09b314) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 8 2 32 0x42321c1146e3883842508044)
theorem p22_4 : PowerClaim 5 F R21 4 r22_4 := by
  exact mulStep 5 F r22_2 r22_2 r22_4 (encodedSized 8 2 31 0x11424840a8e33222ca523454) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
theorem p22_5 : PowerClaim 5 F R21 5 R22 := by
  exact mulStep 5 F r22_4 R21 R22 (encodedSized 8 2 31 0x10481965a5212d45248d2902) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
theorem frob22 : FrobClaim 5 F 22 R22 :=
  powerStepAt 5 F R21 R22 21 22 (by decide) frob21 p22_5
def R23 : Digits := (encodedSized 8 2 32 0x2e08da31c44b0da32201225b)
theorem u23 : PowerClaim 5 F R22 1 R22 := powOneStep 5 _ _
def r23_2 : Digits := (encodedSized 8 2 32 0x2896c821b32312226251a211)
theorem p23_2 : PowerClaim 5 F R22 2 r23_2 := by
  exact mulStep 5 F R22 R22 r23_2 (encodedSized 8 2 31 0x5b25c9042dc48845b90c0a2) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 8 2 32 0x6422e02e332449985c704221)
theorem p23_4 : PowerClaim 5 F R22 4 r23_4 := by
  exact mulStep 5 F r23_2 r23_2 r23_4 (encodedSized 8 2 31 0x4005c4c309a401812043440) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
theorem p23_5 : PowerClaim 5 F R22 5 R23 := by
  exact mulStep 5 F r23_4 R22 R23 (encodedSized 8 2 31 0x9808221a3180220a3318410) R22 6 4 1 5 (by decide) p23_4 u23 (by decide)
theorem frob23 : FrobClaim 5 F 23 R23 :=
  powerStepAt 5 F R22 R23 22 23 (by decide) frob22 p23_5
def R24 : Digits := (encodedSized 8 2 31 0x9901b24080230b2c410a118)
theorem u24 : PowerClaim 5 F R23 1 R23 := powOneStep 5 _ _
def r24_2 : Digits := (encodedSized 8 2 32 0x51c88a6a22041216dc520710)
theorem p24_2 : PowerClaim 5 F R23 2 r24_2 := by
  exact mulStep 5 F R23 R23 r24_2 (encodedSized 8 2 31 0x538da2890a481a06268c851) R23 6 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 8 2 32 0x8a345025c0d34e11035130dc)
theorem p24_4 : PowerClaim 5 F R23 4 r24_4 := by
  exact mulStep 5 F r24_2 r24_2 r24_4 (encodedSized 8 2 31 0x1040ca0d00134cc71b31c0c4) R23 6 2 2 4 (by decide) p24_2 p24_2 (by decide)
theorem p24_5 : PowerClaim 5 F R23 5 R24 := by
  exact mulStep 5 F r24_4 R23 R24 (encodedSized 8 2 31 0x11825289b4082432e30896cb) R23 6 4 1 5 (by decide) p24_4 u24 (by decide)
theorem frob24 : FrobClaim 5 F 24 R24 :=
  powerStepAt 5 F R23 R24 23 24 (by decide) frob23 p24_5
def R25 : Digits := (encodedSized 8 2 32 0x68850a89385a2c3680263282)
theorem u25 : PowerClaim 5 F R24 1 R24 := powOneStep 5 _ _
def r25_2 : Digits := (encodedSized 8 2 32 0x50b01932090940b8104a4908)
theorem p25_2 : PowerClaim 5 F R24 2 r25_2 := by
  exact mulStep 5 F R24 R24 r25_2 (encodedSized 8 2 29 0x420910a1012e05182d40c8) R24 6 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 8 2 32 0x2982095122e08432d08c88a1)
theorem p25_4 : PowerClaim 5 F R24 4 r25_4 := by
  exact mulStep 5 F r25_2 r25_2 r25_4 (encodedSized 8 2 31 0x1014540ca6629238d08cc0d1) R24 6 2 2 4 (by decide) p25_2 p25_2 (by decide)
theorem p25_5 : PowerClaim 5 F R24 5 R25 := by
  exact mulStep 5 F r25_4 R24 R25 (encodedSized 8 2 30 0x1400948a0613248a20e289a) R24 6 4 1 5 (by decide) p25_4 u25 (by decide)
theorem frob25 : FrobClaim 5 F 25 R25 :=
  powerStepAt 5 F R24 R25 24 25 (by decide) frob24 p25_5
def R26 : Digits := (encodedSized 8 2 31 0x630d125c6a46c231351c861)
theorem u26 : PowerClaim 5 F R25 1 R25 := powOneStep 5 _ _
def r26_2 : Digits := (encodedSized 8 2 32 0x72044181b0596c3649901703)
theorem p26_2 : PowerClaim 5 F R25 2 r26_2 := by
  exact mulStep 5 F R25 R25 r26_2 (encodedSized 8 2 31 0x10a25b40130101c499921254) R25 6 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 8 2 32 0x4010210914618632e46c28d3)
theorem p26_4 : PowerClaim 5 F R25 4 r26_4 := by
  exact mulStep 5 F r26_2 r26_2 r26_4 (encodedSized 8 2 31 0x11c8128986446e3212644424) R25 6 2 2 4 (by decide) p26_2 p26_2 (by decide)
theorem p26_5 : PowerClaim 5 F R25 5 R26 := by
  exact mulStep 5 F r26_4 R25 R26 (encodedSized 8 2 31 0x416c424064121b8d4010300) R25 6 4 1 5 (by decide) p26_4 u26 (by decide)
theorem frob26 : FrobClaim 5 F 26 R26 :=
  powerStepAt 5 F R25 R26 25 26 (by decide) frob25 p26_5
def R27 : Digits := (encodedSized 8 2 32 0x44169948121326181170c4c1)
theorem u27 : PowerClaim 5 F R26 1 R26 := powOneStep 5 _ _
def r27_2 : Digits := (encodedSized 8 2 32 0x5207213124620e28a37102c9)
theorem p27_2 : PowerClaim 5 F R26 2 r27_2 := by
  exact mulStep 5 F R26 R26 r27_2 (encodedSized 8 2 29 0x182029904960a2e328a118) R26 6 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 8 2 31 0x994e36d121148a6948848c2)
theorem p27_4 : PowerClaim 5 F R26 4 r27_4 := by
  exact mulStep 5 F r27_2 r27_2 r27_4 (encodedSized 8 2 31 0x10324424b45250265b200009) R26 6 2 2 4 (by decide) p27_2 p27_2 (by decide)
theorem p27_5 : PowerClaim 5 F R26 5 R27 := by
  exact mulStep 5 F r27_4 R26 R27 (encodedSized 8 2 29 0x26022588044185088c3324) R26 6 4 1 5 (by decide) p27_4 u27 (by decide)
theorem frob27 : FrobClaim 5 F 27 R27 :=
  powerStepAt 5 F R26 R27 26 27 (by decide) frob26 p27_5
def R28 : Digits := (encodedSized 8 2 32 0x41a44430b6e04a32d1291841)
theorem u28 : PowerClaim 5 F R27 1 R27 := powOneStep 5 _ _
def r28_2 : Digits := (encodedSized 8 2 29 0x364a1082a280364b28a281)
theorem p28_2 : PowerClaim 5 F R27 2 r28_2 := by
  exact mulStep 5 F R27 R27 r28_2 (encodedSized 8 2 31 0x1184d840945c709308019040) R27 6 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 8 2 32 0x89b5125242512d452430009a)
theorem p28_4 : PowerClaim 5 F R27 4 r28_4 := by
  exact mulStep 5 F r28_2 r28_2 r28_4 (encodedSized 8 2 25 0x44e36dc6c88980d8689) R27 6 2 2 4 (by decide) p28_2 p28_2 (by decide)
theorem p28_5 : PowerClaim 5 F R27 5 R28 := by
  exact mulStep 5 F r28_4 R27 R28 (encodedSized 8 2 31 0xc910b4e23090d3118040924) R27 6 4 1 5 (by decide) p28_4 u28 (by decide)
theorem frob28 : FrobClaim 5 F 28 R28 :=
  powerStepAt 5 F R27 R28 27 28 (by decide) frob27 p28_5
def R29 : Digits := (encodedSized 8 2 32 0x8d32a371b45c60a30445c05b)
theorem u29 : PowerClaim 5 F R28 1 R28 := powOneStep 5 _ _
def r29_2 : Digits := (encodedSized 8 2 32 0x6a341b8c430368931145a711)
theorem p29_2 : PowerClaim 5 F R28 2 r29_2 := by
  exact mulStep 5 F R28 R28 r29_2 (encodedSized 8 2 31 0x1224d944c7089200d88d12d0) R28 6 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 8 2 32 0x6910114403142494104d4600)
theorem p29_4 : PowerClaim 5 F R28 4 r29_4 := by
  exact mulStep 5 F r29_2 r29_2 r29_4 (encodedSized 8 2 31 0x1088e120b50149482331085c) R28 6 2 2 4 (by decide) p29_2 p29_2 (by decide)
theorem p29_5 : PowerClaim 5 F R28 5 R29 := by
  exact mulStep 5 F r29_4 R28 R29 (encodedSized 8 2 31 0x4211a66061c4db2c031a613) R28 6 4 1 5 (by decide) p29_4 u29 (by decide)
theorem frob29 : FrobClaim 5 F 29 R29 :=
  powerStepAt 5 F R28 R29 28 29 (by decide) frob28 p29_5
def R30 : Digits := (encodedSized 8 2 32 0x9244921030a468420306141b)
theorem u30 : PowerClaim 5 F R29 1 R29 := powOneStep 5 _ _
def r30_2 : Digits := (encodedSized 8 2 32 0x2c872289a4109080136c0002)
theorem p30_2 : PowerClaim 5 F R29 2 r30_2 := by
  exact mulStep 5 F R29 R29 r30_2 (encodedSized 8 2 31 0x4481a08225a24124108a44b) R29 6 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 8 2 32 0x49188a2524492122e1043484)
theorem p30_4 : PowerClaim 5 F R29 4 r30_4 := by
  exact mulStep 5 F r30_2 r30_2 r30_4 (encodedSized 8 2 31 0x520e40920a06834898cc680) R29 6 2 2 4 (by decide) p30_2 p30_2 (by decide)
theorem p30_5 : PowerClaim 5 F R29 5 R30 := by
  exact mulStep 5 F r30_4 R29 R30 (encodedSized 8 2 31 0xd250140c8420438ca2582e1) R29 6 4 1 5 (by decide) p30_4 u30 (by decide)
theorem frob30 : FrobClaim 5 F 30 R30 :=
  powerStepAt 5 F R29 R30 29 30 (by decide) frob29 p30_5
def R31 : Digits := (encodedSized 8 2 32 0x64869064b0632900c868b818)
theorem u31 : PowerClaim 5 F R30 1 R30 := powOneStep 5 _ _
def r31_2 : Digits := (encodedSized 8 2 32 0x42390a08149221a0582da4e0)
theorem p31_2 : PowerClaim 5 F R30 2 r31_2 := by
  exact mulStep 5 F R30 R30 r31_2 (encodedSized 8 2 31 0x580524896038c26a28916a1) R30 6 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 8 2 32 0x6522919236c802149165201a)
theorem p31_4 : PowerClaim 5 F R30 4 r31_4 := by
  exact mulStep 5 F r31_2 r31_2 r31_4 (encodedSized 8 2 31 0x1210a44db44470c51c6080e2) R30 6 2 2 4 (by decide) p31_2 p31_2 (by decide)
theorem p31_5 : PowerClaim 5 F R30 5 R31 := by
  exact mulStep 5 F r31_4 R30 R31 (encodedSized 8 2 31 0x9851462361b6204e2091404) R30 6 4 1 5 (by decide) p31_4 u31 (by decide)
theorem frob31 : FrobClaim 5 F 31 R31 :=
  powerStepAt 5 F R30 R31 30 31 (by decide) frob30 p31_5
def R32 : Digits := (Digits.leaf [0, 1])
theorem u32 : PowerClaim 5 F R31 1 R31 := powOneStep 5 _ _
def r32_2 : Digits := (encodedSized 8 2 32 0x7122e44044c08a149a8a3893)
theorem p32_2 : PowerClaim 5 F R31 2 r32_2 := by
  exact mulStep 5 F R31 R31 r32_2 (encodedSized 8 2 31 0x1032a282081b00421a2e130b) R31 6 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 8 2 31 0x1035245118c109a44c0a3200)
theorem p32_4 : PowerClaim 5 F R31 4 r32_4 := by
  exact mulStep 5 F r32_2 r32_2 r32_4 (encodedSized 8 2 31 0x11a70868a31989c8607094c9) R31 6 2 2 4 (by decide) p32_2 p32_2 (by decide)
theorem p32_5 : PowerClaim 5 F R31 5 R32 := by
  exact mulStep 5 F r32_4 R31 R32 (encodedSized 8 2 30 0x114e46c06e101905831b0c8) R31 6 4 1 5 (by decide) p32_4 u32 (by decide)
theorem frob32 : FrobClaim 5 F 32 R32 :=
  powerStepAt 5 F R31 R32 31 32 (by decide) frob31 p32_5
theorem coprime1 : FrobCoprime 5 F 1 := by
  refine ⟨coprimeStep 5 1 F R1 (Digits.leaf [0, 4, 0, 0, 0, 1]) (encodedSized 8 2 32 0x4c18cc88028950252050084c) (Digits.leaf [1, 2, 3, 0, 2]) (encoded 8 3 0x2580906c84e14980510210e14c1) (encoded 2 0 0x82) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 5 F 2 := by
  refine ⟨coprimeStep 5 2 F R2 (encodedSized 8 2 26 0x8000000000000000020) (encodedSized 8 2 31 0xc24c80e30e46843120db421) (encoded 8 2 0x6d32dc8606d924c6a1) (encoded 32 3 0xc631910a5ad6e746338ce56b5ad8aeab7beefcb569794e2f6bd6c52909290c728461) (Digits.leaf []) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 5 F 4 := by
  refine ⟨coprimeStep 5 4 F R4 (encodedSized 8 2 32 0x45268924364229085b898702) (encodedSized 8 2 32 0x6610636148dc11b49b612208) (encoded 8 2 0x484502804d109430060c109) (encoded 8 2 0x80186034ac509) (encoded 16 3 0x102222232125333646334287659282a74073447643533070201000000000000) frob4 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 5 F 8 := by
  refine ⟨coprimeStep 5 8 F R8 (encodedSized 8 2 30 0x90d40604438236c1683489) (encodedSized 8 2 31 0x5c41c8d18a10028c24da601) (encoded 8 2 0x20c2d0821642258811820) (encoded 8 3 0x20004004008000000000614d1460c40844d3464698) (encoded 16 3 0x1002221030002150132133703180702000104010001020000000000000) frob8 (by decide) (by decide)⟩
theorem coprime16 : FrobCoprime 5 F 16 := by
  refine ⟨coprimeStep 5 16 F R16 (encodedSized 8 2 32 0x324001823088062693912719) (encodedSized 8 2 32 0x60b31410088250c65c6db4d2) (encoded 8 2 0xc02d068c8a44d30da418724) (encoded 16 3 0x103403365480963300042012029714831411100000000000223343) (encoded 16 3 0x2320236020000000000000030500600100000000000018765532442000000) frob16 (by decide) (by decide)⟩
theorem certified : (asPoly 5 F.flat).Monic ∧ Irreducible (asPoly 5 F.flat) ∧
    (asPoly 5 F.flat).natDegree = 32 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply certifyPackedFactor 5 F 32 (by decide) (by decide) (by decide) R32 frob32 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 16 at hle
  change d ∣ 32 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he8 : d = 8
  · subst d; exact coprime8
  by_cases he16 : d = 16
  · subst d; exact coprime16
  interval_cases d <;> norm_num at *
end Factor123
