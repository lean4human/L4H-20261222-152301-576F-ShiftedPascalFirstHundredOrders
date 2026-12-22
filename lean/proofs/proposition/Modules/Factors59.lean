import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor175
def F : Digits := (encodedSized 16 2 23 0x104353953081925236742a4)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 11 F 0 R0 := rootStep 11 _
def R1 : Digits := (encodedSized 2 1 12 0x800)
theorem u1 : PowerClaim 11 F R0 1 R0 := powOneStep 11 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 11 F R0 2 r1_2 := by
  exact mulStep 11 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 11 F R0 4 r1_4 := by
  exact mulStep 11 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 5 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 11 F R0 5 r1_5 := by
  exact mulStep 11 F r1_4 R0 r1_5 (Digits.leaf []) R0 5 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 11 F R0 10 r1_10 := by
  exact mulStep 11 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 5 5 5 10 (by decide) p1_5 p1_5 (by decide)
theorem p1_11 : PowerClaim 11 F R0 11 R1 := by
  exact mulStep 11 F r1_10 R0 R1 (Digits.leaf []) R0 5 10 1 11 (by decide) p1_10 u1 (by decide)
theorem frob1 : FrobClaim 11 F 1 R1 :=
  powerStepAt 11 F R0 R1 0 1 (by decide) frob0 p1_11
def R2 : Digits := (encodedSized 16 2 22 0xaa8284777995761a801682)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 16 2 21 0x786826803a29698547917)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf [1]) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 2 22 0x5078701238578a97366539)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 2 19 0x52791937217366a808a) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 2 22 0x4371442070214063320594)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x5094185503a) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 2 22 0x71a4226608420233889690)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 2 21 0x52158053a498509541034) R1 6 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x71413448225) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 2 22 0x2443412468179933893653)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 2 22 0x85a2551068749761469687)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 2 21 0x1232a0179697345568612) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 2 22 0x45449238542756192640a4)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 2 21 0x936512943352355903773) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 2 21 0x60941a703866341455805)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 2 21 0x726073688866319002279) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 2 22 0x908588709a635263107690)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 2 19 0x3086233237324558309) R2 6 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 2 21 0x221245331001460695512) R2 6 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 2 22 0x4140235305841533971007)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 2 22 0xa79a1a752933a331444847)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 2 21 0x455114748154a97944486) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 2 22 0x2916782686a72192312972)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 2 21 0x1855588309640aa765099) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 2 22 0x63a5455873318614094578)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 2 21 0x44882a126855a886559a5) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 2 22 0x57046525aa823828129152)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 2 21 0x33705756281a6544632aa) R3 6 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 2 21 0xa186601818375a1572608) R3 6 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 2 22 0xaa07763529a38281a27863)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 2 22 0x8174923543a99022246696)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 2 21 0x582582287221639957288) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 2 22 0x8a32a64151200aa9875619)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 2 21 0x950997275563038aaa834) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 2 22 0x4140a49430aa7a80316037)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 2 21 0xa43577054a786a43536a3) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 2 22 0xa68274183440349a340228)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 2 21 0x58256498588a383596252) R4 6 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 2 21 0x7164929906a0090012665) R4 6 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 2 22 0x2735137003655887032a23)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 2 22 0x4944624a58054823004946)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 2 21 0x1288645531830a785a129) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 2 22 0x745903100576a045382028)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 2 21 0x565a718347387a514a457) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 2 22 0x7513084802403553701a52)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 2 21 0x408157737386416841140) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 2 22 0x61605268777916a061a747)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 2 21 0x548a685529303a26445a2) R5 6 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 2 21 0x5465552651163154911aa) R5 6 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 2 22 0x8670702552922aa0624748)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 2 22 0x24630949307124a024a184)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 2 21 0x46148693426a5a3217624) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 2 22 0x212557723194542a6409a4)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 2 21 0x452665544399194282263) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 2 20 0x348890383a43538a0697)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 2 21 0x45158a8423a9318aa8a04) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 2 22 0xa571265366613133450215)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 2 17 0x92608204891851810) R6 6 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 2 21 0x93a06528288647968502a) R6 6 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 2 22 0xa4240748a293464476a051)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 2 22 0x2a08780692884a36860391)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 2 21 0x98237a043311737962762) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 2 22 0x1126823a1a445323428028)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 2 21 0x477394a7725024579a171) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 2 22 0x808430692a7021232a8979)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 2 21 0x8389739375a4a93a64620) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 2 22 0xa717a14226aaa11629a972)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 2 21 0x904479811401162851116) R7 6 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 2 21 0x369198608909773901741) R7 6 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 2 22 0x78746a4552a81666a6a929)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 2 22 0x8a061368a0006672893250)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 2 21 0x13841a128260429969223) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 2 22 0x7a14138178182a2a794369)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 2 21 0x9691427a8264a73400806) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 2 21 0x4a56456aa55aa52950823)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 2 21 0x47480484143944aa9a937) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 2 22 0x429257751a7a6099a63335)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 2 19 0x53a04a5a61908085081) R8 6 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 2 21 0x731a325672245864a459a) R8 6 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 2 22 0x39757500789596634749a5)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 2 22 0x847179511894537a39a359)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 2 21 0x52a259219a95114566847) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 2 22 0x90245a85744353a2419897)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 2 21 0x9949463a9115547124272) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 2 22 0x555a47555677387a474964)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 2 21 0x861a77557256a05833461) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 2 22 0xa231aa17217351608268a6)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 2 21 0x368719764351745042668) R9 6 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 2 21 0x463571673396818287824) R9 6 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 2 22 0x225a706204a642748a4452)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 2 22 0xa311418951a86653422004)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 2 21 0x9aa105552789885025958) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 2 22 0x47713155131a4263781579)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 2 21 0x15330860aa8021060279a) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 2 22 0x2147261a88665274689a60)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 2 21 0x129361847713331290533) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 2 22 0x6501aa5770339582263223)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 2 21 0x441826705982400703202) R10 6 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 2 21 0x7342240aa763162102826) R10 6 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 2 21 0xa6673913454a5402877a8)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 2 21 0x2946a5803824a292a5750)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 2 21 0x48856a066a66096261941) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 2 22 0xa380032268501196617258)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 2 19 0x4346999939795698719) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 2 22 0x354a3aa363179178815451)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 2 21 0x94305795903149a48a761) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 2 22 0x60a9a77199734735819186)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 2 21 0x98282a55a03464aa87357) R11 6 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 2 21 0x11234a77a86a508835911) R11 6 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 2 22 0x749a5a7468764378356715)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 2 22 0xa4884430419158a5860228)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 2 19 0x1a94a6045a1789314a3) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 2 22 0x8103a28319769091645172)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 2 21 0x13701397043697837986a) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 2 22 0x398a9190a7432364114955)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 2 20 0x33951328745681428840) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 2 22 0x19880307a764507a38607a)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 2 21 0x9a5557284131990632901) R12 6 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 2 20 0xa8167743635687a80575) R12 6 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 2 22 0xa55672a594315a05286438)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 2 22 0x76a0239476830252847395)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 2 21 0x511615759071502922875) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 2 22 0x223a6375a37304a7724781)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 2 21 0x57208a603532372065106) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 2 22 0xaa49343339347123501a46)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 2 21 0x3021602a0333708318438) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 2 21 0x538850663749462893953)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 2 21 0x120736a58822a93854980) R13 6 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 2 20 0x28664611a55994a7656a) R13 6 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 2 21 0x8336331590140a6286310)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 2 22 0x90106828884a9a0260242a)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 2 21 0x1109852388500a5130788) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 2 22 0x1a47387211820713a72428)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 2 21 0x402a49030a52a86314271) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 2 22 0x6227538a27389259912165)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 2 21 0xa6047703a419a80208a61) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 2 22 0xa6a27a7054454175638711)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 2 21 0x325973993863869313686) R14 6 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 2 21 0x10030a1293356272a8132) R14 6 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 2 22 0x8636362453314206713386)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 2 22 0x29a0a0676865961650a99a)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 2 19 0x94a57517873aa993343) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 2 22 0x9a974101a6041a13227757)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 2 21 0x4362a6471281119952694) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 2 22 0x3755a9a3065a563245579a)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 2 20 0x6867141898a936943433) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 2 22 0x585362695996a3a0a0585a)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 2 21 0x99a4a52183a8060a83a46) R15 6 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 2 20 0x727902379682a3270574) R15 6 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 2 21 0x693296810151849756851)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 2 22 0x727aaa1a69241883026a49)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 2 21 0x984706159a61491676a24) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 2 22 0x57a5847383008608404a68)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 2 21 0x565818271a8603475358a) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 2 22 0x57434234a1773835450023)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 2 21 0x79a629668488675423063) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 2 22 0x15484a096346807100868a)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 2 21 0x340653036997043482a38) R16 6 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 2 21 0x82002718a9095037a9291) R16 6 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 2 22 0x3a532303995638a3632750)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 2 22 0x8915410566a2a3a0089548)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 2 19 0x3960a9646343a9910a1) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 2 22 0x2163283072996257631a5a)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 2 21 0x916160952549563143a38) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 2 22 0x64518702055a9533640047)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 2 20 0x1232a138857013949649) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 2 22 0x5a33a10973136410579815)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 2 21 0x3495055903a957a261200) R17 6 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 2 20 0x863439a64a9871204994) R17 6 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 2 21 0x795a80548312586160770)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 2 22 0x672275a744301747691432)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 2 21 0x956529669569a69350765) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 2 22 0x6759617aa5946851056521)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 2 21 0x3764107a2338280674129) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 2 22 0x350805615aa61759536428)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 2 21 0x74a529466106781305539) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 2 22 0x7839699a79822175a72059)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 2 21 0x980007196985139118740) R18 6 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 2 21 0xa679a657473783a829240) R18 6 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 2 22 0x71037a455a144741942855)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 2 21 0x13aa84667336599552614)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 2 19 0x55a86a492749a30575a) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 2 22 0x665274977121003497a485)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 2 19 0x16399248633aa558300) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 2 22 0x2a88670814a51424775473)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 2 20 0x98628775281994a49222) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 2 22 0x8099333aa88857927441a2)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 2 21 0x47697a404016a1691465a) R19 6 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 2 20 0x160a10624960a76a7047) R19 6 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 2 22 0x63331672a30012731a4861)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 2 22 0x3659925154535843741089)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 2 21 0x5334303856a67221a7164) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 2 22 0x46050490337a3097869494)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 2 21 0x9389295a06a6816670990) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 2 21 0x230708942621056a193a2)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 2 21 0x624aa884a95a0741aa48a) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 2 22 0x7548691a1101645809a05a)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 2 19 0x41413a4855539061374) R20 6 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 2 21 0x5928a00329a62503610a4) R20 6 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (Digits.leaf [0, 1])
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 2 22 0x942658a421a071361311a8)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 2 21 0x330046684634082126991) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 2 22 0x8a4a98947804813359307a)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 2 21 0x4630436589370648790a8) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 2 21 0xa41a48a26120382433921)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 2 21 0x4779a5812925420753415) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 2 22 0x57a5770a83526526880238)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 2 19 0x13a6881265190938661) R21 6 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 2 21 0x829994298760333964422) R21 6 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 2 22 0x92a03058701347a1061434) (encoded 16 1 0x9279156a118) (encoded 32 2 0xc874b9cf9b5d1cceb09baf7bd1d17b53020083) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 2 22 0xaa8284777995761a801672) (encodedSized 16 2 22 0x11401149150081262a15aa) (encoded 16 2 0xa97628055314304796412) (encoded 16 3 0x2587510443001000000000000000000000050000) (encoded 32 3 0x21000000002000000034c20916819a06bb94d730c12a4001a8c1) frob2 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 11 F 11 := by
  refine ⟨coprimeStep 11 11 F R11 (encodedSized 16 2 22 0x225a706204a642748a4442) (encodedSized 16 2 22 0x714a518383143996a19309) (encoded 16 2 0x35082a7a7598263765987) (encoded 16 2 0x70a070000076636f8770000208838861) (encoded 16 3 0x113673c101400050a5a660000000000205040000000) frob11 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 22 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 22 (by decide) (by decide) (by decide) R22 frob22 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 11 at hle
  change d ∣ 22 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he11 : d = 11
  · subst d; exact coprime11
  interval_cases d <;> norm_num at *
end Factor175

namespace Factor176
def F : Digits := (encodedSized 16 2 31 0x194922599aa96835615a56012566799)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 11 F 0 R0 := rootStep 11 _
def R1 : Digits := (encodedSized 2 1 12 0x800)
theorem u1 : PowerClaim 11 F R0 1 R0 := powOneStep 11 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 11 F R0 2 r1_2 := by
  exact mulStep 11 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 11 F R0 4 r1_4 := by
  exact mulStep 11 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 5 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 11 F R0 5 r1_5 := by
  exact mulStep 11 F r1_4 R0 r1_5 (Digits.leaf []) R0 5 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 11 F R0 10 r1_10 := by
  exact mulStep 11 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 5 5 5 10 (by decide) p1_5 p1_5 (by decide)
theorem p1_11 : PowerClaim 11 F R0 11 R1 := by
  exact mulStep 11 F r1_10 R0 R1 (Digits.leaf []) R0 5 10 1 11 (by decide) p1_10 u1 (by decide)
theorem frob1 : FrobClaim 11 F 1 R1 :=
  powerStepAt 11 F R0 R1 0 1 (by decide) frob0 p1_11
def R2 : Digits := (encodedSized 16 2 29 0x60053a68818232a87211066869018)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 5 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 2 30 0xa23809979593a0127959566a070549)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 15 0x12051940746673a) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 2 29 0x6a871584a4414941a99998624a804)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0xa0793672292) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 2 29 0x1798151985756a6820166a2282443)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 2 27 0x35729273a06827564911a18523a) R1 6 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 10 0x1919926124) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 2 30 0x48323162499a169a4523a23207a987)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 2 30 0x12715870228466294587a714216374)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 2 27 0x36095a0a474a5400013a3202893) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 2 30 0x9324a6a509802a3575a794aa440a4a)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 2 29 0x164514755835a8975410a571503a8) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 2 30 0x876711054192492584868973938147)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 2 28 0xa540a0730881337a41393002a312) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 2 30 0x8234795588296818748840a9a61401)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 2 29 0x996301871335130440064a3158679) R2 6 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 2 28 0x499a458202076583916555055245) R2 6 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 2 30 0x144025779542174574691038270004)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 2 30 0x72a70a467aa0742016305029902400)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 2 29 0x58711a51305473503a99401484473) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 2 30 0x1a16738a5a37784a70080824178447)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 2 29 0x5520a97404105992433953594a249) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 2 30 0x47419977464070758a04927898a25a)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 2 29 0x417516248587513043822a5051428) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 2 29 0x50216a64321102912107604078694)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 2 29 0x50699384220a95657318504930987) R3 6 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 2 28 0x934032530472451889138154413a) R3 6 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 2 30 0x39a064aa031710582067785a88a866)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 2 30 0x31817066585241a87407a8a221aa65)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 2 29 0x1a784583441a2087a022731688230) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 2 30 0x860733477718106aa00581404667a2)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 2 29 0x92604671302016160046a59857535) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 2 29 0x1a6351002aa5415a9974298426970)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 2 29 0x8a07a79a844586822a85391604047) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 2 30 0x7418a92002a24458887941a5860907)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 2 27 0x109384467488971007174960429) R4 6 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 2 29 0x72aa83735a3690128901690605530) R4 6 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 2 30 0x75261290203a940277172219487715)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 2 30 0x970746538529111905211703a70758)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 2 29 0x96715101783376103106370aa3788) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 2 30 0x9881a6056229476a11912856033a72)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 2 29 0x424209462a92953050a6995907402) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 2 30 0x86a822701378844aa6468868832054)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 2 29 0x550210388a55a3862114495090877) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 2 30 0x43151a97810761203a955a7667177a)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 2 29 0x9433335371992573635744a1a0538) R5 6 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 2 29 0x136199334829a40914700a71435a0) R5 6 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 2 30 0x1012062479053a78a29178a172214a)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 2 30 0x4231928598a72240976a2462815669)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 2 29 0x53643446a456765511066733a2563) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 2 30 0x6071aa33483a87a613a20997851a8a)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 2 29 0x54521076932736812554113915223) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 2 30 0x3384a78a37777924281a0a9a833083)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 2 29 0x94033128065642800302209937884) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 2 30 0x849413964981829496816137902576)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 2 29 0x93506a37843059294750574530934) R6 6 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 2 29 0x14425999058373447687285a19381) R6 6 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 2 30 0x4370999469843599716a7a60927854)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 2 30 0x49a07a949a84035926190172697091)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 2 29 0x1222a4085534584a4190532750130) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 2 30 0x33758a964655511253a80345632a34)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 2 29 0x558a1a33455a34555059662482927) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 2 30 0x350584157335248889a07716251833)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 2 29 0x3955140807080a198041367001889) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 2 29 0x6292393a27421730a4a93a03a2214)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 2 29 0x9484981526894973a546402a66053) R7 6 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 2 28 0x638a984720380361225851082224) R7 6 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 2 30 0xa93712396535127127aa738317a803)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 2 30 0x2553459a4257259738258644a13166)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 2 29 0x513a033948a2a5305419090a930a6) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 2 30 0xa97a123a2508796915247309169a61)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 2 29 0x468727810219988912693382aa41a) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 2 30 0x1103387124933215377804438420a9)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 2 29 0x7342aa7a8599320105686907251a8) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 2 30 0xa19967755431a1aa6712a118429694)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 2 29 0x14522748a146546602295a9249080) R8 6 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 2 29 0x741444633949428235017142a7a6a) R8 6 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 2 30 0x3366033901449544075172a4a037a8)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 2 30 0x894a441037a55279518208a82a76a5)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 2 29 0x166836604912995450a34a27a5979) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 2 29 0xa7a37802522640506758831601aaa)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 2 29 0x9846130161aa077286a2033768519) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 2 30 0x91793976aa1a416022215784548517)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 2 28 0x1878163027394200a29282a94185) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 2 30 0x604463401582359647698293529552)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 2 29 0x449a64552023172037259a95a5684) R9 6 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 2 29 0x591695a1469061913099237226621) R9 6 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 2 30 0xa5445790181135338886aa4946822a)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 2 30 0x947aa7852314a123575a7520820454)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 2 29 0x93497886632589862882641a31923) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 2 30 0x749788645666042836401861314744)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 2 29 0x430110548217329384a0724640aa5) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 2 30 0x6469385a9660a80947a81061020473)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 2 29 0xa9479493587789367276812816942) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 2 30 0x50aa2642a27a7a996a330391060627)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 2 29 0x3a8668711a637852944895796343a) R10 6 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 2 29 0x412a39759874a5794840a8256623a) R10 6 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 2 30 0x79474221825089904814a484776a72)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 2 29 0x915242aa62a88582a196741868669)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 2 29 0x13856257747a07641730809a52514) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 2 30 0xa56091656492a757942a34287128a9)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 2 27 0x44661580413a8901957791a3698) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 2 29 0x6360803256346390a251aa046a097)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 2 29 0x1364704941517014a1125453a9498) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 2 30 0x65204208a491aa3902333463059679)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 2 27 0x39a42a05a2a313441a95a4a59a2) R11 6 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 2 29 0x52986046811887310254984317590) R11 6 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 2 30 0x1737150700a609399312077a87a105)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 2 30 0x6877713020aa69407a19a5a9908778)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 2 29 0x54477029593767855971758982642) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 2 30 0x58a95575a996990120039a4671479a)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 2 29 0x33a1927a107652459a33518064736) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 2 30 0x3665821337a46160446a915a389514)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 2 29 0x2614247969a36212029872702a433) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 2 30 0x57744a1277440a07659347a8a3a702)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 2 29 0x9a1599a4956730a76880616659534) R12 6 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 2 29 0x2a1a6522a4609a603206654432196) R12 6 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 2 30 0x413150aa5235035925457576012980)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 2 30 0x413417528557905040913257706056)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 2 29 0x15666a78315360a84710014993217) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 2 30 0x491624773252413a12a56430399143)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 2 29 0x5783328a951532030329179743550) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 2 30 0x92534032a7817635a75805a6541551)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 2 29 0x4179a54182827646a212254355254) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 2 30 0x4125a13566356605538076951a7a78)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 2 29 0x401713965669868a33aa669217269) R13 6 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 2 29 0x44223833672564007a62379121912) R13 6 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 2 30 0x3980335070a64034a196107073403a)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 2 30 0x645424890504438555154918233449)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 2 29 0x57813a00978362503347a6011123a) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 2 30 0x72a7459444a3996759265771a04143)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 2 29 0x3a72561080a82162582a05a666255) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 2 29 0x691a2a8099815314038a238361809)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 2 29 0x655992676662085a188777963740a) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 2 30 0x8a209aa32509009683a56a48159427)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 2 27 0x341919282957276218061022a57) R14 6 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 2 29 0xa2694656886014129665356830475) R14 6 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 2 30 0x1a46968803593219641a87aa892a57)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 2 30 0x26a25303891207002405a7a397543a)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 2 29 0x96670481765a814984843a325450a) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 2 30 0xa544793a13218a795454118aa29346)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 2 29 0x4a3374392299855484a3555011a88) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 2 30 0x31117988209a1a2477572a47432406)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 2 29 0x806632a1962963a89758060927496) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 2 30 0x86291692a953a776346937179a8750)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 2 29 0x928117663aa001143581684411644) R15 6 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 2 29 0x267a3659590094840635897a84979) R15 6 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 2 30 0x910569270aaa805497058063349958)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 2 30 0x931649830087968485867235713731)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 2 29 0x1055a626a834a30295043a1925679) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 2 30 0x3985783898a6294a393488a2418353)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 2 29 0x473163aa50234555918641a502641) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 2 30 0x269393251014763741555352383a47)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 2 29 0x311082246a84a5a3127898a897864) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 2 29 0x10077753053752288982970a88668)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 2 29 0x4aa909407683a865a516678958917) R16 6 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 2 28 0x112493a725399218a76247455229) R16 6 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 2 30 0x2485461896a53198485534938a7968)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 2 30 0x7494892553561253a3570a849695a0)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 2 29 0x444277097438767135a4281795781) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 2 30 0x808878a95649a48022506930578aa4)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 2 29 0x501875015616914559092a3a36332) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 2 30 0x5a5691311a4aaa3a05499860972921)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 2 29 0x690894a01049046058921560a9851) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 2 30 0xa8209a1504232392853a95026aaa26)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 2 29 0x379222865525320a6912303487928) R17 6 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 2 29 0x293443a29a030a1550010178a2002) R17 6 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 2 29 0x84578914903a50838a7a834272688)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 2 29 0x46a7494681a096a731a2009853772)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 2 29 0x4232987aa4a628868552422227032) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 2 30 0x82843a7a77643a970093a04a430831)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 2 27 0x5334a1471151925868363155704) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 2 30 0x2424329a19826a2168903069778317)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 2 29 0x5260a2713a954a807017450722485) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 2 30 0xaa39903a714557645758661060622a)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 2 29 0x421198390a7a24648095601922588) R18 6 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 2 29 0x91465a8235633013119382325a328) R18 6 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 2 30 0x91a623a3a82156712301a212545939)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 2 30 0xa35a9297170909750162704623a756)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 2 27 0x954461804165655416482934364) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 2 30 0x97166a6aaa29780141834958574873)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 2 29 0x179237a722873026a000a00606910) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 2 30 0x3638785863146a9735407101952368)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 2 28 0x6511744a53978094250607832543) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 2 30 0x8512361322aa38a414749839380188)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 2 29 0x9a56937395a3779648a744893a365) R19 6 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 2 28 0x92373889164a1958987aa5782790) R19 6 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 2 29 0x992220a205a77449109a26336a619)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 2 30 0x40827a8896972a4987365244302a49)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 2 29 0x44843306a7470555665960a5a0808) R20 6 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 2 30 0x45857a36473a407a5011754aa91959)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 2 29 0x5a943270508a62923455730122988) R20 6 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 2 30 0x58770a675323231209661684408905)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 2 29 0x306267a359a0816aa2745361a9126) R20 6 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 2 30 0x521a9a8337829868a743843238a954)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 2 29 0x39834aa2aa8039078170a22086626) R20 6 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 2 29 0x138444a2aa74a2305551aa6331623) R20 6 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 2 30 0x61482a43a925a9442a49768338799a)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 2 30 0x6423637530314aa6835361a4976069)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 2 27 0x45170090a35a6548a958271a488) R21 6 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 2 30 0x647766103167a7507a591375362167)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 2 29 0x3a447aaaa06889888736735298a87) R21 6 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 2 30 0x30879727a43aa33820519a21565180)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 2 28 0xa050148135767377276728999857) R21 6 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 2 30 0x84a519542763587417484278334a73)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 2 29 0x974727459a91a485521838a19a127) R21 6 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 2 28 0x6a60587a537247598a0530878628) R21 6 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 2 30 0x8523012178187619a634247a598797)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 2 30 0x224a638380623123470a2922461838)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 2 29 0x37788135063520342218666683879) R22 6 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 2 30 0x27a4a1960112a898a8305987280a77)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 2 29 0x45365298426740a610a816632228a) R22 6 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 2 30 0x41901a5047317158272a8696772016)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 2 29 0x129220767aaa69485a282686987a1) R22 6 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 2 30 0x7a822a234114830947286193705139)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 2 29 0x57125722623866184a88495892793) R22 6 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 2 29 0x9803147635376aa70021421557478) R22 6 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 2 30 0xa978a2916632353a855597569a3671)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 2 30 0xa469a9820803951701873654a5a224)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 2 29 0x9a877363672482508a522440067a5) R23 6 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 2 30 0x99710a7172166a732a9812569692a7)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 2 29 0x15aaa41527240568812581a946471) R23 6 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 2 30 0x868a7089553131a05391aa18309a49)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 2 29 0x6814a25430012745a679462745252) R23 6 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 2 29 0x1218a12044aa40535580249460985)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 2 29 0x9442a743a1508284a847706592466) R23 6 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 2 28 0x84728aa0743a3479833804976435) R23 6 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 2 30 0x6931829a0348192223536112206419)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 2 30 0x54422743112892562528264437a932)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 2 29 0x1697733aa31358902114500720156) R24 6 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 2 30 0x3282370529683495a6142388a9a92a)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 2 29 0x3243737387a5097400395a434a633) R24 6 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 2 30 0x83849a96a33706a290380437716606)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 2 29 0x88414502aa17923893166600885a9) R24 6 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 2 30 0x971a60421a3421a657872126837767)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 2 29 0x90221561778700a87aa4860439112) R24 6 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 2 29 0x21962357840075881268393051a51) R24 6 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 2 30 0x767a5a0aa7147807566a6a0474031a)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 2 30 0x701564914556a69103144036525530)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 2 29 0x343767326206a88a6546013a17309) R25 6 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 2 30 0x51569578499078056364a35589a9a3)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 2 29 0x5a32aa8693181750632a322a05a97) R25 6 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 2 30 0xa69414199907784aa035415a482299)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 2 29 0x8126045a1496a63010a6642345602) R25 6 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 2 30 0x67983298009a971433454491554a87)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 2 29 0x11594a85434a376363a7885331047) R25 6 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 2 29 0x3381a6169a437a351713342648441) R25 6 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 2 30 0x89206370689807088a166a83a31a64)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 2 30 0x1820a964a795a25127561337217614)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 2 29 0x5650108579aa6a5769599a6588807) R26 6 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 2 30 0xa0342184288254414124912240a463)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 2 29 0x171848470659a397420957154570a) R26 6 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 2 30 0xaa82a14657666a00998004134a5612)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 2 29 0x4227103a612a3648999380aa71458) R26 6 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 2 30 0x405468499623179466313268910a54)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 2 29 0x140a044194a1259217475aa162360) R26 6 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 2 29 0x631139aa86519635005aa61007554) R26 6 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (encodedSized 16 2 29 0x4462668aa49814a91180278139446)
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 2 30 0x1a1980078202630753769a95499181)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 2 29 0x985aa247a25748716829086226349) R27 6 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 2 30 0x9435a7928078789333193617042228)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 2 29 0x10a50058466357967663697760a69) R27 6 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 2 30 0x2a4777687631510a17815368990229)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 2 29 0x647841016156a486a24124aa75615) R27 6 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 2 30 0x347691025834305246298601825155)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 2 29 0x4498a507132009171416466299166) R27 6 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 2 29 0x2876057227982aa4305783a457164) R27 6 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
def R29 : Digits := (encodedSized 16 2 30 0x80a32124663a490a8690389a268300)
theorem u29 : PowerClaim 11 F R28 1 R28 := powOneStep 11 _ _
def r29_2 : Digits := (encodedSized 16 2 30 0x28239674973705717a765a83103a07)
theorem p29_2 : PowerClaim 11 F R28 2 r29_2 := by
  exact mulStep 11 F R28 R28 r29_2 (encodedSized 16 2 27 0x5978829397a1105564012a80672) R28 6 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 16 2 30 0x29a68453386a7091906305237712a1)
theorem p29_4 : PowerClaim 11 F R28 4 r29_4 := by
  exact mulStep 11 F r29_2 r29_2 r29_4 (encodedSized 16 2 29 0x474aa3303391a3962101993244579) R28 6 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 16 2 30 0x662743a1565aa40699761741060111)
theorem p29_5 : PowerClaim 11 F R28 5 r29_5 := by
  exact mulStep 11 F r29_4 R28 r29_5 (encodedSized 16 2 28 0x8508269235723a37854532027143) R28 6 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 16 2 30 0x3849910222929423a1647aa4001712)
theorem p29_10 : PowerClaim 11 F R28 10 r29_10 := by
  exact mulStep 11 F r29_5 r29_5 r29_10 (encodedSized 16 2 29 0x31610203239a331a3a712851912a6) R28 6 5 5 10 (by decide) p29_5 p29_5 (by decide)
theorem p29_11 : PowerClaim 11 F R28 11 R29 := by
  exact mulStep 11 F r29_10 R28 R29 (encodedSized 16 2 28 0x12012886005537190274833004a5) R28 6 10 1 11 (by decide) p29_10 u29 (by decide)
theorem frob29 : FrobClaim 11 F 29 R29 :=
  powerStepAt 11 F R28 R29 28 29 (by decide) frob28 p29_11
def R30 : Digits := (Digits.leaf [0, 1])
theorem u30 : PowerClaim 11 F R29 1 R29 := powOneStep 11 _ _
def r30_2 : Digits := (encodedSized 16 2 30 0x3918685129465aa2475438876a6392)
theorem p30_2 : PowerClaim 11 F R29 2 r30_2 := by
  exact mulStep 11 F R29 R29 r30_2 (encodedSized 16 2 29 0x976660985518a8422321993a83791) R29 6 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 16 2 30 0xa086019504015a3a30832763205721)
theorem p30_4 : PowerClaim 11 F R29 4 r30_4 := by
  exact mulStep 11 F r30_2 r30_2 r30_4 (encodedSized 16 2 29 0x968a9445455502a53091a16249314) R29 6 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 16 2 30 0x7599023122a2583922058516847069)
theorem p30_5 : PowerClaim 11 F R29 5 r30_5 := by
  exact mulStep 11 F r30_4 R29 r30_5 (encodedSized 16 2 29 0x36a3655782841a93246347282024a) R29 6 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 16 2 30 0x2a761508054337411992455332651a)
theorem p30_10 : PowerClaim 11 F R29 10 r30_10 := by
  exact mulStep 11 F r30_5 r30_5 r30_10 (encodedSized 16 2 29 0x53541567a3a83764578a2a9815243) R29 6 5 5 10 (by decide) p30_5 p30_5 (by decide)
theorem p30_11 : PowerClaim 11 F R29 11 R30 := by
  exact mulStep 11 F r30_10 R29 R30 (encodedSized 16 2 29 0x52510333a158102862a5972476160) R29 6 10 1 11 (by decide) p30_10 u30 (by decide)
theorem frob30 : FrobClaim 11 F 30 R30 :=
  powerStepAt 11 F R29 R30 29 30 (by decide) frob29 p30_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 2 30 0x10053a95016a0913988069513a6466) (encoded 16 1 0x120a333a586) (encoded 64 3 0x4208a18c2914dd71d65c59d7a28573dc3d33cc2d154e28f5d1310449185) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 2 29 0x60053a68818232a87211066869008) (encodedSized 16 2 30 0x39387466496857504899a244516672) (encoded 16 2 0x7252400344293362698276647679) (encoded 32 3 0x1194010000000000000000006700000018edb0801015f6735610190dbb8e449d4e73106) (encoded 32 3 0x200004051d4a1a4475aa51388001956b4000000020400000000020000000000000000000) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 11 F 3 := by
  refine ⟨coprimeStep 11 3 F R3 (encodedSized 16 2 30 0x48323162499a169a4523a23207a977) (encodedSized 16 2 30 0x623215a9692989188971600816453a) (encoded 16 2 0x254947124602226726aa293489704) (encoded 32 3 0x11a4e50040629c0000000000000082001c6c2906400000000000108583088404e100000) (encoded 32 3 0x86000000100000002029a29425044000e0800000000298d03c8aa500000000000000114a3) frob3 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 11 F 5 := by
  refine ⟨coprimeStep 11 5 F R5 (encodedSized 16 2 30 0x39a064aa031710582067785a88a856) (encodedSized 16 2 30 0x4618827a618aa551253a16734495a6) (encoded 16 2 0x117646003134765281730823aa40a) (Digits.leaf [5, 0, 0, 0, 1]) (encoded 64 3 0x11070431c43d234c18c24a0c41901800c12433964db4a010b58b38e20824908614330e49540f28b0c00c2000) frob5 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 11 F 6 := by
  refine ⟨coprimeStep 11 6 F R6 (encodedSized 16 2 30 0x75261290203a940277172219487705) (encodedSized 16 2 30 0x1a71020a695a89a87481aa44229700) (encoded 16 2 0x719844520781a0400111914439456) (encoded 32 3 0x4152c111918a9206a80008082000000012748000280000000000000008011950d6a125) (encoded 32 3 0x2500000000000000000025018000613ca08000242a016ae31c8992185280000000000000) frob6 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 11 F 10 := by
  refine ⟨coprimeStep 11 10 F R10 (encodedSized 16 2 30 0x3366033901449544075172a4a03798) (encodedSized 16 2 30 0x371376015859288448573988097a62) (encoded 16 2 0x94337a3a5407319693a5470079529) (encoded 32 3 0xa3288c95d2b56d2b7ccf76fda7164238d21b169cd5934c00000002401000000006200066) (encoded 32 2 0xa5ad0b38100316305140000800) frob10 (by decide) (by decide)⟩
theorem coprime15 : FrobCoprime 11 F 15 := by
  refine ⟨coprimeStep 11 15 F R15 (encodedSized 16 2 30 0x3980335070a64034a196107073402a) (encodedSized 16 2 30 0x97a4234243462a8648190001a03230) (encoded 16 2 0x52671237285766448945647763716) (encoded 64 3 0x124818734b24730c3d552079449d7e66e396595d72989e7167113d761174858f51024e2480c5) (encoded 16 3 0x25b43021000000000000000000000000000000000000000000000000000) frob15 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 30 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 30 (by decide) (by decide) (by decide) R30 frob30 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 15 at hle
  change d ∣ 30 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he6 : d = 6
  · subst d; exact coprime6
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he15 : d = 15
  · subst d; exact coprime15
  interval_cases d <;> norm_num at *
end Factor176

namespace Factor177
def F : Digits := (encodedSized 2 4 84 0xb0b8b000b0b80000b0b8b)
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
def R7 : Digits := (encodedSized 2 4 83 0x540f82e5bd181000441ef)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 46 0x2e70cfc3497d) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 81 0x171b5a5b30161a916a877)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 4 82 0x2cb9b36ecfa4c5dd2dace) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 83 0x7c6267cdfb202533d24e3)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 78 0x2c0055b63e1e9a1bdea2) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 82 0x2e046bfe5b6698ec76b51)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 82 0x279c66d82412a2020f1ec) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 83 0x672efb62b589c58b6739c)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 80 0xb001c1db972aaa889a03) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 83 0x7ee5559b79aba74ee3df3)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 82 0x25cbfcc3d6c6f0de64759) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 4 82 0x3a5cf136be86d83b5ab15)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 4 82 0x2797430fe94d98b147b70) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 79 0x698b12a2f39a516e402a)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 4 80 0x9c94c00f53a85cf1fe11) 8 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 82 0x3a22c4e9df3416e820392)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 4 74 0x25576173efd29c3fe42) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 83 0x7bc2d41f3ac8b455107d1)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 80 0x9c96b97236129c12137b) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 78 0x3211f4de12fcf6655eda)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 82 0x27bbdf7757f10ee8db8b1) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 81 0x1edb75e7c91c50b8a6621)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 72 0x970a1da630c03cfc6b) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 83 0x6756e0c993d179f294b31)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 4 78 0x27bb6db693caf937be90) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 83 0x6e286d02b5d7f74878d79)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 82 0x25cbdb71e761545d3aee8) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 82 0x301922aa9fe3efd56566f)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 82 0x2570d8d5702a580d8ff2a) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 81 0x105574eefc31b97767661)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 80 0x97b3d50c59066666f5cc) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 82 0x3df324f4eb2527a78a55f)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 78 0x2e72047474e87e7e277a) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 83 0x412e807df155b7ccf7f5f)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 80 0x9eef5316bdff98797696) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 83 0x7b10772dd74b7b6ddb07a)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 82 0x2e7223cf10b9ff9e5673d) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 82 0x3d882372f83edb6d8b535)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 82 0x27bb4a2885a6d89475047) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 81 0x1a33779e63d4f3cf26c09)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 80 0x9eed28a2337e5e795ec8) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 82 0x3077e2b91be56bd68d1c7)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 78 0x2555a82aa7fda7da58f2) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 81 0x111175dca874b864cda81)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 80 0x97b182081d331dae24ac) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 83 0x70762ca913e163974f487)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 78 0x2e5e91504747476b33f2) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 81 0x101172f4b963972e4ca81)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 82 0x270bd7e1b88d8c31124ac) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 82 0x25ecd9f8420d63b5ab3ac)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 78 0x2e70e19f867e37a4de93) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 79 0x5d81c458401ddc019c58)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 80 0xbb0388b0803bb80338b8) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 73 0x1601170100171617160)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 4 74 0x2c022e02002e2c2e2e0) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 65 0x11502000000020002)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 62 0x2c2e002e2c00002e) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 66 0x32911000101100004)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 46 0x2e5c76700000) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 68 0xe8e40000404440010)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 48 0x9701819c0000) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 72 0xe44044004440000100)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 52 0x9c969c0000000) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 80 0xe4a8a000440044410000)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 60 0x9c019d819c00000) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 64 0xe4a8a001e4a84440)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 76 0x9c010117000000019c0) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 65 0x1a0a8000000000000)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 44 0x9c010117000) 7 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 81 0x17143fd70ecc144007055)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 46 0x25553422fafb) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 83 0x7c10f39813b871229c550)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 78 0x2c005c58eeef98fdffd7) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 79 0x728b9c9772799ae89774)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 82 0x279c41d8f3e492e068c0c) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 80 0xdffe37406800686f2000)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 74 0x2700d58f63d962aba70) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 3 64 0xd17e9001bffe41a0)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 76 0x95caaaa973cbd801e60) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 65 0x1be5e400000000000)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 44 0x95563ca9c00) 7 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 82 0x25728fffda8d55557027f)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 3 46 0x25728fffda8d) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 83 0x5d841999c41ddddd80598)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 80 0xbb083333883bbbbb00b3) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 81 0x160117170116161600160)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 82 0x2c022e2e022c2c2c002e0) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 81 0x114011402000315020002)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 78 0x2c2e002e2c002c00002e) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 82 0x32a032910000729100004)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 78 0x2e5c5800585c2e700000) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 83 0x7a386a44e0a8e8e49239b)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 80 0x970116013970e19c5801) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 80 0xca1c6e90dafce0a8cbc4)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 82 0x27b9a6018b2fed60f0b97) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 80 0x9c00d0defc00ece1ec00)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 76 0x9701adb20b00d7d9570) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 81 0x18995d001d9c1d8010117)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 76 0xbbb380014a594b01415) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 83 0x7472620076702e0070763)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 78 0x25e745c0272580002022) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 67 0x74002022900010111)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 82 0x2725a70025e760002022c) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 82 0x31357002b39101013123b)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 3 50 0x2725800067606) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 79 0x7cdaa8a0389a90011010)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 80 0x979d15795380066091fb) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 79 0x7ca0ec4090017cda6ca0)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 74 0x279cd6d970017161a60) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 65 0x1288a0000288a28a0)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 4 74 0x279cf160f19c0000d60) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 81 0x13dd9736c8b0100003cce)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 3 46 0x2ec29b58a28a) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 82 0x2d2e3fdd4fd52316180cc)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 4 78 0x2eee2022bbc4a662ea48) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 81 0x1a9174d180699072ee381)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 4 80 0xb096c0cf5d1f5db7d027) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 83 0x5414e44d92b16b8fda485)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 78 0x255e8d63ab888d77afdc) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 80 0xcb53d7582631f845a8e5)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 82 0x2cb9b1395e9152a0a6d8c) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 82 0x2a54c8d0660c5f9a49914)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 76 0x97036450403b78cfd4b) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 79 0x5cb9876c50583b603bb8)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 4 80 0xb2e40450b52d61c17fd8) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 81 0x1600014d3e9d120226117)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 4 74 0x2c00c0cc2e50edb3ad5) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 4 82 0x2c0005bf2f3834150c22e)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 78 0x2c2e000070e32d105011) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 82 0x31b8a47edd58c144f1333)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 4 80 0xb0b80001c1fcb0453045) 8 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 83 0x50fd2daa9ebcfc08f0e4e)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 4 80 0x97968016bb3bca998e41) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 80 0x968848442620ce410a0a)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 4 82 0x2c975d62eddd280c2c67a) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 78 0x3910742289019d821514)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 76 0xbb016677f001819dfb0) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 4 80 0xca4530224a445a0a5054)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 72 0x9c019d83c006067a9c) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 83 0x74b9caa8be7c1eca64a8b)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 4 76 0x9701819ec007076d171) 8 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (encodedSized 2 4 83 0x7b0bb2cc92e6c01ae0663)
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 4 82 0x27253003dfcf706c50492) 8 77 78 (by decide) frob77 (by decide)
def R79 : Digits := (encodedSized 2 4 80 0xaf6634f86fa9b7d87866)
theorem frob79 : FrobClaim 2 F 79 R79 :=
  squareStep F R78 R79 (encodedSized 2 4 82 0x27bb487fa6c516e0cb919) 8 78 79 (by decide) frob78 (by decide)
def R80 : Digits := (encodedSized 2 4 80 0xb001e660d600d6d8b000)
theorem frob80 : FrobClaim 2 F 80 R80 :=
  squareStep F R79 R80 (encodedSized 2 4 76 0xb2c1e1fb2cb92d8052c) 8 79 80 (by decide) frob79 (by decide)
def R81 : Digits := (encodedSized 2 3 63 0x5d819c01c001c1d8)
theorem frob81 : FrobClaim 2 F 81 R81 :=
  squareStep F R80 R81 (encodedSized 2 4 76 0xb0b80003b8383800888) 8 80 81 (by decide) frob80 (by decide)
def R82 : Digits := (encodedSized 2 4 65 0x16171600000000000)
theorem frob82 : FrobClaim 2 F 82 R82 :=
  squareStep F R81 R82 (encodedSized 2 3 42 0x2c022e022c0) 7 81 82 (by decide) frob81 (by decide)
def R83 : Digits := (Digits.leaf [0, 1])
theorem frob83 : FrobClaim 2 F 83 R83 :=
  squareStep F R82 R83 (encodedSized 2 3 46 0x2c2e2c002c2e) 8 82 83 (by decide) frob82 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 82 0x37cbc80037cbffffc8343) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x4f0700004f07ffff00404) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 83 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 83 (by decide) (by decide) (by decide) R83 frob83 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 41 at hle
  change d ∣ 83 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor177
