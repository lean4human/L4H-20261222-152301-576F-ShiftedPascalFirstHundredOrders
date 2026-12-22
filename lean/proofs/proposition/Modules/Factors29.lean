import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor85
def F : Digits := (encodedSized 8 3 44 0x2cc325a0895482cb69b51781da5010c72)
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
def R2 : Digits := (encodedSized 8 3 43 0xdacc1cd6254cce88d0dc8aa492743a82)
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
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf [6, 3, 1, 3, 1, 4, 1]) R1 6 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 3 43 0x5406300d06ea0bc52814935c51c1dca3)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 3 43 0xc3c408a2cc098e8b22b12108c6c552a5)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 3 42 0x158ab02b830772ac65301333859a48db) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 3 43 0xe22adc6651295839932805020ea1ca18)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 42 0x1384a39271e42b59bb6957108a82122d) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 3 42 0x2db968a5a208b324e80838c599ac985a)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 3 42 0x140e2af275932471360828890875c42e) R2 7 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 41 0x1c0504c8468991182642a8a99281b5c) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 3 43 0x96a5c264cf0c1070821280d00d872172)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 3 43 0x736e242a50d304996a5ad340dca4e58b)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 3 42 0x9253c692d0c1e49c96e6db5747b50b3) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 3 42 0x1590885832d533cb652d52a08ad4ab64)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 3 42 0xd654172306b853b686a1a6c5bba392e) R3 7 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 3 43 0xc82e1405d616e5b4d93170529d190aac)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 3 40 0x8708cb3b5d45d21162862845cd35b6) R3 7 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 3 42 0x1d61b245c0dc814a1469b4059461c08d) R3 7 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 3 43 0x131844cd596c79da4d603d338c00f056e)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 3 43 0xd151079392407369506bd8edb495d175)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 3 42 0x2326a01ac99a9670a4ab0e4c70c69ac3) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 3 43 0xce442a74b4b019601399ac869575bdab)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 3 42 0x360f36cd91e8f079591d0d570dc12348) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 3 43 0x18c175da3640aeeb52105ac5d436f6593)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 3 42 0x1009844c29da9bc5c284c1ca2d09dd2b) R4 7 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 3 42 0x2e574d1e8b1010972c43bb2329306aa8) R4 7 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 3 43 0x19b48bd3404a0440c651697355b4a0508)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 3 43 0xdbc5d96275a856048a55d8106e228b14)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 42 0x1005a3ac332ce622d86c45e393890892) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 3 43 0x63b0c8655094544cc28aaee60291bc23)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 3 42 0x298cb1aa554cb194b72ec1088268ad80) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 3 43 0x4331921e52bc899ac2166d2cd60c5d46)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 3 42 0xdc14103db152b694db5998886a8c965) R5 7 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 3 42 0x21d6511cc0a5358529560ee49590b074) R5 7 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 3 43 0x18c493755a943466300f40acc6676bdb1)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 3 43 0x1707b4d02b4288e516d30ce23991734d2)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 3 42 0xd29d01862026ab52918665d2c25c116) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 3 43 0x4a20b20e7b1a192ce5490b66c89a6735)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 3 42 0x1332ca1a52a5488e60b100d4934d1411) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 3 41 0x628eb88229c402908090c66f30d8362)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 3 42 0xe0c08ee985a90c640580006f2a6e6a1) R6 7 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 3 40 0x2241134238a478381ac9321d9918db) R6 7 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 3 42 0x10854655d3482a0a18ce6542ed536d5a)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 3 43 0x5ec5e274700d09304899404c0a8ebd26)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 3 42 0xa171a4212d1b23696212c1d62b18249) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 3 43 0x10eb6d923b68a1aca61a92196d1cd0d5d)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 3 42 0x31d9e8d5411c44072af37617b262525c) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 3 43 0x1a5c269944367802968b21430818e4d6b)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 3 42 0x12cead24b898324e532446285dc097a4) R7 7 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 3 42 0xe956406a632aec523a5d143b166d02c) R7 7 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 3 43 0x168c8e47471e4442333094b2cd0aa038e)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 3 43 0x1b2ceb59ed3098ea9bae406142492d4dc)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 3 40 0x8b38a9073ad6418c030d0374500cc8) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 3 43 0x1ad75a8058e9731a18381d8e270c9a6e6)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 3 41 0x5933665c98c3036d241b68ad8310421) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 3 43 0xf37244008f148e594daec6c06900bb42)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 42 0x99a06aa76881510a8a6963832a1274b) R8 7 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 3 41 0x6290b9b8ac02d71cb1a2cb809d62b56) R8 7 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 3 43 0x19b0ebb60d333715b06ac4f059333530e)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 3 43 0x14004ab8d926d5c2cece21aa018ca0572)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 3 42 0x23b51da000006c71417561accda0594b) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 3 43 0x53d2e00250238e42eb913287704f0790)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 3 42 0x26d22203708183711133826618671706) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 3 43 0xe259e07550c8663ad6cbb9d6507a8d56)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 3 42 0x9c70a62ad196a063c56c2e8aedb4d4c) R9 7 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 3 42 0xc60b2c2d66b2a2e329b7aeac5a68251) R9 7 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 3 43 0xb633047162b136d194da234d1619dc00)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 3 41 0x2546d8c4a3ce10c5a58736330099503)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 3 42 0xd3aa60d1214896d467152501682c4d6) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 3 43 0x16a823baa4aab1310975ac2679085a8c0)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 3 40 0xac58b5a13d8031b8895b344b833c72) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 3 43 0xea0f5d043129b04e9536a26c914760f6)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 3 42 0x23846868035db222c1588ca905a058f4) R10 7 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 3 42 0x2618aacbb5a516d1138acc6144298a94) R10 7 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 3 43 0x14079b0531ac6998c8d258d4330393043)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 3 43 0x8199da9e66a2a3b1811ca0a374d1b2d0)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 3 42 0x25c824223809a5780d5515d41a672d70) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 3 43 0x69423d432e13b30b22740dccd912e56b)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 3 42 0x20744006936a1286bb050a5865825652) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 3 43 0x109b2b94dcc0376b9b2aa488c33b848a3)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 3 42 0x8a9102608121d992c56599da61161a3) R11 7 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 3 42 0xa85d598a6336aa480b43a6a5eb2e58a) R11 7 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 3 43 0x113025011ba9c1a2d1a701a818082e0c8)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 3 43 0x122356bb1d06b618762c08f2a0a041005)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 3 42 0x228148cb296cda2c90294081886eb18a) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 3 43 0x482f458359b76cd0ba9981a935699224)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 3 42 0x32b13b045a3b63b180b322c352a4ba72) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 3 43 0x5264c1068903a686d8736c339949a9b6)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 3 42 0xe71c2cc213351c169b5b10a1011c36d) R12 7 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 3 42 0x2ad8e390a4aa0e41458db56ba9d942b2) R12 7 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 3 42 0x2c11b8866dc1227a6c4069041c24e5ac)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 3 43 0xf23a8b29d43d513120aa88565335e0b6)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 3 42 0x1379442cb2909623649ec928d2789934) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 3 43 0xc5298498a045208712312aa1a0d1d45c)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 3 42 0x2914c65568d0a428189c712ab5215325) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 3 43 0x1886986ad68177428cd1b60ea4010a382)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 3 42 0x11995c1031a1665666d5a5075b41aa68) R13 7 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 3 42 0x1866a54012c85cc80562d580ea19574d) R13 7 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 3 42 0x12941cac15c0b09408f1171626b41c44)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 3 43 0x56a28a0590191e6231290622a2954b20)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 3 40 0x82aa4b76dc560024c8699a610194c9) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 3 42 0x1519e48b78c45174290e6a90b3b1506e)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 3 41 0x5c5e14d4b3358c88d2b0ee18958b824) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 3 43 0x886f6c092c889b996ab339645ea1c9ae)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 3 40 0x862b31ba1b118da6564748d6a72841) R14 7 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 3 41 0x38e881cd984a013148414c1a68262d3) R14 7 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 3 41 0x1666965d1ea1a8840d90ecad376910a)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 3 43 0x18e86cc8695376ac96212a08d30028591)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 3 40 0x8c38c051431cc4bc66343aabb6eacc) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 3 43 0x5b44c7ad535a4c56579bca46e9b5584d)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 3 41 0x5c648844428d0b29ce94ae3a64e03ab) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 3 43 0x9e36630a28c390b22b502768294e4901)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 3 42 0xba2e2a5d66161610015340365a580e5) R15 7 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 3 41 0x4a0b512430c2125e82cc70c0d81a981) R15 7 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 3 43 0x126190b3686acaea45a2226ea0a1342ea)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 3 43 0x1b0055452b86198615b8908035013245e)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 3 38 0xb324cd01a109408011dd8b99ab46) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 3 43 0xa8ce2802191d9a63666cc2d431d9e11e)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 3 40 0xd80746013671c8c4aa64dd304f1033) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 3 43 0x1216a865bc5496471c782299a5976e76d)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 3 42 0x218ab776cc32cac5564d67592a809265) R16 7 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 3 40 0x90b221645c5d8ad0105759698a2604) R16 7 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 3 43 0xe04325756134a4596ad34a0ca1762928)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 3 43 0x18c4b008c72166d6c55a6b70ad995c086)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 3 42 0x15ba64598442e9699d6b16333218e636) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 3 43 0x156569380168d2e5938cbc6959496ad54)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 3 42 0x1d71e954084a0d9a46c8b848260b0314) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 3 43 0x76c4c062b488016eb78c2d96c3263821)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 3 42 0x212f38c18c3d8976874da4821e6aa0cc) R17 7 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 3 42 0x22514932d1aca9780d80cb60b3900389) R17 7 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 3 42 0x121858e9d0d2206ccb02b02105005621)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 3 43 0xf178e704375b25c1e55c08d32bc731ab)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 3 42 0x14441716da274a703223da39b10b1592) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 3 42 0x252ab19d09d2660eeb60629896065a9e)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 3 42 0x134b16db128345ac959e90d20cbb668c) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 3 43 0x1434db762659b0b8f5330506535c2c060)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 3 40 0x5b1ad0d8a6b3cd2b0aa1c72475d4a4) R18 7 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 3 42 0xbcd8b648e5870d515b5b618d66f40db) R18 7 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 3 43 0x1b6749af63296d132ec652cbb0a3a87a2)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 3 43 0x5ad2381e8d1969454a812086218c992e)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 3 40 0x8ecb302213038ae15564832189b4d1) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 3 43 0x1b458c0ccca14a61804037483a8c00aa5)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 3 41 0x24b1c61853195111622a518e4388324) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 3 43 0xdec5b921da2c1358ca984b235d430819)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 3 42 0xe40aa7562a6d6c8ac93c913a58c6345) R19 7 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 3 41 0x62a1bac98466ed05122af6941a410db) R19 7 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 3 43 0x1319602f11b424a0d2b02c50235a4d81a)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 3 43 0x718a832c6c2cc684175e1425910f4a43)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 3 42 0xeb8249375231b88b1639b3b01a62d5c) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 3 43 0x190a2294a281a85544816bb21298a865b)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 3 42 0x33b9b6ec25b05c3886a4b434d28c4405) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 3 43 0x6c5a52c9356c0e29378276c24e219001)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 3 42 0x874b1b0880da525d6e582e8158aa124) R20 7 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 3 42 0x3419c2f1bb2d892a8495ca554e72d160) R20 7 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 3 43 0x112a908c2bb5b1e88d38969b5200d6905)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 3 42 0x1b688805060226466103201a116e05aa)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 3 42 0x10040db4d5028331099437039e2250e1) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 3 43 0x1985a25348225420133b080285a0b59b3)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 3 41 0x530a6a089e3560e449569eb4cac6144) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 3 43 0x1ab464c98280218413d50753a713a5d16)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 3 42 0xd066594868548a0b52d6e06c4075a55) R21 7 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 3 42 0x1d5226ec70364106d942881cd8230c20) R21 7 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 3 43 0xc5a9818b5a948d23060c51ac1b386153)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 3 42 0x23d52818da9cb0856282829b553a4694)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 3 42 0x134cdae976dc9e99cb6b05980b959470) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 3 43 0x9900d68b6134088590028c62e2a1a24e)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 3 41 0x20680e59a413645ed8b59930ea04988) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 3 43 0x1890561837418597b210376188b2e5ba4)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 3 42 0x205483128de461d95ce109ebb324556a) R22 7 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 3 42 0x1836356c93002e3024651a28f30a164d) R22 7 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 3 43 0xe8a833ac051b312250420b2c69659b6a)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 3 43 0x1aa96659c50d7a0c6aae2ca5946b64723)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 3 42 0x118866d00d20c0c55961b21c05735913) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 3 43 0x14eb640b3596410220c2136d013174293)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 3 42 0x23412491626333c612c8c4c4d6d93333) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 3 43 0x19465024a8025aed504a9a939102127b5)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 3 42 0x251ad88819ab4ca4578c21931d5329a2) R23 7 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 3 42 0x211225642016d541292e44b210775ab3) R23 7 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 3 43 0x186cc02e805111538c66e4b24a35b464c)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 3 43 0x65664c9860eb30d2c2d37aa48e324653)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 3 42 0x1316b70911c4200e8073c3665bd58c64) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 3 43 0x1a1c8c476c09732043caea0c22dc88629)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 3 42 0x192aa79a71c01340cbb474296891875e) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 3 43 0x113843d32c44a90682370391bb0859300)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 3 42 0xb971b269509a165072bb6e0d5c25144) R24 7 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 3 42 0x2c4d485eb8309cb610d1221521d68a95) R24 7 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 3 43 0xae791d55273861071b40b1317384aa69)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 3 43 0x183a2e663a8957642dc66b68c522f5658)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 3 42 0xc7b0b46b8bbaa8c0475c8a79480dd59) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 3 43 0x163985c217a2753901ad02d3a691201b0)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 3 42 0xcd6d491b6a0117b064b55d392d55898) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 3 43 0x14c58351e548d35ad960c592a1935a744)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 3 42 0x20192b9161519a7a131520b2d62650b5) R25 7 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 3 42 0x106e48a8a9a9a1998bb5da1a61b9116c) R25 7 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 3 43 0x6842b26cb41344c80a06824a2e11b92b)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 3 42 0x196eeb6db55218ad570880370bb9a385)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 3 42 0x2118920864ac9c1a3d447638a406b2e5) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 3 43 0xaacf18807a16d6a91a512b595a46892a)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 3 41 0x6d6806e0c3874acd42500d1966c3895) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 3 42 0x826c44e6e4ade85b646d040adcf404a)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 3 42 0x21b740ab6726d1d08026cc9a1e4cec19) R26 7 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 3 41 0x2ca12ebc8839488264eba87aa29c84b) R26 7 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 3 43 0x9b981383171d8d8d156225006d4a6111)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 3 43 0x18431945328b0ab8d8423b750e9481761)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 3 42 0x8748849558c6a62e112c6c52e4254cc) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 3 43 0xee4dd445cd509958da244b045a388919)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 3 42 0x359991404516a59ad3b2130b556deb61) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 3 43 0xb299c05b02674cc00cb6704854cccb62)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 3 42 0x132a1388af1d9624c55c7104e00a5133) R27 7 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 3 42 0x1301e34bb9b651b9d2f164972acf6ab6) R27 7 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 3 43 0x1a8d9e431b2a8ed05c719b8b701d60983)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 3 43 0x18c382c5614392a8f6c6c984644719245)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 3 42 0x20693861800d96a820f45560c874bc0d) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 3 43 0x14e62c44442430e6d98a1ce8d95c08918)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 3 42 0x2d4ddab3500b835a437494054395321e) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 3 43 0x194c5b8d4071709312c950e4c93d0eb11)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 3 42 0x250240314856595634cd19dc729400e3) R28 7 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 3 42 0x28c9810e16618010d2222850ec518bae) R28 7 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 3 43 0x161186c1498e8a1530ad0c6846b7a364c)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 3 43 0xe382221214b4aa9746adce30926360b1)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 3 42 0x911968b19d42b95c9161ae185cf5d34) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 3 43 0x9b6e0d44d6bd2a49a3923b634a9542b5)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 3 42 0x2644e9344f3986a8469e5896023514d6) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 3 43 0x158c5189c00415b6704292d81b46462d4)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 3 42 0x2075b00a4661884309b00b1b50784b88) R29 7 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 3 42 0x1202039806e80a31c956a9bd23c2d10c) R29 7 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 3 43 0x136ae82c139d9ae1b0c190cada8cda036)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 3 43 0x18c71b9320a8884a1546828d968b95cea)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 3 42 0x202eb399db60edd4b1a4513660503aa8) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 3 43 0x6c2c831bcecd8122d5646cdcc8302d62)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 3 42 0x1236248828c81055d11e52dc0186e283) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 3 43 0xdaa66904c36403992d42722a112b140d)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 3 42 0x89685aeac6ab505d60ca4ec0c486013) R30 7 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 3 42 0xb354b5edb1348843100a32a208ca0a8) R30 7 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 3 43 0x92cc4984020631a9c88509e768553045)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 3 43 0x55d5bc2c1a1a62ce6975a5c15b0a2980)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 3 42 0x10b4560ed8926d4d8db6cb3d5802291c) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 3 43 0x181009a2982b52065d6c339dc6469e236)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 3 42 0x2212802ec73c51a46ba23350ee60b774) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 3 43 0x17439868a5530a2cd6a428208deadac41)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 3 42 0xcc864ced0c05bac5b4380866e425308) R31 7 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 3 42 0x317ab86676d772a8461c350d028e42ec) R31 7 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 3 43 0x18a48519654e509ca6c622cbacc4b2105)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 3 43 0xde28220ed495417534ccd9ec0a8d88de)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 3 42 0x23cacb9c4e3b04a322d12ab1b00460ee) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 3 43 0x44a84a0bd1866eb5216e9a2cad1057a5)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 3 42 0x312e0d645a089b94161e28e30d01865a) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 3 43 0x10295e4215444c3130362674b64261113)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 3 42 0xc4f31a29ab988846522b66dabab0584) R32 7 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 3 42 0xd72b61a63499549593655ec9edadca5) R32 7 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 3 43 0xe924b4c29482c8a7199ab82234993815)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 3 43 0x10085626cb7428d4b5a0b2cd388673165)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 3 42 0xa8de52cc319188a62acda335426c01b) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 3 43 0x19ed6cb00655db059e2448cb60095411a)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 3 42 0x1ac09632853cc8daecad183220aee811) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 3 43 0x5a554c1013366c7186092f090bce2898)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 3 42 0xd4aa74ea290ad605a584e269648d052) R33 7 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 3 42 0x31252225b6b640b41ac166aa9d504241) R33 7 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 3 43 0x134615a8bc2e6d46228ec99a045c254a0)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 3 43 0x9e140d198deca5486a50782daed5090a)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 3 42 0x13c4808dd308257828220602a8c53059) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 3 43 0x59b65259816ba500a8661a17ac92d56b)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 3 42 0x31aaa7063b5c98525ac8068031660b90) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 3 43 0xc136e04eb00d4e58da8e8eb62c921a26)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 3 42 0xb3940a625c5a8ab2a931a96d62044ed) R34 7 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 3 42 0x12a1246a330670609b8d649915b5da61) R34 7 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (encodedSized 8 3 43 0x1951a6761a34923243830582463adc729)
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 3 43 0x15ccdb78bb6ac5cc58332b1574aa73d22)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 3 42 0x1078c9614724a5d6d335692d04d8c80e) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 3 43 0xb56c44d9a5e92c625a1a22b4da04335e)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 3 42 0x33870d41404d1b965009a962e000298c) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 3 43 0x987b21b576e2e1589432245d24129498)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 3 42 0x254dc8ab471d2c2de469ba352b2cbd0c) R35 7 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 3 42 0x8822b2652b6296db9266b3185149ab3) R35 7 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
def R37 : Digits := (encodedSized 8 3 43 0x193d00a9a8d0295363976b31512866a52)
theorem u37 : PowerClaim 7 F R36 1 R36 := powOneStep 7 _ _
def r37_2 : Digits := (encodedSized 8 3 43 0x188b2aceeb4ed260f6b4278a213a94d26)
theorem p37_2 : PowerClaim 7 F R36 2 r37_2 := by
  exact mulStep 7 F R36 R36 r37_2 (encodedSized 8 3 42 0x80b6036da4d01731cf3936a6d00a601) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 8 3 43 0x5920b8aaca628ea86249d9ca693ac142)
theorem p37_3 : PowerClaim 7 F R36 3 r37_3 := by
  exact mulStep 7 F r37_2 R36 r37_3 (encodedSized 8 3 42 0x90981635a56e3825d425a836045a162) R36 7 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 8 3 43 0x16e51a84c1a86951a9cd275ec75396c2b)
theorem p37_6 : PowerClaim 7 F R36 6 r37_6 := by
  exact mulStep 7 F r37_3 r37_3 r37_6 (encodedSized 8 3 42 0xb3758d5541791aae0b5b4d94348c99c) R36 7 3 3 6 (by decide) p37_3 p37_3 (by decide)
theorem p37_7 : PowerClaim 7 F R36 7 R37 := by
  exact mulStep 7 F r37_6 R36 R37 (encodedSized 8 3 42 0x1644c64e02e420c82b9bd6a83001a724) R36 7 6 1 7 (by decide) p37_6 u37 (by decide)
theorem frob37 : FrobClaim 7 F 37 R37 :=
  powerStepAt 7 F R36 R37 36 37 (by decide) frob36 p37_7
def R38 : Digits := (encodedSized 8 3 43 0x56d268e62ec4557605760662cb78110a)
theorem u38 : PowerClaim 7 F R37 1 R37 := powOneStep 7 _ _
def r38_2 : Digits := (encodedSized 8 3 43 0xf14edc53b1caaea8c5328a14938e1163)
theorem p38_2 : PowerClaim 7 F R37 2 r38_2 := by
  exact mulStep 7 F R37 R37 r38_2 (encodedSized 8 3 42 0x896da198834d439b41c966416c2e964) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 8 3 43 0x1a92cc35b09a448ac25ad619a18944854)
theorem p38_3 : PowerClaim 7 F R37 3 r38_3 := by
  exact mulStep 7 F r38_2 R37 r38_3 (encodedSized 8 3 42 0x2269b970c8101d4282f3582d09794719) R37 7 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 8 3 43 0x94083b75366b8631dad432bb08b6684d)
theorem p38_6 : PowerClaim 7 F R37 6 r38_6 := by
  exact mulStep 7 F r38_3 r38_3 r38_6 (encodedSized 8 3 42 0x9a996300730ee13410906c1544ad82a) R37 7 3 3 6 (by decide) p38_3 p38_3 (by decide)
theorem p38_7 : PowerClaim 7 F R37 7 R38 := by
  exact mulStep 7 F r38_6 R37 R38 (encodedSized 8 3 42 0x29b20aa658d21450b0cd659c81c9a1a4) R37 7 6 1 7 (by decide) p38_6 u38 (by decide)
theorem frob38 : FrobClaim 7 F 38 R38 :=
  powerStepAt 7 F R37 R38 37 38 (by decide) frob37 p38_7
def R39 : Digits := (encodedSized 8 3 43 0x1158c4056d924c9719525022292069b28)
theorem u39 : PowerClaim 7 F R38 1 R38 := powOneStep 7 _ _
def r39_2 : Digits := (encodedSized 8 3 42 0x284e1d0671b72b4a8aab815a12aada20)
theorem p39_2 : PowerClaim 7 F R38 2 r39_2 := by
  exact mulStep 7 F R38 R38 r39_2 (encodedSized 8 3 42 0x9a9cc256f442b00334012554d208c4a) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 8 3 43 0x18e49574576c2d84a421431381a0e13a5)
theorem p39_3 : PowerClaim 7 F R38 3 r39_3 := by
  exact mulStep 7 F r39_2 R38 r39_3 (encodedSized 8 3 41 0x540d0aa4b689acdb1a84ac02841d571) R38 7 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 8 3 43 0x1200154f4b8169c41c66c8ce05cb36230)
theorem p39_6 : PowerClaim 7 F R38 6 r39_6 := by
  exact mulStep 7 F r39_3 r39_3 r39_6 (encodedSized 8 3 42 0xa61cd49aa5601c49aa43108e988ab22) R38 7 3 3 6 (by decide) p39_3 p39_3 (by decide)
theorem p39_7 : PowerClaim 7 F R38 7 R39 := by
  exact mulStep 7 F r39_6 R38 R39 (encodedSized 8 3 42 0x2011dd6229daf276d30695158022c840) R38 7 6 1 7 (by decide) p39_6 u39 (by decide)
theorem frob39 : FrobClaim 7 F 39 R39 :=
  powerStepAt 7 F R38 R39 38 39 (by decide) frob38 p39_7
def R40 : Digits := (encodedSized 8 3 42 0x3661a750c9c4a5af61706e2382381a10)
theorem u40 : PowerClaim 7 F R39 1 R39 := powOneStep 7 _ _
def r40_2 : Digits := (encodedSized 8 3 43 0xadc750a040c08b551a10af6741d32a70)
theorem p40_2 : PowerClaim 7 F R39 2 r40_2 := by
  exact mulStep 7 F R39 R39 r40_2 (encodedSized 8 3 42 0x13b584f0d03a496e68cc5a03a2a4da20) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 8 3 43 0x5834bdaa2711aa4562da393adedb6033)
theorem p40_3 : PowerClaim 7 F R39 3 r40_3 := by
  exact mulStep 7 F r40_2 R39 r40_3 (encodedSized 8 3 42 0x8886265d6a2d2b96a5acdd65b61e5aa) R39 7 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 8 3 43 0x106d8971093409a6ad4ac4c88a9c52b04)
theorem p40_6 : PowerClaim 7 F R39 6 r40_6 := by
  exact mulStep 7 F r40_3 r40_3 r40_6 (encodedSized 8 3 42 0xbd590aa03374e2e6ab4995861b48186) R39 7 3 3 6 (by decide) p40_3 p40_3 (by decide)
theorem p40_7 : PowerClaim 7 F R39 7 R40 := by
  exact mulStep 7 F r40_6 R39 R40 (encodedSized 8 3 42 0x1233658e25c60bd118c86028a6369090) R39 7 6 1 7 (by decide) p40_6 u40 (by decide)
theorem frob40 : FrobClaim 7 F 40 R40 :=
  powerStepAt 7 F R39 R40 39 40 (by decide) frob39 p40_7
def R41 : Digits := (encodedSized 8 3 43 0x5e305399204d8ea439ab670a668a568b)
theorem u41 : PowerClaim 7 F R40 1 R40 := powOneStep 7 _ _
def r41_2 : Digits := (encodedSized 8 3 43 0x69b92880b004e0da38928494c194b592)
theorem p41_2 : PowerClaim 7 F R40 2 r41_2 := by
  exact mulStep 7 F R40 R40 r41_2 (encodedSized 8 3 40 0x3a0410029adcc768824d9955622716) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 8 3 43 0xb5cd806b1293b355c84ac58acdb45129)
theorem p41_3 : PowerClaim 7 F R40 3 r41_3 := by
  exact mulStep 7 F r41_2 R40 r41_3 (encodedSized 8 3 41 0x681248e0a4126a189884923b148838b) R40 7 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 8 3 43 0x116ae2629a4c34b31e0b04ad64c941c8d)
theorem p41_6 : PowerClaim 7 F R40 6 r41_6 := by
  exact mulStep 7 F r41_3 r41_3 r41_6 (encodedSized 8 3 42 0x2545e8444493801b5846b50448595b85) R40 7 3 3 6 (by decide) p41_3 p41_3 (by decide)
theorem p41_7 : PowerClaim 7 F R40 7 R41 := by
  exact mulStep 7 F r41_6 R40 R41 (encodedSized 8 3 41 0x3d052dc2b328297019e225c86322c12) R40 7 6 1 7 (by decide) p41_6 u41 (by decide)
theorem frob41 : FrobClaim 7 F 41 R41 :=
  powerStepAt 7 F R40 R41 40 41 (by decide) frob40 p41_7
def R42 : Digits := (encodedSized 8 3 43 0xdb972895d187aed1ed0e496714988d86)
theorem u42 : PowerClaim 7 F R41 1 R41 := powOneStep 7 _ _
def r42_2 : Digits := (encodedSized 8 3 43 0xb0c434da0f42c159da817aa7224d1966)
theorem p42_2 : PowerClaim 7 F R41 2 r42_2 := by
  exact mulStep 7 F R41 R41 r42_2 (encodedSized 8 3 42 0xb963c1281574d34a85a04e22d703145) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 8 3 43 0x14a4715635226633906b6293828884a04)
theorem p42_3 : PowerClaim 7 F R41 3 r42_3 := by
  exact mulStep 7 F r42_2 R41 r42_3 (encodedSized 8 3 42 0x166244ceda0730756083c4ba6e751190) R41 7 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 8 3 43 0x14c034d8d2ea14b00a05c8ce05cc12960)
theorem p42_6 : PowerClaim 7 F R41 6 r42_6 := by
  exact mulStep 7 F r42_3 r42_3 r42_6 (encodedSized 8 3 42 0x2550ed5b8d9b7135b026b60761ce6d51) R41 7 3 3 6 (by decide) p42_3 p42_3 (by decide)
theorem p42_7 : PowerClaim 7 F R41 7 R42 := by
  exact mulStep 7 F r42_6 R41 R42 (encodedSized 8 3 42 0x2939aace408b03a434484c4cc340574c) R41 7 6 1 7 (by decide) p42_6 u42 (by decide)
theorem frob42 : FrobClaim 7 F 42 R42 :=
  powerStepAt 7 F R41 R42 41 42 (by decide) frob41 p42_7
def R43 : Digits := (Digits.leaf [0, 1])
theorem u43 : PowerClaim 7 F R42 1 R42 := powOneStep 7 _ _
def r43_2 : Digits := (encodedSized 8 3 43 0xc811d1568dd760b14a598700aea88c25)
theorem p43_2 : PowerClaim 7 F R42 2 r43_2 := by
  exact mulStep 7 F R42 R42 r43_2 (encodedSized 8 3 42 0x157b62d87a46ab8400525264256ce925) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_3 : Digits := (encodedSized 8 3 43 0xf65ab0e2a03722b5e945056cd0bad8a2)
theorem p43_3 : PowerClaim 7 F R42 3 r43_3 := by
  exact mulStep 7 F r43_2 R42 r43_3 (encodedSized 8 3 42 0x16d0e65905b362a65b44c41b3428e558) R42 7 2 1 3 (by decide) p43_2 u43 (by decide)
def r43_6 : Digits := (encodedSized 8 3 43 0xca4ec2a68c9c6a21c56451ba5656d61d)
theorem p43_6 : PowerClaim 7 F R42 6 r43_6 := by
  exact mulStep 7 F r43_3 r43_3 r43_6 (encodedSized 8 3 42 0x1226d39e7986f2a204064c4d2c80b10b) R42 7 3 3 6 (by decide) p43_3 p43_3 (by decide)
theorem p43_7 : PowerClaim 7 F R42 7 R43 := by
  exact mulStep 7 F r43_6 R42 R43 (encodedSized 8 3 42 0x16b4d0c6ad3c9c5614894c2b0a775151) R42 7 6 1 7 (by decide) p43_6 u43 (by decide)
theorem frob43 : FrobClaim 7 F 43 R43 :=
  powerStepAt 7 F R42 R43 42 43 (by decide) frob42 p43_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 3 43 0xd533218a3718ca85d7166a3664998cd3) (encoded 8 0 0xc2843) (encoded 8 3 0x10d350d414122664b3c91a111792c080a0401) (encoded 2 3 0x800000494) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 43 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 43 (by decide) (by decide) (by decide) R43 frob43 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 21 at hle
  change d ∣ 43 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor85

namespace Factor86
def F : Digits := (encodedSized 16 3 37 0x127332a5240a1a0439589415167202a407338)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 11 F 0 R0 := rootStep 11 _
def R1 : Digits := (encodedSized 2 1 12 0x800)
theorem u1 : PowerClaim 11 F R0 1 R0 := powOneStep 11 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 11 F R0 2 r1_2 := by
  exact mulStep 11 F R0 R0 r1_2 (Digits.leaf []) R0 6 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 11 F R0 4 r1_4 := by
  exact mulStep 11 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 6 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 11 F R0 5 r1_5 := by
  exact mulStep 11 F r1_4 R0 r1_5 (Digits.leaf []) R0 6 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 11 F R0 10 r1_10 := by
  exact mulStep 11 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 6 5 5 10 (by decide) p1_5 p1_5 (by decide)
theorem p1_11 : PowerClaim 11 F R0 11 R1 := by
  exact mulStep 11 F r1_10 R0 R1 (Digits.leaf []) R0 6 10 1 11 (by decide) p1_10 u1 (by decide)
theorem frob1 : FrobClaim 11 F 1 R1 :=
  powerStepAt 11 F R0 R1 0 1 (by decide) frob0 p1_11
def R2 : Digits := (encodedSized 16 3 36 0x85a30a7a64524554a340a491066674033173)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 16 3 36 0x8877266a79040a595a5a5647344964770096)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (encodedSized 16 1 9 0x198612752) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 3 35 0xa47113319063370807532148942801389a9)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 11 0x830613aa5a3) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 3 36 0x26a090605667a178199822aa033888327674)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 3 33 0x114343a3a9837871a614238430a099010) R1 7 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x22376844171) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 3 36 0x292386391916a02063570a31985407a85749)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 3 35 0x12509a407256379660595a2700300423aa8)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 3 35 0x979aa95a06891688756a2a2178797846307) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 3 36 0x831905aa7821563262849175670852244333)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 3 33 0x1238802069533936990592727a1910189) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 3 36 0x245010095862a68a36797920457754954058)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 3 35 0x923777918a58878a0a57554596a60687267) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 3 36 0x17596a43216583a192531aa546835a949823)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 3 35 0x483a74134177683a0958263837396a15159) R2 7 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 3 35 0x81589744a8aa947884108170789236a6370) R2 7 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 3 36 0xa9882a1526042886412222132a6576aa5aa4)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 3 36 0xa7082279359a7366a6523231788002104474)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 3 35 0x4656258889489234866574040297686a240) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 3 36 0x9148790aa510732777042133403430265a66)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 3 35 0x1680961466677660892479281191a08a824) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 3 36 0x519a830418019aa989847341448558288848)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 3 35 0x7322075912884908481a596161a49097943) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 3 36 0x460a65999a815275667a97a3a816519109a4)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 3 35 0x3471a67886670879484321a36a642775762) R3 7 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 3 35 0x8a80926864177320538288030952076a354) R3 7 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 3 36 0x18966268691a45218007684a6157a55699a6)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 3 36 0x6492126a65375495a052650186622a99507a)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 3 35 0x12a39129980153084a44a42a53385514739) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 3 36 0xa294a5627573287107340759867038a33570)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 3 35 0x39881820451617721965636a51a51258a37) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 3 36 0x2333720857267831959206a57200692a29a0)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 3 35 0x19916947548022422263961840074442050) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 3 36 0x90a7838a693928a17831671aa80aa89aaa44)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 3 35 0x44798349068423a640aa3484535332257a5) R4 7 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 3 35 0x204923147153406875a04441a6375a60774) R4 7 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 3 35 0xa1482a6157111922967655a398a45468008)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 3 36 0x22277288858269996a373a87125587389578)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 3 35 0x1335349a423343a3a7500472a5322a9a889) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 3 36 0x58623132a0880124702428284a996108310a)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 3 35 0x406141499915513829001919a8406536574) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 3 36 0x336501a97568486127a6978496416268689a)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 3 35 0x55464626259a5a3a2948009261596595689) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 3 36 0x78873581a681661451613658573568600580)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 3 35 0x904949473a1040271880313675761369a17) R5 7 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 3 35 0x768725665390a8a6607515940190976945a) R5 7 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 3 36 0x5625667a9135120548594934317780782828)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 3 36 0x39505854021552a5733621259128a3244722)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 3 33 0x1757a7a55a4100616652a899313790225) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 3 36 0x724aa945a236358a27133584a16053463781)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 3 35 0x93927101522a82859a61773a295836128aa) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 3 36 0x7a8917100a45aaa6804847a8843409737030)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 3 34 0x484476a2019aa5351724753050182307a1) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 3 36 0x96a2445a02a15505a1a892604032a8146a89)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 3 35 0x595052821994981335442484a91939a9923) R6 7 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 3 34 0x2a9a71655a346301aaa73a1397a1a64828) R6 7 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 3 35 0x787a71aa207289748a72663334258956958)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 3 36 0xa345437a419a313a12709249891810a23021)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 3 35 0x3a49672377991260a4447894a6a92829321) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 3 35 0x6a8831745971917421178638198147a1a37)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 3 35 0x13a358a8599236714a780153390a7923292) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 3 36 0x125856642964832388048347630815a91044)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 3 34 0x844107a2672221888a860775a468929281) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 3 36 0x725a71341065a5222214a670976288393240)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 3 35 0x1232043287131121690915412a423374102) R7 7 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 3 35 0x247532a647407142631a51965433783561a) R7 7 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 3 36 0x1756273a5aa48467415a43469aa871802471)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 3 36 0x9428150a5222735a463482658a0071255236)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 3 33 0x53075198824a70963571508898a3771aa) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 3 36 0x47965a1718a31248714029576488237963a7)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 3 35 0x496722415870415135957577455214a3605) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 3 36 0x86a92a4192a4185390863321a85177a79097)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 3 34 0x630aa808941224a4a61940184847701072) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 3 36 0x41a139a27360a55506483735a003834a36a0)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 3 35 0x91a16813985326a74283940479134733a02) R8 7 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 3 34 0x65a6079353940773419735289050534094) R8 7 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 3 36 0x56606588797903049443224166190285221a)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 3 36 0x9151084200a1528831331660037082281723)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 3 35 0x11650055329577216a15535714666622a48) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 3 35 0x7224096390725019346801423a2791a7a82)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 3 35 0x4aa385120752951401a9130944539663405) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 3 36 0x60788277a849617228939240446164485581)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 3 34 0x745076070375962720228584a999a72167) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 3 36 0xa49995822829650419325849941752311a39)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 3 35 0x3591123a920944a7994a047579a7a44192a) R9 7 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 3 35 0xaa8366071330aa48490731a353366744584) R9 7 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 3 36 0xa47042035a18516457a35649855910015141)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 3 36 0x47417860479412a288389a88513410a2619a)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 3 35 0x3a0454867251545499a4418489a25621033) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 3 36 0x30a245a8190a112923a16652172481a05824)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 3 35 0x529616037803576586390162a6025892741) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 3 36 0x2a4994428007a099136036856091a4406451)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 3 35 0x4a93a3584996599814a61634232198605a9) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 3 36 0x724133767748526a15884901a51546119a48)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 3 35 0x4a286238367937491523663218831606646) R10 7 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 3 35 0x248293105455638a75181a55135a316a333) R10 7 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 3 36 0x5668aa3855728a7328a226aa2379aaa45332)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 3 36 0x8383a05492311a8828a14a67812a76270a26)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 3 35 0x1145842518572553371a474179203a96679) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 3 36 0x4154752a5836483210311062687058a11540)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 3 35 0x98372436844583535310765a8504198237a) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 3 35 0x547680784009428467aa587813338aa4685)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 3 35 0x719a8a56aa36366a36a2023749928a22739) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 3 35 0x24519792960165463333338622310404077)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 3 33 0x318778a7a0205179758a86155862aa3a5) R11 7 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 3 34 0x9816109335097973855a95174a90069162) R11 7 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 3 36 0x893709135956669656241323785822a71070)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 3 36 0x70321907869709a3135129a9681a51258192)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 3 35 0x3a073515159774229715600427490321223) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 3 36 0xa9051438a6a55201047357345128596022a6)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 3 35 0x5157069862494a356a5a852108125850938) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 3 36 0x82913257905759a1709534aa269139a74745)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 3 35 0x657472585213890027073569230a6500215) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 3 36 0x8887127746630650aa7174039a9aa346a001)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 3 35 0x93206696190a687662947186076a6129883) R12 7 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 3 35 0x7859954395736a8a55984784574aa776a83) R12 7 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 3 36 0x340625978241a537081a70708135a959a410)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 3 36 0x67a14a35524a17a958a99490306411168017)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 3 35 0x9513322964a892626864691917707aa87a6) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 3 36 0xa68709214a54579054713a8633a614597070)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 3 35 0x31391308736a2a6a794952a964032220572) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 3 36 0x1417511aa10434a5863121894a85a216a31a)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 3 35 0x30687284a41397269692639a27775814a07) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 3 36 0x8587a97652036373a0422a2880422a659730)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 3 35 0x16a1776789aa91182a268437963187a1557) R13 7 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 3 35 0x9633976257257021697a81a731404404240) R13 7 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 3 35 0x617718a6279481691711640283121a58474)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 3 36 0x44a8126159a2316997667492499017762833)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 3 35 0x96785037658848437238305130865044921) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 3 36 0x99304185a393143870055215334725825395)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 3 35 0x50672441359654a6784118864a830068236) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 3 36 0xa871304a1051829754aa10a6944969046542)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 3 35 0x5934202a5313936a5160477531667a7a448) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 3 36 0x3319700122a3273306489560085965409180)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 3 35 0x14291a19688108562827749295837134576) R14 7 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 3 35 0x931a7756484a82043a41608421473377005) R14 7 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 3 36 0x923934444722851150561974993879136a21)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 3 36 0xa724749245423a61230a792aa35126035518)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 3 33 0x36897535024247a176415121020854611) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 3 34 0x61097793746a7a5840a57a7a6214240220)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 3 35 0x16408385a92271871aa575800034347a778) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 3 36 0x136109a51621268885123283075271592155)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 2 32 0x36aa20484307735a1a7792a2a4433a89) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 3 35 0x5109286aa2a188546411005802000265396)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 3 35 0x14666a390372a3280554616a953aa893721) R15 7 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 3 33 0x86165a02956718892824a069471a39307) R15 7 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 3 36 0x1048a0000205a7307967987138a5269598a3)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 3 36 0x92163173655675289473601003105714a315)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 3 35 0x46776826365541a004298aa9430a8660245) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 3 36 0x613047356a38a49a6630821307a20442a5a7)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 3 35 0x46469a72aa0855875a9680309341a468555) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 3 36 0x341037900275036a8a524825126436363931)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 3 35 0xa18a7575136a356270269816586a0340829) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 3 36 0x234854646a3610a61476a357a71950065988)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 3 35 0x96212292a36a7220150a503316660969336) R16 7 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 3 35 0x769470089686811606202619a8a79126012) R16 7 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 3 36 0x151060061839046262712558003005804117)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 3 36 0x44118265a24a3471a504274415a633061333)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 3 35 0x1956358a10a40133747a9a6108681608219) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 3 36 0x5031a418a6a38a4025518589261662580193)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 3 35 0x5001185053377870915a255703181a27a69) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 3 36 0x4261a7721a40188839332896009482709262)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 3 35 0x518331480428286949550998060242396a5) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 3 36 0x90779841a081619164789213874059877835)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 3 35 0x56591060666092068603504977321a97084) R17 7 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 3 35 0x94533950416955509a446a3148336455301) R17 7 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 3 36 0x7257577214664439927246445270332143a1)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 3 36 0xa8436846a01aa90a7a877a42182424584801)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 3 35 0x184962031a2044957478875a53557646556) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 3 36 0x429225a3a6550472248892566066740a61a2)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 3 35 0x148035541184431543701433169a3694a04) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 3 36 0x8232a05210a526a35a299838705a253a0247)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 3 35 0x43053411007334853a35224503120383085) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 3 36 0x208a83124378500a137567329619568a0389)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 3 35 0x9358257587aa768a5a23a542a8405935605) R18 7 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 3 35 0x2661a8a1854938a87253650733064198255) R18 7 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 3 35 0x62645345784532084505039666602849283)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 3 36 0x375047257862371585747965a6023a649352)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 3 35 0x573434105736a7a074952705969690159a4) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 3 36 0xa134064518011708a9041325048822a09a1a)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 3 35 0x9215a52aa42a47586616188311387583732) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 3 36 0x2163627a191875492a879046532920114695)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 3 35 0x4875716523856352798835513677699aa82) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 3 36 0x512309479a9458a2856aa88788677a730634)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 3 35 0x475843870a4074259115aa96a9208571084) R19 7 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 3 35 0x221a993141472807725443633a292a2a9a7) R19 7 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 3 36 0x499738401a3806263959a13a66236482a090)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 3 36 0x6821a181928aa49656281649566a16237219)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 3 33 0x378987494386a27673002a641813220a0) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 3 36 0x98a6831640477a1a63a2477400a247a7a105)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 3 35 0x3285491a9973864461a718a7a5297995194) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 3 36 0x74828167226493a676353a7179a317a34945)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 3 34 0xa216a9339882538143300592720621a234) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 3 34 0x8843a658724014709a2504019536692a5a)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 3 35 0x521699222572284032aaa21a07617126596) R20 7 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 2 32 0x413482124aa664810850835789366291) R20 7 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 3 36 0xa663a49833487a0558509a74a4a454175769)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 3 36 0xa28968363a250162782a00a56a842a898058)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 3 35 0x5751471a09847864a4aa15357480647328a) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 3 36 0x8515345a16084863773361247830a4221970)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 3 35 0x154173313662801979594573202960a5128) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 3 35 0x80099a630531922a07aa615660760a3494a)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 3 35 0xa662999409136994a064280167889000117) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 3 36 0x812606058294951862339543a94646624951)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 3 33 0x946088005247854018239a31358167880) R21 7 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 3 35 0xa163096010610a936a97191989465452723) R21 7 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 3 36 0x690995669268992154466453923820931922)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 3 36 0x2a6a03875258a8038131001874a437a48698)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 3 35 0x181582050748865505088282997a04a0255) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 3 36 0x8a36394a98286600159741776a49a7412424)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 3 35 0x4aa38556056926300a391a9426024514962) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 3 36 0x4050915775673958835809a0947623936679)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 3 35 0x3a9a6886072555884246688000784073252) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 3 36 0x103617039a1a310259a9545251a887aa4931)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 3 35 0x51354987184017a2106891408060033632a) R22 7 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 3 35 0xa8574966983a0a405728572955963875425) R22 7 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 3 36 0x15a7030a401823080a9a5627654741749468)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 3 36 0x1918672883650412a89a2a03246953952321)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 3 35 0x33a302a325481681592aa5662530017628a) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 3 36 0xa778800418a7410277107419149477475037)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 3 35 0x15074994764933048115548a15231a33492) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 3 36 0x7a52a5842939aa8464855215a59595863550)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 3 35 0x512a13890791a0442261627a2411327115a) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 3 36 0x584436874869579717234a12487780827a22)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 3 35 0x5973960001a800a7208a3256a829a21a858) R23 7 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 3 35 0x807184a36009889101446119315a4455485) R23 7 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 3 36 0x6a96664409556339589501533558a1428209)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 3 36 0x470492a97251063808617507040453897287)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 3 35 0x18000a0286694a05a043a64246931a06a33) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 3 36 0x924a4624356941310a11562a4484303a0150)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 3 35 0x52a55791406876789899a8a614512515432) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 3 35 0xa696a0859101035085377887375a2607220)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 3 35 0x97554754464953136874442137759774120) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 3 36 0x73731951a041770192739206584281224042)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 3 33 0x186333a6129038644139103513a726528) R24 7 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 3 35 0x72648a91688a79740588752492741a01055) R24 7 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 3 36 0x7a17a836986a8a64769428714a146a798641)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 3 36 0x83a6562a80a88125895a44623255a250a92a)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 3 35 0x34300959305a557123109483705879863a2) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 3 36 0x59663818423891600655363308a880299368)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 3 35 0x982328921499391a803a1804a8996019a26) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 3 36 0x4906481523a763002458a071302320769a48)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 3 35 0x8058943957861315579785909a462624368) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 3 36 0x3342307a0577a89163691938013575a01110)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 3 35 0x57a8750a1305939248141409a0594540a98) R25 7 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 3 35 0x718912127a0507046354586485842925964) R25 7 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 3 36 0x10987269374415776573084a100139541466)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 3 36 0x9a0479a9a5246688a83519a379980253603a)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 3 35 0x59669212741896426a1a1a1384049906653) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 3 36 0x5251a172417229748762a74819628a1731a8)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 3 35 0x4735a088a68593a8636170a6147442a1046) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 3 35 0x2572557a213251430358a0018505781a0a1)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 3 35 0x25332744401225180a378a4347a72335a95) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 3 36 0x7573096a294373a46a3283093576249a29a4)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 3 33 0x41128a373150aa170661486823063a551) R26 7 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 3 35 0x572040a840191a71a0291948992467a0158) R26 7 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (encodedSized 16 3 36 0x28073537694a945a315633a6880278298504)
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 3 36 0x4224441630594552542a40287911084907a5)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 3 35 0x1948a9604615503324a54a26710a2337a28) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 3 36 0x56113881407194a914977895126a76305230)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 3 35 0x5664280654488516161059214488702557a) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 3 36 0x54996883963a561631a70183648388385182)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 3 35 0x578464824895a6345a4922041367a18a318) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 3 36 0x6823274623a108737a679534982119214086)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 3 35 0x3162157932582631a59a326246263608008) R27 7 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 3 35 0x67018797149684185538086358246472994) R27 7 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
def R29 : Digits := (encodedSized 16 3 36 0x2085a75873a9874029a38559817a11293873)
theorem u29 : PowerClaim 11 F R28 1 R28 := powOneStep 11 _ _
def r29_2 : Digits := (encodedSized 16 3 36 0x5259896117a0192397933644665435010761)
theorem p29_2 : PowerClaim 11 F R28 2 r29_2 := by
  exact mulStep 11 F R28 R28 r29_2 (encodedSized 16 3 35 0x42a46616169a952a260657a92364a280386) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 16 3 36 0x2156114315934066693971145543667a6843)
theorem p29_4 : PowerClaim 11 F R28 4 r29_4 := by
  exact mulStep 11 F r29_2 r29_2 r29_4 (encodedSized 16 3 35 0x33543597a44249184871000367875a41398) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 16 3 36 0x81237565a62a877296664346998917a743a5)
theorem p29_5 : PowerClaim 11 F R28 5 r29_5 := by
  exact mulStep 11 F r29_4 R28 r29_5 (encodedSized 16 3 35 0x4a30004490094782877443557a854a95835) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 16 3 36 0x909391619098200039347594194512468859)
theorem p29_10 : PowerClaim 11 F R28 10 r29_10 := by
  exact mulStep 11 F r29_5 r29_5 r29_10 (encodedSized 16 3 35 0x99732457185545459056153869509248572) R28 7 5 5 10 (by decide) p29_5 p29_5 (by decide)
theorem p29_11 : PowerClaim 11 F R28 11 R29 := by
  exact mulStep 11 F r29_10 R28 R29 (encodedSized 16 3 35 0x737872981690707858289269021a3457230) R28 7 10 1 11 (by decide) p29_10 u29 (by decide)
theorem frob29 : FrobClaim 11 F 29 R29 :=
  powerStepAt 11 F R28 R29 28 29 (by decide) frob28 p29_11
def R30 : Digits := (encodedSized 16 3 35 0x3411105827086685541a077933862748191)
theorem u30 : PowerClaim 11 F R29 1 R29 := powOneStep 11 _ _
def r30_2 : Digits := (encodedSized 16 3 36 0x404495306747a4613a1435196285a8994508)
theorem p30_2 : PowerClaim 11 F R29 2 r30_2 := by
  exact mulStep 11 F R29 R29 r30_2 (encodedSized 16 3 35 0x439257071747293622589a877a77188a647) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 16 3 34 0x28a0285875067672898a82342766301a16)
theorem p30_4 : PowerClaim 11 F R29 4 r30_4 := by
  exact mulStep 11 F r30_2 r30_2 r30_4 (encodedSized 16 3 35 0x5169a27200084a95423573551334715683a) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 16 3 36 0x5446a972792a2a3479a07a13835264693556)
theorem p30_5 : PowerClaim 11 F R29 5 r30_5 := by
  exact mulStep 11 F r30_4 R29 r30_5 (encodedSized 16 3 33 0x4830a02a137336a990a409a9159987717) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 16 3 36 0x737a074a672510788326216159a52a0a0118)
theorem p30_10 : PowerClaim 11 F R29 10 r30_10 := by
  exact mulStep 11 F r30_5 r30_5 r30_10 (encodedSized 16 3 35 0x310a076979409a78749a074173541697749) R29 7 5 5 10 (by decide) p30_5 p30_5 (by decide)
theorem p30_11 : PowerClaim 11 F R29 11 R30 := by
  exact mulStep 11 F r30_10 R29 R30 (encodedSized 16 3 35 0x3055a0a890416a1446439a69325a1126657) R29 7 10 1 11 (by decide) p30_10 u30 (by decide)
theorem frob30 : FrobClaim 11 F 30 R30 :=
  powerStepAt 11 F R29 R30 29 30 (by decide) frob29 p30_11
def R31 : Digits := (encodedSized 16 3 35 0xa0236554277508815265618054989942941)
theorem u31 : PowerClaim 11 F R30 1 R30 := powOneStep 11 _ _
def r31_2 : Digits := (encodedSized 16 3 36 0x63461107a060a2a38310530a16902671596a)
theorem p31_2 : PowerClaim 11 F R30 2 r31_2 := by
  exact mulStep 11 F R30 R30 r31_2 (encodedSized 16 3 33 0x962782935869148337a9a5989705833a3) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 16 3 36 0x963a578895583a174a575931923343134490)
theorem p31_4 : PowerClaim 11 F R30 4 r31_4 := by
  exact mulStep 11 F r31_2 r31_2 r31_4 (encodedSized 16 3 35 0x3892811792405390aa35298674181a88937) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_5 : Digits := (encodedSized 16 3 36 0xa21843a075669a4361552425746747945674)
theorem p31_5 : PowerClaim 11 F R30 5 r31_5 := by
  exact mulStep 11 F r31_4 R30 r31_5 (encodedSized 16 3 34 0x5076846444418905350953013a5624a585) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
def r31_10 : Digits := (encodedSized 16 3 36 0x679566437562a955565696724439517094a2)
theorem p31_10 : PowerClaim 11 F R30 10 r31_10 := by
  exact mulStep 11 F r31_5 r31_5 r31_10 (encodedSized 16 3 35 0x1572909198036aa091533966a165583132a) R30 7 5 5 10 (by decide) p31_5 p31_5 (by decide)
theorem p31_11 : PowerClaim 11 F R30 11 R31 := by
  exact mulStep 11 F r31_10 R30 R31 (encodedSized 16 3 34 0x795340106859873571385a722a67956aa7) R30 7 10 1 11 (by decide) p31_10 u31 (by decide)
theorem frob31 : FrobClaim 11 F 31 R31 :=
  powerStepAt 11 F R30 R31 30 31 (by decide) frob30 p31_11
def R32 : Digits := (encodedSized 16 3 36 0x14a254a44716525459732511916708975aa8)
theorem u32 : PowerClaim 11 F R31 1 R31 := powOneStep 11 _ _
def r32_2 : Digits := (encodedSized 16 3 36 0x5965a61521683545a61877401a9965298177)
theorem p32_2 : PowerClaim 11 F R31 2 r32_2 := by
  exact mulStep 11 F R31 R31 r32_2 (encodedSized 16 3 33 0x194863a548787a171521983a639822092) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 16 3 36 0x2975537a039663244953655a3641938a8030)
theorem p32_4 : PowerClaim 11 F R31 4 r32_4 := by
  exact mulStep 11 F r32_2 r32_2 r32_4 (encodedSized 16 3 35 0x37798801480a2a69a433162133a40428a72) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_5 : Digits := (encodedSized 16 3 36 0x3214160992aa88508040272082a80a96a808)
theorem p32_5 : PowerClaim 11 F R31 5 r32_5 := by
  exact mulStep 11 F r32_4 R31 r32_5 (encodedSized 16 3 34 0x96a77795867aa1418a5907a9887434539a) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
def r32_10 : Digits := (encodedSized 16 3 36 0x1438930929aa8082149932446a3473438451)
theorem p32_10 : PowerClaim 11 F R31 10 r32_10 := by
  exact mulStep 11 F r32_5 r32_5 r32_10 (encodedSized 16 3 35 0x953478a7629aa0035042887186670341aa1) R31 7 5 5 10 (by decide) p32_5 p32_5 (by decide)
theorem p32_11 : PowerClaim 11 F R31 11 R32 := by
  exact mulStep 11 F r32_10 R31 R32 (encodedSized 16 3 34 0xa9a09060a83a59040a38977599829531a6) R31 7 10 1 11 (by decide) p32_10 u32 (by decide)
theorem frob32 : FrobClaim 11 F 32 R32 :=
  powerStepAt 11 F R31 R32 31 32 (by decide) frob31 p32_11
def R33 : Digits := (encodedSized 16 3 36 0x620962883706a967550336540a97a5139593)
theorem u33 : PowerClaim 11 F R32 1 R32 := powOneStep 11 _ _
def r33_2 : Digits := (encodedSized 16 3 35 0x2891994888737a8869064a1589529a57559)
theorem p33_2 : PowerClaim 11 F R32 2 r33_2 := by
  exact mulStep 11 F R32 R32 r33_2 (encodedSized 16 3 35 0x16659802342362088412085610856143a70) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 16 3 36 0x46248a7056902495423440492a09056566a8)
theorem p33_4 : PowerClaim 11 F R32 4 r33_4 := by
  exact mulStep 11 F r33_2 r33_2 r33_4 (encodedSized 16 3 33 0x42288738846132560712208249a345245) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_5 : Digits := (encodedSized 16 3 36 0x2423521942612a03a18761a9021912a9aa73)
theorem p33_5 : PowerClaim 11 F R32 5 r33_5 := by
  exact mulStep 11 F r33_4 R32 r33_5 (encodedSized 16 3 35 0x43a581513929853973736a009015a073829) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
def r33_10 : Digits := (encodedSized 16 3 35 0x60855290746775116330032660023649101)
theorem p33_10 : PowerClaim 11 F R32 10 r33_10 := by
  exact mulStep 11 F r33_5 r33_5 r33_10 (encodedSized 16 3 35 0x48209443aa0510a3339163009579a376791) R32 7 5 5 10 (by decide) p33_5 p33_5 (by decide)
theorem p33_11 : PowerClaim 11 F R32 11 R33 := by
  exact mulStep 11 F r33_10 R32 R33 (encodedSized 16 3 34 0x61295701310762aa457874950a12569392) R32 7 10 1 11 (by decide) p33_10 u33 (by decide)
theorem frob33 : FrobClaim 11 F 33 R33 :=
  powerStepAt 11 F R32 R33 32 33 (by decide) frob32 p33_11
def R34 : Digits := (encodedSized 16 3 36 0x2775733006a09304303605520961a0536a62)
theorem u34 : PowerClaim 11 F R33 1 R33 := powOneStep 11 _ _
def r34_2 : Digits := (encodedSized 16 3 36 0x75746a40174265a35184963535532241a471)
theorem p34_2 : PowerClaim 11 F R33 2 r34_2 := by
  exact mulStep 11 F R33 R33 r34_2 (encodedSized 16 3 35 0x37225229027937a795a1679087400500201) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 16 3 36 0x14755585835735090a2225048a8665082735)
theorem p34_4 : PowerClaim 11 F R33 4 r34_4 := by
  exact mulStep 11 F r34_2 r34_2 r34_4 (encodedSized 16 3 35 0x5518a944a54635a2a1869585071665a0855) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_5 : Digits := (encodedSized 16 3 36 0x4686848447639a46737007585a2233676371)
theorem p34_5 : PowerClaim 11 F R33 5 r34_5 := by
  exact mulStep 11 F r34_4 R33 r34_5 (encodedSized 16 3 35 0x632aa19485654367971176097233073939a) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
def r34_10 : Digits := (encodedSized 16 3 36 0x96a970a93578602a28467a56862554087790)
theorem p34_10 : PowerClaim 11 F R33 10 r34_10 := by
  exact mulStep 11 F r34_5 r34_5 r34_10 (encodedSized 16 3 35 0x550646414953021194101a3688218156097) R33 7 5 5 10 (by decide) p34_5 p34_5 (by decide)
theorem p34_11 : PowerClaim 11 F R33 11 R34 := by
  exact mulStep 11 F r34_10 R33 R34 (encodedSized 16 3 35 0xa108967a8915050863406a085a170431418) R33 7 10 1 11 (by decide) p34_10 u34 (by decide)
theorem frob34 : FrobClaim 11 F 34 R34 :=
  powerStepAt 11 F R33 R34 33 34 (by decide) frob33 p34_11
def R35 : Digits := (encodedSized 16 3 36 0x8499837661998a7a38717a63031a27951a95)
theorem u35 : PowerClaim 11 F R34 1 R34 := powOneStep 11 _ _
def r35_2 : Digits := (encodedSized 16 3 36 0xa6538820925342249820817176576295a386)
theorem p35_2 : PowerClaim 11 F R34 2 r35_2 := by
  exact mulStep 11 F R34 R34 r35_2 (encodedSized 16 3 35 0x4993683325a719199a881199186382171a8) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 16 3 36 0x961016986600a60923501870388957a70231)
theorem p35_4 : PowerClaim 11 F R34 4 r35_4 := by
  exact mulStep 11 F r35_2 r35_2 r35_4 (encodedSized 16 3 35 0x1830845a6765468a6299873916538721153) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
def r35_5 : Digits := (encodedSized 16 3 36 0x32a163626a9517003a92a260a67001366a08)
theorem p35_5 : PowerClaim 11 F R34 5 r35_5 := by
  exact mulStep 11 F r35_4 R34 r35_5 (encodedSized 16 3 35 0x7625682aa00a5603a824271082787487092) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
def r35_10 : Digits := (encodedSized 16 3 36 0x16a109090735a4a980846314201171594561)
theorem p35_10 : PowerClaim 11 F R34 10 r35_10 := by
  exact mulStep 11 F r35_5 r35_5 r35_10 (encodedSized 16 3 35 0x9522338181177a046193540350036604031) R34 7 5 5 10 (by decide) p35_5 p35_5 (by decide)
theorem p35_11 : PowerClaim 11 F R34 11 R35 := by
  exact mulStep 11 F r35_10 R34 R35 (encodedSized 16 3 35 0x2432555312279701a58a36028032a241291) R34 7 10 1 11 (by decide) p35_10 u35 (by decide)
theorem frob35 : FrobClaim 11 F 35 R35 :=
  powerStepAt 11 F R34 R35 34 35 (by decide) frob34 p35_11
def R36 : Digits := (Digits.leaf [0, 1])
theorem u36 : PowerClaim 11 F R35 1 R35 := powOneStep 11 _ _
def r36_2 : Digits := (encodedSized 16 3 36 0x37934918332334367a69455232299663821a)
theorem p36_2 : PowerClaim 11 F R35 2 r36_2 := by
  exact mulStep 11 F R35 R35 r36_2 (encodedSized 16 3 35 0x9250471308470788963152219a28567a726) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 16 3 34 0xa2722391198792a0403045611281114a01)
theorem p36_4 : PowerClaim 11 F R35 4 r36_4 := by
  exact mulStep 11 F r36_2 r36_2 r36_4 (encodedSized 16 3 35 0x9239968aa987994a2631558852182810580) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
def r36_5 : Digits := (encodedSized 16 3 36 0x866843199165690913996205013895a68574)
theorem p36_5 : PowerClaim 11 F R35 5 r36_5 := by
  exact mulStep 11 F r36_4 R35 r36_5 (encodedSized 16 3 33 0x3602006802468a37559a31136703a96a7) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
def r36_10 : Digits := (encodedSized 16 3 36 0x93a7779a89a0438a2726808a453779646741)
theorem p36_10 : PowerClaim 11 F R35 10 r36_10 := by
  exact mulStep 11 F r36_5 r36_5 r36_10 (encodedSized 16 3 35 0x911a77948182107a11a6640877144218476) R35 7 5 5 10 (by decide) p36_5 p36_5 (by decide)
theorem p36_11 : PowerClaim 11 F R35 11 R36 := by
  exact mulStep 11 F r36_10 R35 R36 (encodedSized 16 3 35 0x642099326386694559a7540942326721802) R35 7 10 1 11 (by decide) p36_10 u36 (by decide)
theorem frob36 : FrobClaim 11 F 36 R36 :=
  powerStepAt 11 F R35 R36 35 36 (by decide) frob35 p36_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 3 36 0x2984324532062179473190687747a1873233) (encoded 16 1 0x25665103a54) (encoded 32 3 0x229d09531f13a1b49b96cadb129a970952467218e4a52a7106439c43) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 11 F 2 := by
  refine ⟨coprimeStep 11 2 F R2 (encodedSized 16 3 36 0x85a30a7a64524554a340a491066674033163) (encodedSized 16 3 36 0x5219916a9334663480226746817766158097) (encoded 16 3 0x75952281261333a4a48525a9848a0826278) (encoded 32 3 0x4010000000a030001418080bdad60928449c300906610021a4c038024) (encoded 32 4 0xc401892732e545be366510b08d456b00c0518a12011000600014000000000000000018000000800000200000) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 11 F 3 := by
  refine ⟨coprimeStep 11 3 F R3 (encodedSized 16 3 36 0x292386391916a02063570a31985407a85739) (encodedSized 16 3 35 0x4a356a65a6085a05749a0633599a045860a) (encoded 16 3 0x871587a62a50866490776045914871a387) (encoded 16 4 0x100000004000000400a000010020000000005000004000600000000000005002050) (encoded 32 4 0x3180a91810a5818b3846900ca03846502ee09aa87a35f2f01a96c8c0812605d54844aca5b52e3812801403) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 11 F 4 := by
  refine ⟨coprimeStep 11 4 F R4 (encodedSized 16 3 36 0xa9882a1526042886412222132a6576aa5a94) (encodedSized 16 3 36 0x3956892348647310900aa5a1945a1a733613) (encoded 16 3 0x827671a9117696a57871889825134aa5980) (encoded 32 3 0x80000a64ac02990861040008040018e04bd4b6802b4d4841800000000000000006400c60) (encoded 32 4 0x9286ba4c598f13b00c020000000000000000870180e8000300000000000000001d149a64d551e721c0000001) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 11 F 6 := by
  refine ⟨coprimeStep 11 6 F R6 (encodedSized 16 3 35 0xa1482a6157111922967655a398a454680a8) (encodedSized 16 3 36 0x2070830a5209798949257602817411a80572) (encoded 16 3 0x9633710194451a257a4aa51379858675a6) (encoded 16 4 0x20500a000000000000904100000100000800000000242000b440400202002c5027023) (encoded 32 4 0x200006302463104e8189a950200009611001208852038491216760000199600000020007000800010000800) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 11 F 9 := by
  refine ⟨coprimeStep 11 9 F R9 (encodedSized 16 3 36 0x1756273a5aa48467415a43469aa871802461) (encodedSized 16 3 36 0x20739029a749a64038303635082a32816294) (encoded 16 3 0x2a50919272143583998834042a1326757aa) (encoded 16 4 0x22104250000000000000000200000000000000000000054ae680200000000d8999477) (encoded 32 4 0xc0001e48ae36671773a4b0618154f9db366c8d22e28928a28426000000002020d65014020000000000) frob9 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 11 F 12 := by
  refine ⟨coprimeStep 11 12 F R12 (encodedSized 16 3 36 0x5668aa3855728a7328a226aa2379aaa45322) (encodedSized 16 3 36 0xa4750418055a2a55469097a04a9254997784) (encoded 16 3 0x62742a175817629347274975a7a30192a85) (Digits.leaf [3, 5, 7, 3, 5]) (encoded 64 4 0x41862cb3c72c715005529750e5d154b5d17585d5597b2595c9e8a5f65f86239c81b35b5ea4883d351845139138f58d20a0c0000000) frob12 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 11 F 18 := by
  refine ⟨coprimeStep 11 18 F R18 (encodedSized 16 3 36 0x151060061839046262712558003005804107) (encodedSized 16 3 36 0x23a51535325a7418a191671620455a09a998) (encoded 16 3 0x296a888516882635a752100a20432260310) (encoded 32 4 0x1195478458e4bd8f736757ced8ad09764a92718ed75d0030c0018000000200000000000108000000000000) (encoded 32 3 0x50004c039e42a011798c89250d001c7444a4490a5) frob18 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 36 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 36 (by decide) (by decide) (by decide) R36 frob36 (by rfl)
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
end Factor86

namespace Factor87
def F : Digits := (encodedSized 2 2 25 0x14840d9)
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
def R5 : Digits := (encodedSized 2 2 24 0xffa7a5)
theorem frob5 : FrobClaim 2 F 5 R5 :=
  squareStep F R4 R5 (encodedSized 2 1 9 0x15d) 6 4 5 (by decide) frob4 (by decide)
def R6 : Digits := (encodedSized 2 2 24 0xd881e3)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 23 0x46c242) 6 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 24 0xd1b460)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 23 0x43a49d) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 2 24 0xeb2ee6)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 23 0x43f2b6) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 23 0x602fa6)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 23 0x478a02) 6 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 24 0xdb6015)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 21 0x10ab99) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 2 24 0xe0ed61)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 23 0x43a0f0) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 2 24 0xc95e59)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 23 0x47d918) 6 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 2 24 0xbe99c9)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 23 0x42f848) 6 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 24 0x81b742)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 23 0x531fab) 6 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 2 22 0x3094b1)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 23 0x5773cd) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 20 0xc25e8)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 19 0x42ab1) 6 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 2 21 0x141643)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 1 15 0x42ab) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 2 24 0xc81743)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 17 0x14816) 6 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 2 24 0xed7105)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 23 0x42f900) 6 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 2 22 0x2f5554)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 23 0x479abd) 6 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 2 22 0x35078c)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 19 0x531bc) 6 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 2 23 0x4a41e6)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 19 0x43e66) 6 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 24 0xecbdb4)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 21 0x158ea0) 6 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (Digits.leaf [0, 1])
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 23 0x479ba2) 6 23 24 (by decide) frob23 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 23 0x63e024) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x878000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 2 24 0x88bb19) (Digits.leaf [1, 1, 0, 1]) (encoded 2 2 0x24000c9) (encoded 2 2 0x13000) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 2 24 0xfe5631) (encoded 2 0 0xcb) (encoded 4 2 0x4000010149141) (encoded 2 2 0x40000) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 2 24 0xad5a9d) (encoded 2 1 0x8bd3) (encoded 4 3 0x455145410a5959101) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 2 F 6 := by
  refine ⟨coprimeStep 2 6 F R6 (encodedSized 2 2 24 0xd881e1) (encodedSized 2 2 24 0xdfa7d4) (encoded 2 2 0x41082d) (encoded 2 0 0x69) (encoded 4 3 0x465a956abaad91599100000) frob6 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 2 F 8 := by
  refine ⟨coprimeStep 2 8 F R8 (encodedSized 2 2 24 0xeb2ee4) (encodedSized 2 2 24 0xa387dc) (encoded 2 2 0x77e2e9) (encoded 2 3 0x208000000c9) (encoded 4 3 0x10166578805595410000) frob8 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 2 F 12 := by
  refine ⟨coprimeStep 2 12 F R12 (encodedSized 2 2 24 0xc95e5b) (encodedSized 2 2 23 0x6b5351) (encoded 2 2 0x2460da) (encoded 2 0 0x80) (encoded 4 3 0x1045159e665f2a692040000) frob12 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 24 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 24 (by decide) (by decide) (by decide) R24 frob24 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 12 at hle
  change d ∣ 24 at hdiv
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
  by_cases he8 : d = 8
  · subst d; exact coprime8
  by_cases he12 : d = 12
  · subst d; exact coprime12
  interval_cases d <;> norm_num at *
end Factor87
