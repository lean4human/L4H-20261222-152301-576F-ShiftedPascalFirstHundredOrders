import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor208
def F : Digits := (encodedSized 8 4 70 0xc920a2c8869506dcd06aee4363205ad74c0e0d8bda348604070b)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 7 F 0 R0 := rootStep 7 _
def R1 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 0, 1])
theorem u1 : PowerClaim 7 F R0 1 R0 := powOneStep 7 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 7 F R0 2 r1_2 := by
  exact mulStep 7 F R0 R0 r1_2 (Digits.leaf []) R0 7 1 1 2 (by decide) u1 u1 (by decide)
def r1_3 : Digits := (Digits.leaf [0, 0, 0, 1])
theorem p1_3 : PowerClaim 7 F R0 3 r1_3 := by
  exact mulStep 7 F r1_2 R0 r1_3 (Digits.leaf []) R0 7 2 1 3 (by decide) p1_2 u1 (by decide)
def r1_6 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 0, 1])
theorem p1_6 : PowerClaim 7 F R0 6 r1_6 := by
  exact mulStep 7 F r1_3 r1_3 r1_6 (Digits.leaf []) R0 7 3 3 6 (by decide) p1_3 p1_3 (by decide)
theorem p1_7 : PowerClaim 7 F R0 7 R1 := by
  exact mulStep 7 F r1_6 R0 R1 (Digits.leaf []) R0 7 6 1 7 (by decide) p1_6 u1 (by decide)
theorem frob1 : FrobClaim 7 F 1 R1 :=
  powerStepAt 7 F R0 R1 0 1 (by decide) frob0 p1_7
def R2 : Digits := (encodedSized 2 3 50 0x2000000000000)
theorem u2 : PowerClaim 7 F R1 1 R1 := powOneStep 7 _ _
def r2_2 : Digits := (encodedSized 2 1 15 0x4000)
theorem p2_2 : PowerClaim 7 F R1 2 r2_2 := by
  exact mulStep 7 F R1 R1 r2_2 (Digits.leaf []) R1 7 1 1 2 (by decide) u2 u2 (by decide)
def r2_3 : Digits := (encodedSized 2 2 22 0x200000)
theorem p2_3 : PowerClaim 7 F R1 3 r2_3 := by
  exact mulStep 7 F r2_2 R1 r2_3 (Digits.leaf []) R1 7 2 1 3 (by decide) p2_2 u2 (by decide)
def r2_6 : Digits := (encodedSized 2 3 43 0x40000000000)
theorem p2_6 : PowerClaim 7 F R1 6 r2_6 := by
  exact mulStep 7 F r2_3 r2_3 r2_6 (Digits.leaf []) R1 7 3 3 6 (by decide) p2_3 p2_3 (by decide)
theorem p2_7 : PowerClaim 7 F R1 7 R2 := by
  exact mulStep 7 F r2_6 R1 R2 (Digits.leaf []) R1 7 6 1 7 (by decide) p2_6 u2 (by decide)
theorem frob2 : FrobClaim 7 F 2 R2 :=
  powerStepAt 7 F R1 R2 1 2 (by decide) frob1 p2_7
def R3 : Digits := (encodedSized 8 4 68 0x22ecb1574ae134cc43a6d6e65158ca316d88d33034c0181a56a)
theorem u3 : PowerClaim 7 F R2 1 R2 := powOneStep 7 _ _
def r3_2 : Digits := (encodedSized 8 4 69 0x6cc0a8179115c623899dae151186c24681c290a40cd01baaa8e6)
theorem p3_2 : PowerClaim 7 F R2 2 r3_2 := by
  exact mulStep 7 F R2 R2 r3_2 (encodedSized 8 2 30 0xbb9a211b82b0a505b54765) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_3 : Digits := (encodedSized 8 4 69 0x640a275c991aa14c591153b4502129d09eccc2ad30a15d335671)
theorem p3_3 : PowerClaim 7 F R2 3 r3_3 := by
  exact mulStep 7 F r3_2 R2 r3_3 (encodedSized 8 3 49 0x66ae8884464352587596a4cc1aec216db4252) R2 7 2 1 3 (by decide) p3_2 u3 (by decide)
def r3_6 : Digits := (encodedSized 8 4 69 0x2682346b65d4012068ad0922e8e36148624554ae31145b334419)
theorem p3_6 : PowerClaim 7 F R2 6 r3_6 := by
  exact mulStep 7 F r3_3 r3_3 r3_6 (encodedSized 8 4 68 0x3a30c5b1b8b431d8cb80da1e491a41a0d61d21494525d510c18) R2 8 3 3 6 (by decide) p3_3 p3_3 (by decide)
theorem p3_7 : PowerClaim 7 F R2 7 R3 := by
  exact mulStep 7 F r3_6 R2 R3 (encodedSized 8 3 49 0x2429920a89c222063a58042208eec91356c64) R2 7 6 1 7 (by decide) p3_6 u3 (by decide)
theorem frob3 : FrobClaim 7 F 3 R3 :=
  powerStepAt 7 F R2 R3 2 3 (by decide) frob2 p3_7
def R4 : Digits := (encodedSized 8 4 69 0x2cb5815959cab5322eec33656c3565586e49a8a03b6c84d89023)
theorem u4 : PowerClaim 7 F R3 1 R3 := powOneStep 7 _ _
def r4_2 : Digits := (encodedSized 8 4 69 0x4ba22327446236e5a2c82b60280ed0e9acaed19a0d381d602b44)
theorem p4_2 : PowerClaim 7 F R3 2 r4_2 := by
  exact mulStep 7 F R3 R3 r4_2 (encodedSized 8 4 66 0xb3830426d12e632024910bbb0d0ea6cd8d1a14552b4169650) R3 8 1 1 2 (by decide) u4 u4 (by decide)
def r4_3 : Digits := (encodedSized 8 4 68 0x22032c64128d9800167b18b5a967a87836ca54999b2d46f6c9a)
theorem p4_3 : PowerClaim 7 F R3 3 r4_3 := by
  exact mulStep 7 F r4_2 R3 r4_3 (encodedSized 8 4 67 0x11db344cb7364ac0f170818dc763a60404488210d98a62cc56a) R3 8 2 1 3 (by decide) p4_2 u4 (by decide)
def r4_6 : Digits := (encodedSized 8 4 69 0x19405b338635522cd35b350f13845526a12f16cea90569a246f1)
theorem p4_6 : PowerClaim 7 F R3 6 r4_6 := by
  exact mulStep 7 F r4_3 r4_3 r4_6 (encodedSized 8 4 66 0xbca87ae8f3ba0b83ae8b6c2b586876226a79865b04c4b58a1) R3 8 3 3 6 (by decide) p4_3 p4_3 (by decide)
theorem p4_7 : PowerClaim 7 F R3 7 R4 := by
  exact mulStep 7 F r4_6 R3 R4 (encodedSized 8 4 67 0x46a01d193ae46eac90ea7a56218e5b2380b99115e881a1e0b2) R3 8 6 1 7 (by decide) p4_6 u4 (by decide)
theorem frob4 : FrobClaim 7 F 4 R4 :=
  powerStepAt 7 F R3 R4 3 4 (by decide) frob3 p4_7
def R5 : Digits := (encodedSized 8 4 67 0x45cf555e4dbd33c8d64ad0d71eb665984c60db40585220008a)
theorem u5 : PowerClaim 7 F R4 1 R4 := powOneStep 7 _ _
def r5_2 : Digits := (encodedSized 8 4 69 0x40f29a99894762a62b683088079815d0ac928453592cc50a6699)
theorem p5_2 : PowerClaim 7 F R4 2 r5_2 := by
  exact mulStep 7 F R4 R4 r5_2 (encodedSized 8 4 68 0x85a1ae12ac6e472028c15d9641106e2f1a7389a15da2805cb1d) R4 8 1 1 2 (by decide) u5 u5 (by decide)
def r5_3 : Digits := (encodedSized 8 4 69 0x2c06a93a95b1a970b1192a9010da393a1ed9a6e26519009b6b62)
theorem p5_3 : PowerClaim 7 F R4 3 r5_3 := by
  exact mulStep 7 F r5_2 R4 r5_3 (encodedSized 8 4 68 0x3859aeb4b82917281d6b4604b53114d0ea929226a351d028375) R4 8 2 1 3 (by decide) p5_2 u5 (by decide)
def r5_6 : Digits := (encodedSized 8 4 69 0x6b320eb48959ea49c45cb340b9896c532dba0371adb08a0764e9)
theorem p5_6 : PowerClaim 7 F R4 6 r5_6 := by
  exact mulStep 7 F r5_3 r5_3 r5_6 (encodedSized 8 4 68 0x85074d0ac45a1b43a151a4eb86915c30c95da0aaab32cb90609) R4 8 3 3 6 (by decide) p5_3 p5_3 (by decide)
theorem p5_7 : PowerClaim 7 F R4 7 R5 := by
  exact mulStep 7 F r5_6 R4 R5 (encodedSized 8 4 68 0xb5ad657b211b4498c68363964554b3518649d440736718ad915) R4 8 6 1 7 (by decide) p5_6 u5 (by decide)
theorem frob5 : FrobClaim 7 F 5 R5 :=
  powerStepAt 7 F R4 R5 4 5 (by decide) frob4 p5_7
def R6 : Digits := (encodedSized 8 4 69 0x4dad2b505c96d0c6316d0cae9ad44b6753cc1373a1096a2c660c)
theorem u6 : PowerClaim 7 F R5 1 R5 := powOneStep 7 _ _
def r6_2 : Digits := (encodedSized 8 4 69 0x69880540986006810b4199a18ce3c0cb99c55221b0b42165d2a1)
theorem p6_2 : PowerClaim 7 F R5 2 r6_2 := by
  exact mulStep 7 F R5 R5 r6_2 (encodedSized 8 3 64 0x2ce226623b5828280b86d9131207a505c7a5608673c89b51) R5 8 1 1 2 (by decide) u6 u6 (by decide)
def r6_3 : Digits := (encodedSized 8 4 69 0x23009a326d011172593af38f5d25a69b40329c80d03a0b4a8ca9)
theorem p6_3 : PowerClaim 7 F R5 3 r6_3 := by
  exact mulStep 7 F r6_2 R5 r6_3 (encodedSized 8 4 66 0x3131c3b3a352a1a6976bad539e653450110c1688ece1571c15) R5 8 2 1 3 (by decide) p6_2 u6 (by decide)
def r6_6 : Digits := (encodedSized 8 4 69 0x366ab9bd850c93954c12a3533526693cd3d9a18207461c74c11c)
theorem p6_6 : PowerClaim 7 F R5 6 r6_6 := by
  exact mulStep 7 F r6_3 r6_3 r6_6 (encodedSized 8 4 68 0x8850aab5a89566e02ad9829d4185748b4c65a454edd32d4206e) R5 8 3 3 6 (by decide) p6_3 p6_3 (by decide)
theorem p6_7 : PowerClaim 7 F R5 7 R6 := by
  exact mulStep 7 F r6_6 R5 R6 (encodedSized 8 4 66 0x1da1ca896ee473acd470a761810b1ac98dc2b4a8d8e3961b4e) R5 8 6 1 7 (by decide) p6_6 u6 (by decide)
theorem frob6 : FrobClaim 7 F 6 R6 :=
  powerStepAt 7 F R5 R6 5 6 (by decide) frob5 p6_7
def R7 : Digits := (encodedSized 8 4 69 0x4930c318a43852c190849b498aa27a13334f56d80d6b66c21419)
theorem u7 : PowerClaim 7 F R6 1 R6 := powOneStep 7 _ _
def r7_2 : Digits := (encodedSized 8 4 69 0x5c23863d2b6657653029a82a50ccd8db429abb1dcdd89c0b2196)
theorem p7_2 : PowerClaim 7 F R6 2 r7_2 := by
  exact mulStep 7 F R6 R6 r7_2 (encodedSized 8 4 68 0x54074b35c28510c4558d1c4e2162146e44a54a512a2c1a0a161) R6 8 1 1 2 (by decide) u7 u7 (by decide)
def r7_3 : Digits := (encodedSized 8 4 68 0xc31030634440772901510259856d58b2075b5182d3991c144ee)
theorem p7_3 : PowerClaim 7 F R6 3 r7_3 := by
  exact mulStep 7 F r7_2 R6 r7_3 (encodedSized 8 4 68 0xcb014d60924678810508d19e888146236b5a39531940489430e) R6 8 2 1 3 (by decide) p7_2 u7 (by decide)
def r7_6 : Digits := (encodedSized 8 4 69 0x204d88cc008d42d04894641082e1d1d7a3d0560265c969b62b45)
theorem p7_6 : PowerClaim 7 F R6 6 r7_6 := by
  exact mulStep 7 F r7_3 r7_3 r7_6 (encodedSized 8 4 66 0xb0cd8d6ca1971d1015c8c2813a7126c96ed0e842671144cc9) R6 8 3 3 6 (by decide) p7_3 p7_3 (by decide)
theorem p7_7 : PowerClaim 7 F R6 7 R7 := by
  exact mulStep 7 F r7_6 R6 R7 (encodedSized 8 4 68 0x249babcd8ade315444ae4a72c91a95cb172b110622b2a295224) R6 8 6 1 7 (by decide) p7_6 u7 (by decide)
theorem frob7 : FrobClaim 7 F 7 R7 :=
  powerStepAt 7 F R6 R7 6 7 (by decide) frob6 p7_7
def R8 : Digits := (encodedSized 8 4 69 0x524eb4ea761415abab52166707064f560bc2cb69a406c5b6966d)
theorem u8 : PowerClaim 7 F R7 1 R7 := powOneStep 7 _ _
def r8_2 : Digits := (encodedSized 8 4 69 0x64a108a1b4790590709d9e21082d301a51a2b07515b6ec313935)
theorem p8_2 : PowerClaim 7 F R7 2 r8_2 := by
  exact mulStep 7 F R7 R7 r8_2 (encodedSized 8 4 68 0x4c415d6895aa85d65228964ad1646ca44d9ca74c93ad9c62a91) R7 8 1 1 2 (by decide) u8 u8 (by decide)
def r8_3 : Digits := (encodedSized 8 4 69 0x686ba4c45ea4ecea82a2993ac2a24680da824589b0527605638e)
theorem p8_3 : PowerClaim 7 F R7 3 r8_3 := by
  exact mulStep 7 F r8_2 R7 r8_3 (encodedSized 8 4 68 0x7a22a0cf6c164480902a952ea66c64b58974d729251ae8454f2) R7 8 2 1 3 (by decide) p8_2 u8 (by decide)
def r8_6 : Digits := (encodedSized 8 4 69 0x6732683b21c6d4ea9a400ec520a4c25a48b75d82b55660d13245)
theorem p8_6 : PowerClaim 7 F R7 6 r8_6 := by
  exact mulStep 7 F r8_3 r8_3 r8_6 (encodedSized 8 4 68 0x296b9200462d04924ace586977346cca306540194b6d5ab2ab1) R7 8 3 3 6 (by decide) p8_3 p8_3 (by decide)
theorem p8_7 : PowerClaim 7 F R7 7 R8 := by
  exact mulStep 7 F r8_6 R7 R8 (encodedSized 8 4 68 0x6c17b6c2c895d506a085275a86d9059626629a9d6cb5358b888) R7 8 6 1 7 (by decide) p8_6 u8 (by decide)
theorem frob8 : FrobClaim 7 F 8 R8 :=
  powerStepAt 7 F R7 R8 7 8 (by decide) frob7 p8_7
def R9 : Digits := (encodedSized 8 4 69 0x45659436138e84338d90cd69016c676b69a8a3ad1182d222d2a8)
theorem u9 : PowerClaim 7 F R8 1 R8 := powOneStep 7 _ _
def r9_2 : Digits := (encodedSized 8 4 68 0xcb0812c94556741a4c10528b70571ed6b4d2a4c76529b87030e)
theorem p9_2 : PowerClaim 7 F R8 2 r9_2 := by
  exact mulStep 7 F R8 R8 r9_2 (encodedSized 8 4 68 0x8685151aac2d3200a0b0ec12d61ce5b71a1c42dc9ec1c59060c) R8 8 1 1 2 (by decide) u9 u9 (by decide)
def r9_3 : Digits := (encodedSized 8 4 67 0x120288a72840114929953b94b8ad0e92328edb231e15a024cb1)
theorem p9_3 : PowerClaim 7 F R8 3 r9_3 := by
  exact mulStep 7 F r9_2 R8 r9_3 (encodedSized 8 4 67 0x8d7b099e6aa71615b48e1a2861a184e1a5160aa9dcab19c14d) R8 8 2 1 3 (by decide) p9_2 u9 (by decide)
def r9_6 : Digits := (encodedSized 8 4 69 0x336178655905062436162184146ec68175332ae1d662822d309d)
theorem p9_6 : PowerClaim 7 F R8 6 r9_6 := by
  exact mulStep 7 F r9_3 r9_3 r9_6 (encodedSized 8 3 64 0x4dc8f311a56122a2f098bc9831261ed002ea85c2d3d52b69) R8 8 3 3 6 (by decide) p9_3 p9_3 (by decide)
theorem p9_7 : PowerClaim 7 F R8 7 R9 := by
  exact mulStep 7 F r9_6 R8 R9 (encodedSized 8 4 68 0x31122276adb180a212da41b3aab7a2a0b4d876b8b6b26d8caae) R8 8 6 1 7 (by decide) p9_6 u9 (by decide)
theorem frob9 : FrobClaim 7 F 9 R9 :=
  powerStepAt 7 F R8 R9 8 9 (by decide) frob8 p9_7
def R10 : Digits := (encodedSized 8 4 69 0x361ace3549c8d3131555ad36c5552e261b5b21b3cf00e328ed32)
theorem u10 : PowerClaim 7 F R9 1 R9 := powOneStep 7 _ _
def r10_2 : Digits := (encodedSized 8 4 69 0x6d8a4dc42a4a003328a9ae21319478d99819111ecc531490374b)
theorem p10_2 : PowerClaim 7 F R9 2 r10_2 := by
  exact mulStep 7 F R9 R9 r10_2 (encodedSized 8 4 68 0x463c461326a8b9532e699a233012f663262884d50510c351846) R9 8 1 1 2 (by decide) u10 u10 (by decide)
def r10_3 : Digits := (encodedSized 8 4 69 0x673205b58ba734d90238062968e98e5b8b26436d09015cb5db22)
theorem p10_3 : PowerClaim 7 F R9 3 r10_3 := by
  exact mulStep 7 F r10_2 R9 r10_3 (encodedSized 8 4 68 0x6c4b4e68d49478d37491ba8390472c54cb46159c8d6b41b1704) R9 8 2 1 3 (by decide) p10_2 u10 (by decide)
def r10_6 : Digits := (encodedSized 8 4 69 0x56835882b69a16e109d024a8b69131bb18aaa2da48500d2cbc5e)
theorem p10_6 : PowerClaim 7 F R9 6 r10_6 := by
  exact mulStep 7 F r10_3 r10_3 r10_6 (encodedSized 8 4 68 0x3150934300ac750d6b614192d0ba73a2d0c8310928d51510d1c) R9 8 3 3 6 (by decide) p10_3 p10_3 (by decide)
theorem p10_7 : PowerClaim 7 F R9 7 R10 := by
  exact mulStep 7 F r10_6 R9 R10 (encodedSized 8 4 68 0xd517ac6b21a1cf006ead646420099a05954b521c1e340996b14) R9 8 6 1 7 (by decide) p10_6 u10 (by decide)
theorem frob10 : FrobClaim 7 F 10 R10 :=
  powerStepAt 7 F R9 R10 9 10 (by decide) frob9 p10_7
def R11 : Digits := (encodedSized 8 4 69 0x1a5a46a7730cc9a87756eecc315175ad0565bcc925bc857b390a)
theorem u11 : PowerClaim 7 F R10 1 R10 := powOneStep 7 _ _
def r11_2 : Digits := (encodedSized 8 4 69 0x50436366ce660ad92b6a5ca1a18664630e6cdceb1506e54992b6)
theorem p11_2 : PowerClaim 7 F R10 2 r11_2 := by
  exact mulStep 7 F R10 R10 r11_2 (encodedSized 8 4 68 0x4d8b2cc656e2b2d0a6af2149d48ad09ac6dc83650a9a8830a84) R10 8 1 1 2 (by decide) u11 u11 (by decide)
def r11_3 : Digits := (encodedSized 8 4 69 0x21937acc2e3194254a3808c491194712a9241b9d4d28a1b9eaa5)
theorem p11_3 : PowerClaim 7 F R10 3 r11_3 := by
  exact mulStep 7 F r11_2 R10 r11_3 (encodedSized 8 4 68 0x323d11ca9a424f32739888d806d951d22950dad36a4d9d92058) R10 8 2 1 3 (by decide) p11_2 u11 (by decide)
def r11_6 : Digits := (encodedSized 8 4 69 0x36a2ae1a80101d668ea6e1d295a105ad3431189eb9e70a84eb43)
theorem p11_6 : PowerClaim 7 F R10 6 r11_6 := by
  exact mulStep 7 F r11_3 r11_3 r11_6 (encodedSized 8 4 68 0x956262a23402c04502d763660e848d79d4608d8d1206dc40985) R10 8 3 3 6 (by decide) p11_3 p11_3 (by decide)
theorem p11_7 : PowerClaim 7 F R10 7 R11 := by
  exact mulStep 7 F r11_6 R10 R11 (encodedSized 8 4 68 0x4d658460cc6a99632b88cd08380a51c2a663c83ce1d0d9236f6) R10 8 6 1 7 (by decide) p11_6 u11 (by decide)
theorem frob11 : FrobClaim 7 F 11 R11 :=
  powerStepAt 7 F R10 R11 10 11 (by decide) frob10 p11_7
def R12 : Digits := (encodedSized 8 4 69 0x693666415c0182a3284095ce9a4a6d4d4eccd91d0aad09d46cb6)
theorem u12 : PowerClaim 7 F R11 1 R11 := powOneStep 7 _ _
def r12_2 : Digits := (encodedSized 8 4 69 0x4889ad4d9053642815679474e4da12d6152e9984d108c50a6aa3)
theorem p12_2 : PowerClaim 7 F R11 2 r12_2 := by
  exact mulStep 7 F R11 R11 r12_2 (encodedSized 8 4 68 0x3b62cc3b4ce3cb0c1e70aa369b1ac885ab26a4e58acd14c0c9d) R11 8 1 1 2 (by decide) u12 u12 (by decide)
def r12_3 : Digits := (encodedSized 8 4 69 0x2760c302b198a221ced8d898d288a14564c0bab1d2d253b15d54)
theorem p12_3 : PowerClaim 7 F R11 3 r12_3 := by
  exact mulStep 7 F r12_2 R11 r12_3 (encodedSized 8 4 68 0x87476b30dce8a5535691e72b6a957378c90154e09e0e1a55953) R11 8 2 1 3 (by decide) p12_2 u12 (by decide)
def r12_6 : Digits := (encodedSized 8 4 69 0x6763d1121e8e6a04c61dac8b650512361e35a11b70645299692d)
theorem p12_6 : PowerClaim 7 F R11 6 r12_6 := by
  exact mulStep 7 F r12_3 r12_3 r12_6 (encodedSized 8 4 68 0x8c866d7748d999b984b8e443d9641c958d049156f04c3883926) R11 8 3 3 6 (by decide) p12_3 p12_3 (by decide)
theorem p12_7 : PowerClaim 7 F R11 7 R12 := by
  exact mulStep 7 F r12_6 R11 R12 (encodedSized 8 4 68 0xc88c5038cb5e33024d211995cb54048b0741c29398b960b1a8e) R11 8 6 1 7 (by decide) p12_6 u12 (by decide)
theorem frob12 : FrobClaim 7 F 12 R12 :=
  powerStepAt 7 F R11 R12 11 12 (by decide) frob11 p12_7
def R13 : Digits := (encodedSized 8 4 69 0x429ccc120869038934c91d12a172654796d50ba182a295c0141c)
theorem u13 : PowerClaim 7 F R12 1 R12 := powOneStep 7 _ _
def r13_2 : Digits := (encodedSized 8 4 68 0xc3069bc612ea39b8828ce88554c0f55ab5ac65e89c4d45b1311)
theorem p13_2 : PowerClaim 7 F R12 2 r13_2 := by
  exact mulStep 7 F R12 R12 r13_2 (encodedSized 8 4 68 0x29b45544672260eaec5a615e231cb04e2695bb65092800e5c00) R12 8 1 1 2 (by decide) u13 u13 (by decide)
def r13_3 : Digits := (encodedSized 8 4 69 0x3462893890b55120c816ded42526b1578a4511968adcc9c8c44a)
theorem p13_3 : PowerClaim 7 F R12 3 r13_3 := by
  exact mulStep 7 F r13_2 R12 r13_3 (encodedSized 8 4 67 0x7455d3129a5af1a58c2cd492e962db19b14a06019791145236) R12 8 2 1 3 (by decide) p13_2 u13 (by decide)
def r13_6 : Digits := (encodedSized 8 4 69 0x1b60ad9b5474cd5430b64c4119691b2c5e6aa3564b59b1d46b8d)
theorem p13_6 : PowerClaim 7 F R12 6 r13_6 := by
  exact mulStep 7 F r13_3 r13_3 r13_6 (encodedSized 8 4 68 0x5046ee49c622d1bcd9a41b15b16d16853b5bcabb6402c91802a) R12 8 3 3 6 (by decide) p13_3 p13_3 (by decide)
theorem p13_7 : PowerClaim 7 F R12 7 R13 := by
  exact mulStep 7 F r13_6 R12 R13 (encodedSized 8 4 68 0xce48114db6dc0d9941542573228b4c620a9d471d03b85c8106c) R12 8 6 1 7 (by decide) p13_6 u13 (by decide)
theorem frob13 : FrobClaim 7 F 13 R13 :=
  powerStepAt 7 F R12 R13 12 13 (by decide) frob12 p13_7
def R14 : Digits := (encodedSized 8 4 69 0x5708415a9c72a661d2dba860cb5691a39581c80a8832a282aa35)
theorem u14 : PowerClaim 7 F R13 1 R13 := powOneStep 7 _ _
def r14_2 : Digits := (encodedSized 8 4 69 0x4ad010381b8ac690b5e124418d1388e81ad6a51834ad2e468070)
theorem p14_2 : PowerClaim 7 F R13 2 r14_2 := by
  exact mulStep 7 F R13 R13 r14_2 (encodedSized 8 4 68 0x415cab4a905a81e57278466b4803594c178d2952945b3ceed2b) R13 8 1 1 2 (by decide) u14 u14 (by decide)
def r14_3 : Digits := (encodedSized 8 4 69 0x575e51555aa12c9d2234a072e090194ace4d2476c76d6e03052a)
theorem p14_3 : PowerClaim 7 F R13 3 r14_3 := by
  exact mulStep 7 F r14_2 R13 r14_3 (encodedSized 8 4 68 0x49215632ec9a86a2a024b5498b09ad3b1380805226c2c80e9ac) R13 8 2 1 3 (by decide) p14_2 u14 (by decide)
def r14_6 : Digits := (encodedSized 8 4 69 0x526625e491331b4b91104279189b01a845d30ae01089ac809a4b)
theorem p14_6 : PowerClaim 7 F R13 6 r14_6 := by
  exact mulStep 7 F r14_3 r14_3 r14_6 (encodedSized 8 4 68 0x80d1a54ae6e2b1da6a16585daac6cc6169a84b3b6d074003885) R13 8 3 3 6 (by decide) p14_3 p14_3 (by decide)
theorem p14_7 : PowerClaim 7 F R13 7 R14 := by
  exact mulStep 7 F r14_6 R13 R14 (encodedSized 8 4 68 0xd9628a610ac8923ba0202504ab588025c04d0b0759785aa8200) R13 8 6 1 7 (by decide) p14_6 u14 (by decide)
theorem frob14 : FrobClaim 7 F 14 R14 :=
  powerStepAt 7 F R13 R14 13 14 (by decide) frob13 p14_7
def R15 : Digits := (encodedSized 8 4 69 0x34b1233588ce1a9e8b249ca6a158621d96098a623100a66b2442)
theorem u15 : PowerClaim 7 F R14 1 R14 := powOneStep 7 _ _
def r15_2 : Digits := (encodedSized 8 4 69 0x6d9cae108d8c92b5da44ad334564782831cdc41022299570bd9d)
theorem p15_2 : PowerClaim 7 F R14 2 r15_2 := by
  exact mulStep 7 F R14 R14 r15_2 (encodedSized 8 4 68 0x82d3736402d1a21200710a1234175d19d1b1d74d3222d670092) R14 8 1 1 2 (by decide) u15 u15 (by decide)
def r15_3 : Digits := (encodedSized 8 4 69 0x6c94b6a9368410c91a309285c2ebd13c869118e394841a3414e3)
theorem p15_3 : PowerClaim 7 F R14 3 r15_3 := by
  exact mulStep 7 F r15_2 R14 r15_3 (encodedSized 8 4 68 0x556d58d0225e3b24c6b1c5b236b761b0670042e5949a59ab2ad) R14 8 2 1 3 (by decide) p15_2 u15 (by decide)
def r15_6 : Digits := (encodedSized 8 4 69 0x34a02309b5785b5b89a622661b312b57ad99cb608e946b0526ab)
theorem p15_6 : PowerClaim 7 F R14 6 r15_6 := by
  exact mulStep 7 F r15_3 r15_3 r15_6 (encodedSized 8 4 68 0x34e6226406ddcf2ceeda1a2178582404a388b59700a0b2f44ca) R14 8 3 3 6 (by decide) p15_3 p15_3 (by decide)
theorem p15_7 : PowerClaim 7 F R14 7 R15 := by
  exact mulStep 7 F r15_6 R14 R15 (encodedSized 8 4 68 0x275ac17184c9ba09555add6278ab529345ad8634b4d9a781152) R14 8 6 1 7 (by decide) p15_6 u15 (by decide)
theorem frob15 : FrobClaim 7 F 15 R15 :=
  powerStepAt 7 F R14 R15 14 15 (by decide) frob14 p15_7
def R16 : Digits := (encodedSized 8 4 69 0x25316f3a564035357b08b16d280ead803159c995b11163618821)
theorem u16 : PowerClaim 7 F R15 1 R15 := powOneStep 7 _ _
def r16_2 : Digits := (encodedSized 8 4 69 0x1a8982920b5156d2b18d802b48719a1d4b5010d6358d818d12c1)
theorem p16_2 : PowerClaim 7 F R15 2 r16_2 := by
  exact mulStep 7 F R15 R15 r16_2 (encodedSized 8 4 68 0x53349ebb24b0626875200624280256473a50c33826c9ec760d1) R15 8 1 1 2 (by decide) u16 u16 (by decide)
def r16_3 : Digits := (encodedSized 8 4 69 0x35566e96aa6f24e408e3592ac35e4a86f22a2942b8369aca62a3)
theorem p16_3 : PowerClaim 7 F R15 3 r16_3 := by
  exact mulStep 7 F r16_2 R15 r16_3 (encodedSized 8 4 68 0x74540a499cc87250854729b2acc96834eda16c8c2e8096942aa) R15 8 2 1 3 (by decide) p16_2 u16 (by decide)
def r16_6 : Digits := (encodedSized 8 4 69 0x226ad53cc9a4601e31acf0301ae3aaebab06a4295310ec8a84f1)
theorem p16_6 : PowerClaim 7 F R15 6 r16_6 := by
  exact mulStep 7 F r16_3 r16_3 r16_6 (encodedSized 8 4 68 0x51b0446f6932250c925ad6db92385e5946b39ad1ae698763255) R15 8 3 3 6 (by decide) p16_3 p16_3 (by decide)
theorem p16_7 : PowerClaim 7 F R15 7 R16 := by
  exact mulStep 7 F r16_6 R15 R16 (encodedSized 8 4 68 0xd2311d2ddb1b866a10a996dd244384d102dab5c576ad469220d) R15 8 6 1 7 (by decide) p16_6 u16 (by decide)
theorem frob16 : FrobClaim 7 F 16 R16 :=
  powerStepAt 7 F R15 R16 15 16 (by decide) frob15 p16_7
def R17 : Digits := (encodedSized 8 4 69 0x151e7265b460c6538d261358146da22a4e5080f2522a66386970)
theorem u17 : PowerClaim 7 F R16 1 R16 := powOneStep 7 _ _
def r17_2 : Digits := (encodedSized 8 4 69 0x5d50c0eb9b026c42a5ba865a3aae0c5b19a5d46611da8865c972)
theorem p17_2 : PowerClaim 7 F R16 2 r17_2 := by
  exact mulStep 7 F R16 R16 r17_2 (encodedSized 8 4 68 0x98b496686674619535b16810c058f64140aa453d0cb72126c42) R16 8 1 1 2 (by decide) u17 u17 (by decide)
def r17_3 : Digits := (encodedSized 8 4 69 0x41234823abd8d6c868608e2dc3a0411d900864a6491c832e0715)
theorem p17_3 : PowerClaim 7 F R16 3 r17_3 := by
  exact mulStep 7 F r17_2 R16 r17_3 (encodedSized 8 4 68 0x6e09aab40b8e4f32e86a60f4000b5332a0d429330669c25ea96) R16 8 2 1 3 (by decide) p17_2 u17 (by decide)
def r17_6 : Digits := (encodedSized 8 4 69 0x2c09c6212b392a1c1030536f197207192292055467305a6010a8)
theorem p17_6 : PowerClaim 7 F R16 6 r17_6 := by
  exact mulStep 7 F r17_3 r17_3 r17_6 (encodedSized 8 4 68 0x5803a1c3449e66c81e96d834c546ee4e896812329a94509ad5e) R16 8 3 3 6 (by decide) p17_3 p17_3 (by decide)
theorem p17_7 : PowerClaim 7 F R16 7 R17 := by
  exact mulStep 7 F r17_6 R16 R17 (encodedSized 8 4 68 0x82610355c05960e4482712b4c5500e6f0126d2bc1dd12242950) R16 8 6 1 7 (by decide) p17_6 u17 (by decide)
theorem frob17 : FrobClaim 7 F 17 R17 :=
  powerStepAt 7 F R16 R17 16 17 (by decide) frob16 p17_7
def R18 : Digits := (encodedSized 8 4 69 0x36c1bb620032d4da898b9b340ae046b23642d221281251c808d5)
theorem u18 : PowerClaim 7 F R17 1 R17 := powOneStep 7 _ _
def r18_2 : Digits := (encodedSized 8 4 69 0x260ca962e0aea194334854adb4752a96a6a5e83196a643725265)
theorem p18_2 : PowerClaim 7 F R17 2 r18_2 := by
  exact mulStep 7 F R17 R17 r18_2 (encodedSized 8 4 68 0x20898200466dc6baaa7aa75b716a53da0756d8da00bb30218c3) R17 8 1 1 2 (by decide) u18 u18 (by decide)
def r18_3 : Digits := (encodedSized 8 4 69 0x325d9004718d8201b99a89d5d2f4280c9625370c4f5259234114)
theorem p18_3 : PowerClaim 7 F R17 3 r18_3 := by
  exact mulStep 7 F r18_2 R17 r18_3 (encodedSized 8 4 68 0x59bd1275a6ca8a2cd4b2031c2e14d68565a14616c4526316b91) R17 8 2 1 3 (by decide) p18_2 u18 (by decide)
def r18_6 : Digits := (encodedSized 8 4 69 0x5193546566a1014122e730a6678d140c41d5d2488e03a9776d94)
theorem p18_6 : PowerClaim 7 F R17 6 r18_6 := by
  exact mulStep 7 F r18_3 r18_3 r18_6 (encodedSized 8 4 68 0x546c01ac544b2c5886d294cc2dc26e30a78e50a4e10a8b7548c) R17 8 3 3 6 (by decide) p18_3 p18_3 (by decide)
theorem p18_7 : PowerClaim 7 F R17 7 R18 := by
  exact mulStep 7 F r18_6 R17 R18 (encodedSized 8 4 68 0xb2578193090226503286e7a16324084852c3cea58ca467a82a3) R17 8 6 1 7 (by decide) p18_6 u18 (by decide)
theorem frob18 : FrobClaim 7 F 18 R18 :=
  powerStepAt 7 F R17 R18 17 18 (by decide) frob17 p18_7
def R19 : Digits := (encodedSized 8 4 69 0x4121d00aecc62675a98114d4869e282722986493b9a5a207228d)
theorem u19 : PowerClaim 7 F R18 1 R18 := powOneStep 7 _ _
def r19_2 : Digits := (encodedSized 8 4 69 0x103171d04569cd18b7698d5854edad573029302e656c5d713975)
theorem p19_2 : PowerClaim 7 F R18 2 r19_2 := by
  exact mulStep 7 F R18 R18 r19_2 (encodedSized 8 4 68 0x4c57b091264e3036c950e89c5066a00a1261b62636925cd8c62) R18 8 1 1 2 (by decide) u19 u19 (by decide)
def r19_3 : Digits := (encodedSized 8 4 68 0x2e80262a36e6184a9b4a2c8baa5c69a5601951b9930f6d66a34)
theorem p19_3 : PowerClaim 7 F R18 3 r19_3 := by
  exact mulStep 7 F r19_2 R18 r19_3 (encodedSized 8 4 68 0x774c05a1ea9d41291eb0130b770c621b1c0a76c01d3b4c0eb50) R18 8 2 1 3 (by decide) p19_2 u19 (by decide)
def r19_6 : Digits := (encodedSized 8 4 69 0x3b3636001809d8dd8a66f31a4da162d79b0a4114c998f1168aac)
theorem p19_6 : PowerClaim 7 F R18 6 r19_6 := by
  exact mulStep 7 F r19_3 r19_3 r19_6 (encodedSized 8 4 66 0xa122a62c125b0b9085e52991dc1454bd315b60b0c19305734) R18 8 3 3 6 (by decide) p19_3 p19_3 (by decide)
theorem p19_7 : PowerClaim 7 F R18 7 R19 := by
  exact mulStep 7 F r19_6 R18 R19 (encodedSized 8 4 68 0x4b5a6a261485260965135d9d90d3407240564da70c40a0d8355) R18 8 6 1 7 (by decide) p19_6 u19 (by decide)
theorem frob19 : FrobClaim 7 F 19 R19 :=
  powerStepAt 7 F R18 R19 18 19 (by decide) frob18 p19_7
def R20 : Digits := (encodedSized 8 4 69 0x244db72ab2668cb6a958c56ab2a5855698466b8cd0d5610e2175)
theorem u20 : PowerClaim 7 F R19 1 R19 := powOneStep 7 _ _
def r20_2 : Digits := (encodedSized 8 4 69 0x113524260d2ca445690970769728b1c800110b72cc554d8ca016)
theorem p20_2 : PowerClaim 7 F R19 2 r20_2 := by
  exact mulStep 7 F R19 R19 r20_2 (encodedSized 8 4 68 0x580d34b5d6c2606395c160d97a63aeb8b0e84c674d91a302cb4) R19 8 1 1 2 (by decide) u20 u20 (by decide)
def r20_3 : Digits := (encodedSized 8 4 69 0x268ca9ec31b89cf61a4c632218cc1356ad96e19d2a13617a1ac4)
theorem p20_3 : PowerClaim 7 F R19 3 r20_3 := by
  exact mulStep 7 F r20_2 R19 r20_3 (encodedSized 8 4 68 0x9684864a13968aa5a058c8202c284330cb75271b808990a6b24) R19 8 2 1 3 (by decide) p20_2 u20 (by decide)
def r20_6 : Digits := (encodedSized 8 4 69 0x2b6540455ca6503446b25d8a2c41291a3353484669688c48402c)
theorem p20_6 : PowerClaim 7 F R19 6 r20_6 := by
  exact mulStep 7 F r20_3 r20_3 r20_6 (encodedSized 8 4 68 0x8dca80d5404164355d9a8aa336b0b1774349d994eadb30015a4) R19 8 3 3 6 (by decide) p20_3 p20_3 (by decide)
theorem p20_7 : PowerClaim 7 F R19 7 R20 := by
  exact mulStep 7 F r20_6 R19 R20 (encodedSized 8 4 68 0x293510a25469d98552243524d9c02806b45e0dc274370b0a675) R19 8 6 1 7 (by decide) p20_6 u20 (by decide)
theorem frob20 : FrobClaim 7 F 20 R20 :=
  powerStepAt 7 F R19 R20 19 20 (by decide) frob19 p20_7
def R21 : Digits := (encodedSized 8 4 69 0x2b85576cab8c116c8acccaaa135ed54b634840e23750a888ed8d)
theorem u21 : PowerClaim 7 F R20 1 R20 := powOneStep 7 _ _
def r21_2 : Digits := (encodedSized 8 4 69 0x3b0d5612a92c8246d15d8a8a519b75e8a84f342886416c788da3)
theorem p21_2 : PowerClaim 7 F R20 2 r21_2 := by
  exact mulStep 7 F R20 R20 r21_2 (encodedSized 8 4 68 0x99d59239a8502c98c28825352850b17ae1460423558d956eb5d) R20 8 1 1 2 (by decide) u21 u21 (by decide)
def r21_3 : Digits := (encodedSized 8 4 69 0x14ac77243354c1a500b4d581a6ce191c8506932910e108a8b64a)
theorem p21_3 : PowerClaim 7 F R20 3 r21_3 := by
  exact mulStep 7 F r21_2 R20 r21_3 (encodedSized 8 4 68 0xd8929489a2aa835c8bc4d00c27502d8296e5cd6423b994a4b82) R20 8 2 1 3 (by decide) p21_2 u21 (by decide)
def r21_6 : Digits := (encodedSized 8 4 69 0x14ec16a72918a04c4a88194e9c4160c4606ab42b65e10c8f1119)
theorem p21_6 : PowerClaim 7 F R20 6 r21_6 := by
  exact mulStep 7 F r21_3 r21_3 r21_6 (encodedSized 8 4 68 0x225cc0a14776da9311c85c04622b2262db4404554d0b32e6981) R20 8 3 3 6 (by decide) p21_3 p21_3 (by decide)
theorem p21_7 : PowerClaim 7 F R20 7 R21 := by
  exact mulStep 7 F r21_6 R20 R21 (encodedSized 8 4 68 0x563115a4629627382d4892ab4c141b42a29ea8ea268842b3c10) R20 8 6 1 7 (by decide) p21_6 u21 (by decide)
theorem frob21 : FrobClaim 7 F 21 R21 :=
  powerStepAt 7 F R20 R21 20 21 (by decide) frob20 p21_7
def R22 : Digits := (encodedSized 8 4 68 0x59202c80406822d7085ac3132f60f4d4189a6182da32e56a083)
theorem u22 : PowerClaim 7 F R21 1 R21 := powOneStep 7 _ _
def r22_2 : Digits := (encodedSized 8 4 69 0x2b90c110e84632b466c18e01daaa569515d4333119567546d4c2)
theorem p22_2 : PowerClaim 7 F R21 2 r22_2 := by
  exact mulStep 7 F R21 R21 r22_2 (encodedSized 8 4 68 0x91a9b6806006c89040d1d2aa56e32c6ee232d996465a8740583) R21 8 1 1 2 (by decide) u22 u22 (by decide)
def r22_3 : Digits := (encodedSized 8 4 69 0x569551ac128b28c6a920c46948c484d18602a21e8eca75496134)
theorem p22_3 : PowerClaim 7 F R21 3 r22_3 := by
  exact mulStep 7 F r22_2 R21 r22_3 (encodedSized 8 4 68 0x91e4140f185580a81977681ac6ea838ee71d34280b00661086a) R21 8 2 1 3 (by decide) p22_2 u22 (by decide)
def r22_6 : Digits := (encodedSized 8 4 69 0x281d2f64d614ecd439e64099c24b06c0014c30a2acb2f6a44173)
theorem p22_6 : PowerClaim 7 F R21 6 r22_6 := by
  exact mulStep 7 F r22_3 r22_3 r22_6 (encodedSized 8 4 68 0x8364b450b9a4a700da3a88059a644b6237b1c2c7a2411b846e2) R21 8 3 3 6 (by decide) p22_3 p22_3 (by decide)
theorem p22_7 : PowerClaim 7 F R21 7 R22 := by
  exact mulStep 7 F r22_6 R21 R22 (encodedSized 8 4 68 0x88ad0c0494224a808a2f0419ac976822549042451659492472c) R21 8 6 1 7 (by decide) p22_6 u22 (by decide)
theorem frob22 : FrobClaim 7 F 22 R22 :=
  powerStepAt 7 F R21 R22 21 22 (by decide) frob21 p22_7
def R23 : Digits := (encodedSized 8 4 69 0x5b53971ad4cdcc7192039964b5688a40512ab38dc22460020911)
theorem u23 : PowerClaim 7 F R22 1 R22 := powOneStep 7 _ _
def r23_2 : Digits := (encodedSized 8 4 69 0x2d903b4cd1cdcae0d4a4eb7107468531a502b65960395c30576a)
theorem p23_2 : PowerClaim 7 F R22 2 r23_2 := by
  exact mulStep 7 F R22 R22 r23_2 (encodedSized 8 4 66 0x2161990a3a80f3c5ca8b5596f2335d5ccb301c5aa69498a198) R22 8 1 1 2 (by decide) u23 u23 (by decide)
def r23_3 : Digits := (encodedSized 8 4 69 0x58013757a3110949d0bb1808aad020652dd050808d5ae00a2205)
theorem p23_3 : PowerClaim 7 F R22 3 r23_3 := by
  exact mulStep 7 F r23_2 R22 r23_3 (encodedSized 8 4 67 0x10cd05442ca43b365808c2ad135085b1b25a6ce69d74d4ec70d) R22 8 2 1 3 (by decide) p23_2 u23 (by decide)
def r23_6 : Digits := (encodedSized 8 4 69 0x258ba66b72a511221646e83add13acaa8a0094230ac2ae660328)
theorem p23_6 : PowerClaim 7 F R22 6 r23_6 := by
  exact mulStep 7 F r23_3 r23_3 r23_6 (encodedSized 8 4 68 0x8d6d868d83a0845d818714b1c45a6e902021551351b6406848e) R22 8 3 3 6 (by decide) p23_3 p23_3 (by decide)
theorem p23_7 : PowerClaim 7 F R22 7 R23 := by
  exact mulStep 7 F r23_6 R22 R23 (encodedSized 8 4 67 0x10567541b272b75b4ec4b5837841553194f0b8c951260c33772) R22 8 6 1 7 (by decide) p23_6 u23 (by decide)
theorem frob23 : FrobClaim 7 F 23 R23 :=
  powerStepAt 7 F R22 R23 22 23 (by decide) frob22 p23_7
def R24 : Digits := (encodedSized 8 4 69 0x34958e2d8534bb4169aba64a6b32dae6994d02d8aeeb6939669d)
theorem u24 : PowerClaim 7 F R23 1 R23 := powOneStep 7 _ _
def r24_2 : Digits := (encodedSized 8 4 69 0x4358ce31a222b58319d72b11cc459a351ea50391b18b1e169255)
theorem p24_2 : PowerClaim 7 F R23 2 r24_2 := by
  exact mulStep 7 F R23 R23 r24_2 (encodedSized 8 4 68 0x982db3ce20a5175104375ab0ae0765759271c890f134a2e4ce9) R23 8 1 1 2 (by decide) u24 u24 (by decide)
def r24_3 : Digits := (encodedSized 8 4 69 0x601456d0206080e4616c98450a54c2e80a883aea2db166a62c5c)
theorem p24_3 : PowerClaim 7 F R23 3 r24_3 := by
  exact mulStep 7 F r24_2 R23 r24_3 (encodedSized 8 4 68 0xc4838629a2b4ba6ce141928822a75e8d9356a8458b412712335) R23 8 2 1 3 (by decide) p24_2 u24 (by decide)
def r24_6 : Digits := (encodedSized 8 4 69 0x5288a06415181b080aa21d8e9b1c946b60ab3553921144cf496a)
theorem p24_6 : PowerClaim 7 F R23 6 r24_6 := by
  exact mulStep 7 F r24_3 r24_3 r24_6 (encodedSized 8 4 68 0x2ea8de9a38b010ad9e2b145eb120c689e32c384141ae89b4b60) R23 8 3 3 6 (by decide) p24_3 p24_3 (by decide)
theorem p24_7 : PowerClaim 7 F R23 7 R24 := by
  exact mulStep 7 F r24_6 R23 R24 (encodedSized 8 4 68 0x81a70b1736190363a13232ed2943185599423892e0559a09b86) R23 8 6 1 7 (by decide) p24_6 u24 (by decide)
theorem frob24 : FrobClaim 7 F 24 R24 :=
  powerStepAt 7 F R23 R24 23 24 (by decide) frob23 p24_7
def R25 : Digits := (encodedSized 8 4 69 0x694e349ca979b60adb3108c61daa216dad40391256156d6844e3)
theorem u25 : PowerClaim 7 F R24 1 R24 := powOneStep 7 _ _
def r25_2 : Digits := (encodedSized 8 4 69 0x1750d408057536c5033d21d664d98d244d05946c91d0c1a9a565)
theorem p25_2 : PowerClaim 7 F R24 2 r25_2 := by
  exact mulStep 7 F R24 R24 r25_2 (encodedSized 8 4 68 0x5302511634300a121cc4d87629b8d0835c240591334e331bd4a) R24 8 1 1 2 (by decide) u25 u25 (by decide)
def r25_3 : Digits := (encodedSized 8 4 69 0x5a6ab0cd726cc38b9b592e949cd850211694c5935b021e6d509c)
theorem p25_3 : PowerClaim 7 F R24 3 r25_3 := by
  exact mulStep 7 F r25_2 R24 r25_3 (encodedSized 8 4 68 0x78d0f06dac89a9b141ad888673394269dd6c0202eab05575db0) R24 8 2 1 3 (by decide) p25_2 u25 (by decide)
def r25_6 : Digits := (encodedSized 8 4 69 0x37894208f4cb0d90a09a066dc42a041416510b954f04d2140af5)
theorem p25_6 : PowerClaim 7 F R24 6 r25_6 := by
  exact mulStep 7 F r25_3 r25_3 r25_6 (encodedSized 8 4 68 0x99569288ccf154cc765252ded64c44503b1311861b8e1b86366) R24 8 3 3 6 (by decide) p25_3 p25_3 (by decide)
theorem p25_7 : PowerClaim 7 F R24 7 R25 := by
  exact mulStep 7 F r25_6 R24 R25 (encodedSized 8 4 68 0x40928e434d53ad61294e92120f2a3164b4754acb1612a69c96d) R24 8 6 1 7 (by decide) p25_6 u25 (by decide)
theorem frob25 : FrobClaim 7 F 25 R25 :=
  powerStepAt 7 F R24 R25 24 25 (by decide) frob24 p25_7
def R26 : Digits := (encodedSized 8 4 69 0x1831a92c8c58b81ea11b51a05811aa185b28155031b712b10418)
theorem u26 : PowerClaim 7 F R25 1 R25 := powOneStep 7 _ _
def r26_2 : Digits := (encodedSized 8 4 69 0x30066e9a75a6602c4d1d0870215082ea88ba665c8347067ac884)
theorem p26_2 : PowerClaim 7 F R25 2 r26_2 := by
  exact mulStep 7 F R25 R25 r26_2 (encodedSized 8 4 68 0x28925d4306a86569a2c55d34b0e82e3aba0ac810dd993158814) R25 8 1 1 2 (by decide) u26 u26 (by decide)
def r26_3 : Digits := (encodedSized 8 4 69 0x2100c245126e83a0aaba30982882ac9c726e9b52229a4441e866)
theorem p26_3 : PowerClaim 7 F R25 3 r26_3 := by
  exact mulStep 7 F r26_2 R25 r26_3 (encodedSized 8 4 68 0x8ceba28150533a50e05165760c511462e49d25450bc8d13674a) R25 8 2 1 3 (by decide) p26_2 u26 (by decide)
def r26_6 : Digits := (encodedSized 8 4 69 0x3dabb1d58acec58928464b40d52836dd422ab243c7394442c42e)
theorem p26_6 : PowerClaim 7 F R25 6 r26_6 := by
  exact mulStep 7 F r26_3 r26_3 r26_6 (encodedSized 8 4 68 0x94a64c94250c25470ba98d10ab165878e558c1d29c45d48ed23) R25 8 3 3 6 (by decide) p26_3 p26_3 (by decide)
theorem p26_7 : PowerClaim 7 F R25 7 R26 := by
  exact mulStep 7 F r26_6 R25 R26 (encodedSized 8 4 68 0x90ad002d46734da4918ec120b455190900702c164822bd6679e) R25 8 6 1 7 (by decide) p26_6 u26 (by decide)
theorem frob26 : FrobClaim 7 F 26 R26 :=
  powerStepAt 7 F R25 R26 25 26 (by decide) frob25 p26_7
def R27 : Digits := (encodedSized 8 4 69 0x642d559ceb51e9b0a19754c9cd4ed34788ae615d3a111a475490)
theorem u27 : PowerClaim 7 F R26 1 R26 := powOneStep 7 _ _
def r27_2 : Digits := (encodedSized 8 4 69 0x24145aea5ec82da22d510c4d210db40adec91b64ae38c884d75e)
theorem p27_2 : PowerClaim 7 F R26 2 r27_2 := by
  exact mulStep 7 F R26 R26 r27_2 (encodedSized 8 4 68 0x31901b4748a449961eaa5d0a2cca42028933b9663646331aa55) R26 8 1 1 2 (by decide) u27 u27 (by decide)
def r27_3 : Digits := (encodedSized 8 4 69 0x4ce4214929985d35a148e2273580c754d8ca1c30c2d09bd3259c)
theorem p27_3 : PowerClaim 7 F R26 3 r27_3 := by
  exact mulStep 7 F r27_2 R26 r27_3 (encodedSized 8 4 68 0x4b2c6cb7475c284c8e11e29dcf43b5896b4100d62e3a3619481) R26 8 2 1 3 (by decide) p27_2 u27 (by decide)
def r27_6 : Digits := (encodedSized 8 4 69 0x67b361b29a54b423b352d8d11221584b2a4c4d71705540964854)
theorem p27_6 : PowerClaim 7 F R26 6 r27_6 := by
  exact mulStep 7 F r27_3 r27_3 r27_6 (encodedSized 8 4 68 0x563b54071c2b65d2432c46c3a81d48506776c56b554b5b8c2b4) R26 8 3 3 6 (by decide) p27_3 p27_3 (by decide)
theorem p27_7 : PowerClaim 7 F R26 7 R27 := by
  exact mulStep 7 F r27_6 R26 R27 (encodedSized 8 4 68 0xcdc373b30758b708dec18399372830d5957219b653806a54c48) R26 8 6 1 7 (by decide) p27_6 u27 (by decide)
theorem frob27 : FrobClaim 7 F 27 R27 :=
  powerStepAt 7 F R26 R27 26 27 (by decide) frob26 p27_7
def R28 : Digits := (encodedSized 8 4 69 0x5c527a12b26f4aab66b45c0c2260b0e1762844500d3b5035c72b)
theorem u28 : PowerClaim 7 F R27 1 R27 := powOneStep 7 _ _
def r28_2 : Digits := (encodedSized 8 4 69 0x666d254ce10e3394996266912a36565b4a7300859101b5946d6a)
theorem p28_2 : PowerClaim 7 F R27 2 r28_2 := by
  exact mulStep 7 F R27 R27 r28_2 (encodedSized 8 4 68 0x3a20daa58cc59ad8e62522ccd1a98ad22d282e2c9aae1c64624) R27 8 1 1 2 (by decide) u28 u28 (by decide)
def r28_3 : Digits := (encodedSized 8 4 68 0x6aa51ea1e20dca1ae169b724ce916e8120f6308d58263688084)
theorem p28_3 : PowerClaim 7 F R27 3 r28_3 := by
  exact mulStep 7 F r28_2 R27 r28_3 (encodedSized 8 4 68 0x35263222177071238931174b888968648c69b54adb1a3919209) R27 8 2 1 3 (by decide) p28_2 u28 (by decide)
def r28_6 : Digits := (encodedSized 8 4 69 0x410c24482b733a64b2eb62a758218ec785a11d5034999c58290b)
theorem p28_6 : PowerClaim 7 F R27 6 r28_6 := by
  exact mulStep 7 F r28_3 r28_3 r28_6 (encodedSized 8 4 66 0x146e36f5175d480226040d9709ceab4c16201caaead666ed32) R27 8 3 3 6 (by decide) p28_3 p28_3 (by decide)
theorem p28_7 : PowerClaim 7 F R27 7 R28 := by
  exact mulStep 7 F r28_6 R27 R28 (encodedSized 8 4 68 0x6c37a378346315acb3602cf07128cd6abc13d045a9a8256e11e) R27 8 6 1 7 (by decide) p28_6 u28 (by decide)
theorem frob28 : FrobClaim 7 F 28 R28 :=
  powerStepAt 7 F R27 R28 27 28 (by decide) frob27 p28_7
def R29 : Digits := (encodedSized 8 4 69 0x594c45088dc59da992400e00daa5a5b1152e6d65d8c9536a92d2)
theorem u29 : PowerClaim 7 F R28 1 R28 := powOneStep 7 _ _
def r29_2 : Digits := (encodedSized 8 4 69 0x32750da07340bc41391c9cd649641892e0524b2475349b185272)
theorem p29_2 : PowerClaim 7 F R28 2 r29_2 := by
  exact mulStep 7 F R28 R28 r29_2 (encodedSized 8 4 68 0x88c3686ed808298c6e64dd4ab30631d7405156512a96ea6e108) R28 8 1 1 2 (by decide) u29 u29 (by decide)
def r29_3 : Digits := (encodedSized 8 4 68 0x91a78d1ad2d27202da435aadd1b510206b99c86846a86794a2e)
theorem p29_3 : PowerClaim 7 F R28 3 r29_3 := by
  exact mulStep 7 F r29_2 R28 r29_3 (encodedSized 8 4 68 0x363999b00cd2a5c86c80d01a2967b60dac59386029a4d691458) R28 8 2 1 3 (by decide) p29_2 u29 (by decide)
def r29_6 : Digits := (encodedSized 8 4 69 0x58829693206a37a9085c540c1273b3192b2b193048d351525a00)
theorem p29_6 : PowerClaim 7 F R28 6 r29_6 := by
  exact mulStep 7 F r29_3 r29_3 r29_6 (encodedSized 8 4 66 0x13cc10b281eb024560d2b7300115c52692c4a990cce8d04255) R28 8 3 3 6 (by decide) p29_3 p29_3 (by decide)
theorem p29_7 : PowerClaim 7 F R28 7 R29 := by
  exact mulStep 7 F r29_6 R28 R29 (encodedSized 8 4 68 0x9b4d9879146268ed2e30b82e8b3c2571c4e68599118d2525dac) R28 8 6 1 7 (by decide) p29_6 u29 (by decide)
theorem frob29 : FrobClaim 7 F 29 R29 :=
  powerStepAt 7 F R28 R29 28 29 (by decide) frob28 p29_7
def R30 : Digits := (encodedSized 8 4 69 0x11ac3aa8e22d30e826a5635ad45c40c06654db2b5ad8192e2c22)
theorem u30 : PowerClaim 7 F R29 1 R29 := powOneStep 7 _ _
def r30_2 : Digits := (encodedSized 8 4 69 0x40446689abd0500e4ce9718a955902255eab2b4388e2e1a0b469)
theorem p30_2 : PowerClaim 7 F R29 2 r30_2 := by
  exact mulStep 7 F R29 R29 r30_2 (encodedSized 8 4 68 0x8db15cb928048e3d1cc22b0d25dd946556b294294840b10db59) R29 8 1 1 2 (by decide) u30 u30 (by decide)
def r30_3 : Digits := (encodedSized 8 4 69 0x1090adc18672ec1294e00db5314a30cc46b46cdd21b09dbb5244)
theorem p30_3 : PowerClaim 7 F R29 3 r30_3 := by
  exact mulStep 7 F r30_2 R29 r30_3 (encodedSized 8 4 68 0xdab631d636ad72d94c561129d0ca9a932d4922859520b6b422c) R29 8 2 1 3 (by decide) p30_2 u30 (by decide)
def r30_6 : Digits := (encodedSized 8 4 69 0x1272cdcd94b5d885a6ed4864eb0195669e99435e4dbd42a4daf1)
theorem p30_6 : PowerClaim 7 F R29 6 r30_6 := by
  exact mulStep 7 F r30_3 r30_3 r30_6 (encodedSized 8 4 68 0x2d199129003130a963212d4ad307b258c51aca00e266b494b0d) R29 8 3 3 6 (by decide) p30_3 p30_3 (by decide)
theorem p30_7 : PowerClaim 7 F R29 7 R30 := by
  exact mulStep 7 F r30_6 R29 R30 (encodedSized 8 4 68 0xadb4c6c6a4dcda8872ce68598da25d82670064e32e1b304a688) R29 8 6 1 7 (by decide) p30_6 u30 (by decide)
theorem frob30 : FrobClaim 7 F 30 R30 :=
  powerStepAt 7 F R29 R30 29 30 (by decide) frob29 p30_7
def R31 : Digits := (encodedSized 8 4 69 0x2488194468829cd4863a6099b0f115584dd128262c36202230c3)
theorem u31 : PowerClaim 7 F R30 1 R30 := powOneStep 7 _ _
def r31_2 : Digits := (encodedSized 8 4 69 0x12ecb026b49368048e9c6d05c368906816618a239a044e71db1d)
theorem p31_2 : PowerClaim 7 F R30 2 r31_2 := by
  exact mulStep 7 F R30 R30 r31_2 (encodedSized 8 4 68 0x2db8c0a1202b2b1c28604b8e186c34a612c24847a314ec35532) R30 8 1 1 2 (by decide) u31 u31 (by decide)
def r31_3 : Digits := (encodedSized 8 4 69 0x5186499c2241ad0e6d00a9019cd9101d98361148588d65d00533)
theorem p31_3 : PowerClaim 7 F R30 3 r31_3 := by
  exact mulStep 7 F r31_2 R30 r31_3 (encodedSized 8 4 68 0x31d002ce2648db5343ad84c0775aeec74c512b495edb1336c10) R30 8 2 1 3 (by decide) p31_2 u31 (by decide)
def r31_6 : Digits := (encodedSized 8 4 68 0xac5548c8a42882509ba6471592881c9a08114e2d6aa31c4d552)
theorem p31_6 : PowerClaim 7 F R30 6 r31_6 := by
  exact mulStep 7 F r31_3 r31_3 r31_6 (encodedSized 8 4 68 0x959526c531649acd73a0ec4c22305814e9298e831da4b30b790) R30 8 3 3 6 (by decide) p31_3 p31_3 (by decide)
theorem p31_7 : PowerClaim 7 F R30 7 R31 := by
  exact mulStep 7 F r31_6 R30 R31 (encodedSized 8 4 67 0x1612038c135d64b70876181a9993516f32910eea818aeb32cc5) R30 8 6 1 7 (by decide) p31_6 u31 (by decide)
theorem frob31 : FrobClaim 7 F 31 R31 :=
  powerStepAt 7 F R30 R31 30 31 (by decide) frob30 p31_7
def R32 : Digits := (encodedSized 8 4 69 0x221d688da4ca8385109ad621144d982ab166c68ba5c5163b44c3)
theorem u32 : PowerClaim 7 F R31 1 R31 := powOneStep 7 _ _
def r32_2 : Digits := (encodedSized 8 4 69 0x1a038d324d92aaaa0a998b4714e9013d4d0134f404061d81da4a)
theorem p32_2 : PowerClaim 7 F R31 2 r32_2 := by
  exact mulStep 7 F R31 R31 r32_2 (encodedSized 8 4 68 0x9806d596596e5a10ab3b3d52ce56e6cdbaca582369004753350) R31 8 1 1 2 (by decide) u32 u32 (by decide)
def r32_3 : Digits := (encodedSized 8 4 69 0x3d52b6d09d894cdab51d42d00588031a318d60544728405a0a6a)
theorem p32_3 : PowerClaim 7 F R31 3 r32_3 := by
  exact mulStep 7 F r32_2 R31 r32_3 (encodedSized 8 4 68 0x5101304eb295490923c20a5d896c70c0c2a3ad42db8f0640056) R31 8 2 1 3 (by decide) p32_2 u32 (by decide)
def r32_6 : Digits := (encodedSized 8 4 69 0x3a999ab26e62d24aa3607252b65a07280a26d2c66c6582ba391b)
theorem p32_6 : PowerClaim 7 F R31 6 r32_6 := by
  exact mulStep 7 F r32_3 r32_3 r32_6 (encodedSized 8 4 68 0x41074866046d784594d32bb266497114d0760ca1a96d8689d65) R31 8 3 3 6 (by decide) p32_3 p32_3 (by decide)
theorem p32_7 : PowerClaim 7 F R31 7 R32 := by
  exact mulStep 7 F r32_6 R31 R32 (encodedSized 8 4 68 0xd83c2ab23adb0a449512d44675e9aab45781c2e46d99ac06842) R31 8 6 1 7 (by decide) p32_6 u32 (by decide)
theorem frob32 : FrobClaim 7 F 32 R32 :=
  powerStepAt 7 F R31 R32 31 32 (by decide) frob31 p32_7
def R33 : Digits := (encodedSized 8 4 69 0x1ba0d0e29d30941269b6112a435c3a4a62ca6d9833387030a919)
theorem u33 : PowerClaim 7 F R32 1 R32 := powOneStep 7 _ _
def r33_2 : Digits := (encodedSized 8 4 69 0x585eb903a554bac568935b926494391c15428a25381a20cdb202)
theorem p33_2 : PowerClaim 7 F R32 2 r33_2 := by
  exact mulStep 7 F R32 R32 r33_2 (encodedSized 8 4 68 0x8abb2ada9734310b95b42c7474501c31ab5ec8a9086493ab980) R32 8 1 1 2 (by decide) u33 u33 (by decide)
def r33_3 : Digits := (encodedSized 8 4 69 0x2889d1ad64b01d82bb5130ad48f44c67980d405464bb42c800d8)
theorem p33_3 : PowerClaim 7 F R32 3 r33_3 := by
  exact mulStep 7 F r33_2 R32 r33_3 (encodedSized 8 4 68 0x66489a941aee7b13819581a48d9c6b60e80e44606e8b091ba9a) R32 8 2 1 3 (by decide) p33_2 u33 (by decide)
def r33_6 : Digits := (encodedSized 8 4 69 0x653593372c75b81a2d26581b0b4b18ca4432645950d95a4c1caa)
theorem p33_6 : PowerClaim 7 F R32 6 r33_6 := by
  exact mulStep 7 F r33_3 r33_3 r33_6 (encodedSized 8 4 68 0x8087951228db056b0e21e875d730e27310e5a9e8b38f2386164) R32 8 3 3 6 (by decide) p33_3 p33_3 (by decide)
theorem p33_7 : PowerClaim 7 F R32 7 R33 := by
  exact mulStep 7 F r33_6 R32 R33 (encodedSized 8 4 68 0xb14ce2634950ba5c189889283461530d5cac0e428eb800a136c) R32 8 6 1 7 (by decide) p33_6 u33 (by decide)
theorem frob33 : FrobClaim 7 F 33 R33 :=
  powerStepAt 7 F R32 R33 32 33 (by decide) frob32 p33_7
def R34 : Digits := (encodedSized 8 4 69 0x5120d52ad3ab654ac70982372053b4caecba2c314a95523842e2)
theorem u34 : PowerClaim 7 F R33 1 R33 := powOneStep 7 _ _
def r34_2 : Digits := (encodedSized 8 4 68 0x44c9a5333569a9ac73a80894774ab294b144c248ec0c6a94b12)
theorem p34_2 : PowerClaim 7 F R33 2 r34_2 := by
  exact mulStep 7 F R33 R33 r34_2 (encodedSized 8 4 68 0x39460baae082b88a2970904b300ab43a18260885130886214da) R33 8 1 1 2 (by decide) u34 u34 (by decide)
def r34_3 : Digits := (encodedSized 8 4 69 0x58c2071191a45590a9375150b6a2d53b8bc051705584c476cc6b)
theorem p34_3 : PowerClaim 7 F R33 3 r34_3 := by
  exact mulStep 7 F r34_2 R33 r34_3 (encodedSized 8 4 67 0x9d9884b436291a963572556c515a3196a121193208c60dd7aa) R33 8 2 1 3 (by decide) p34_2 u34 (by decide)
def r34_6 : Digits := (encodedSized 8 4 69 0x1333c4e11020c176666c9d09a6d66ae771d2825aa62ae8746209)
theorem p34_6 : PowerClaim 7 F R33 6 r34_6 := by
  exact mulStep 7 F r34_3 r34_3 r34_6 (encodedSized 8 4 68 0x8e15044e050b9ab74a2b28b6c1e961355a0951b9b67855a1c4d) R33 8 3 3 6 (by decide) p34_3 p34_3 (by decide)
theorem p34_7 : PowerClaim 7 F R33 7 R34 := by
  exact mulStep 7 F r34_6 R33 R34 (encodedSized 8 4 68 0x29d79db84d22c53bb226576cc648d83b12aa873120c8eb658a2) R33 8 6 1 7 (by decide) p34_6 u34 (by decide)
theorem frob34 : FrobClaim 7 F 34 R34 :=
  powerStepAt 7 F R33 R34 33 34 (by decide) frob33 p34_7
def R35 : Digits := (encodedSized 8 4 69 0x13405664d1453b8545988202102b01e85c1a5c10754559501a9e)
theorem u35 : PowerClaim 7 F R34 1 R34 := powOneStep 7 _ _
def r35_2 : Digits := (encodedSized 8 4 69 0x18e4454901c905722f04443532f3b9e08ab5e5a888161d50218d)
theorem p35_2 : PowerClaim 7 F R34 2 r35_2 := by
  exact mulStep 7 F R34 R34 r35_2 (encodedSized 8 4 68 0x962a10b8384432e39bcc2caa4f662089caadb8e629b7190d312) R34 8 1 1 2 (by decide) u35 u35 (by decide)
def r35_3 : Digits := (encodedSized 8 4 69 0x181cb8dca5425d14a46299342272c2a6d1a94d915ac403d8cba8)
theorem p35_3 : PowerClaim 7 F R34 3 r35_3 := by
  exact mulStep 7 F r35_2 R34 r35_3 (encodedSized 8 4 68 0xa33d5e4ec834cae5a47b139a242648076674c094646db156599) R34 8 2 1 3 (by decide) p35_2 u35 (by decide)
def r35_6 : Digits := (encodedSized 8 4 69 0x6b61962506714165d1a9a98c22e368478592d284d206c340cc12)
theorem p35_6 : PowerClaim 7 F R34 6 r35_6 := by
  exact mulStep 7 F r35_3 r35_3 r35_6 (encodedSized 8 4 68 0x31acc36b481d6820a98ab6334a461699c8a68b380aaa5adc7ac) R34 8 3 3 6 (by decide) p35_3 p35_3 (by decide)
theorem p35_7 : PowerClaim 7 F R34 7 R35 := by
  exact mulStep 7 F r35_6 R34 R35 (encodedSized 8 4 68 0x4cd2f4998725c23b04aa9d301634336890691756da2c8a244a4) R34 8 6 1 7 (by decide) p35_6 u35 (by decide)
theorem frob35 : FrobClaim 7 F 35 R35 :=
  powerStepAt 7 F R34 R35 34 35 (by decide) frob34 p35_7
def R36 : Digits := (encodedSized 8 4 67 0x71d029a86eb1ad04e336144ba0b0c69a4b208c8e21aab53334)
theorem u36 : PowerClaim 7 F R35 1 R35 := powOneStep 7 _ _
def r36_2 : Digits := (encodedSized 8 4 69 0x5ca24ca3842cb8f12ad5a010429519c61c822982cd23053b644d)
theorem p36_2 : PowerClaim 7 F R35 2 r36_2 := by
  exact mulStep 7 F R35 R35 r36_2 (encodedSized 8 4 68 0x34bc2324342960cd4c98626436ed4664bd868b68756eb7b3511) R35 8 1 1 2 (by decide) u36 u36 (by decide)
def r36_3 : Digits := (encodedSized 8 4 69 0x365430821148329190e5909ad441d74a6292261ec31db114690d)
theorem p36_3 : PowerClaim 7 F R35 3 r36_3 := by
  exact mulStep 7 F r36_2 R35 r36_3 (encodedSized 8 4 68 0xb43d93863d4a2a3154383d768982e99506b0996c16745545706) R35 8 2 1 3 (by decide) p36_2 u36 (by decide)
def r36_6 : Digits := (encodedSized 8 4 69 0x475604e52a41925ccd30edd92992c9325b41146c2720ecae4489)
theorem p36_6 : PowerClaim 7 F R35 6 r36_6 := by
  exact mulStep 7 F r36_3 r36_3 r36_6 (encodedSized 8 4 68 0x4d41535204e23a05b0b2166d3915b1499c21c8a923c84a934e9) R35 8 3 3 6 (by decide) p36_3 p36_3 (by decide)
theorem p36_7 : PowerClaim 7 F R35 7 R36 := by
  exact mulStep 7 F r36_6 R35 R36 (encodedSized 8 4 68 0x974cdb530a266dc8a132e15016dc9ed86262b9e6f6302553343) R35 8 6 1 7 (by decide) p36_6 u36 (by decide)
theorem frob36 : FrobClaim 7 F 36 R36 :=
  powerStepAt 7 F R35 R36 35 36 (by decide) frob35 p36_7
def R37 : Digits := (encodedSized 8 4 69 0x56b26f46c8831aa9a0e684580160099d00da9a8e0e93190a3ced)
theorem u37 : PowerClaim 7 F R36 1 R36 := powOneStep 7 _ _
def r37_2 : Digits := (encodedSized 8 4 69 0x32326f5ca8d6c90c26ba5e9545737821ad91d63249e89c6c8d8e)
theorem p37_2 : PowerClaim 7 F R36 2 r37_2 := by
  exact mulStep 7 F R36 R36 r37_2 (encodedSized 8 3 64 0x251af1b6551802a45032012c9648307036b1cada20b5ea71) R36 8 1 1 2 (by decide) u37 u37 (by decide)
def r37_3 : Digits := (encodedSized 8 4 69 0x18154ce20304279c7b543522ddaa82e826a211304ac4b46e615c)
theorem p37_3 : PowerClaim 7 F R36 3 r37_3 := by
  exact mulStep 7 F r37_2 R36 r37_3 (encodedSized 8 4 66 0x18929352c6cc4cdae281159ba872a58114636c0b5c6c488482) R36 8 2 1 3 (by decide) p37_2 u37 (by decide)
def r37_6 : Digits := (encodedSized 8 4 69 0x4633c149353ab5240abb862648a5b8cb1025ac195546cad23a9c)
theorem p37_6 : PowerClaim 7 F R36 6 r37_6 := by
  exact mulStep 7 F r37_3 r37_3 r37_6 (encodedSized 8 4 68 0x3183767b582db6d6f3c00d2194c599ac13411299223ad3164cc) R36 8 3 3 6 (by decide) p37_3 p37_3 (by decide)
theorem p37_7 : PowerClaim 7 F R36 7 R37 := by
  exact mulStep 7 F r37_6 R36 R37 (encodedSized 8 4 66 0x2498b1597442c81a858a7728e3b48b2d793040d943750b4cf6) R36 8 6 1 7 (by decide) p37_6 u37 (by decide)
theorem frob37 : FrobClaim 7 F 37 R37 :=
  powerStepAt 7 F R36 R37 36 37 (by decide) frob36 p37_7
def R38 : Digits := (encodedSized 8 4 69 0x583250c69a0ce584261c98b3405ab59a40d35406c75a2d2e0423)
theorem u38 : PowerClaim 7 F R37 1 R37 := powOneStep 7 _ _
def r38_2 : Digits := (encodedSized 8 4 69 0x20cc4d885aacc6e344a61dccdc503a84e94caa5e7760a57b45a0)
theorem p38_2 : PowerClaim 7 F R37 2 r38_2 := by
  exact mulStep 7 F R37 R37 r38_2 (encodedSized 8 4 68 0x8348e5035a43db3226ca4da4d6888e548d70d4b81890c6f3826) R37 8 1 1 2 (by decide) u38 u38 (by decide)
def r38_3 : Digits := (encodedSized 8 4 69 0x536c9691601abb1a88ca0b8062185b4a70ba2613619198d15b1a)
theorem p38_3 : PowerClaim 7 F R37 3 r38_3 := by
  exact mulStep 7 F r38_2 R37 r38_3 (encodedSized 8 4 68 0x65dc9ed6c1058d2ca6a61b19d1ea6282875073594059c699414) R37 8 2 1 3 (by decide) p38_2 u38 (by decide)
def r38_6 : Digits := (encodedSized 8 4 69 0x4245681946b504184d8125b1a8d2cab88c6286150f40f34a519e)
theorem p38_6 : PowerClaim 7 F R37 6 r38_6 := by
  exact mulStep 7 F r38_3 r38_3 r38_6 (encodedSized 8 4 68 0x858275818ad04cc4dc3004f432d7a4c71cde51cc35a7374a0a4) R37 8 3 3 6 (by decide) p38_3 p38_3 (by decide)
theorem p38_7 : PowerClaim 7 F R37 7 R38 := by
  exact mulStep 7 F r38_6 R37 R38 (encodedSized 8 4 68 0xc32c6a53528d2eb6e44c521dc2058972a8837267adba4cd0a32) R37 8 6 1 7 (by decide) p38_6 u38 (by decide)
theorem frob38 : FrobClaim 7 F 38 R38 :=
  powerStepAt 7 F R37 R38 37 38 (by decide) frob37 p38_7
def R39 : Digits := (encodedSized 8 4 69 0x5d95d8e5a825527335e7468350ae1b40687b237589d37356d794)
theorem u39 : PowerClaim 7 F R38 1 R38 := powOneStep 7 _ _
def r39_2 : Digits := (encodedSized 8 4 69 0x60f4256685b2055b66e4aed0a0cd88985e418799456d5665c21c)
theorem p39_2 : PowerClaim 7 F R38 2 r39_2 := by
  exact mulStep 7 F R38 R38 r39_2 (encodedSized 8 4 68 0x8d3c5e7b3302396a1c931da50e4816b53a96ae64d920400d08c) R38 8 1 1 2 (by decide) u39 u39 (by decide)
def r39_3 : Digits := (encodedSized 8 4 69 0x206574ec9a71a60838d74c50c4ec1ac35ece342c0c22342e08d6)
theorem p39_3 : PowerClaim 7 F R38 3 r39_3 := by
  exact mulStep 7 F r39_2 R38 r39_3 (encodedSized 8 4 68 0x4b3944392bb092b6c2d5e31581933540ec26c6dd6cd82d95342) R38 8 2 1 3 (by decide) p39_2 u39 (by decide)
def r39_6 : Digits := (encodedSized 8 4 69 0x60f552bb1e25b2e812bc1b394594b45490c04d6e052b7448b0ab)
theorem p39_6 : PowerClaim 7 F R38 6 r39_6 := by
  exact mulStep 7 F r39_3 r39_3 r39_6 (encodedSized 8 4 68 0x95b78998880541e66009024e248c082a8100a034990d069546c) R38 8 3 3 6 (by decide) p39_3 p39_3 (by decide)
theorem p39_7 : PowerClaim 7 F R38 7 R39 := by
  exact mulStep 7 F r39_6 R38 R39 (encodedSized 8 4 68 0x4b3449603d4a78db429466b458230dc944ce8eec03b2045e184) R38 8 6 1 7 (by decide) p39_6 u39 (by decide)
theorem frob39 : FrobClaim 7 F 39 R39 :=
  powerStepAt 7 F R38 R39 38 39 (by decide) frob38 p39_7
def R40 : Digits := (encodedSized 8 4 69 0x10f59015abaf16121b539d823a9565279cd31b09c74688d40469)
theorem u40 : PowerClaim 7 F R39 1 R39 := powOneStep 7 _ _
def r40_2 : Digits := (encodedSized 8 4 69 0x2da6b5299044ac84a19b423433ac96e8f5596b5505803672688e)
theorem p40_2 : PowerClaim 7 F R39 2 r40_2 := by
  exact mulStep 7 F R39 R39 r40_2 (encodedSized 8 4 68 0x894d03db671cca026091cac53282f650cc8180a0806ce0eb181) R39 8 1 1 2 (by decide) u40 u40 (by decide)
def r40_3 : Digits := (encodedSized 8 4 69 0x2206a30cdba0090e0ac650580516d6814cb1b24a6e145028d032)
theorem p40_3 : PowerClaim 7 F R39 3 r40_3 := by
  exact mulStep 7 F r40_2 R39 r40_3 (encodedSized 8 4 68 0x695245aeb62d633248b6c95da444aa51d2e038dccd5008a8b65) R39 8 2 1 3 (by decide) p40_2 u40 (by decide)
def r40_6 : Digits := (encodedSized 8 4 69 0x2db2700446b128d5cc654eb5bc99394252d6b8ca70b26516ba26)
theorem p40_6 : PowerClaim 7 F R39 6 r40_6 := by
  exact mulStep 7 F r40_3 r40_3 r40_6 (encodedSized 8 4 68 0x8ad5185198e6c59646043300a618a58a96abb6ad690c34e085c) R39 8 3 3 6 (by decide) p40_3 p40_3 (by decide)
theorem p40_7 : PowerClaim 7 F R39 7 R40 := by
  exact mulStep 7 F r40_6 R39 R40 (encodedSized 8 4 68 0x69154e0e349d70d96032bb94ab6a8dbac5a9c89c0e615283353) R39 8 6 1 7 (by decide) p40_6 u40 (by decide)
theorem frob40 : FrobClaim 7 F 40 R40 :=
  powerStepAt 7 F R39 R40 39 40 (by decide) frob39 p40_7
def R41 : Digits := (encodedSized 8 4 68 0x241af0b8db76cccd6e5616b60a61a5db6c56c33658282b558e4)
theorem u41 : PowerClaim 7 F R40 1 R40 := powOneStep 7 _ _
def r41_2 : Digits := (encodedSized 8 4 69 0x6d020e0880345222cb5589cce2ad892703a0c591baab894180de)
theorem p41_2 : PowerClaim 7 F R40 2 r41_2 := by
  exact mulStep 7 F R40 R40 r41_2 (encodedSized 8 4 68 0x2e18c264a81b57255a6d26d1876143db1ccc499a21ab63930b3) R40 8 1 1 2 (by decide) u41 u41 (by decide)
def r41_3 : Digits := (encodedSized 8 4 69 0x296dc65d895020e19b448b3a18e88de12b458a41c1aa42822454)
theorem p41_3 : PowerClaim 7 F R40 3 r41_3 := by
  exact mulStep 7 F r41_2 R40 r41_3 (encodedSized 8 4 68 0xcc4074562014299554a5a023d091241854c4a949928955b3583) R40 8 2 1 3 (by decide) p41_2 u41 (by decide)
def r41_6 : Digits := (encodedSized 8 4 69 0x1d292b573124b1b534d57670ad0e4cc81c0da5a0266166310011)
theorem p41_6 : PowerClaim 7 F R40 6 r41_6 := by
  exact mulStep 7 F r41_3 r41_3 r41_6 (encodedSized 8 4 68 0x8360e9aa920c61cb53b9439314c52a4842050006806668d945d) R40 8 3 3 6 (by decide) p41_3 p41_3 (by decide)
theorem p41_7 : PowerClaim 7 F R40 7 R41 := by
  exact mulStep 7 F r41_6 R40 R41 (encodedSized 8 4 68 0x292ab335351871d0de635240a99c994243a51a4828b6e2068b6) R40 8 6 1 7 (by decide) p41_6 u41 (by decide)
theorem frob41 : FrobClaim 7 F 41 R41 :=
  powerStepAt 7 F R40 R41 40 41 (by decide) frob40 p41_7
def R42 : Digits := (encodedSized 8 4 67 0x162d2b56e60eba14c10042c2ce8c469aeace1a5a98c93d85185)
theorem u42 : PowerClaim 7 F R41 1 R41 := powOneStep 7 _ _
def r42_2 : Digits := (encodedSized 8 4 69 0x33a60e384d34a4b1ba12424736c5b96974060832c66a90460466)
theorem p42_2 : PowerClaim 7 F R41 2 r42_2 := by
  exact mulStep 7 F R41 R41 r42_2 (encodedSized 8 4 66 0xda1e0e83a2a5565d4e23708ead1839975a19d04a110c16d11) R41 8 1 1 2 (by decide) u42 u42 (by decide)
def r42_3 : Digits := (encodedSized 8 4 69 0x42db45224c714c4529accbd5498255d0901a31138f60dbaf01ad)
theorem p42_3 : PowerClaim 7 F R41 3 r42_3 := by
  exact mulStep 7 F r42_2 R41 r42_3 (encodedSized 8 4 67 0xf642d042b830a07b19a9c821121b308c422776d1ea9b05e54c) R41 8 2 1 3 (by decide) p42_2 u42 (by decide)
def r42_6 : Digits := (encodedSized 8 4 67 0x71698703554496722a32816aae71e3748d48c31a2ab152410a)
theorem p42_6 : PowerClaim 7 F R41 6 r42_6 := by
  exact mulStep 7 F r42_3 r42_3 r42_6 (encodedSized 8 4 68 0x41b0a5c1b6cc4ab8de384840074c84a0216bc9c4cdc538dc433) R41 8 3 3 6 (by decide) p42_3 p42_3 (by decide)
theorem p42_7 : PowerClaim 7 F R41 7 R42 := by
  exact mulStep 7 F r42_6 R41 R42 (encodedSized 8 4 65 0x1766508a028f1aa96ebb04d83a698dc6cc46656cd8865a471) R41 8 6 1 7 (by decide) p42_6 u42 (by decide)
theorem frob42 : FrobClaim 7 F 42 R42 :=
  powerStepAt 7 F R41 R42 41 42 (by decide) frob41 p42_7
def R43 : Digits := (encodedSized 8 4 69 0x28abb912e83004c2c35a95183b2269bb59314ce0349740a5b728)
theorem u43 : PowerClaim 7 F R42 1 R42 := powOneStep 7 _ _
def r43_2 : Digits := (encodedSized 8 4 69 0x509ca0c35e51b3b442960904d7106ed700771a964c16de199d1b)
theorem p43_2 : PowerClaim 7 F R42 2 r43_2 := by
  exact mulStep 7 F R42 R42 r43_2 (encodedSized 8 3 64 0x8ca60b6284a195b180cb32495ac0b4d4d2f54d53ae413c95) R42 8 1 1 2 (by decide) u43 u43 (by decide)
def r43_3 : Digits := (encodedSized 8 4 69 0x32e88d88c576bd468cc5059246552e13aa9059144adb6676ea64)
theorem p43_3 : PowerClaim 7 F R42 3 r43_3 := by
  exact mulStep 7 F r43_2 R42 r43_3 (encodedSized 8 4 66 0x245b521e16ea8dc2bad54e1a45942a8a144081d5004cce44e6) R42 8 2 1 3 (by decide) p43_2 u43 (by decide)
def r43_6 : Digits := (encodedSized 8 4 69 0x33249ab5b03b0194ae2959a75d9631a108a423291a148a84d6da)
theorem p43_6 : PowerClaim 7 F R42 6 r43_6 := by
  exact mulStep 7 F r43_3 r43_3 r43_6 (encodedSized 8 4 68 0x56aa022ed5461252cc242112a1a3584dac1a813108d1c031ae8) R42 8 3 3 6 (by decide) p43_3 p43_3 (by decide)
theorem p43_7 : PowerClaim 7 F R42 7 R43 := by
  exact mulStep 7 F r43_6 R42 R43 (encodedSized 8 4 66 0xe592d136aa56148b1a1d540b2c5caa215ed10132902bb68d9) R42 8 6 1 7 (by decide) p43_6 u43 (by decide)
theorem frob43 : FrobClaim 7 F 43 R43 :=
  powerStepAt 7 F R42 R43 42 43 (by decide) frob42 p43_7
def R44 : Digits := (encodedSized 8 4 69 0x139a11156b485b0eb6324cb546542756c689128d86095198459e)
theorem u44 : PowerClaim 7 F R43 1 R43 := powOneStep 7 _ _
def r44_2 : Digits := (encodedSized 8 4 69 0x32562eb34a8a6929064cd1d00a8dc1dd4210d086825d23b95a0a)
theorem p44_2 : PowerClaim 7 F R43 2 r44_2 := by
  exact mulStep 7 F R43 R43 r44_2 (encodedSized 8 4 68 0x80a0cd18b9a385d8f50c04a615361e57597322e116c71a1069c) R43 8 1 1 2 (by decide) u44 u44 (by decide)
def r44_3 : Digits := (encodedSized 8 4 67 0xd1d50c4442320d4cbc7683529cdb34b08c4854c8b1295546a3)
theorem p44_3 : PowerClaim 7 F R43 3 r44_3 := by
  exact mulStep 7 F r44_2 R43 r44_3 (encodedSized 8 4 68 0xd0618db19916da4706b501106d9226790aa0c9a79552eb62946) R43 8 2 1 3 (by decide) p44_2 u44 (by decide)
def r44_6 : Digits := (encodedSized 8 4 69 0x1119b244aec760a6c806e37b372a0d015303137170e498add185)
theorem p44_6 : PowerClaim 7 F R43 6 r44_6 := by
  exact mulStep 7 F r44_3 r44_3 r44_6 (encodedSized 8 3 64 0x50254d769a54166846c55b8ec0555a86267655265e1b5cb6) R43 8 3 3 6 (by decide) p44_3 p44_3 (by decide)
theorem p44_7 : PowerClaim 7 F R43 7 R44 := by
  exact mulStep 7 F r44_6 R43 R44 (encodedSized 8 4 68 0x4e588444d42810641b8935806cb72e2d84955401935806b120d) R43 8 6 1 7 (by decide) p44_6 u44 (by decide)
theorem frob44 : FrobClaim 7 F 44 R44 :=
  powerStepAt 7 F R43 R44 43 44 (by decide) frob43 p44_7
def R45 : Digits := (encodedSized 8 4 69 0x493030690375ad7674c1620a40cc891a086e14032c19099b0810)
theorem u45 : PowerClaim 7 F R44 1 R44 := powOneStep 7 _ _
def r45_2 : Digits := (encodedSized 8 4 68 0x85dbab17559ba26c0e632db22ca21814828d4520687544b432b)
theorem p45_2 : PowerClaim 7 F R44 2 r45_2 := by
  exact mulStep 7 F R44 R44 r45_2 (encodedSized 8 4 68 0x35bb252cd6420858eaa72ce67a06c926bd4a56402ea914ee254) R44 8 1 1 2 (by decide) u45 u45 (by decide)
def r45_3 : Digits := (encodedSized 8 4 69 0x4c46cf61a6d0a75a06337186eb2d28bd1574dc11da9b193592de)
theorem p45_3 : PowerClaim 7 F R44 3 r45_3 := by
  exact mulStep 7 F r45_2 R44 r45_3 (encodedSized 8 4 67 0x118b44736705910705acd8369800a1aa1696920d21258d29db4) R44 8 2 1 3 (by decide) p45_2 u45 (by decide)
def r45_6 : Digits := (encodedSized 8 4 69 0x12ea81bd89a710ca7745186ac163a816a8b240b0785a6c3868f2)
theorem p45_6 : PowerClaim 7 F R44 6 r45_6 := by
  exact mulStep 7 F r45_3 r45_3 r45_6 (encodedSized 8 4 68 0x554902808a4ad6dac60e60de04a50462a590b12a0c8253b0c82) R44 8 3 3 6 (by decide) p45_3 p45_3 (by decide)
theorem p45_7 : PowerClaim 7 F R44 7 R45 := by
  exact mulStep 7 F r45_6 R44 R45 (encodedSized 8 4 68 0x340cc2422a4d6e626b6dd1aa0d64d96c8c767980d6ab5bb00ac) R44 8 6 1 7 (by decide) p45_6 u45 (by decide)
theorem frob45 : FrobClaim 7 F 45 R45 :=
  powerStepAt 7 F R44 R45 44 45 (by decide) frob44 p45_7
def R46 : Digits := (encodedSized 8 4 69 0x4943d73da28092c4d190b449c66d6c597637427512c4a442ec4a)
theorem u46 : PowerClaim 7 F R45 1 R45 := powOneStep 7 _ _
def r46_2 : Digits := (encodedSized 8 4 69 0x56f2380116dae793886556673326c91316506c7695cb8aada662)
theorem p46_2 : PowerClaim 7 F R45 2 r46_2 := by
  exact mulStep 7 F R45 R45 r46_2 (encodedSized 8 4 68 0x4c400d51b6eab9520e5432f1cf61b099b6e814a0c6931a92294) R45 8 1 1 2 (by decide) u46 u46 (by decide)
def r46_3 : Digits := (encodedSized 8 4 69 0x6d5ac3581816cb769ad20392124473692080ca9aa094e4803116)
theorem p46_3 : PowerClaim 7 F R45 3 r46_3 := by
  exact mulStep 7 F r46_2 R45 r46_3 (encodedSized 8 4 68 0xc50bb31144f171d8c02c8b9251d7b3cda51c1734866c86d5cb5) R45 8 2 1 3 (by decide) p46_2 u46 (by decide)
def r46_6 : Digits := (encodedSized 8 4 69 0x565cc528642ea775b1bac33938c4732476405299adcae6c6b131)
theorem p46_6 : PowerClaim 7 F R45 6 r46_6 := by
  exact mulStep 7 F r46_3 r46_3 r46_6 (encodedSized 8 4 68 0x3510d44a8043b142c8d945ad76e68358e48c49e1534604ad430) R45 8 3 3 6 (by decide) p46_3 p46_3 (by decide)
theorem p46_7 : PowerClaim 7 F R45 7 R46 := by
  exact mulStep 7 F r46_6 R45 R46 (encodedSized 8 4 68 0xc4da4331e111724469d2ad05c32a280e584148b88c31a036c74) R45 8 6 1 7 (by decide) p46_6 u46 (by decide)
theorem frob46 : FrobClaim 7 F 46 R46 :=
  powerStepAt 7 F R45 R46 45 46 (by decide) frob45 p46_7
def R47 : Digits := (encodedSized 8 4 69 0x6c2b46530b3119a0823769450c14ad0d892b114d25810bd2b354)
theorem u47 : PowerClaim 7 F R46 1 R46 := powOneStep 7 _ _
def r47_2 : Digits := (encodedSized 8 4 69 0x14003828de050c9948b4082119acd980957436d5d94118c9e851)
theorem p47_2 : PowerClaim 7 F R46 2 r47_2 := by
  exact mulStep 7 F R46 R46 r47_2 (encodedSized 8 4 68 0x4ca65e2058c0dae2554688519040c28da4a5072691b8c5912e9) R46 8 1 1 2 (by decide) u47 u47 (by decide)
def r47_3 : Digits := (encodedSized 8 4 69 0x1b36c9a90b48e36b95945c520b1ed09b30ae32166d6696184b80)
theorem p47_3 : PowerClaim 7 F R46 3 r47_3 := by
  exact mulStep 7 F r47_2 R46 r47_3 (encodedSized 8 4 68 0x8f0063c496831140f4ae502126b80eba5274133b2981329db1b) R46 8 2 1 3 (by decide) p47_2 u47 (by decide)
def r47_6 : Digits := (encodedSized 8 4 69 0x4a2566530954a97505a2dc699a58c0069564681a5b4590633173)
theorem p47_6 : PowerClaim 7 F R46 6 r47_6 := by
  exact mulStep 7 F r47_3 r47_3 r47_6 (encodedSized 8 4 68 0x3ac78c40e0f38195a2a5c80002636a29bad41425ae0e9b10c5e) R46 8 3 3 6 (by decide) p47_3 p47_3 (by decide)
theorem p47_7 : PowerClaim 7 F R46 7 R47 := by
  exact mulStep 7 F r47_6 R46 R47 (encodedSized 8 4 68 0x423a482922d080579502c622ce3a195a55228c101865396934b) R46 8 6 1 7 (by decide) p47_6 u47 (by decide)
theorem frob47 : FrobClaim 7 F 47 R47 :=
  powerStepAt 7 F R46 R47 46 47 (by decide) frob46 p47_7
def R48 : Digits := (encodedSized 8 4 69 0x1d28c06d2a3b64818d0b49a5570530bb250c44c544306d469ab1)
theorem u48 : PowerClaim 7 F R47 1 R47 := powOneStep 7 _ _
def r48_2 : Digits := (encodedSized 8 4 69 0x5218da093020a81e3a9b5a0d446d21c519481c50475db60a6d44)
theorem p48_2 : PowerClaim 7 F R47 2 r48_2 := by
  exact mulStep 7 F R47 R47 r48_2 (encodedSized 8 4 68 0x36a523c54cce253093c25a30c9dc4267109679d4e8424c12d24) R47 8 1 1 2 (by decide) u48 u48 (by decide)
def r48_3 : Digits := (encodedSized 8 4 69 0x69437ae8e56181a436d3166c30ee618974563c95348b8d734270)
theorem p48_3 : PowerClaim 7 F R47 3 r48_3 := by
  exact mulStep 7 F r48_2 R47 r48_3 (encodedSized 8 4 68 0x429c60773cac2aed755967b43a3af161e9934aca8e92b7b6193) R47 8 2 1 3 (by decide) p48_2 u48 (by decide)
def r48_6 : Digits := (encodedSized 8 4 69 0x197499a829c9eb9c32200d0d62a84e6b25af1342b542ae7097ac)
theorem p48_6 : PowerClaim 7 F R47 6 r48_6 := by
  exact mulStep 7 F r48_3 r48_3 r48_6 (encodedSized 8 4 68 0x28ba842a8170d9ca9dc50b51498ca4631430d74192913d2e029) R47 8 3 3 6 (by decide) p48_3 p48_3 (by decide)
theorem p48_7 : PowerClaim 7 F R47 7 R48 := by
  exact mulStep 7 F r48_6 R47 R48 (encodedSized 8 4 68 0xdb6310b5330680b90a90ca80159525c42d45445053acc72004d) R47 8 6 1 7 (by decide) p48_6 u48 (by decide)
theorem frob48 : FrobClaim 7 F 48 R48 :=
  powerStepAt 7 F R47 R48 47 48 (by decide) frob47 p48_7
def R49 : Digits := (encodedSized 8 4 69 0x2d9c208cb1134836030202b03533b55749ce66d54824f5d2dd2b)
theorem u49 : PowerClaim 7 F R48 1 R48 := powOneStep 7 _ _
def r49_2 : Digits := (encodedSized 8 4 69 0x6c4ea18b940eca5b95ea81221370adcb69af419930c99cc194ad)
theorem p49_2 : PowerClaim 7 F R48 2 r49_2 := by
  exact mulStep 7 F R48 R48 r49_2 (encodedSized 8 4 68 0x24cd26655a05d63950080c618e416541eb8b60a812536863b91) R48 8 1 1 2 (by decide) u49 u49 (by decide)
def r49_3 : Digits := (encodedSized 8 4 69 0x40639b1b0d8006128e58412b109a696aae303758b0400ea0e2ac)
theorem p49_3 : PowerClaim 7 F R48 3 r49_3 := by
  exact mulStep 7 F r49_2 R48 r49_3 (encodedSized 8 4 68 0xd00d248de02c1a2c55013cc3191a110966557496b448638a635) R48 8 2 1 3 (by decide) p49_2 u49 (by decide)
def r49_6 : Digits := (encodedSized 8 4 69 0x17ae27476d709b58a492a18d862ec8615c6e6d21b483229707a9)
theorem p49_6 : PowerClaim 7 F R48 6 r49_6 := by
  exact mulStep 7 F r49_3 r49_3 r49_6 (encodedSized 8 4 68 0x5a5d4bc4805821e771ba961e9464e569b56396dda536d206b1d) R48 8 3 3 6 (by decide) p49_3 p49_3 (by decide)
theorem p49_7 : PowerClaim 7 F R48 7 R49 := by
  exact mulStep 7 F r49_6 R48 R49 (encodedSized 8 4 68 0x364a1acab84c89210025ad630c0059c580c564b0d4da4b4e95c) R48 8 6 1 7 (by decide) p49_6 u49 (by decide)
theorem frob49 : FrobClaim 7 F 49 R49 :=
  powerStepAt 7 F R48 R49 48 49 (by decide) frob48 p49_7
def R50 : Digits := (encodedSized 8 4 69 0x66d545334250dd1ccb3210d9971d2da30a96a59061167394585d)
theorem u50 : PowerClaim 7 F R49 1 R49 := powOneStep 7 _ _
def r50_2 : Digits := (encodedSized 8 4 69 0x2564b280a8c0872576954895b629456b415208f1a20af2872c73)
theorem p50_2 : PowerClaim 7 F R49 2 r50_2 := by
  exact mulStep 7 F R49 R49 r50_2 (encodedSized 8 4 68 0x86aa613a5cb51b3ad2520189542d862e055440a4602e219b62a) R49 8 1 1 2 (by decide) u50 u50 (by decide)
def r50_3 : Digits := (encodedSized 8 4 69 0x5da40e8c3610ba260a8c140769aa294d6c6f6329482b43450026)
theorem p50_3 : PowerClaim 7 F R49 3 r50_3 := by
  exact mulStep 7 F r50_2 R49 r50_3 (encodedSized 8 4 68 0x823915aa122b66b96398e6184e2404a8e2c5910974a8a968c81) R49 8 2 1 3 (by decide) p50_2 u50 (by decide)
def r50_6 : Digits := (encodedSized 8 4 69 0x270d072b9871274b9122962138662ed882b2dc4db44664398781)
theorem p50_6 : PowerClaim 7 F R49 6 r50_6 := by
  exact mulStep 7 F r50_3 r50_3 r50_6 (encodedSized 8 4 68 0x893600166ca570120b4e2d492d416b12065577448d4f4944950) R49 8 3 3 6 (by decide) p50_3 p50_3 (by decide)
theorem p50_7 : PowerClaim 7 F R49 7 R50 := by
  exact mulStep 7 F r50_6 R49 R50 (encodedSized 8 4 68 0x885cf26d90c346972b2b32b68ceb75da54c07240c1cf128bb64) R49 8 6 1 7 (by decide) p50_6 u50 (by decide)
theorem frob50 : FrobClaim 7 F 50 R50 :=
  powerStepAt 7 F R49 R50 49 50 (by decide) frob49 p50_7
def R51 : Digits := (encodedSized 8 4 69 0x57a29aac864cedb5559d5ecec76d14545d19cb9679a582571245)
theorem u51 : PowerClaim 7 F R50 1 R50 := powOneStep 7 _ _
def r51_2 : Digits := (encodedSized 8 4 69 0x313110d6b58edcab256aa82e38a9d3651a61179d798d9d972851)
theorem p51_2 : PowerClaim 7 F R50 2 r51_2 := by
  exact mulStep 7 F R50 R50 r51_2 (encodedSized 8 4 68 0x3260ca7287890ceaa4b582d474951ac20d8c83556698a9a0511) R50 8 1 1 2 (by decide) u51 u51 (by decide)
def r51_3 : Digits := (encodedSized 8 4 68 0x444cc0d20a80a2e78ba2e01b16435e4cb2655280c69a1065088)
theorem p51_3 : PowerClaim 7 F R50 3 r51_3 := by
  exact mulStep 7 F r51_2 R50 r51_3 (encodedSized 8 4 68 0x81d7728f3d7153370a594c508e908924271342968245eb5e26c) R50 8 2 1 3 (by decide) p51_2 u51 (by decide)
def r51_6 : Digits := (encodedSized 8 4 69 0x5b52d42693333c1e2681719ae77451600bd5a36174b568b2c390)
theorem p51_6 : PowerClaim 7 F R50 6 r51_6 := by
  exact mulStep 7 F r51_3 r51_3 r51_6 (encodedSized 8 4 66 0x22a1231dc65864794525384193236420580808cda61b315d20) R50 8 3 3 6 (by decide) p51_3 p51_3 (by decide)
theorem p51_7 : PowerClaim 7 F R50 7 R51 := by
  exact mulStep 7 F r51_6 R50 R51 (encodedSized 8 4 68 0x4905b6865aaa4ca18a214a520545a0574586313240c6e1b28c3) R50 8 6 1 7 (by decide) p51_6 u51 (by decide)
theorem frob51 : FrobClaim 7 F 51 R51 :=
  powerStepAt 7 F R50 R51 50 51 (by decide) frob50 p51_7
def R52 : Digits := (encodedSized 8 4 69 0x1259003c2aa8e2439aa42092e6d6216a6ad5e15bd262128b3358)
theorem u52 : PowerClaim 7 F R51 1 R51 := powOneStep 7 _ _
def r52_2 : Digits := (encodedSized 8 4 69 0x329d5a1a69303588364a5b50871c0e602cc0075cc89cf068cd71)
theorem p52_2 : PowerClaim 7 F R51 2 r52_2 := by
  exact mulStep 7 F R51 R51 r52_2 (encodedSized 8 4 68 0x822a213932f2cde229c1a59ac615499214e470c81b950500341) R51 8 1 1 2 (by decide) u52 u52 (by decide)
def r52_3 : Digits := (encodedSized 8 4 69 0x42268de9ae1669144c9360d3609c26e41ac0b74e644449d22c16)
theorem p52_3 : PowerClaim 7 F R51 3 r52_3 := by
  exact mulStep 7 F r52_2 R51 r52_3 (encodedSized 8 4 68 0x2cd42409a41ca58644b3049ba64cb462009e3a268b348445622) R51 8 2 1 3 (by decide) p52_2 u52 (by decide)
def r52_6 : Digits := (encodedSized 8 4 69 0x16452e8053a5ec5b4a4786d76b424e5ceb459b02114a33d0a960)
theorem p52_6 : PowerClaim 7 F R51 6 r52_6 := by
  exact mulStep 7 F r52_3 r52_3 r52_6 (encodedSized 8 4 68 0x40320ab60ac0d320b24d6188654560aaa474050c4936968b6ed) R51 8 3 3 6 (by decide) p52_3 p52_3 (by decide)
theorem p52_7 : PowerClaim 7 F R51 7 R52 := by
  exact mulStep 7 F r52_6 R51 R52 (encodedSized 8 4 68 0xb4a093bb055811b75164a44db325342aa196a80793410812b08) R51 8 6 1 7 (by decide) p52_6 u52 (by decide)
theorem frob52 : FrobClaim 7 F 52 R52 :=
  powerStepAt 7 F R51 R52 51 52 (by decide) frob51 p52_7
def R53 : Digits := (encodedSized 8 4 68 0x7334a6d29c058ebd53daa72226cbadb4a26e48c0dab9305b722)
theorem u53 : PowerClaim 7 F R52 1 R52 := powOneStep 7 _ _
def r53_2 : Digits := (encodedSized 8 4 69 0x6a9109e6296d57b0210d3258212a8d672964e2e1b18626493a5d)
theorem p53_2 : PowerClaim 7 F R52 2 r53_2 := by
  exact mulStep 7 F R52 R52 r53_2 (encodedSized 8 4 68 0x3450d42615917012990ca91e776a6d3b3856a801360a5d4b52b) R52 8 1 1 2 (by decide) u53 u53 (by decide)
def r53_3 : Digits := (encodedSized 8 4 69 0x6d8b38830d7238a4a56d43a4bc68ca53812dd05b35dd9e4a2969)
theorem p53_3 : PowerClaim 7 F R52 3 r53_3 := by
  exact mulStep 7 F r53_2 R52 r53_3 (encodedSized 8 4 68 0xc73832d20cf6091473c9e065a2651822a6043b2041413d29cea) R52 8 2 1 3 (by decide) p53_2 u53 (by decide)
def r53_6 : Digits := (encodedSized 8 4 69 0x142d34dcd50955492630026f315b66318a274296229126501913)
theorem p53_6 : PowerClaim 7 F R52 6 r53_6 := by
  exact mulStep 7 F r53_3 r53_3 r53_6 (encodedSized 8 4 68 0x344483d523005b0a335a0274a01453c2375bd953a22cb684af4) R52 8 3 3 6 (by decide) p53_3 p53_3 (by decide)
theorem p53_7 : PowerClaim 7 F R52 7 R53 := by
  exact mulStep 7 F r53_6 R52 R53 (encodedSized 8 4 68 0x39dcd350e793682565609028ac6a355b26ea120c05482a7226c) R52 8 6 1 7 (by decide) p53_6 u53 (by decide)
theorem frob53 : FrobClaim 7 F 53 R53 :=
  powerStepAt 7 F R52 R53 52 53 (by decide) frob52 p53_7
def R54 : Digits := (encodedSized 8 4 69 0x516c295b632063a96b6d46091305706d31c9c8e830ec6ba66c28)
theorem u54 : PowerClaim 7 F R53 1 R53 := powOneStep 7 _ _
def r54_2 : Digits := (encodedSized 8 4 69 0x62e304514dd884eda416b02ee5762157094f629e62881bc4c1a5)
theorem p54_2 : PowerClaim 7 F R53 2 r54_2 := by
  exact mulStep 7 F R53 R53 r54_2 (encodedSized 8 4 66 0x1230c45800b88dac149d6c27167299580a60d842e51605b84a) R53 8 1 1 2 (by decide) u54 u54 (by decide)
def r54_3 : Digits := (encodedSized 8 4 69 0x328b3b13752710764b08c08656dcc50b7222846e4732a22d40e2)
theorem p54_3 : PowerClaim 7 F R53 3 r54_3 := by
  exact mulStep 7 F r54_2 R53 r54_3 (encodedSized 8 4 67 0x123953a46b2485835b5a100b00942187625b7190a58da4a8225) R53 8 2 1 3 (by decide) p54_2 u54 (by decide)
def r54_6 : Digits := (encodedSized 8 4 69 0x2a0565ab828e6b768f181d955c25b54634ce8ac441ec5019a0dc)
theorem p54_6 : PowerClaim 7 F R53 6 r54_6 := by
  exact mulStep 7 F r54_3 r54_3 r54_6 (encodedSized 8 4 68 0x570018242871135b24684290866d0971389464926dd9b5a14d0) R53 8 3 3 6 (by decide) p54_3 p54_3 (by decide)
theorem p54_7 : PowerClaim 7 F R53 7 R54 := by
  exact mulStep 7 F r54_6 R53 R54 (encodedSized 8 4 67 0x1b56ddd319a3b087a39acc189a1b336e205e02594884c02e865) R53 8 6 1 7 (by decide) p54_6 u54 (by decide)
theorem frob54 : FrobClaim 7 F 54 R54 :=
  powerStepAt 7 F R53 R54 53 54 (by decide) frob53 p54_7
def R55 : Digits := (encodedSized 8 4 69 0x14c66540cab04a1522b3b1325b129609688d9d9dc8adae8c581e)
theorem u55 : PowerClaim 7 F R54 1 R54 := powOneStep 7 _ _
def r55_2 : Digits := (encodedSized 8 4 69 0x45082c9a8da5aab086dd25652c4a65275c99ab3519421b7856c1)
theorem p55_2 : PowerClaim 7 F R54 2 r55_2 := by
  exact mulStep 7 F R54 R54 r55_2 (encodedSized 8 4 68 0x94024d40c8443a0a938229812e98242d1db1213cb319c625662) R54 8 1 1 2 (by decide) u55 u55 (by decide)
def r55_3 : Digits := (encodedSized 8 4 69 0x2b20d76d580b521cb440e47530c5472b6a8691a84c1d9045036e)
theorem p55_3 : PowerClaim 7 F R54 3 r55_3 := by
  exact mulStep 7 F r55_2 R54 r55_3 (encodedSized 8 4 68 0xc134122b2db3b8bd9c6ed390db380ed30b9dc94a8b56589401d) R54 8 2 1 3 (by decide) p55_2 u55 (by decide)
def r55_6 : Digits := (encodedSized 8 4 69 0x5a94bb12ce18132b39d00a23558a08d5920cdcc999b41e80c95c)
theorem p55_6 : PowerClaim 7 F R54 6 r55_6 := by
  exact mulStep 7 F r55_3 r55_3 r55_6 (encodedSized 8 4 68 0x9123a1604a618c14ec36cd4c80271d42ab0dd7303688dcd8b9e) R54 8 3 3 6 (by decide) p55_3 p55_3 (by decide)
theorem p55_7 : PowerClaim 7 F R54 7 R55 := by
  exact mulStep 7 F r55_6 R54 R55 (encodedSized 8 4 68 0x8a69a163384a8e32cb05922e1901608835307a19ad0269a0325) R54 8 6 1 7 (by decide) p55_6 u55 (by decide)
theorem frob55 : FrobClaim 7 F 55 R55 :=
  powerStepAt 7 F R54 R55 54 55 (by decide) frob54 p55_7
def R56 : Digits := (encodedSized 8 4 69 0x579a16ca70c2c561c93d4450e5194e38b04a0645506ca41436a4)
theorem u56 : PowerClaim 7 F R55 1 R55 := powOneStep 7 _ _
def r56_2 : Digits := (encodedSized 8 4 69 0x40a92eeaf282440d95a62005ed030c5643d9a4246c0172052c92)
theorem p56_2 : PowerClaim 7 F R55 2 r56_2 := by
  exact mulStep 7 F R55 R55 r56_2 (encodedSized 8 4 68 0x2352f10a6533b62242b5e74e281475c9559434b200371996832) R55 8 1 1 2 (by decide) u56 u56 (by decide)
def r56_3 : Digits := (encodedSized 8 4 69 0x4b8856965422ed084d5a8d050c022cd51e0b20ac32850bb86462)
theorem p56_3 : PowerClaim 7 F R55 3 r56_3 := by
  exact mulStep 7 F r56_2 R55 r56_3 (encodedSized 8 4 68 0x993589299240119c628104452602042ea60d106898ad2aae391) R55 8 2 1 3 (by decide) p56_2 u56 (by decide)
def r56_6 : Digits := (encodedSized 8 4 68 0xb66098a85a2d6935068c1809d7368b2817b65b2b6a71d56e761)
theorem p56_6 : PowerClaim 7 F R55 6 r56_6 := by
  exact mulStep 7 F r56_3 r56_3 r56_6 (encodedSized 8 4 68 0x5021340d52e0496b9c66bc303191ad7b4d01636ae52900c8331) R55 8 3 3 6 (by decide) p56_3 p56_3 (by decide)
theorem p56_7 : PowerClaim 7 F R55 7 R56 := by
  exact mulStep 7 F r56_6 R55 R56 (encodedSized 8 4 67 0x1519b0355b822e13315328f3281c4b64315239259a1aec56513) R55 8 6 1 7 (by decide) p56_6 u56 (by decide)
theorem frob56 : FrobClaim 7 F 56 R56 :=
  powerStepAt 7 F R55 R56 55 56 (by decide) frob55 p56_7
def R57 : Digits := (encodedSized 8 4 69 0x382b9a0a4150d4b2b030907767295904adac2c18ad98f20eb022)
theorem u57 : PowerClaim 7 F R56 1 R56 := powOneStep 7 _ _
def r57_2 : Digits := (encodedSized 8 4 69 0x64d9b2e99bcf3558344d60921af569a5a60c8a92220da290b896)
theorem p57_2 : PowerClaim 7 F R56 2 r57_2 := by
  exact mulStep 7 F R56 R56 r57_2 (encodedSized 8 4 68 0x8269a58103a53a93114e20e2d9271e6f50715a20b1448506429) R56 8 1 1 2 (by decide) u57 u57 (by decide)
def r57_3 : Digits := (encodedSized 8 4 69 0x54ca251ab12ec8346b145b78247622272e6e16ec534ca1218506)
theorem p57_3 : PowerClaim 7 F R56 3 r57_3 := by
  exact mulStep 7 F r57_2 R56 r57_3 (encodedSized 8 4 68 0x5a6d96919432d82b1321d79572d35017111139e6ccb8122b666) R56 8 2 1 3 (by decide) p57_2 u57 (by decide)
def r57_6 : Digits := (encodedSized 8 4 69 0x606d1ad16470468aab40d9440aa3382311692105a6605a0b00c5)
theorem p57_6 : PowerClaim 7 F R56 6 r57_6 := by
  exact mulStep 7 F r57_3 r57_3 r57_6 (encodedSized 8 4 68 0x91345e370d9e3544c8915a52ca366c31c463853316932b40191) R56 8 3 3 6 (by decide) p57_3 p57_3 (by decide)
theorem p57_7 : PowerClaim 7 F R56 7 R57 := by
  exact mulStep 7 F r57_6 R56 R57 (encodedSized 8 4 68 0x4c582e76904cc764b302471259b30a1ae85942dd1d70422958e) R56 8 6 1 7 (by decide) p57_6 u57 (by decide)
theorem frob57 : FrobClaim 7 F 57 R57 :=
  powerStepAt 7 F R56 R57 56 57 (by decide) frob56 p57_7
def R58 : Digits := (encodedSized 8 4 69 0x27a9b75db44c912415b829d95273a71205b656e33ac8a6461985)
theorem u58 : PowerClaim 7 F R57 1 R57 := powOneStep 7 _ _
def r58_2 : Digits := (encodedSized 8 4 69 0x38509316d26845b404b7a88acae43ac49ca9c853c9ed42d40ccd)
theorem p58_2 : PowerClaim 7 F R57 2 r58_2 := by
  exact mulStep 7 F R57 R57 r58_2 (encodedSized 8 4 68 0x48014224a488a58cf0bab4a1c06c7314a65451348d80ed8b052) R57 8 1 1 2 (by decide) u58 u58 (by decide)
def r58_3 : Digits := (encodedSized 8 4 69 0x3862b2d2954cc7319ac0a84e998924b2432ca3120f4d064b5aab)
theorem p58_3 : PowerClaim 7 F R57 3 r58_3 := by
  exact mulStep 7 F r58_2 R57 r58_3 (encodedSized 8 4 68 0x49c159454c356f6b61462115a9555d59e45c5113307694e4a08) R57 8 2 1 3 (by decide) p58_2 u58 (by decide)
def r58_6 : Digits := (encodedSized 8 4 69 0x5da36d3754908d6602b175cf48192e3a0964e518da8c1c896413)
theorem p58_6 : PowerClaim 7 F R57 6 r58_6 := by
  exact mulStep 7 F r58_3 r58_3 r58_6 (encodedSized 8 4 68 0x4b65118ab49602455e9034aba268160c6c64a36766ac0b745a2) R57 8 3 3 6 (by decide) p58_3 p58_3 (by decide)
theorem p58_7 : PowerClaim 7 F R57 7 R58 := by
  exact mulStep 7 F r58_6 R57 R58 (encodedSized 8 4 68 0x3853a31633803211b05aeda0c0b18e02962d59654e0dbda5db5) R57 8 6 1 7 (by decide) p58_6 u58 (by decide)
theorem frob58 : FrobClaim 7 F 58 R58 :=
  powerStepAt 7 F R57 R58 57 58 (by decide) frob57 p58_7
def R59 : Digits := (encodedSized 8 4 69 0x1961399b98610a15202ce6184841a8476d00542969d2b5a438b2)
theorem u59 : PowerClaim 7 F R58 1 R58 := powOneStep 7 _ _
def r59_2 : Digits := (encodedSized 8 4 68 0x30c0f6781d452aeccb72153604833101390cdb5aea93576328e)
theorem p59_2 : PowerClaim 7 F R58 2 r59_2 := by
  exact mulStep 7 F R58 R58 r59_2 (encodedSized 8 4 68 0x8e999ca70a444c6d44386a32705ad429145aa328a2d156e079c) R58 8 1 1 2 (by decide) u59 u59 (by decide)
def r59_3 : Digits := (encodedSized 8 4 69 0x401ec0b11d4e8ace116198d71413c722e8a60b8159938841a59d)
theorem p59_3 : PowerClaim 7 F R58 3 r59_3 := by
  exact mulStep 7 F r59_2 R58 r59_3 (encodedSized 8 4 67 0x98c84c5c42102aa75b99058d6e57256176327081dc8d8f154e) R58 8 2 1 3 (by decide) p59_2 u59 (by decide)
def r59_6 : Digits := (encodedSized 8 4 69 0x3374a4e3512b04a8199d35803092d53c021122a41a2600910555)
theorem p59_6 : PowerClaim 7 F R58 6 r59_6 := by
  exact mulStep 7 F r59_3 r59_3 r59_6 (encodedSized 8 4 68 0x5990463206dc87045eaf063472ed6bd1095e7864c5683223262) R58 8 3 3 6 (by decide) p59_3 p59_3 (by decide)
theorem p59_7 : PowerClaim 7 F R58 7 R59 := by
  exact mulStep 7 F r59_6 R58 R59 (encodedSized 8 4 68 0xc59d9272d99c82604d78cb0c2a8383635010a05a4a455a9ad6b) R58 8 6 1 7 (by decide) p59_6 u59 (by decide)
theorem frob59 : FrobClaim 7 F 59 R59 :=
  powerStepAt 7 F R58 R59 58 59 (by decide) frob58 p59_7
def R60 : Digits := (encodedSized 8 4 69 0x5cac846ac434260382ba5ecdb709cd36a55a4a9aa43810d03259)
theorem u60 : PowerClaim 7 F R59 1 R59 := powOneStep 7 _ _
def r60_2 : Digits := (encodedSized 8 4 69 0x35b3576ba4b23146885b9c86c366444ab0d2654e0c9ad3903371)
theorem p60_2 : PowerClaim 7 F R59 2 r60_2 := by
  exact mulStep 7 F R59 R59 r60_2 (encodedSized 8 4 68 0x334d7325c7226265a2b24a13d08ce1848b6ad1e892b01c9c689) R59 8 1 1 2 (by decide) u60 u60 (by decide)
def r60_3 : Digits := (encodedSized 8 4 69 0x2ab1c2c72285ed0a51086ab532642a94e17b5ceb0012b116845e)
theorem p60_3 : PowerClaim 7 F R59 3 r60_3 := by
  exact mulStep 7 F r60_2 R59 r60_3 (encodedSized 8 4 68 0x6930d8b10a882307514c6cd698d0844997854a02d61868d0341) R59 8 2 1 3 (by decide) p60_2 u60 (by decide)
def r60_6 : Digits := (encodedSized 8 4 69 0x2a66b3366b2a808a75cd4b12916059b95038c596c30d5485071d)
theorem p60_6 : PowerClaim 7 F R59 6 r60_6 := by
  exact mulStep 7 F r60_3 r60_3 r60_6 (encodedSized 8 4 68 0x9091b584d29931dcc834e0894854746086d80c475e1290cb031) R59 8 3 3 6 (by decide) p60_3 p60_3 (by decide)
theorem p60_7 : PowerClaim 7 F R59 7 R60 := by
  exact mulStep 7 F r60_6 R59 R60 (encodedSized 8 4 68 0x559b2e4563196115204261aacc48848d10b5123573a0c8cac9b) R59 8 6 1 7 (by decide) p60_6 u60 (by decide)
theorem frob60 : FrobClaim 7 F 60 R60 :=
  powerStepAt 7 F R59 R60 59 60 (by decide) frob59 p60_7
def R61 : Digits := (encodedSized 8 4 69 0x23a590e76a433d246ca71c655d216ab59b5aeb3151a3365551b1)
theorem u61 : PowerClaim 7 F R60 1 R60 := powOneStep 7 _ _
def r61_2 : Digits := (encodedSized 8 4 69 0x490b196a24950934a9926a19ac557b2a20d9281b2a56d5265a10)
theorem p61_2 : PowerClaim 7 F R60 2 r61_2 := by
  exact mulStep 7 F R60 R60 r61_2 (encodedSized 8 4 68 0x8a6b7572194eda98eccb565a85405b2f1d620a6aa322379c055) R60 8 1 1 2 (by decide) u61 u61 (by decide)
def r61_3 : Digits := (encodedSized 8 4 69 0x3d0e2cd1a6841c7165cb36c66b8008842b51b2d5a22929b3334b)
theorem p61_3 : PowerClaim 7 F R60 3 r61_3 := by
  exact mulStep 7 F r61_2 R60 r61_3 (encodedSized 8 4 68 0xda02366e0d880510d602d85eac2c9425488c012133a9c4d8ade) R60 8 2 1 3 (by decide) p61_2 u61 (by decide)
def r61_6 : Digits := (encodedSized 8 4 69 0x20e5a1018434a0ab521346d20a2c4e349d4ebc8c62b981d35566)
theorem p61_6 : PowerClaim 7 F R60 6 r61_6 := by
  exact mulStep 7 F r61_3 r61_3 r61_6 (encodedSized 8 4 68 0x41ed5b883472c447233a86620d23513993667808eaa83045c69) R60 8 3 3 6 (by decide) p61_3 p61_3 (by decide)
theorem p61_7 : PowerClaim 7 F R60 7 R61 := by
  exact mulStep 7 F r61_6 R60 R61 (encodedSized 8 4 68 0x601ba2a66232a5e22bc519167a2c49c24952b9bba86e90061a4) R60 8 6 1 7 (by decide) p61_6 u61 (by decide)
theorem frob61 : FrobClaim 7 F 61 R61 :=
  powerStepAt 7 F R60 R61 60 61 (by decide) frob60 p61_7
def R62 : Digits := (encodedSized 8 4 69 0x12802dc27548b58c54549408ad8459606501d4c9790cc5cd2bae)
theorem u62 : PowerClaim 7 F R61 1 R61 := powOneStep 7 _ _
def r62_2 : Digits := (encodedSized 8 4 69 0x2a4d51441bab5db3330c96014d6518d2d821398652048919a4cb)
theorem p62_2 : PowerClaim 7 F R61 2 r62_2 := by
  exact mulStep 7 F R61 R61 r62_2 (encodedSized 8 4 68 0x88828c8d8462558d5c0e275e953cccb336f66e9da264d39ed44) R61 8 1 1 2 (by decide) u62 u62 (by decide)
def r62_3 : Digits := (encodedSized 8 4 69 0x11a4c5532ec31a23b6370558d32361575e095d6e7b66b5670319)
theorem p62_3 : PowerClaim 7 F R61 3 r62_3 := by
  exact mulStep 7 F r62_2 R61 r62_3 (encodedSized 8 4 68 0x8e8ccac11b4b19cad048e16c4f500601e38d2de9024cc0ee8d3) R61 8 2 1 3 (by decide) p62_2 u62 (by decide)
def r62_6 : Digits := (encodedSized 8 4 69 0x468e09dd83790d1e912a42699131ce902dc6044b105c92563a6e)
theorem p62_6 : PowerClaim 7 F R61 6 r62_6 := by
  exact mulStep 7 F r62_3 r62_3 r62_6 (encodedSized 8 4 68 0x2d9b69594a366a6631cac62022a6ae2ab0cc92d8f339c90a223) R61 8 3 3 6 (by decide) p62_3 p62_3 (by decide)
theorem p62_7 : PowerClaim 7 F R61 7 R62 := by
  exact mulStep 7 F r62_6 R61 R62 (encodedSized 8 4 68 0x39d80dcf2912622d9ccdd2f0a23c03ca60b475e906cde0a0628) R61 8 6 1 7 (by decide) p62_6 u62 (by decide)
theorem frob62 : FrobClaim 7 F 62 R62 :=
  powerStepAt 7 F R61 R62 61 62 (by decide) frob61 p62_7
def R63 : Digits := (encodedSized 8 4 69 0x564aa0806ecd04938a667502a31000d29140dd6b680cf3885d0a)
theorem u63 : PowerClaim 7 F R62 1 R62 := powOneStep 7 _ _
def r63_2 : Digits := (encodedSized 8 4 69 0x37b5cd93ad46455635917465e85c5621744cc389b6ea0dacb172)
theorem p63_2 : PowerClaim 7 F R62 2 r63_2 := by
  exact mulStep 7 F R62 R62 r63_2 (encodedSized 8 4 68 0x350088da8d1e35375481bb821998300b3b3114ec402dc2ce28a) R62 8 1 1 2 (by decide) u63 u63 (by decide)
def r63_3 : Digits := (encodedSized 8 4 69 0x1cb60681b05091916c49b4041d3199903295bc820591ae6d5329)
theorem p63_3 : PowerClaim 7 F R62 3 r63_3 := by
  exact mulStep 7 F r63_2 R62 r63_3 (encodedSized 8 4 68 0x67634354a24852da69a021a0a4858068dc2501e202b4a3930c6) R62 8 2 1 3 (by decide) p63_2 u63 (by decide)
def r63_6 : Digits := (encodedSized 8 4 69 0x233678e014b0b1a855c50c05066a0354b10db6c1d681412de42d)
theorem p63_6 : PowerClaim 7 F R62 6 r63_6 := by
  exact mulStep 7 F r63_3 r63_3 r63_6 (encodedSized 8 4 68 0x26559c34aa50275c426dad7232c94d243571363b1e90161a2f1) R62 8 3 3 6 (by decide) p63_3 p63_3 (by decide)
theorem p63_7 : PowerClaim 7 F R62 7 R63 := by
  exact mulStep 7 F r63_6 R62 R63 (encodedSized 8 4 68 0x483c1b975c84213951b5332280b3acada56e551c50060726520) R62 8 6 1 7 (by decide) p63_6 u63 (by decide)
theorem frob63 : FrobClaim 7 F 63 R63 :=
  powerStepAt 7 F R62 R63 62 63 (by decide) frob62 p63_7
def R64 : Digits := (encodedSized 8 4 69 0x2ae9ccd73105cb833685739aca14d418e414a935a73b1931ac6e)
theorem u64 : PowerClaim 7 F R63 1 R63 := powOneStep 7 _ _
def r64_2 : Digits := (encodedSized 8 4 69 0x3ced35e9a5cdd5704294f578aa33396db2ced61a908272cda642)
theorem p64_2 : PowerClaim 7 F R63 2 r64_2 := by
  exact mulStep 7 F R63 R63 r64_2 (encodedSized 8 4 68 0x81aaee0d649e4aa12e765d0e11d7a9cb0af6081714875a6c8ab) R63 8 1 1 2 (by decide) u64 u64 (by decide)
def r64_3 : Digits := (encodedSized 8 4 69 0x591098c08879c3b192235a71a909d6bd8042d69819c6e4224c6d)
theorem p64_3 : PowerClaim 7 F R63 3 r64_3 := by
  exact mulStep 7 F r64_2 R63 r64_3 (encodedSized 8 4 68 0x222c04112b686da13198eb6d72ecc9cee76164cb700b582391a) R63 8 2 1 3 (by decide) p64_2 u64 (by decide)
def r64_6 : Digits := (encodedSized 8 4 69 0x497360d94c78561b35cb43b8002036649400e782b0c59070c756)
theorem p64_6 : PowerClaim 7 F R63 6 r64_6 := by
  exact mulStep 7 F r64_3 r64_3 r64_6 (encodedSized 8 4 68 0x8c3c4bc8ac4a65d240d4241372939178255430e975204bac79c) R63 8 3 3 6 (by decide) p64_3 p64_3 (by decide)
theorem p64_7 : PowerClaim 7 F R63 7 R64 := by
  exact mulStep 7 F r64_6 R63 R64 (encodedSized 8 4 68 0xc713a6cf462d47389dc493030494f2c1e86d2e9511c8a40110a) R63 8 6 1 7 (by decide) p64_6 u64 (by decide)
theorem frob64 : FrobClaim 7 F 64 R64 :=
  powerStepAt 7 F R63 R64 63 64 (by decide) frob63 p64_7
def R65 : Digits := (encodedSized 8 4 69 0x674e62e8654ab40a395466305748308664309c6c186419b52c71)
theorem u65 : PowerClaim 7 F R64 1 R64 := powOneStep 7 _ _
def r65_2 : Digits := (encodedSized 8 4 68 0x7a9c685b0945d80d80d0c36269d79936bcda4346b429120d562)
theorem p65_2 : PowerClaim 7 F R64 2 r65_2 := by
  exact mulStep 7 F R64 R64 r65_2 (encodedSized 8 4 68 0x92da89162c5ba8b99d24348691bd05a10942863b290f20960a2) R64 8 1 1 2 (by decide) u65 u65 (by decide)
def r65_3 : Digits := (encodedSized 8 4 69 0x675e398a11653d1a224a359800cca20ba526e89830d7a1ac9a65)
theorem p65_3 : PowerClaim 7 F R64 3 r65_3 := by
  exact mulStep 7 F r65_2 R64 r65_3 (encodedSized 8 4 67 0x19e140a10cb5372cf56026ca9826196b48132938abc83706498) R64 8 2 1 3 (by decide) p65_2 u65 (by decide)
def r65_6 : Digits := (encodedSized 8 4 69 0x21aac93b76b726a1300b26a366e296510199bacb2ea940a9d296)
theorem p65_6 : PowerClaim 7 F R64 6 r65_6 := by
  exact mulStep 7 F r65_3 r65_3 r65_6 (encodedSized 8 4 68 0x3044cad254540203237aac6413244b2d50c23a4d93994116094) R64 8 3 3 6 (by decide) p65_3 p65_3 (by decide)
theorem p65_7 : PowerClaim 7 F R64 7 R65 := by
  exact mulStep 7 F r65_6 R64 R65 (encodedSized 8 4 68 0x86b9b42f204b652290d89b9d3201546c9786cd30b38198c0768) R64 8 6 1 7 (by decide) p65_6 u65 (by decide)
theorem frob65 : FrobClaim 7 F 65 R65 :=
  powerStepAt 7 F R64 R65 64 65 (by decide) frob64 p65_7
def R66 : Digits := (encodedSized 8 4 68 0x44ed25b483286ad22aa2ec9b0613a43631100f05a62cda51510)
theorem u66 : PowerClaim 7 F R65 1 R65 := powOneStep 7 _ _
def r66_2 : Digits := (encodedSized 8 4 69 0x1adb8e58d28db001ae980592eb596a821d19bcf6762b7402a553)
theorem p66_2 : PowerClaim 7 F R65 2 r66_2 := by
  exact mulStep 7 F R65 R65 r66_2 (encodedSized 8 4 68 0x30154150ace204318e58546341696cbad5a18d8432589625d54) R65 8 1 1 2 (by decide) u66 u66 (by decide)
def r66_3 : Digits := (encodedSized 8 4 68 0x87321966ea264d24f17a69b025554c3b0700a35b65346b15615)
theorem p66_3 : PowerClaim 7 F R65 3 r66_3 := by
  exact mulStep 7 F r66_2 R65 r66_3 (encodedSized 8 4 68 0xcb44189aada9b2c8035181adb12b110e0a1a602b2352d080384) R65 8 2 1 3 (by decide) p66_2 u66 (by decide)
def r66_6 : Digits := (encodedSized 8 4 69 0x448b40a4d613531003607006c570660b5d95a1227189aec99445)
theorem p66_6 : PowerClaim 7 F R65 6 r66_6 := by
  exact mulStep 7 F r66_3 r66_3 r66_6 (encodedSized 8 4 66 0x10d14d63ac4aa1668c2b79e0ecd21cab3245143602a6054c72) R65 8 3 3 6 (by decide) p66_3 p66_3 (by decide)
theorem p66_7 : PowerClaim 7 F R65 7 R66 := by
  exact mulStep 7 F r66_6 R65 R66 (encodedSized 8 4 68 0x7754667b662c46281ed5eb89414ba62a086acf42f6516542c8c) R65 8 6 1 7 (by decide) p66_6 u66 (by decide)
theorem frob66 : FrobClaim 7 F 66 R66 :=
  powerStepAt 7 F R65 R66 65 66 (by decide) frob65 p66_7
def R67 : Digits := (encodedSized 8 4 69 0x165c9958844284a9642570ceac4e155a0a87236a6b4c1c110344)
theorem u67 : PowerClaim 7 F R66 1 R66 := powOneStep 7 _ _
def r67_2 : Digits := (encodedSized 8 4 69 0x20a172d4e991c7118b3418dac3b09ab1593b411031c01e4e3469)
theorem p67_2 : PowerClaim 7 F R66 2 r67_2 := by
  exact mulStep 7 F R66 R66 r67_2 (encodedSized 8 4 66 0x2244a16591434356c55dd230ebc6d3036a408814807126c8c2) R66 8 1 1 2 (by decide) u67 u67 (by decide)
def r67_3 : Digits := (encodedSized 8 4 69 0x40f26d872648bb508980a40dd34e8cc3412b5510245d5dac192a)
theorem p67_3 : PowerClaim 7 F R66 3 r67_3 := by
  exact mulStep 7 F r67_2 R66 r67_3 (encodedSized 8 4 67 0x10483109ed95c5a4092c01857a292c4e0965972a8a714526344) R66 8 2 1 3 (by decide) p67_2 u67 (by decide)
def r67_6 : Digits := (encodedSized 8 4 68 0x86a556a89a1466dc9124b6b681ad81362b248e240421016d173)
theorem p67_6 : PowerClaim 7 F R66 6 r67_6 := by
  exact mulStep 7 F r67_3 r67_3 r67_6 (encodedSized 8 4 68 0x5b6360d0e7ad6b6d121a0c61193672cdd1a2514961364d7549d) R66 8 3 3 6 (by decide) p67_3 p67_3 (by decide)
theorem p67_7 : PowerClaim 7 F R66 7 R67 := by
  exact mulStep 7 F r67_6 R66 R67 (encodedSized 8 4 66 0xa6e87734b45b14e488cc00b893742e10e614658d72934a1a1) R66 8 6 1 7 (by decide) p67_6 u67 (by decide)
theorem frob67 : FrobClaim 7 F 67 R67 :=
  powerStepAt 7 F R66 R67 66 67 (by decide) frob66 p67_7
def R68 : Digits := (encodedSized 8 4 69 0x491420ed9aa32b52a4a3b16dc3335b6333c5558baa66f031b92d)
theorem u68 : PowerClaim 7 F R67 1 R67 := powOneStep 7 _ _
def r68_2 : Digits := (encodedSized 8 4 68 0xb8b515d205b2a9c200ada59851039a25362b802a89b18904591)
theorem p68_2 : PowerClaim 7 F R67 2 r68_2 := by
  exact mulStep 7 F R67 R67 r68_2 (encodedSized 8 4 68 0x2b4783b8d22b686ac448c3acd140da98ea96741b03365d19805) R67 8 1 1 2 (by decide) u68 u68 (by decide)
def r68_3 : Digits := (encodedSized 8 4 69 0x590904b4aa60848a7a1c8eb1518d7ae6a398627550e4c1d1d2c3)
theorem p68_3 : PowerClaim 7 F R67 3 r68_3 := by
  exact mulStep 7 F r68_2 R67 r68_3 (encodedSized 8 4 67 0x14861388dd8e018870166c6eca2a4b5768120f660c18466070d) R67 8 2 1 3 (by decide) p68_2 u68 (by decide)
def r68_6 : Digits := (encodedSized 8 4 69 0x38731b3898d238a8951183609760063356331858ad042a11cd9b)
theorem p68_6 : PowerClaim 7 F R67 6 r68_6 := by
  exact mulStep 7 F r68_3 r68_3 r68_6 (encodedSized 8 4 68 0x8c0c7240b840cd676ba0452b4d2a13b504a8493191ae36ab95a) R67 8 3 3 6 (by decide) p68_3 p68_3 (by decide)
theorem p68_7 : PowerClaim 7 F R67 7 R68 := by
  exact mulStep 7 F r68_6 R67 R68 (encodedSized 8 4 68 0x646c6829820bccaa5606b8a13530d3d598335a3804a64371200) R67 8 6 1 7 (by decide) p68_6 u68 (by decide)
theorem frob68 : FrobClaim 7 F 68 R68 :=
  powerStepAt 7 F R67 R68 67 68 (by decide) frob67 p68_7
def R69 : Digits := (Digits.leaf [0, 1])
theorem u69 : PowerClaim 7 F R68 1 R68 := powOneStep 7 _ _
def r69_2 : Digits := (encodedSized 8 4 69 0x6685786d6025c845a604291511742e82d85291864068748ec419)
theorem p69_2 : PowerClaim 7 F R68 2 r69_2 := by
  exact mulStep 7 F R68 R68 r69_2 (encodedSized 8 4 68 0x4c044996991ccc6035b53ce05263883130ea8146f21758f00b1) R68 8 1 1 2 (by decide) u69 u69 (by decide)
def r69_3 : Digits := (encodedSized 8 4 67 0x85cdd55378241490aa9542e5a48229b2c0cc9c34da449a3ce4)
theorem p69_3 : PowerClaim 7 F R68 3 r69_3 := by
  exact mulStep 7 F r69_2 R68 r69_3 (encodedSized 8 4 68 0x6f58c98d2a6b8d902c6ce44ea8a014454d4e1028add9d85a3b5) R68 8 2 1 3 (by decide) p69_2 u69 (by decide)
def r69_6 : Digits := (encodedSized 8 4 69 0x5b113566cc30d596c5c95d5095aca012db163590444a5128d02e)
theorem p69_6 : PowerClaim 7 F R68 6 r69_6 := by
  exact mulStep 7 F r69_3 r69_3 r69_6 (encodedSized 8 3 64 0x96b9140cd4cb159743a25c984b1176b097424c8273c0d9a1) R68 8 3 3 6 (by decide) p69_3 p69_3 (by decide)
theorem p69_7 : PowerClaim 7 F R68 7 R69 := by
  exact mulStep 7 F r69_6 R68 R69 (encodedSized 8 4 68 0xc9b4a4546341db34a66f24de4ea8d584c826964aabda1ade09b) R68 8 6 1 7 (by decide) p69_6 u69 (by decide)
theorem frob69 : FrobClaim 7 F 69 R69 :=
  powerStepAt 7 F R68 R69 68 69 (by decide) frob68 p69_7
theorem coprime1 : FrobCoprime 7 F 1 := by
  refine ⟨coprimeStep 7 1 F R1 (Digits.leaf [0, 6, 0, 0, 0, 0, 0, 1]) (encodedSized 8 4 69 0x4c5064375e3ac44104829c0c2b9a27048dda3b726f64480f5d4b) (encoded 8 0 0x1246da) (encoded 16 4 0x257987498a77a896649457aaccdcddbaa8b8a856aacb79776455799a8a97524324621100201) (Digits.leaf [0, 1]) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 7 F 3 := by
  refine ⟨coprimeStep 7 3 F R3 (encodedSized 8 4 68 0x22ecb1574ae134cc43a6d6e65158ca316d88d33034c0181a562) (encodedSized 8 4 69 0x130bb2e51a805add29a68b2a2d162e8c1829866da1b7556acb19) (encoded 8 4 0x63385214a9a31a44625b8f66eb84b86ca763b1993ae8709165) (encoded 32 5 0x4430880000000000000000000000000000000218000000000000018401124096828a4420a29c25028054012501dc7031e88d02a4c9487aca94ace060d0d5814059c24004e0000010000000400000000000000822) (encoded 16 5 0x10575c4865a4978be72637833000514a226202000000300700000000000020060000007000000000000000000000000b0000004002022015131044443377731000) frob3 (by decide) (by decide)⟩
theorem coprime23 : FrobCoprime 7 F 23 := by
  refine ⟨coprimeStep 7 23 F R23 (encodedSized 8 4 69 0x5b53971ad4cdcc7192039964b5688a40512ab38dc22460020909) (encodedSized 8 4 69 0x3b69aaca28d36272352aca384c555988ccb2c5a17ab923b5ccc5) (encoded 8 4 0x24e79880b3166e40c2850d110f612d60b640363233930840d96) (encoded 32 4 0x260000000000000000000000000000000000000000000600004001840444065040300060000003980200000000400008010c2010c000000218c22) (encoded 32 5 0x22a1253112c5b94b73ab07bd79766136c9935b10f53689421ab2c8008190f93a745cf2a496099be30c46761c1124214641403884012800800120000201a40242d0100040188836a40608804000020008228c6000000) frob23 (by decide) (by decide)⟩
theorem certified : (asPoly 7 F.flat).Monic ∧ Irreducible (asPoly 7 F.flat) ∧
    (asPoly 7 F.flat).natDegree = 69 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply certifyPackedFactor 7 F 69 (by decide) (by decide) (by decide) R69 frob69 (by rfl)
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
end Factor208

namespace Factor209
def F : Digits := (encodedSized 2 3 41 0x16f94bdef63)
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
def R6 : Digits := (encodedSized 2 3 39 0x5ceb80b5de)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 25 0x17df00a) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 36 0xf60d921f5)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 37 0x16ea1ea37f) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 40 0x9315480b90)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 31 0x4c3b1a9f) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 38 0x38fd8d5de1)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 39 0x5e0579c0bf) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 40 0xe8d8db1c66)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 35 0x4d500417d) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 39 0x76d97cb2ed)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 39 0x4d0bf79fb7) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 40 0xda729d414e)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 37 0x134751c755) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 39 0x5f3dfcb7d5)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 39 0x49846aad9f) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 40 0x8c2928854e)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 37 0x16eedd5f95) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 40 0xc1ed67b2a6)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 39 0x5f34a43a6e) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 38 0x2f40819990)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 39 0x48a232d8fc) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 40 0xbc5872a3f0)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 35 0x5bbfec450) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 40 0xc4110ff37e)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 39 0x5bbe874d6a) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 39 0x76d742de47)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 39 0x48b4dc49d1) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 40 0xdedc991cfa)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 37 0x1347518a05) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 39 0x5623d03c53)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 39 0x4993ef6bad) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 37 0x1a6c2dfcd4)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 37 0x16b0dd9daf) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 40 0xe5a96b95b8)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 33 0x12769a898) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 39 0x40025b31a2)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 39 0x4d423a399e) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 40 0xc296c815ce)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 37 0x17df00a186) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 36 0xd9317d331)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 39 0x48a6abe643) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 39 0x68d18d878b)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 31 0x4980f746) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 39 0x51eb795d24)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 37 0x1277f5503f) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 40 0xe9d2c85184)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 37 0x16a3c0510c) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 40 0xaec1456969)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 39 0x4d0a8a3537) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 39 0x60a013d197)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 39 0x5ac6ded8f2) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 40 0xcea63d8932)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 37 0x12289a06bd) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 40 0xc9dd6d52da)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 3 39 0x48ee0c6e0a) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 40 0xe92934a643)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 39 0x48fd4a505d) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 40 0xf11200a5e4)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 39 0x4d0ac647bf) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 40 0x8bf3024e2e)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 39 0x4c284e9eaa) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 40 0xbcce56c30b)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 39 0x5f27b88e95) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 39 0x405be65b7a)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 39 0x5bbed95eb5) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 2 32 0xa59d38b0)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 37 0x17df165d2c) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (Digits.leaf [0, 1])
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 2 23 0x5a9d3e) 6 39 40 (by decide) frob39 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 39 0x6d4635ad6f) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x900842109c) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 37 0x1477bc5479) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 2 0x6b400090) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 38 0x3f60dcfcd8) (encoded 2 1 0x358f) (encoded 8 3 0x4145249b48a49a4534d26e251b49a492240249) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 3 35 0x6c64aa584) (encoded 2 2 0x7eafee7) (encoded 16 4 0x11122323333343444556666676776768767676676666654445333331122100111) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 2 F 8 := by
  refine ⟨coprimeStep 2 8 F R8 (encodedSized 2 3 40 0x9315480b92) (encodedSized 2 3 37 0x1bd291f1a9) (encoded 2 3 0xe75332ce1) (encoded 8 4 0x80412882510492914dc4a38924d16d151331825a289208240048001) (encoded 2 1 0x210) frob8 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 3 40 0xe8d8db1c64) (encodedSized 2 3 39 0x4c4e74056c) (encoded 2 3 0x34420d7c0f) (encoded 8 4 0x4024120000000100968124904044170845128a45a692249448040249) (encoded 4 4 0x4001509184000000500000000000000000000) frob10 (by decide) (by decide)⟩
theorem coprime20 : FrobCoprime 2 F 20 := by
  refine ⟨coprimeStep 2 20 F R20 (encodedSized 2 3 40 0xdedc991cf8) (encodedSized 2 3 37 0x1346075654) (encoded 2 3 0xe964bf53f) (encoded 8 4 0x80010480402101084d269149a6c3962a8b91b8926d2491489049249) (encoded 2 4 0x10000000000000000) frob20 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 40 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 40 (by decide) (by decide) (by decide) R40 frob40 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 20 at hle
  change d ∣ 40 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he8 : d = 8
  · subst d; exact coprime8
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he20 : d = 20
  · subst d; exact coprime20
  interval_cases d <;> norm_num at *
end Factor209

namespace Factor210
def F : Digits := (encodedSized 2 3 41 0x17d0096be59)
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
def R6 : Digits := (encodedSized 2 3 40 0xff41cbe4c6)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 25 0x16f6896) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 39 0x69135cc451)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 39 0x49b78e873d) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 38 0x24d79ba918)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 37 0x13119f1041) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 38 0x2d63d61f6e)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 35 0x5ab1883be) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 38 0x28196a331d)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 35 0x5f1f2d091) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 38 0x306f3f3998)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 35 0x5e6794b11) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 40 0xd966a6e792)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 35 0x4d2d9cf62) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 40 0xef73ebf6fb)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 39 0x4c196258f7) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 40 0xde0781cd68)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 39 0x48d8e2c695) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 38 0x271f6dfd06)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 39 0x4c0b555116) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 40 0xbcf84733f8)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 35 0x5af873e4c) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 40 0xcfcaa59df4)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 39 0x5f458a7254) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 37 0x18c416d020)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 39 0x4d651fcfb0) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 40 0xcebc0a003f)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 33 0x134ff8937) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 39 0x722f08ada5)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 39 0x4d64629070) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 40 0x8eabeeb9d8)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 37 0x1221fbf611) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 40 0x8b20fa3049)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 39 0x5b92ea80d1) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 40 0xceff171197)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 39 0x5b8528e406) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 40 0xc906fbd64f)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 39 0x4d6474622a) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 39 0x614483f69c)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 39 0x4d76198511) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 36 0xe78d2a0be)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 37 0x134a52be7e) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 40 0xa38965d8b9)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 31 0x48837155) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 39 0x5594f7d628)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 39 0x5e630ea7b1) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 40 0xc185ac9866)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 37 0x178e22b976) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 37 0x10581957db)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 39 0x4d2d987e47) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 40 0x85a50f94a5)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 33 0x16f7f54e0) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 35 0x5701a910a)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 39 0x5bcde22773) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 40 0xc22a9fb3e5)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 29 0x178bc5b9) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 40 0xd2321b91ee)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 39 0x4d29149af7) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 40 0xfbbf726ff0)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 3 39 0x4c467d38c4) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 40 0xaa5ab5cbb8)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 39 0x49a131b8f8) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 40 0xe044169aa3)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 39 0x5e39f7adcb) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 39 0x5677cc1641)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 39 0x4891186024) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 40 0xa36ddbb98a)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 37 0x178ab8e663) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (Digits.leaf [0, 1])
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 3 39 0x5e63462016) 7 39 40 (by decide) frob39 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 39 0x6a7fc6cae4) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x80ff090180) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 40 0x947fa46ed9) (Digits.leaf [1, 1, 0, 1]) (encoded 2 3 0x2f800b53249) (encoded 2 2 0xfa400100) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 2 F 4 := by
  refine ⟨coprimeStep 2 4 F R4 (encodedSized 2 2 17 0x10002) (encodedSized 2 3 40 0x9af29fc22d) (encoded 2 1 0xa833) (encoded 4 3 0x455445565440256a559a9954501) (Digits.leaf []) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 3 37 0x1a4a85d884) (encoded 2 2 0x1f01d0d1) (encoded 8 4 0x4a49224104a4924934db71b6934da89b4924d2449288241001) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime8 : FrobCoprime 2 F 8 := by
  refine ⟨coprimeStep 2 8 F R8 (encodedSized 2 3 38 0x24d79ba91a) (encodedSized 2 3 40 0xdd8357e58c) (encoded 2 3 0x1d2cf03ce1) (encoded 2 4 0x5c80000600001d3b601) (encoded 4 4 0x42041a5e20015895c4250045000000000) frob8 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 3 38 0x28196a331f) (encodedSized 2 3 40 0xe5e7208bfb) (encoded 2 3 0x1e94ec1a48) (encoded 4 4 0x5a60040045004260400000000040000000000) (encoded 4 3 0x40001100020101d2389014919ab9a54) frob10 (by decide) (by decide)⟩
theorem coprime20 : FrobCoprime 2 F 20 := by
  refine ⟨coprimeStep 2 20 F R20 (encodedSized 2 3 39 0x722f08ada7) (encodedSized 2 3 39 0x694634a09f) (encoded 2 3 0x17a208d69c) (encoded 4 4 0x1595400000109a26400400006149104000000) (encoded 4 4 0x40000164650000040244089330000000450554) frob20 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 40 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 40 (by decide) (by decide) (by decide) R40 frob40 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 20 at hle
  change d ∣ 40 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he8 : d = 8
  · subst d; exact coprime8
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he20 : d = 20
  · subst d; exact coprime20
  interval_cases d <;> norm_num at *
end Factor210
