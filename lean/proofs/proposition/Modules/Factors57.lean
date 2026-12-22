import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor169
def F : Digits := (encodedSized 2 3 34 0x27c7ce1cf)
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
def R6 : Digits := (encodedSized 2 2 32 0x87450e2f)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 2 32 0x9dd95a21) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 2 30 0x2aae6c76)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 2 30 0x277d6875) 6 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 33 0x13c0c0866)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 2 26 0x2524176) 6 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 2 32 0xc2d7a49e)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 2 32 0x9f1d4dfe) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 2 31 0x4062421a)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 2 30 0x2ea99a72) 6 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 33 0x10f9066a2)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 2 28 0x9dd9e0a) 6 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 33 0x185b6b467)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 2 32 0x9df53cb5) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 33 0x139e4165b)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 2 32 0xbaa66972) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 2 32 0x9fa3a232)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 2 32 0x9f142149) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 33 0x115a918be)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 2 30 0x27c7ebae) 6 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 2 32 0x8450ba6b)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 2 32 0x9d4de611) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 33 0x10a3b0dfe)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 2 30 0x277f825d) 6 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 33 0x1262b326f)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 2 32 0x9dfc59dd) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 33 0x1d97f88dc)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 2 32 0x9fa597eb) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 33 0x15b61c3e3)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 2 32 0xb3c8a0c5) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 33 0x13df20fc2)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 2 32 0x94bc8199) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 33 0x11b30fa22)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 2 32 0x9f1dfc4a) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 2 32 0x93d705fd)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 2 32 0x9d611d7b) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 2 32 0xc92af130)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 2 30 0x27e94b53) 6 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 33 0x19f5d173d)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 2 30 0x2e8c2af7) 6 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 2 32 0xa181906f)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 2 32 0xba1e9de2) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 2 32 0xd16efb80)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 2 30 0x2501894f) 6 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 2 31 0x739416f5)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 2 30 0x2e368c2f) 6 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 33 0x18778178b)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 2 28 0xb35e4ce) 6 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 33 0x185d2ab35)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 2 32 0xbaa43090) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 33 0x16ff4d26e)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 2 32 0xbaa662d1) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 2 32 0x8d8238a0)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 2 32 0x965fc7dc) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (Digits.leaf [0, 1])
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 30 0x275847e6) 6 32 33 (by decide) frob32 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 2 32 0xea15d05d) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0x180030030) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 3 33 0x10390f77d) (encoded 2 0 0x9d) (encoded 4 3 0x5556955655440155551) (Digits.leaf []) frob3 (by decide) (by decide)⟩
theorem coprime11 : FrobCoprime 2 F 11 := by
  refine ⟨coprimeStep 2 11 F R11 (encodedSized 2 3 33 0x10f9066a0) (encodedSized 2 2 32 0xeecd2bfa) (encoded 2 2 0x7f4b9b33) (encoded 8 3 0x124920100a4932900982885114924c1648201209449249) (encoded 2 3 0x1000000000) frob11 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 33 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 33 (by decide) (by decide) (by decide) R33 frob33 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 16 at hle
  change d ∣ 33 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he11 : d = 11
  · subst d; exact coprime11
  interval_cases d <;> norm_num at *
end Factor169

namespace Factor170
def F : Digits := (encodedSized 2 4 82 0x3033b000303380003033b)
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
def R7 : Digits := (encodedSized 2 4 79 0x6600fffd31d900016717)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 48 0xff0d55543245) 8 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 4 81 0x1340114c8208971604402)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 4 76 0xc00ece020fd10541c45) 8 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 4 78 0x3938e393537bb383893f)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 4 80 0xfc019d819c00cf007601) 8 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 4 81 0x18fd826ea0ed40ced8fc7)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 4 74 0x33c0764cc3a2a02833e) 8 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 4 80 0xe45ee0fcf49a44ca65a8)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 4 80 0xc0fd004a736f602eb0d3) 8 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 4 80 0xb6dafca0ca00cac50000)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 4 78 0x33c04abc6e45ee2c45c0) 8 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 63 0x5edac401f6da9a80)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 4 78 0x3ccc5145894c58003580) 8 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 4 65 0x16cca000000000000)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 44 0xf3c2745c000) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 4 81 0x1a337db6c15ed1450e621)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 48 0xf331b6db9e87) 8 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 4 81 0x10552a5fb5af65be4bb0d)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 4 80 0xc3313563950495c99fa4) 8 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 4 81 0x11117817eef97ee906ee9)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 4 80 0xff0255802a572aa57028) 8 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 4 81 0x10116feffe916e80017e9)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 4 80 0xfff2a7fff258f2aa5558) 8 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 4 81 0x10117fee80117fffefee9)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 4 80 0xff0daaaa55a700f2aa58) 8 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 4 81 0x1fe1b5554ab4ffffe01e6)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 4 80 0xff0daaaaaaaa55555555) 8 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 4 81 0x132157776456333320122)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 4 80 0xcc0e2222ee2ccccc00c2) 8 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 4 80 0xb708a7a710afb7b700af)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 4 80 0xfc0d91916d9cfcfc00f1) 8 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 4 81 0x1e761e79c00fde69c00fc)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 4 78 0x3ccc9e87a24b3cf3003f) 8 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 4 81 0x1755174359c8374359c82)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 4 80 0xccce1fe054b0cc0cf3fe) 8 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 4 81 0x1349835b9b32bdc6ac71f)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 4 80 0xf3f1b8d65e7c6b7110e1) 8 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 4 81 0x131af05327ce7f7867911)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 4 80 0xfc01a282fba45150f05c) 8 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 4 81 0x1a91684b7cd86f2ffa8f3)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 4 80 0xfc0eae55335d1104df1e) 8 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 4 80 0xe5176bd474e34e010041)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 4 80 0xc30d09ff503c1040d35c) 8 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 4 79 0x5c9685e4341dcfd62be6)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 4 78 0x33c0ba7eede309ee0695) 8 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 4 79 0x54818decb9603c94c00a)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 4 76 0xf3fd4b07c7593e7281a) 8 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 4 81 0x19d0329ea44c16c2ab414)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 4 76 0xf001716d7fec0b093b0) 8 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 4 81 0x1467bb10f3477132f4226)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 4 80 0xc001c1da3f06922f22c2) 8 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 4 80 0x9a61b27b5eb7d0663bb8)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 4 80 0xf0f1802e608a1df820c4) 8 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 4 80 0xf1c82f842640eca1288a)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 4 78 0x3f006b6c7b318ee00ab6) 8 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 4 78 0x33907620a9819d029514)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 4 78 0x333077015e8059ddd4b0) 8 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 4 80 0xe4013c2ac8041c485410)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 4 74 0x3000404500010114b00) 8 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 4 81 0x18180522dc59d8a800a97)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 4 78 0x33c04580b601776485c5) 8 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 4 81 0x19cbb858b405200008b97)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 4 80 0xc0cec0cf31d97385454e) 8 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 4 79 0x749ab0a8749b162c2c2a)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 4 80 0xc0010228f85da280cb9d) 8 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 4 79 0x67e1140437f033c0a8e0)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 4 76 0xcfc2280493c2e707afc) 8 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 4 81 0x140000671516120224116)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 4 76 0xc0020220c022e0ecc22) 8 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 4 81 0x1833b1531b0bb8117019f)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 4 80 0xf0fd8001716d70119011) 8 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 4 76 0xa9b0782ae9e441a000a)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 4 80 0xc0cd0006c64dc1849abd) 8 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 4 80 0xa017fecee04944e00901)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 4 70 0x3c0060983d99daa73b) 8 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 4 80 0xbe788e44a4e8a0010808)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 4 78 0x3c3f60f391e31ac05b5f) 8 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 4 81 0x11b9d90111b9df671cf17)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 4 78 0x3cf3ae2c4c85e2e07385) 8 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 4 81 0x1e8525451bc52f9b10017)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 4 80 0xffcea76098ce585ca7ce) 8 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 4 81 0x1433d59c2919b20a8e22a)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 4 80 0xccfd2c585300d8d6219d) 8 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 4 81 0x1693cc67619ce845bf253)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 4 80 0xf0fe800a8ad80edba545) 8 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (encodedSized 2 4 79 0x45fe0e241e0a9a112a28)
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 4 80 0xf33e8a3f1a4f432cef23) 8 49 50 (by decide) frob49 (by decide)
def R51 : Digits := (encodedSized 2 4 81 0x1b83dd0f5409d3fd7f5f7)
theorem frob51 : FrobClaim 2 F 51 R51 :=
  squareStep F R50 R51 (encodedSized 2 4 76 0xfffe98e34b59622af25) 8 50 51 (by decide) frob50 (by decide)
def R52 : Digits := (encodedSized 2 4 81 0x1415296fda5121cb9b9b7)
theorem frob52 : FrobClaim 2 F 52 R52 :=
  squareStep F R51 R52 (encodedSized 2 4 80 0xc3f2f867ab6245c0fbae) 8 51 52 (by decide) frob51 (by decide)
def R53 : Digits := (encodedSized 2 4 81 0x123976d629433d0446281)
theorem frob53 : FrobClaim 2 F 53 R53 :=
  squareStep F R52 R53 (encodedSized 2 4 80 0xf0fd70003f3067e1616c) 8 52 53 (by decide) frob52 (by decide)
def R54 : Digits := (encodedSized 2 4 79 0x6e72d1ae5aa7a55e758f)
theorem frob54 : FrobClaim 2 F 54 R54 :=
  squareStep F R53 R54 (encodedSized 2 4 80 0xfcf25c09c559e09f1aea) 8 53 54 (by decide) frob53 (by decide)
def R55 : Digits := (encodedSized 2 4 81 0x164188e4f19d5309a99af)
theorem frob55 : FrobClaim 2 F 55 R55 :=
  squareStep F R54 R55 (encodedSized 2 4 76 0xc3f2345675e667f8c26) 8 54 55 (by decide) frob54 (by decide)
def R56 : Digits := (encodedSized 2 4 81 0x151fba2dd0143cf96ced5)
theorem frob56 : FrobClaim 2 F 56 R56 :=
  squareStep F R55 R56 (encodedSized 2 4 80 0xf30e4541851bd4c54580) 8 55 56 (by decide) frob55 (by decide)
def R57 : Digits := (encodedSized 2 4 80 0xf99b5c958b7ed7afa522)
theorem frob57 : FrobClaim 2 F 57 R57 :=
  squareStep F R56 R57 (encodedSized 2 4 80 0xf00241553456b5eae639) 8 56 57 (by decide) frob56 (by decide)
def R58 : Digits := (encodedSized 2 4 81 0x18d6ddac6b231d8ececf0)
theorem frob58 : FrobClaim 2 F 58 R58 :=
  squareStep F R57 R58 (encodedSized 2 4 78 0x330fbb58dc443115394c) 8 57 58 (by decide) frob57 (by decide)
def R59 : Digits := (encodedSized 2 4 77 0x18016ed80f1601c1c1c0)
theorem frob59 : FrobClaim 2 F 59 R59 :=
  squareStep F R58 R59 (encodedSized 2 4 80 0xc0fec0b077b2290b4640) 8 58 59 (by decide) frob58 (by decide)
def R60 : Digits := (encodedSized 2 4 79 0x6660f19c970116017160)
theorem frob60 : FrobClaim 2 F 60 R60 :=
  squareStep F R59 R60 (encodedSized 2 4 72 0xc0ce00f20c9e789220) 8 59 60 (by decide) frob59 (by decide)
def R61 : Digits := (encodedSized 2 4 65 0x13520200020200002)
theorem frob61 : FrobClaim 2 F 61 R61 :=
  squareStep F R60 R61 (encodedSized 2 4 76 0xc00e0ecc0cec0002cce) 8 60 61 (by decide) frob60 (by decide)
def R62 : Digits := (encodedSized 2 4 66 0x3a391000101100004)
theorem frob62 : FrobClaim 2 F 62 R62 :=
  squareStep F R61 R62 (encodedSized 2 3 48 0xfc0161700000) 8 61 62 (by decide) frob61 (by decide)
def R63 : Digits := (encodedSized 2 4 68 0xce404400444000010)
theorem frob63 : FrobClaim 2 F 63 R63 :=
  squareStep F R62 R63 (encodedSized 2 3 50 0x33f045c000000) 8 62 63 (by decide) frob62 (by decide)
def R64 : Digits := (encodedSized 2 4 72 0xc0ce00004044400100)
theorem frob64 : FrobClaim 2 F 64 R64 :=
  squareStep F R63 R64 (encodedSized 2 3 54 0x30004045c00000) 8 63 64 (by decide) frob63 (by decide)
def R65 : Digits := (encodedSized 2 4 80 0xc0004044400000010000)
theorem frob65 : FrobClaim 2 F 65 R65 :=
  squareStep F R64 R65 (encodedSized 2 3 62 0x3033b00000000000) 8 64 65 (by decide) frob64 (by decide)
def R66 : Digits := (encodedSized 2 4 81 0x1819d8001819d80010117)
theorem frob66 : FrobClaim 2 F 66 R66 :=
  squareStep F R65 R66 (encodedSized 2 4 78 0x303380004045c0004045) 8 65 66 (by decide) frob65 (by decide)
def R67 : Digits := (encodedSized 2 4 81 0x141520001415240010117)
theorem frob67 : FrobClaim 2 F 67 R67 :=
  squareStep F R66 R67 (encodedSized 2 4 80 0xc0cec000c0ce0000c0ce) 8 66 67 (by decide) frob66 (by decide)
def R68 : Digits := (encodedSized 2 4 67 0x7800282a380010111)
theorem frob68 : FrobClaim 2 F 68 R68 :=
  squareStep F R67 R68 (encodedSized 2 4 80 0xf0fd700000000001819c) 8 67 68 (by decide) frob67 (by decide)
def R69 : Digits := (encodedSized 2 4 71 0x72002220b800101100)
theorem frob69 : FrobClaim 2 F 69 R69 :=
  squareStep F R68 R69 (encodedSized 2 3 52 0xccc2e00111067) 8 68 69 (by decide) frob68 (by decide)
def R70 : Digits := (encodedSized 2 4 79 0x72e42280100010110000)
theorem frob70 : FrobClaim 2 F 70 R70 :=
  squareStep F R69 R70 (encodedSized 2 3 60 0xcf0116011700000) 8 69 70 (by decide) frob69 (by decide)
def R71 : Digits := (encodedSized 2 3 64 0xe8e4400162e4a800)
theorem frob71 : FrobClaim 2 F 71 R71 :=
  squareStep F R70 R71 (encodedSized 2 4 76 0xcf022a054f076005800) 8 70 71 (by decide) frob70 (by decide)
def R72 : Digits := (encodedSized 2 4 65 0x1ca44000000000000)
theorem frob72 : FrobClaim 2 F 72 R72 :=
  squareStep F R71 R72 (encodedSized 2 3 46 0x33f045c00000) 7 71 72 (by decide) frob71 (by decide)
def R73 : Digits := (encodedSized 2 4 80 0x9b432e5c22315045da54)
theorem frob73 : FrobClaim 2 F 73 R73 :=
  squareStep F R72 R73 (encodedSized 2 3 48 0xcf02e5cb582c) 8 72 73 (by decide) frob72 (by decide)
def R74 : Digits := (encodedSized 2 4 81 0x184759f3741dde9b6a82f)
theorem frob74 : FrobClaim 2 F 74 R74 :=
  squareStep F R73 R74 (encodedSized 2 4 78 0x3f00979ed809d14c679d) 8 73 74 (by decide) frob73 (by decide)
def R75 : Digits := (encodedSized 2 4 81 0x1dbc2a7a711c2116d10af)
theorem frob75 : FrobClaim 2 F 75 R75 :=
  squareStep F R74 R75 (encodedSized 2 4 80 0xc0c1fc28b61562850f26) 8 74 75 (by decide) frob74 (by decide)
def R76 : Digits := (encodedSized 2 4 79 0x7999ce3e007f3cf13c8e)
theorem frob76 : FrobClaim 2 F 76 R76 :=
  squareStep F R75 R76 (encodedSized 2 4 80 0xcffd285c3ccca28ae7a1) 8 75 76 (by decide) frob75 (by decide)
def R77 : Digits := (encodedSized 2 4 78 0x3ffcff0ecf0167164e9c)
theorem frob77 : FrobClaim 2 F 77 R77 :=
  squareStep F R76 R77 (encodedSized 2 4 76 0xcccee0e13dfb4fb4378) 8 76 77 (by decide) frob76 (by decide)
def R78 : Digits := (encodedSized 2 4 80 0xf001696059c0599d7000)
theorem frob78 : FrobClaim 2 F 78 R78 :=
  squareStep F R77 R78 (encodedSized 2 4 74 0x3303bb8bc33dc6be8b0) 8 77 78 (by decide) frob77 (by decide)
def R79 : Digits := (encodedSized 2 3 64 0xcf011601d801d9c0)
theorem frob79 : FrobClaim 2 F 79 R79 :=
  squareStep F R78 R79 (encodedSized 2 4 78 0x3330b800b870ce004540) 8 78 79 (by decide) frob78 (by decide)
def R80 : Digits := (encodedSized 2 4 65 0x1819d800000000000)
theorem frob80 : FrobClaim 2 F 80 R80 :=
  squareStep F R79 R80 (encodedSized 2 3 46 0x3000b0b8b000) 7 79 80 (by decide) frob79 (by decide)
def R81 : Digits := (Digits.leaf [0, 1])
theorem frob81 : FrobClaim 2 F 81 R81 :=
  squareStep F R80 R81 (encodedSized 2 3 48 0xc0cec000c0ce) 8 80 81 (by decide) frob80 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 4 80 0x808b7fff7f740000808b) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 4 0x4fffcfcc000000004) frob1 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 2 F 3 := by
  refine ⟨coprimeStep 2 3 F R3 (encodedSized 2 1 9 0x102) (encodedSized 2 4 81 0x1eb250b17c77c50a0a9a0) (encoded 2 0 0xa7) (encoded 4 4 0x100055591000000000001504000000001400655955) (encoded 2 3 0x16000000a0000000) frob3 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 2 F 9 := by
  refine ⟨coprimeStep 2 9 F R9 (encodedSized 2 4 78 0x3938e393537bb383893d) (encodedSized 2 4 80 0xcf08ec2db2704a89e735) (encoded 2 4 0xe9d016a42ecb8d88c28) (encoded 2 5 0x1000000000000000000000000000000000) (encoded 16 5 0x12100000011000012200142332332213312323533322434223136554355345443674387556763453434256745684332433653456333323531321124113201131002012321021011110110100) frob9 (by decide) (by decide)⟩
theorem coprime27 : FrobCoprime 2 F 27 := by
  refine ⟨coprimeStep 2 27 F R27 (encodedSized 2 4 81 0x1a91684b7cd86f2ffa8f1) (encodedSized 2 4 81 0x12919cb4ec02a13f16c55) (encoded 2 4 0x8f3a7c9c508f0bc3f8bc) (encoded 4 5 0x40110194401000000000000000000000000000000000000000000000000000000000112014440) (encoded 8 5 0x80010000002000002000912900d12582c44902a17247244ba7a576a6e4f2a7146e5b6491152d76a3125646e269b8da6a2691248008000000000000) frob27 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 81 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 81 (by decide) (by decide) (by decide) R81 frob81 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 40 at hle
  change d ∣ 81 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he3 : d = 3
  · subst d; exact coprime3
  by_cases he9 : d = 9
  · subst d; exact coprime9
  by_cases he27 : d = 27
  · subst d; exact coprime27
  interval_cases d <;> norm_num at *
end Factor170

namespace Factor171
def F : Digits := (encodedSized 4 3 37 0x1045218555a02a64a01)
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
def R4 : Digits := (encodedSized 4 3 36 0xa94a882491aa15968a)
theorem u4 : PowerClaim 3 F R3 1 R3 := powOneStep 3 _ _
def r4_2 : Digits := (encodedSized 4 3 35 0x2602a4125556506114)
theorem p4_2 : PowerClaim 3 F R3 2 r4_2 := by
  exact mulStep 3 F R3 R3 r4_2 (encodedSized 4 2 19 0x1088046a28) R3 6 1 1 2 (by decide) u4 u4 (by decide)
theorem p4_3 : PowerClaim 3 F R3 3 R4 := by
  exact mulStep 3 F r4_2 R3 R4 (encodedSized 4 2 26 0x99a4980aa4645) R3 6 2 1 3 (by decide) p4_2 u4 (by decide)
theorem frob4 : FrobClaim 3 F 4 R4 :=
  powerStepAt 3 F R3 R4 3 4 (by decide) frob3 p4_3
def R5 : Digits := (encodedSized 4 3 34 0x812009122514a5059)
theorem u5 : PowerClaim 3 F R4 1 R4 := powOneStep 3 _ _
def r5_2 : Digits := (encodedSized 4 3 36 0x6562584812261a8060)
theorem p5_2 : PowerClaim 3 F R4 2 r5_2 := by
  exact mulStep 3 F R4 R4 r5_2 (encodedSized 4 3 35 0x189628042042029269) R4 7 1 1 2 (by decide) u5 u5 (by decide)
theorem p5_3 : PowerClaim 3 F R4 3 R5 := by
  exact mulStep 3 F r5_2 R4 R5 (encodedSized 4 3 35 0x224584514811a14586) R4 7 2 1 3 (by decide) p5_2 u5 (by decide)
theorem frob5 : FrobClaim 3 F 5 R5 :=
  powerStepAt 3 F R4 R5 4 5 (by decide) frob4 p5_3
def R6 : Digits := (encodedSized 4 3 36 0x962088aa565aa92206)
theorem u6 : PowerClaim 3 F R5 1 R5 := powOneStep 3 _ _
def r6_2 : Digits := (encodedSized 4 3 36 0x40505445104454a454)
theorem p6_2 : PowerClaim 3 F R5 2 r6_2 := by
  exact mulStep 3 F R5 R5 r6_2 (encodedSized 4 2 31 0x10041100449948a1) R5 7 1 1 2 (by decide) u6 u6 (by decide)
theorem p6_3 : PowerClaim 3 F R5 3 R6 := by
  exact mulStep 3 F r6_2 R5 R6 (encodedSized 4 3 33 0x20aa95449a5858441) R5 7 2 1 3 (by decide) p6_2 u6 (by decide)
theorem frob6 : FrobClaim 3 F 6 R6 :=
  powerStepAt 3 F R5 R6 5 6 (by decide) frob5 p6_3
def R7 : Digits := (encodedSized 4 3 34 0xa51499480a0955612)
theorem u7 : PowerClaim 3 F R6 1 R6 := powOneStep 3 _ _
def r7_2 : Digits := (encodedSized 4 3 36 0x515524212a25622962)
theorem p7_2 : PowerClaim 3 F R6 2 r7_2 := by
  exact mulStep 3 F R6 R6 r7_2 (encodedSized 4 3 35 0x16100524486a8008a6) R6 7 1 1 2 (by decide) u7 u7 (by decide)
theorem p7_3 : PowerClaim 3 F R6 3 R7 := by
  exact mulStep 3 F r7_2 R6 R7 (encodedSized 4 3 35 0x22288105569019894a) R6 7 2 1 3 (by decide) p7_2 u7 (by decide)
theorem frob7 : FrobClaim 3 F 7 R7 :=
  powerStepAt 3 F R6 R7 6 7 (by decide) frob6 p7_3
def R8 : Digits := (encodedSized 4 3 35 0x2498496094a495684a)
theorem u8 : PowerClaim 3 F R7 1 R7 := powOneStep 3 _ _
def r8_2 : Digits := (encodedSized 4 3 34 0x45a9426115a81990a)
theorem p8_2 : PowerClaim 3 F R7 2 r8_2 := by
  exact mulStep 3 F R7 R7 r8_2 (encodedSized 4 2 31 0x1a429596480a0916) R7 7 1 1 2 (by decide) u8 u8 (by decide)
theorem p8_3 : PowerClaim 3 F R7 3 R8 := by
  exact mulStep 3 F r8_2 R7 R8 (encodedSized 4 2 31 0x282266205216426a) R7 7 2 1 3 (by decide) p8_2 u8 (by decide)
theorem frob8 : FrobClaim 3 F 8 R8 :=
  powerStepAt 3 F R7 R8 7 8 (by decide) frob7 p8_3
def R9 : Digits := (encodedSized 4 3 36 0xa9980944995a028401)
theorem u9 : PowerClaim 3 F R8 1 R8 := powOneStep 3 _ _
def r9_2 : Digits := (encodedSized 4 3 34 0xa150086929105aa96)
theorem p9_2 : PowerClaim 3 F R8 2 r9_2 := by
  exact mulStep 3 F R8 R8 r9_2 (encodedSized 4 3 33 0x155aa21581a685186) R8 7 1 1 2 (by decide) u9 u9 (by decide)
theorem p9_3 : PowerClaim 3 F R8 3 R9 := by
  exact mulStep 3 F r9_2 R8 R9 (encodedSized 4 2 32 0x4a045a46181aa090) R8 7 2 1 3 (by decide) p9_2 u9 (by decide)
theorem frob9 : FrobClaim 3 F 9 R9 :=
  powerStepAt 3 F R8 R9 8 9 (by decide) frob8 p9_3
def R10 : Digits := (encodedSized 4 3 36 0x4409481868868a55aa)
theorem u10 : PowerClaim 3 F R9 1 R9 := powOneStep 3 _ _
def r10_2 : Digits := (encodedSized 4 3 36 0xa9949464a9a4416966)
theorem p10_2 : PowerClaim 3 F R9 2 r10_2 := by
  exact mulStep 3 F R9 R9 r10_2 (encodedSized 4 3 35 0x18a11a011150a4559a) R9 7 1 1 2 (by decide) u10 u10 (by decide)
theorem p10_3 : PowerClaim 3 F R9 3 R10 := by
  exact mulStep 3 F r10_2 R9 R10 (encodedSized 4 3 35 0x18a240a41658109888) R9 7 2 1 3 (by decide) p10_2 u10 (by decide)
theorem frob10 : FrobClaim 3 F 10 R10 :=
  powerStepAt 3 F R9 R10 9 10 (by decide) frob9 p10_3
def R11 : Digits := (encodedSized 4 3 36 0x526890068282825191)
theorem u11 : PowerClaim 3 F R10 1 R10 := powOneStep 3 _ _
def r11_2 : Digits := (encodedSized 4 3 35 0x191556212910119050)
theorem p11_2 : PowerClaim 3 F R10 2 r11_2 := by
  exact mulStep 3 F R10 R10 r11_2 (encodedSized 4 3 35 0x129185899811541629) R10 7 1 1 2 (by decide) u11 u11 (by decide)
theorem p11_3 : PowerClaim 3 F R10 3 R11 := by
  exact mulStep 3 F r11_2 R10 R11 (encodedSized 4 3 34 0x6910484692182a292) R10 7 2 1 3 (by decide) p11_2 u11 (by decide)
theorem frob11 : FrobClaim 3 F 11 R11 :=
  powerStepAt 3 F R10 R11 10 11 (by decide) frob10 p11_3
def R12 : Digits := (encodedSized 4 3 36 0x9140a995a590685412)
theorem u12 : PowerClaim 3 F R11 1 R11 := powOneStep 3 _ _
def r12_2 : Digits := (encodedSized 4 3 35 0x169584469a92210611)
theorem p12_2 : PowerClaim 3 F R11 2 r12_2 := by
  exact mulStep 3 F R11 R11 r12_2 (encodedSized 4 3 35 0x191445818650228150) R11 7 1 1 2 (by decide) u12 u12 (by decide)
theorem p12_3 : PowerClaim 3 F R11 3 R12 := by
  exact mulStep 3 F r12_2 R11 R12 (encodedSized 4 3 34 0x62652600a50641492) R11 7 2 1 3 (by decide) p12_2 u12 (by decide)
theorem frob12 : FrobClaim 3 F 12 R12 :=
  powerStepAt 3 F R11 R12 11 12 (by decide) frob11 p12_3
def R13 : Digits := (encodedSized 4 3 36 0x514649905022080055)
theorem u13 : PowerClaim 3 F R12 1 R12 := powOneStep 3 _ _
def r13_2 : Digits := (encodedSized 4 3 36 0x859991854484096a92)
theorem p13_2 : PowerClaim 3 F R12 2 r13_2 := by
  exact mulStep 3 F R12 R12 r13_2 (encodedSized 4 3 35 0x152240606a221a6542) R12 7 1 1 2 (by decide) u13 u13 (by decide)
theorem p13_3 : PowerClaim 3 F R12 3 R13 := by
  exact mulStep 3 F r13_2 R12 R13 (encodedSized 4 3 35 0x1a6864659552a95608) R12 7 2 1 3 (by decide) p13_2 u13 (by decide)
theorem frob13 : FrobClaim 3 F 13 R13 :=
  powerStepAt 3 F R12 R13 12 13 (by decide) frob12 p13_3
def R14 : Digits := (encodedSized 4 3 36 0x5644169429aa616425)
theorem u14 : PowerClaim 3 F R13 1 R13 := powOneStep 3 _ _
def r14_2 : Digits := (encodedSized 4 3 36 0x468865140165a40464)
theorem p14_2 : PowerClaim 3 F R13 2 r14_2 := by
  exact mulStep 3 F R13 R13 r14_2 (encodedSized 4 3 35 0x196206499628810115) R13 7 1 1 2 (by decide) u14 u14 (by decide)
theorem p14_3 : PowerClaim 3 F R13 3 R14 := by
  exact mulStep 3 F r14_2 R13 R14 (encodedSized 4 3 35 0x151599684050a01852) R13 7 2 1 3 (by decide) p14_2 u14 (by decide)
theorem frob14 : FrobClaim 3 F 14 R14 :=
  powerStepAt 3 F R13 R14 13 14 (by decide) frob13 p14_3
def R15 : Digits := (encodedSized 4 3 34 0x89a569414aa560526)
theorem u15 : PowerClaim 3 F R14 1 R14 := powOneStep 3 _ _
def r15_2 : Digits := (encodedSized 4 3 36 0x922a45962695552508)
theorem p15_2 : PowerClaim 3 F R14 2 r15_2 := by
  exact mulStep 3 F R14 R14 r15_2 (encodedSized 4 3 35 0x18a8865950058a0961) R14 7 1 1 2 (by decide) u15 u15 (by decide)
theorem p15_3 : PowerClaim 3 F R14 3 R15 := by
  exact mulStep 3 F r15_2 R14 R15 (encodedSized 4 3 35 0x20800895664019a145) R14 7 2 1 3 (by decide) p15_2 u15 (by decide)
theorem frob15 : FrobClaim 3 F 15 R15 :=
  powerStepAt 3 F R14 R15 14 15 (by decide) frob14 p15_3
def R16 : Digits := (encodedSized 4 3 35 0x1a0866266559105602)
theorem u16 : PowerClaim 3 F R15 1 R15 := powOneStep 3 _ _
def r16_2 : Digits := (encodedSized 4 3 36 0x451602010180a92408)
theorem p16_2 : PowerClaim 3 F R15 2 r16_2 := by
  exact mulStep 3 F R15 R15 r16_2 (encodedSized 4 2 31 0x120084a0945a4849) R15 7 1 1 2 (by decide) u16 u16 (by decide)
theorem p16_3 : PowerClaim 3 F R15 3 R16 := by
  exact mulStep 3 F r16_2 R15 R16 (encodedSized 4 3 33 0x215401a2811008a65) R15 7 2 1 3 (by decide) p16_2 u16 (by decide)
theorem frob16 : FrobClaim 3 F 16 R16 :=
  powerStepAt 3 F R15 R16 15 16 (by decide) frob15 p16_3
def R17 : Digits := (encodedSized 4 3 36 0x6651806aa659049255)
theorem u17 : PowerClaim 3 F R16 1 R16 := powOneStep 3 _ _
def r17_2 : Digits := (encodedSized 4 3 36 0x840091088409a8954a)
theorem p17_2 : PowerClaim 3 F R16 2 r17_2 := by
  exact mulStep 3 F R16 R16 r17_2 (encodedSized 4 3 33 0x16466180001159086) R16 7 1 1 2 (by decide) u17 u17 (by decide)
theorem p17_3 : PowerClaim 3 F R16 3 R17 := by
  exact mulStep 3 F r17_2 R16 R17 (encodedSized 4 3 34 0x98402a09465899960) R16 7 2 1 3 (by decide) p17_2 u17 (by decide)
theorem frob17 : FrobClaim 3 F 17 R17 :=
  powerStepAt 3 F R16 R17 16 17 (by decide) frob16 p17_3
def R18 : Digits := (encodedSized 4 3 34 0x98a5120a5aa2224a6)
theorem u18 : PowerClaim 3 F R17 1 R17 := powOneStep 3 _ _
def r18_2 : Digits := (encodedSized 4 3 35 0x24620612622a888098)
theorem p18_2 : PowerClaim 3 F R17 2 r18_2 := by
  exact mulStep 3 F R17 R17 r18_2 (encodedSized 4 3 35 0x1451152848510086a1) R17 7 1 1 2 (by decide) u18 u18 (by decide)
theorem p18_3 : PowerClaim 3 F R17 3 R18 := by
  exact mulStep 3 F r18_2 R17 R18 (encodedSized 4 3 34 0xa52aa82961a429815) R17 7 2 1 3 (by decide) p18_2 u18 (by decide)
theorem frob18 : FrobClaim 3 F 18 R18 :=
  powerStepAt 3 F R17 R18 17 18 (by decide) frob17 p18_3
def R19 : Digits := (encodedSized 4 3 35 0x214908499a85021a24)
theorem u19 : PowerClaim 3 F R18 1 R18 := powOneStep 3 _ _
def r19_2 : Digits := (encodedSized 4 3 35 0x19820059269005141a)
theorem p19_2 : PowerClaim 3 F R18 2 r19_2 := by
  exact mulStep 3 F R18 R18 r19_2 (encodedSized 4 2 31 0x142a84549506a12a) R18 7 1 1 2 (by decide) u19 u19 (by decide)
theorem p19_3 : PowerClaim 3 F R18 3 R19 := by
  exact mulStep 3 F r19_2 R18 R19 (encodedSized 4 2 32 0xa162558a45a65609) R18 7 2 1 3 (by decide) p19_2 u19 (by decide)
theorem frob19 : FrobClaim 3 F 19 R19 :=
  powerStepAt 3 F R18 R19 18 19 (by decide) frob18 p19_3
def R20 : Digits := (encodedSized 4 3 36 0x80089aa18162018a80)
theorem u20 : PowerClaim 3 F R19 1 R19 := powOneStep 3 _ _
def r20_2 : Digits := (encodedSized 4 3 36 0x520a10890025002242)
theorem p20_2 : PowerClaim 3 F R19 2 r20_2 := by
  exact mulStep 3 F R19 R19 r20_2 (encodedSized 4 3 33 0x11199a05a44506811) R19 7 1 1 2 (by decide) u20 u20 (by decide)
theorem p20_3 : PowerClaim 3 F R19 3 R20 := by
  exact mulStep 3 F r20_2 R19 R20 (encodedSized 4 3 34 0xa594a05a809084858) R19 7 2 1 3 (by decide) p20_2 u20 (by decide)
theorem frob20 : FrobClaim 3 F 20 R20 :=
  powerStepAt 3 F R19 R20 19 20 (by decide) frob19 p20_3
def R21 : Digits := (encodedSized 4 3 36 0x902689900228508966)
theorem u21 : PowerClaim 3 F R20 1 R20 := powOneStep 3 _ _
def r21_2 : Digits := (encodedSized 4 3 36 0x528645066258590400)
theorem p21_2 : PowerClaim 3 F R20 2 r21_2 := by
  exact mulStep 3 F R20 R20 r21_2 (encodedSized 4 3 35 0x108a22918456aa9800) R20 7 1 1 2 (by decide) u21 u21 (by decide)
theorem p21_3 : PowerClaim 3 F R20 3 R21 := by
  exact mulStep 3 F r21_2 R20 R21 (encodedSized 4 3 35 0x28a58646a9a4800499) R20 7 2 1 3 (by decide) p21_2 u21 (by decide)
theorem frob21 : FrobClaim 3 F 21 R21 :=
  powerStepAt 3 F R20 R21 20 21 (by decide) frob20 p21_3
def R22 : Digits := (encodedSized 4 3 36 0x956126286616696850)
theorem u22 : PowerClaim 3 F R21 1 R21 := powOneStep 3 _ _
def r22_2 : Digits := (encodedSized 4 3 36 0x60416504aaa10a8849)
theorem p22_2 : PowerClaim 3 F R21 2 r22_2 := by
  exact mulStep 3 F R21 R21 r22_2 (encodedSized 4 3 35 0x15a11126291951a948) R21 7 1 1 2 (by decide) u22 u22 (by decide)
theorem p22_3 : PowerClaim 3 F R21 3 R22 := by
  exact mulStep 3 F r22_2 R21 R22 (encodedSized 4 3 35 0x2a4880150910a5900a) R21 7 2 1 3 (by decide) p22_2 u22 (by decide)
theorem frob22 : FrobClaim 3 F 22 R22 :=
  powerStepAt 3 F R21 R22 21 22 (by decide) frob21 p22_3
def R23 : Digits := (encodedSized 4 3 36 0x88944150a0a2816280)
theorem u23 : PowerClaim 3 F R22 1 R22 := powOneStep 3 _ _
def r23_2 : Digits := (encodedSized 4 3 36 0xa1a8a20a9526a84941)
theorem p23_2 : PowerClaim 3 F R22 2 r23_2 := by
  exact mulStep 3 F R22 R22 r23_2 (encodedSized 4 3 35 0x168056a6a825021a82) R22 7 1 1 2 (by decide) u23 u23 (by decide)
theorem p23_3 : PowerClaim 3 F R22 3 R23 := by
  exact mulStep 3 F r23_2 R22 R23 (encodedSized 4 3 35 0x11899152a4a8450190) R22 7 2 1 3 (by decide) p23_2 u23 (by decide)
theorem frob23 : FrobClaim 3 F 23 R23 :=
  powerStepAt 3 F R22 R23 22 23 (by decide) frob22 p23_3
def R24 : Digits := (encodedSized 4 3 36 0x5a686959191a185459)
theorem u24 : PowerClaim 3 F R23 1 R23 := powOneStep 3 _ _
def r24_2 : Digits := (encodedSized 4 3 36 0xa08216624920aa8a86)
theorem p24_2 : PowerClaim 3 F R23 2 r24_2 := by
  exact mulStep 3 F R23 R23 r24_2 (encodedSized 4 3 35 0x1284a9081aa8850649) R23 7 1 1 2 (by decide) u24 u24 (by decide)
theorem p24_3 : PowerClaim 3 F R23 3 R24 := by
  exact mulStep 3 F r24_2 R23 R24 (encodedSized 4 3 35 0x151426051162669626) R23 7 2 1 3 (by decide) p24_2 u24 (by decide)
theorem frob24 : FrobClaim 3 F 24 R24 :=
  powerStepAt 3 F R23 R24 23 24 (by decide) frob23 p24_3
def R25 : Digits := (encodedSized 4 3 36 0x9284149585a6129208)
theorem u25 : PowerClaim 3 F R24 1 R24 := powOneStep 3 _ _
def r25_2 : Digits := (encodedSized 4 3 35 0x20201a1aa02a195966)
theorem p25_2 : PowerClaim 3 F R24 2 r25_2 := by
  exact mulStep 3 F R24 R24 r25_2 (encodedSized 4 3 35 0x1a6849100818469492) R24 7 1 1 2 (by decide) u25 u25 (by decide)
theorem p25_3 : PowerClaim 3 F R24 3 R25 := by
  exact mulStep 3 F r25_2 R24 R25 (encodedSized 4 3 34 0xa68a50226a1180882) R24 7 2 1 3 (by decide) p25_2 u25 (by decide)
theorem frob25 : FrobClaim 3 F 25 R25 :=
  powerStepAt 3 F R24 R25 24 25 (by decide) frob24 p25_3
def R26 : Digits := (encodedSized 4 3 35 0x110555585150204a52)
theorem u26 : PowerClaim 3 F R25 1 R25 := powOneStep 3 _ _
def r26_2 : Digits := (encodedSized 4 3 36 0x5aa924801a9029122a)
theorem p26_2 : PowerClaim 3 F R25 2 r26_2 := by
  exact mulStep 3 F R25 R25 r26_2 (encodedSized 4 3 35 0x156a1444196a95a625) R25 7 1 1 2 (by decide) u26 u26 (by decide)
theorem p26_3 : PowerClaim 3 F R25 3 R26 := by
  exact mulStep 3 F r26_2 R25 R26 (encodedSized 4 3 35 0x221945461824421805) R25 7 2 1 3 (by decide) p26_2 u26 (by decide)
theorem frob26 : FrobClaim 3 F 26 R26 :=
  powerStepAt 3 F R25 R26 25 26 (by decide) frob25 p26_3
def R27 : Digits := (encodedSized 4 3 35 0x16a054520152995881)
theorem u27 : PowerClaim 3 F R26 1 R26 := powOneStep 3 _ _
def r27_2 : Digits := (encodedSized 4 3 36 0x891696412a299966aa)
theorem p27_2 : PowerClaim 3 F R26 2 r27_2 := by
  exact mulStep 3 F R26 R26 r27_2 (encodedSized 4 3 33 0x129a6a125442940a6) R26 7 1 1 2 (by decide) u27 u27 (by decide)
theorem p27_3 : PowerClaim 3 F R26 3 R27 := by
  exact mulStep 3 F r27_2 R26 R27 (encodedSized 4 3 34 0x86992666280119404) R26 7 2 1 3 (by decide) p27_2 u27 (by decide)
theorem frob27 : FrobClaim 3 F 27 R27 :=
  powerStepAt 3 F R26 R27 26 27 (by decide) frob26 p27_3
def R28 : Digits := (encodedSized 4 3 36 0x4a451161a68a1286a2)
theorem u28 : PowerClaim 3 F R27 1 R27 := powOneStep 3 _ _
def r28_2 : Digits := (encodedSized 4 3 36 0x90809420a96a186522)
theorem p28_2 : PowerClaim 3 F R27 2 r28_2 := by
  exact mulStep 3 F R27 R27 r28_2 (encodedSized 4 3 33 0x1a528200609426952) R27 7 1 1 2 (by decide) u28 u28 (by decide)
theorem p28_3 : PowerClaim 3 F R27 3 R28 := by
  exact mulStep 3 F r28_2 R27 R28 (encodedSized 4 3 34 0x8986a290611121a80) R27 7 2 1 3 (by decide) p28_2 u28 (by decide)
theorem frob28 : FrobClaim 3 F 28 R28 :=
  powerStepAt 3 F R27 R28 27 28 (by decide) frob27 p28_3
def R29 : Digits := (encodedSized 4 3 34 0x42181521a81aa8454)
theorem u29 : PowerClaim 3 F R28 1 R28 := powOneStep 3 _ _
def r29_2 : Digits := (encodedSized 4 3 36 0x450492668628415a05)
theorem p29_2 : PowerClaim 3 F R28 2 r29_2 := by
  exact mulStep 3 F R28 R28 r29_2 (encodedSized 4 3 35 0x1100a54551101581a8) R28 7 1 1 2 (by decide) u29 u29 (by decide)
theorem p29_3 : PowerClaim 3 F R28 3 R29 := by
  exact mulStep 3 F r29_2 R28 R29 (encodedSized 4 3 35 0x108298691994810116) R28 7 2 1 3 (by decide) p29_2 u29 (by decide)
theorem frob29 : FrobClaim 3 F 29 R29 :=
  powerStepAt 3 F R28 R29 28 29 (by decide) frob28 p29_3
def R30 : Digits := (encodedSized 4 3 36 0x589008519898022626)
theorem u30 : PowerClaim 3 F R29 1 R29 := powOneStep 3 _ _
def r30_2 : Digits := (encodedSized 4 3 36 0xa5a555444000486416)
theorem p30_2 : PowerClaim 3 F R29 2 r30_2 := by
  exact mulStep 3 F R29 R29 r30_2 (encodedSized 4 2 31 0x1005115158a28589) R29 7 1 1 2 (by decide) u30 u30 (by decide)
theorem p30_3 : PowerClaim 3 F R29 3 R30 := by
  exact mulStep 3 F r30_2 R29 R30 (encodedSized 4 3 33 0x29120aa6544012555) R29 7 2 1 3 (by decide) p30_2 u30 (by decide)
theorem frob30 : FrobClaim 3 F 30 R30 :=
  powerStepAt 3 F R29 R30 29 30 (by decide) frob29 p30_3
def R31 : Digits := (encodedSized 4 3 35 0x109969165556512450)
theorem u31 : PowerClaim 3 F R30 1 R30 := powOneStep 3 _ _
def r31_2 : Digits := (encodedSized 4 3 34 0x4006098454a85568a)
theorem p31_2 : PowerClaim 3 F R30 2 r31_2 := by
  exact mulStep 3 F R30 R30 r31_2 (encodedSized 4 3 35 0x1a01089a805240588a) R30 7 1 1 2 (by decide) u31 u31 (by decide)
theorem p31_3 : PowerClaim 3 F R30 3 R31 := by
  exact mulStep 3 F r31_2 R30 R31 (encodedSized 4 3 33 0x16948800994601a61) R30 7 2 1 3 (by decide) p31_2 u31 (by decide)
theorem frob31 : FrobClaim 3 F 31 R31 :=
  powerStepAt 3 F R30 R31 30 31 (by decide) frob30 p31_3
def R32 : Digits := (encodedSized 4 3 34 0x86a9441920405a9a5)
theorem u32 : PowerClaim 3 F R31 1 R31 := powOneStep 3 _ _
def r32_2 : Digits := (encodedSized 4 3 34 0x4092a49a4a5801241)
theorem p32_2 : PowerClaim 3 F R31 2 r32_2 := by
  exact mulStep 3 F R31 R31 r32_2 (encodedSized 4 3 33 0x10226a98294168582) R31 7 1 1 2 (by decide) u32 u32 (by decide)
theorem p32_3 : PowerClaim 3 F R31 3 R32 := by
  exact mulStep 3 F r32_2 R31 R32 (encodedSized 4 2 32 0x412901219a1695aa) R31 7 2 1 3 (by decide) p32_2 u32 (by decide)
theorem frob32 : FrobClaim 3 F 32 R32 :=
  powerStepAt 3 F R31 R32 31 32 (by decide) frob31 p32_3
def R33 : Digits := (encodedSized 4 3 36 0x9010662a0844a28824)
theorem u33 : PowerClaim 3 F R32 1 R32 := powOneStep 3 _ _
def r33_2 : Digits := (encodedSized 4 3 36 0x62599a49649091aa84)
theorem p33_2 : PowerClaim 3 F R32 2 r33_2 := by
  exact mulStep 3 F R32 R32 r33_2 (encodedSized 4 2 31 0x1146002569016825) R32 7 1 1 2 (by decide) u33 u33 (by decide)
theorem p33_3 : PowerClaim 3 F R32 3 R33 := by
  exact mulStep 3 F r33_2 R32 R33 (encodedSized 4 3 33 0x2514aa8a98a249460) R32 7 2 1 3 (by decide) p33_2 u33 (by decide)
theorem frob33 : FrobClaim 3 F 33 R33 :=
  powerStepAt 3 F R32 R33 32 33 (by decide) frob32 p33_3
def R34 : Digits := (encodedSized 4 3 34 0x8aa9166025614aaa5)
theorem u34 : PowerClaim 3 F R33 1 R33 := powOneStep 3 _ _
def r34_2 : Digits := (encodedSized 4 3 35 0x16848821618aa24446)
theorem p34_2 : PowerClaim 3 F R33 2 r34_2 := by
  exact mulStep 3 F R33 R33 r34_2 (encodedSized 4 3 35 0x15a980084a0a545a19) R33 7 1 1 2 (by decide) u34 u34 (by decide)
theorem p34_3 : PowerClaim 3 F R33 3 R34 := by
  exact mulStep 3 F r34_2 R33 R34 (encodedSized 4 3 34 0x89aaa88041642a506) R33 7 2 1 3 (by decide) p34_2 u34 (by decide)
theorem frob34 : FrobClaim 3 F 34 R34 :=
  powerStepAt 3 F R33 R34 33 34 (by decide) frob33 p34_3
def R35 : Digits := (encodedSized 4 3 36 0xaa6699108251a55a84)
theorem u35 : PowerClaim 3 F R34 1 R34 := powOneStep 3 _ _
def r35_2 : Digits := (encodedSized 4 3 35 0x2a5456a856066085a4)
theorem p35_2 : PowerClaim 3 F R34 2 r35_2 := by
  exact mulStep 3 F R34 R34 r35_2 (encodedSized 4 2 31 0x12442a9465840805) R34 7 1 1 2 (by decide) u35 u35 (by decide)
theorem p35_3 : PowerClaim 3 F R34 3 R35 := by
  exact mulStep 3 F r35_2 R34 R35 (encodedSized 4 2 32 0x585a089a885a4540) R34 7 2 1 3 (by decide) p35_2 u35 (by decide)
theorem frob35 : FrobClaim 3 F 35 R35 :=
  powerStepAt 3 F R34 R35 34 35 (by decide) frob34 p35_3
def R36 : Digits := (Digits.leaf [0, 1])
theorem u36 : PowerClaim 3 F R35 1 R35 := powOneStep 3 _ _
def r36_2 : Digits := (encodedSized 4 3 36 0x585199a41696090166)
theorem p36_2 : PowerClaim 3 F R35 2 r36_2 := by
  exact mulStep 3 F R35 R35 r36_2 (encodedSized 4 3 35 0x1826a98415996445a9) R35 7 1 1 2 (by decide) u36 u36 (by decide)
theorem p36_3 : PowerClaim 3 F R35 3 R36 := by
  exact mulStep 3 F r36_2 R35 R36 (encodedSized 4 3 35 0x2624aa52a551a40114) R35 7 2 1 3 (by decide) p36_2 u36 (by decide)
theorem frob36 : FrobClaim 3 F 36 R36 :=
  powerStepAt 3 F R35 R36 35 36 (by decide) frob35 p36_3
theorem coprime1 : FrobCoprime 3 F 1 := by
  refine ⟨coprimeStep 3 1 F R1 (Digits.leaf [0, 2, 0, 1]) (encodedSized 4 3 34 0x8a959650a48814a80) (Digits.leaf [2]) (encoded 2 1 0xc01) (encoded 4 3 0x225451401020002000) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 3 F 2 := by
  refine ⟨coprimeStep 3 2 F R2 (encodedSized 4 1 10 0x40008) (encodedSized 4 3 36 0x8a50600444a2656a48) (encoded 4 1 0x22112) (encoded 8 3 0x2490494922a248a4db08b48a001001) (Digits.leaf [0, 0, 1]) frob2 (by decide) (by decide)⟩
theorem coprime3 : FrobCoprime 3 F 3 := by
  refine ⟨coprimeStep 3 3 F R3 (encodedSized 4 2 28 0x40000000000008) (encodedSized 4 3 36 0xa99a150040a2591a89) (encoded 4 2 0x2a82581860581a) (encoded 16 3 0x10121332444545657776577998969a9a8788898458833434443211200001) (Digits.leaf [0, 0, 1]) frob3 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 3 F 4 := by
  refine ⟨coprimeStep 3 4 F R4 (encodedSized 4 3 36 0xa94a882491aa159686) (encodedSized 4 3 35 0x1a5a68081159806410) (encoded 4 3 0x84840216290200262) (encoded 4 2 0x50a10001124201) (encoded 16 4 0x233334567544545523336775547596345566332430021002012321010000001000000) frob4 (by decide) (by decide)⟩
theorem coprime6 : FrobCoprime 3 F 6 := by
  refine ⟨coprimeStep 3 6 F R6 (encodedSized 4 3 36 0x962088aa565aa92202) (encodedSized 4 3 36 0x59461a655885522258) (encoded 4 3 0x209056511559a984a6) (encoded 4 2 0x100003b008c88401) (encoded 16 4 0x1212213023153455444464748745373674336140320303100000000000000000000010) frob6 (by decide) (by decide)⟩
theorem coprime9 : FrobCoprime 3 F 9 := by
  refine ⟨coprimeStep 3 9 F R9 (encodedSized 4 3 36 0xa9980944995a028409) (encodedSized 4 3 34 0xa226a18a8484068a9) (encoded 4 3 0x1a2a245899a590504) (encoded 4 3 0x4040404b828c0900000000) (encoded 8 4 0x149a6e28e269a9112c900208a0d10400880005002c8282681488) frob9 (by decide) (by decide)⟩
theorem coprime12 : FrobCoprime 3 F 12 := by
  refine ⟨coprimeStep 3 12 F R12 (encodedSized 4 3 36 0x9140a995a59068541a) (encodedSized 4 3 35 0x29956a5564984852a2) (encoded 4 3 0x44984198829985184) (encoded 2 2 0x220000) (encoded 8 4 0xa29125492572ef7f75ed36304da32ccadb442281209098253489) frob12 (by decide) (by decide)⟩
theorem coprime18 : FrobCoprime 3 F 18 := by
  refine ⟨coprimeStep 3 18 F R18 (encodedSized 4 3 34 0x98a5120a5aa2224a2) (encodedSized 4 3 36 0x885266a2046a494a6a) (encoded 4 3 0x1a662951112584464) (Digits.leaf []) (encoded 16 4 0x102021120203041321301135343722537337456656765662554758533332432343211) frob18 (by decide) (by decide)⟩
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
end Factor171
