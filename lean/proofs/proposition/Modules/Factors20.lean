import Encoded
open Polynomial ShiftedPascal.Dense

namespace Factor58
def F : Digits := (encodedSized 16 3 48 0x148339347860472a584277603327a767665778677458688a)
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
def R2 : Digits := (encodedSized 16 3 47 0x5a21194633aa3683883a04029a3222220179917a9002252)
theorem u2 : PowerClaim 11 F R1 1 R1 := powOneStep 11 _ _
def r2_2 : Digits := (encodedSized 2 2 23 0x400000)
theorem p2_2 : PowerClaim 11 F R1 2 r2_2 := by
  exact mulStep 11 F R1 R1 r2_2 (Digits.leaf []) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 2 3 45 0x100000000000)
theorem p2_4 : PowerClaim 11 F R1 4 r2_4 := by
  exact mulStep 11 F r2_2 r2_2 r2_4 (Digits.leaf []) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 16 3 47 0x74381a96338a7a7694a412935273945523116882aa91885)
theorem p2_5 : PowerClaim 11 F R1 5 r2_5 := by
  exact mulStep 11 F r2_4 R1 r2_5 (encodedSized 16 1 9 0x17881a345) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 16 3 47 0x736a6a67355391032580828899506187297976941861783)
theorem p2_10 : PowerClaim 11 F R1 10 r2_10 := by
  exact mulStep 11 F r2_5 r2_5 r2_10 (encodedSized 16 3 46 0x53679a6875977269466264934396253644109463947250) R1 7 5 5 10 (by decide) p2_5 p2_5 (by decide)
theorem p2_11 : PowerClaim 11 F R1 11 R2 := by
  exact mulStep 11 F r2_10 R1 R2 (encodedSized 16 1 11 0x78601089aa2) R1 6 10 1 11 (by decide) p2_10 u2 (by decide)
theorem frob2 : FrobClaim 11 F 2 R2 :=
  powerStepAt 11 F R1 R2 1 2 (by decide) frob1 p2_11
def R3 : Digits := (encodedSized 16 3 47 0x8160a6538a884a7365820254238a6467a29796853559670)
theorem u3 : PowerClaim 11 F R2 1 R2 := powOneStep 11 _ _
def r3_2 : Digits := (encodedSized 16 3 47 0x903064513056733042a8622a94455a9a00a8904792a3602)
theorem p3_2 : PowerClaim 11 F R2 2 r3_2 := by
  exact mulStep 11 F R2 R2 r3_2 (encodedSized 16 3 46 0x3089258075159676432aa7379a808178091a0832588a89) R2 7 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 16 3 47 0x96122793a82270a37682470664a388a420022a418626037)
theorem p3_4 : PowerClaim 11 F R2 4 r3_4 := by
  exact mulStep 11 F r3_2 r3_2 r3_4 (encodedSized 16 3 46 0x46933a409668a902551079a1148705615052a913599753) R2 7 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 16 3 47 0x6744113724837115747a08551404a948826863361161225)
theorem p3_5 : PowerClaim 11 F R2 5 r3_5 := by
  exact mulStep 11 F r3_4 R2 r3_5 (encodedSized 16 3 46 0x16761384558a68767491720109a3082537981a362983a2) R2 7 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 16 3 47 0x4a875023039637154706208a8352774a401522423101844)
theorem p3_10 : PowerClaim 11 F R2 10 r3_10 := by
  exact mulStep 11 F r3_5 r3_5 r3_10 (encodedSized 16 3 46 0x3655834a058357271598830676771657a9071276549531) R2 7 5 5 10 (by decide) p3_5 p3_5 (by decide)
theorem p3_11 : PowerClaim 11 F R2 11 R3 := by
  exact mulStep 11 F r3_10 R2 R3 (encodedSized 16 3 46 0x9a39847154493902644a16440994974765509562807a33) R2 7 10 1 11 (by decide) p3_10 u3 (by decide)
theorem frob3 : FrobClaim 11 F 3 R3 :=
  powerStepAt 11 F R2 R3 2 3 (by decide) frob2 p3_11
def R4 : Digits := (encodedSized 16 3 47 0xa80993386135a28a54790845a2294267139a550a74a3376)
theorem u4 : PowerClaim 11 F R3 1 R3 := powOneStep 11 _ _
def r4_2 : Digits := (encodedSized 16 3 47 0x127612379394697504a51aa55a69819a179a67918694371)
theorem p4_2 : PowerClaim 11 F R3 2 r4_2 := by
  exact mulStep 11 F R3 R3 r4_2 (encodedSized 16 3 46 0x92605226134a6845711470a57143783a17022424529541) R3 7 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 16 3 47 0xa1043a546426a1845939778406947346502389058688459)
theorem p4_4 : PowerClaim 11 F R3 4 r4_4 := by
  exact mulStep 11 F r4_2 r4_2 r4_4 (encodedSized 16 3 46 0x10a846678356863294a3062a0401886633392638250208) R3 7 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 16 3 47 0x122582548283913287741a7aa28769a762174317319a92a)
theorem p4_5 : PowerClaim 11 F R3 5 r4_5 := by
  exact mulStep 11 F r4_4 R3 r4_5 (encodedSized 16 3 46 0x36266a4308751a93077a9094329570a513529a0023198a) R3 7 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 16 3 47 0x926a71a15130033548245808483236646063102a880a7a3)
theorem p4_10 : PowerClaim 11 F R3 10 r4_10 := by
  exact mulStep 11 F r4_5 r4_5 r4_10 (encodedSized 16 3 46 0x1004a8356410a85457a6a3780066616067602187359282) R3 7 5 5 10 (by decide) p4_5 p4_5 (by decide)
theorem p4_11 : PowerClaim 11 F R3 11 R4 := by
  exact mulStep 11 F r4_10 R3 R4 (encodedSized 16 3 46 0x618724419741a258a84768859862039938218a52969416) R3 7 10 1 11 (by decide) p4_10 u4 (by decide)
theorem frob4 : FrobClaim 11 F 4 R4 :=
  powerStepAt 11 F R3 R4 3 4 (by decide) frob3 p4_11
def R5 : Digits := (encodedSized 16 3 47 0x283651297530a82304788489531090789a118a15226a011)
theorem u5 : PowerClaim 11 F R4 1 R4 := powOneStep 11 _ _
def r5_2 : Digits := (encodedSized 16 3 46 0x20a9099320026270a1a6218973a00236647282417105a0)
theorem p5_2 : PowerClaim 11 F R4 2 r5_2 := by
  exact mulStep 11 F R4 R4 r5_2 (encodedSized 16 3 46 0x1242071535190187a350a78473401a020892456a862318) R4 7 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 16 3 47 0x2343856742064686781a973194450982610374289697a43)
theorem p5_4 : PowerClaim 11 F R4 4 r5_4 := by
  exact mulStep 11 F r5_2 r5_2 r5_4 (encodedSized 16 3 44 0x466752898127849837341607388a3319903821765463) R4 7 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 16 3 47 0x519094304a38052aa4a9352824675603724605742760932)
theorem p5_5 : PowerClaim 11 F R4 5 r5_5 := by
  exact mulStep 11 F r5_4 R4 r5_5 (encodedSized 16 3 46 0x9a703631331731460a72500957637889a0464077704866) R4 7 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 16 3 47 0x49999a571292280a03453293363280026977398398a5329)
theorem p5_10 : PowerClaim 11 F R4 10 r5_10 := by
  exact mulStep 11 F r5_5 r5_5 r5_10 (encodedSized 16 3 46 0x39908081a137a83aa646298576445a56635a57786a2785) R4 7 5 5 10 (by decide) p5_5 p5_5 (by decide)
theorem p5_11 : PowerClaim 11 F R4 11 R5 := by
  exact mulStep 11 F r5_10 R4 R5 (encodedSized 16 3 46 0x765a6389594a9447761aa8100806a44688011449815a82) R4 7 10 1 11 (by decide) p5_10 u5 (by decide)
theorem frob5 : FrobClaim 11 F 5 R5 :=
  powerStepAt 11 F R4 R5 4 5 (by decide) frob4 p5_11
def R6 : Digits := (encodedSized 16 3 47 0xa5205196883664007365396479a917078648003763021a9)
theorem u6 : PowerClaim 11 F R5 1 R5 := powOneStep 11 _ _
def r6_2 : Digits := (encodedSized 16 3 47 0x865000aa8a7379a294789361519706a363a232704910074)
theorem p6_2 : PowerClaim 11 F R5 2 r6_2 := by
  exact mulStep 11 F R5 R5 r6_2 (encodedSized 16 3 46 0x452117a515959255824867818472631363265203264273) R5 7 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 16 3 47 0xa3106575774022443231302a40475334a57132279783614)
theorem p6_4 : PowerClaim 11 F R5 4 r6_4 := by
  exact mulStep 11 F r6_2 r6_2 r6_4 (encodedSized 16 3 46 0x952759797505779667a411a7367940153797922275363a) R5 7 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 16 3 47 0x2443615291940596017a9a95117408690588095863a5215)
theorem p6_5 : PowerClaim 11 F R5 5 r6_5 := by
  exact mulStep 11 F r6_4 R5 r6_5 (encodedSized 16 3 46 0x9648779917432139818931393477199233a9269365a241) R5 7 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 16 3 47 0x4815692aa0426849a38093904423137a8775a9861848598)
theorem p6_10 : PowerClaim 11 F R5 10 r6_10 := by
  exact mulStep 11 F r6_5 r6_5 r6_10 (encodedSized 16 3 46 0x400a1022081759894158aa1a3327397405311951153665) R5 7 5 5 10 (by decide) p6_5 p6_5 (by decide)
theorem p6_11 : PowerClaim 11 F R5 11 R6 := by
  exact mulStep 11 F r6_10 R5 R6 (encodedSized 16 3 46 0x855466a0a69656650478586664170996533353a8832311) R5 7 10 1 11 (by decide) p6_10 u6 (by decide)
theorem frob6 : FrobClaim 11 F 6 R6 :=
  powerStepAt 11 F R5 R6 5 6 (by decide) frob5 p6_11
def R7 : Digits := (encodedSized 16 3 47 0x467218231866984191977a58863a3842495338a34835a64)
theorem u7 : PowerClaim 11 F R6 1 R6 := powOneStep 11 _ _
def r7_2 : Digits := (encodedSized 16 3 47 0x4350a9868a3001866323398465544839186880061023628)
theorem p7_2 : PowerClaim 11 F R6 2 r7_2 := by
  exact mulStep 11 F R6 R6 r7_2 (encodedSized 16 3 46 0x183734a26271824a581087450a6a3791a464573a756684) R6 7 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 16 3 47 0x30693431249988475669762a66840066387784030551471)
theorem p7_4 : PowerClaim 11 F R6 4 r7_4 := by
  exact mulStep 11 F r7_2 r7_2 r7_4 (encodedSized 16 3 46 0x5440207760a01233173a75582a531764a6704aa72938a3) R6 7 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 16 3 47 0x47aa7139a218231aa240423543360683402913128328005)
theorem p7_5 : PowerClaim 11 F R6 5 r7_5 := by
  exact mulStep 11 F r7_4 R6 r7_5 (encodedSized 16 3 46 0x854738a6aaa49990841201305336a675a462562387a057) R6 7 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 16 3 47 0x13a6138290082054708a3468639966789078642301a5207)
theorem p7_10 : PowerClaim 11 F R6 10 r7_10 := by
  exact mulStep 11 F r7_5 r7_5 r7_10 (encodedSized 16 3 46 0x5305a73034105a3968907912206a5453a23897559864a4) R6 7 5 5 10 (by decide) p7_5 p7_5 (by decide)
theorem p7_11 : PowerClaim 11 F R6 11 R7 := by
  exact mulStep 11 F r7_10 R6 R7 (encodedSized 16 3 46 0xa62829406986723662708715793691a950873709186a37) R6 7 10 1 11 (by decide) p7_10 u7 (by decide)
theorem frob7 : FrobClaim 11 F 7 R7 :=
  powerStepAt 11 F R6 R7 6 7 (by decide) frob6 p7_11
def R8 : Digits := (encodedSized 16 3 47 0x1514a58942238601057836411144aa6a207409406531270)
theorem u8 : PowerClaim 11 F R7 1 R7 := powOneStep 11 _ _
def r8_2 : Digits := (encodedSized 16 3 47 0x634532957497171551582180209981384918579263a8893)
theorem p8_2 : PowerClaim 11 F R7 2 r8_2 := by
  exact mulStep 11 F R7 R7 r8_2 (encodedSized 16 3 46 0x5662360924a88404251548738a3096590035053249a809) R7 7 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 16 3 47 0x59857860aa1673069818856315a504a748911720a903137)
theorem p8_4 : PowerClaim 11 F R7 4 r8_4 := by
  exact mulStep 11 F r8_2 r8_2 r8_4 (encodedSized 16 3 46 0x323392088143819345a348a8228734825277325a1852a9) R7 7 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 16 3 47 0x8725666442469053352a6aa1a3a2384a004436308858568)
theorem p8_5 : PowerClaim 11 F R7 5 r8_5 := by
  exact mulStep 11 F r8_4 R7 r8_5 (encodedSized 16 3 46 0x98640859aaaa7064910287950831775a89882a27332312) R7 7 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 16 3 47 0x57680923677790589234717981462427a24323417428625)
theorem p8_10 : PowerClaim 11 F R7 10 r8_10 := by
  exact mulStep 11 F r8_5 r8_5 r8_10 (encodedSized 16 3 46 0x9a2442a20853295674863111aa698278a91a0361365567) R7 7 5 5 10 (by decide) p8_5 p8_5 (by decide)
theorem p8_11 : PowerClaim 11 F R7 11 R8 := by
  exact mulStep 11 F r8_10 R7 R8 (encodedSized 16 3 46 0x9076248758066a0711315780a900235045706903923a72) R7 7 10 1 11 (by decide) p8_10 u8 (by decide)
theorem frob8 : FrobClaim 11 F 8 R8 :=
  powerStepAt 11 F R7 R8 7 8 (by decide) frob7 p8_11
def R9 : Digits := (encodedSized 16 3 47 0x9272426385504193a04194a221498517314714150221665)
theorem u9 : PowerClaim 11 F R8 1 R8 := powOneStep 11 _ _
def r9_2 : Digits := (encodedSized 16 3 47 0x6493323a96100a87450a738084825916017aa521317a550)
theorem p9_2 : PowerClaim 11 F R8 2 r9_2 := by
  exact mulStep 11 F R8 R8 r9_2 (encodedSized 16 3 46 0x16690175128a599689a19a9a798476a823908297561750) R8 7 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 16 3 47 0x1020706826415892a44514041aaa8933629328713828559)
theorem p9_4 : PowerClaim 11 F R8 4 r9_4 := by
  exact mulStep 11 F r9_2 r9_2 r9_4 (encodedSized 16 3 46 0x3309a9274a59004338375426a204a64400358a7275a809) R8 7 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 16 3 47 0x4979060110838547054982735783a2825137221a0893584)
theorem p9_5 : PowerClaim 11 F R8 5 r9_5 := by
  exact mulStep 11 F r9_4 R8 r9_5 (encodedSized 16 3 46 0x11266243a3464a280122067460291784480aa1249849a4) R8 7 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 16 3 47 0x96395423224a193788872908818703409882564716045a0)
theorem p9_10 : PowerClaim 11 F R8 10 r9_10 := by
  exact mulStep 11 F r9_5 r9_5 r9_10 (encodedSized 16 3 46 0x58a279778a97a90396a050188863740524068251559056) R8 7 5 5 10 (by decide) p9_5 p9_5 (by decide)
theorem p9_11 : PowerClaim 11 F R8 11 R9 := by
  exact mulStep 11 F r9_10 R8 R9 (encodedSized 16 3 46 0x949478535142311a2a8937152953a6060066538a245325) R8 7 10 1 11 (by decide) p9_10 u9 (by decide)
theorem frob9 : FrobClaim 11 F 9 R9 :=
  powerStepAt 11 F R8 R9 8 9 (by decide) frob8 p9_11
def R10 : Digits := (encodedSized 16 3 47 0x66899970807165881a64839a831a70267270740568a18aa)
theorem u10 : PowerClaim 11 F R9 1 R9 := powOneStep 11 _ _
def r10_2 : Digits := (encodedSized 16 3 47 0x6887451a8603802723a8113024758aa2a10500740896681)
theorem p10_2 : PowerClaim 11 F R9 2 r10_2 := by
  exact mulStep 11 F R9 R9 r10_2 (encodedSized 16 3 46 0x497764a4150651211320316896a33476866841086a9a99) R9 7 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 16 3 47 0xa83209151a63613a6047302782a00782724383460a07458)
theorem p10_4 : PowerClaim 11 F R9 4 r10_4 := by
  exact mulStep 11 F r10_2 r10_2 r10_4 (encodedSized 16 3 46 0x3791806840495699897824585285257508501549166317) R9 7 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 16 3 47 0x4818495436a80a9259a9184065666617961664469911851)
theorem p10_5 : PowerClaim 11 F R9 5 r10_5 := by
  exact mulStep 11 F r10_4 R9 r10_5 (encodedSized 16 3 46 0x2734363a3a68120a41a01a7a15468537a155329a624155) R9 7 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 16 3 47 0xa275a60a411aa161a2a72554547757452945a6074919a95)
theorem p10_10 : PowerClaim 11 F R9 10 r10_10 := by
  exact mulStep 11 F r10_5 r10_5 r10_10 (encodedSized 16 3 46 0x50a3a2422208a2a728284220aa9691026a839857962794) R9 7 5 5 10 (by decide) p10_5 p10_5 (by decide)
theorem p10_11 : PowerClaim 11 F R9 11 R10 := by
  exact mulStep 11 F r10_10 R9 R10 (encodedSized 16 3 46 0x2818214137a929a4234033939958903274629276282127) R9 7 10 1 11 (by decide) p10_10 u10 (by decide)
theorem frob10 : FrobClaim 11 F 10 R10 :=
  powerStepAt 11 F R9 R10 9 10 (by decide) frob9 p10_11
def R11 : Digits := (encodedSized 16 3 47 0xa4474222225322104545855510472968628320505305501)
theorem u11 : PowerClaim 11 F R10 1 R10 := powOneStep 11 _ _
def r11_2 : Digits := (encodedSized 16 3 47 0x9595a82804288322a874a83820315833638333722621350)
theorem p11_2 : PowerClaim 11 F R10 2 r11_2 := by
  exact mulStep 11 F R10 R10 r11_2 (encodedSized 16 3 46 0x3501a6368411a786455249934200781aa97504130a836a) R10 7 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 16 3 47 0x86173455039681149404562620724999652322700118537)
theorem p11_4 : PowerClaim 11 F R10 4 r11_4 := by
  exact mulStep 11 F r11_2 r11_2 r11_4 (encodedSized 16 3 46 0x482870894239962a342705064865617500613765862247) R10 7 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 16 3 47 0x98136819aaa9696501301836537035aa56a217221565297)
theorem p11_5 : PowerClaim 11 F R10 5 r11_5 := by
  exact mulStep 11 F r11_4 R10 r11_5 (encodedSized 16 3 46 0x420812328011385233984504806304232422745362a3a3) R10 7 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 16 3 47 0x89a488816695350594791141968304253116207a1227672)
theorem p11_10 : PowerClaim 11 F R10 10 r11_10 := by
  exact mulStep 11 F r11_5 r11_5 r11_10 (encodedSized 16 3 46 0x4702663a550883775532816056a3494125a48269250508) R10 7 5 5 10 (by decide) p11_5 p11_5 (by decide)
theorem p11_11 : PowerClaim 11 F R10 11 R11 := by
  exact mulStep 11 F r11_10 R10 R11 (encodedSized 16 3 46 0x4901902134a704674506a342523925447a3aa857a4a403) R10 7 10 1 11 (by decide) p11_10 u11 (by decide)
theorem frob11 : FrobClaim 11 F 11 R11 :=
  powerStepAt 11 F R10 R11 10 11 (by decide) frob10 p11_11
def R12 : Digits := (encodedSized 16 3 47 0x1a2a989a916a2618165821577aa93740135523845562605)
theorem u12 : PowerClaim 11 F R11 1 R11 := powOneStep 11 _ _
def r12_2 : Digits := (encodedSized 16 3 47 0x944155310125434082245140639960230a0837076839335)
theorem p12_2 : PowerClaim 11 F R11 2 r12_2 := by
  exact mulStep 11 F R11 R11 r12_2 (encodedSized 16 3 46 0x1a47453678960aa0149957307921090908041256084824) R11 7 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 16 3 47 0x52251a0935618121297937234a92112266404331280473a)
theorem p12_4 : PowerClaim 11 F R11 4 r12_4 := by
  exact mulStep 11 F r12_2 r12_2 r12_4 (encodedSized 16 3 46 0x4189a7a20311086386045578080090119864a678887377) R11 7 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 16 3 46 0x82546338a0913858255a9342848a69113aa25a35125263)
theorem p12_5 : PowerClaim 11 F R11 5 r12_5 := by
  exact mulStep 11 F r12_4 R11 r12_5 (encodedSized 16 3 46 0x6522457a36a1862a7646800155360a0925319442948424) R11 7 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 16 3 47 0x6665460258911662a05690a78815556a86581394327a934)
theorem p12_10 : PowerClaim 11 F R11 10 r12_10 := by
  exact mulStep 11 F r12_5 r12_5 r12_10 (encodedSized 16 3 44 0x976a176528391018696558564503143599438a410846) R11 7 5 5 10 (by decide) p12_5 p12_5 (by decide)
theorem p12_11 : PowerClaim 11 F R11 11 R12 := by
  exact mulStep 11 F r12_10 R11 R12 (encodedSized 16 3 46 0x59a2994246a1219597526a7a4413923439902280885351) R11 7 10 1 11 (by decide) p12_10 u12 (by decide)
theorem frob12 : FrobClaim 11 F 12 R12 :=
  powerStepAt 11 F R11 R12 11 12 (by decide) frob11 p12_11
def R13 : Digits := (encodedSized 16 3 47 0x1055880193626a42a0a645993617957a508940853996396)
theorem u13 : PowerClaim 11 F R12 1 R12 := powOneStep 11 _ _
def r13_2 : Digits := (encodedSized 16 3 47 0x54447112859572412545562396914231505802a478634a6)
theorem p13_2 : PowerClaim 11 F R12 2 r13_2 := by
  exact mulStep 11 F R12 R12 r13_2 (encodedSized 16 3 46 0x15aa78820931a2294630a6942163a51230467758a04913) R12 7 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 16 3 47 0x691a0a046482877664685a3118833655106880528001933)
theorem p13_4 : PowerClaim 11 F R12 4 r13_4 := by
  exact mulStep 11 F r13_2 r13_2 r13_4 (encodedSized 16 3 46 0x368575023a28a586975609701301a50886715338907340) R12 7 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 16 3 47 0x427013a84182323543a717a037a61aa09456697a15246aa)
theorem p13_5 : PowerClaim 11 F R12 5 r13_5 := by
  exact mulStep 11 F r13_4 R12 r13_5 (encodedSized 16 3 46 0x617049a582985a092a5627444a4040759037748699a5a6) R12 7 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 16 3 47 0xa324042a780a3035949229043295a4249a487161a2800a8)
theorem p13_10 : PowerClaim 11 F R12 10 r13_10 := by
  exact mulStep 11 F r13_5 r13_5 r13_10 (encodedSized 16 3 46 0x573089791aa9746574291819662a342136796262493797) R12 7 5 5 10 (by decide) p13_5 p13_5 (by decide)
theorem p13_11 : PowerClaim 11 F R12 11 R13 := by
  exact mulStep 11 F r13_10 R12 R13 (encodedSized 16 3 46 0xa86139913596aa94a9332482929706105711803a25966a) R12 7 10 1 11 (by decide) p13_10 u13 (by decide)
theorem frob13 : FrobClaim 11 F 13 R13 :=
  powerStepAt 11 F R12 R13 12 13 (by decide) frob12 p13_11
def R14 : Digits := (encodedSized 16 3 47 0xa17a99aa943785419a3765371660a904027628230749513)
theorem u14 : PowerClaim 11 F R13 1 R13 := powOneStep 11 _ _
def r14_2 : Digits := (encodedSized 16 3 47 0xa79895657292607613282453a6675106283984329564484)
theorem p14_2 : PowerClaim 11 F R13 2 r14_2 := by
  exact mulStep 11 F R13 R13 r14_2 (encodedSized 16 3 46 0x17705698270211406a41524a2596184165864295a3a671) R13 7 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 16 3 47 0xa540a747567730476194a96072396810237245107201202)
theorem p14_4 : PowerClaim 11 F R13 4 r14_4 := by
  exact mulStep 11 F r14_2 r14_2 r14_4 (encodedSized 16 3 46 0x147342a9a357a07647613633915657083156564067a308) R13 7 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 16 3 47 0x389241a6391740727823883976872244125583403416848)
theorem p14_5 : PowerClaim 11 F R13 5 r14_5 := by
  exact mulStep 11 F r14_4 R13 r14_5 (encodedSized 16 3 46 0xa94197a48637a189a907552671a6a910823416a6465897) R13 7 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 16 3 47 0x87681333195a25279931767a62365729311074a61aa1498)
theorem p14_10 : PowerClaim 11 F R13 10 r14_10 := by
  exact mulStep 11 F r14_5 r14_5 r14_10 (encodedSized 16 3 46 0x9198372263820a37327a211264919a353016a12880083a) R13 7 5 5 10 (by decide) p14_5 p14_5 (by decide)
theorem p14_11 : PowerClaim 11 F R13 11 R14 := by
  exact mulStep 11 F r14_10 R13 R14 (encodedSized 16 3 46 0x8858a039571a044460044435604827043148a3083213aa) R13 7 10 1 11 (by decide) p14_10 u14 (by decide)
theorem frob14 : FrobClaim 11 F 14 R14 :=
  powerStepAt 11 F R13 R14 13 14 (by decide) frob13 p14_11
def R15 : Digits := (encodedSized 16 3 47 0x281285170331999136aa430246403a30617333a76354044)
theorem u15 : PowerClaim 11 F R14 1 R14 := powOneStep 11 _ _
def r15_2 : Digits := (encodedSized 16 3 47 0x2803007a8a360832422908a2291a0559644739559146181)
theorem p15_2 : PowerClaim 11 F R14 2 r15_2 := by
  exact mulStep 11 F R14 R14 r15_2 (encodedSized 16 3 46 0x153501585a02495113a01654953527584a833097302443) R14 7 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 16 3 47 0x97949a2a1a07662049490a308593503894913820a6a40a3)
theorem p15_4 : PowerClaim 11 F R14 4 r15_4 := by
  exact mulStep 11 F r15_2 r15_2 r15_4 (encodedSized 16 3 46 0x4510240830597915a56a342a93876508342171058108a2) R14 7 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 16 3 46 0x263097802a6008682476240130040a8a92949a91540134)
theorem p15_5 : PowerClaim 11 F R14 5 r15_5 := by
  exact mulStep 11 F r15_4 R14 r15_5 (encodedSized 16 3 46 0x25397912712602069562526a79353a1a4a517420705376) R14 7 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 16 3 47 0x69440261079a5a626312702528306aa55244a506a332039)
theorem p15_10 : PowerClaim 11 F R14 10 r15_10 := by
  exact mulStep 11 F r15_5 r15_5 r15_10 (encodedSized 16 3 44 0x48628a23355944356497902a414974169973316a8404) R14 7 5 5 10 (by decide) p15_5 p15_5 (by decide)
theorem p15_11 : PowerClaim 11 F R14 11 R15 := by
  exact mulStep 11 F r15_10 R14 R15 (encodedSized 16 3 46 0x5a0682760aaa947258084144609810107747a284699a0a) R14 7 10 1 11 (by decide) p15_10 u15 (by decide)
theorem frob15 : FrobClaim 11 F 15 R15 :=
  powerStepAt 11 F R14 R15 14 15 (by decide) frob14 p15_11
def R16 : Digits := (encodedSized 16 3 47 0x17517a959750256939600343337350627963319a29a7549)
theorem u16 : PowerClaim 11 F R15 1 R15 := powOneStep 11 _ _
def r16_2 : Digits := (encodedSized 16 3 47 0x35aa877744524a00665aa62605240979a01955a773864a0)
theorem p16_2 : PowerClaim 11 F R15 2 r16_2 := by
  exact mulStep 11 F R15 R15 r16_2 (encodedSized 16 3 46 0x4557373075aa1a862491a8204639911a74120299343246) R15 7 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 16 3 47 0x48438215685038377a3262421660223a9a100523454a388)
theorem p16_4 : PowerClaim 11 F R15 4 r16_4 := by
  exact mulStep 11 F r16_2 r16_2 r16_4 (encodedSized 16 3 46 0x954092a0a09716a80929a169373a416478393194423468) R15 7 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 16 3 47 0x69a96243a0841a850259546239956699a00475771318862)
theorem p16_5 : PowerClaim 11 F R15 5 r16_5 := by
  exact mulStep 11 F r16_4 R15 r16_5 (encodedSized 16 3 46 0x853076580929171449022332a1824104a4319899a252a3) R15 7 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 16 3 47 0x60a2335776239007901448aa24833a8838a35570a693a56)
theorem p16_10 : PowerClaim 11 F R15 10 r16_10 := by
  exact mulStep 11 F r16_5 r16_5 r16_10 (encodedSized 16 3 46 0x3829711a416745a921022408093073679179a098616082) R15 7 5 5 10 (by decide) p16_5 p16_5 (by decide)
theorem p16_11 : PowerClaim 11 F R15 11 R16 := by
  exact mulStep 11 F r16_10 R15 R16 (encodedSized 16 3 46 0x107a340080389581500423235350101514912126170857) R15 7 10 1 11 (by decide) p16_10 u16 (by decide)
theorem frob16 : FrobClaim 11 F 16 R16 :=
  powerStepAt 11 F R15 R16 15 16 (by decide) frob15 p16_11
def R17 : Digits := (encodedSized 16 3 47 0x9549a1845a35096240a57688aa2426492117197818286a6)
theorem u17 : PowerClaim 11 F R16 1 R16 := powOneStep 11 _ _
def r17_2 : Digits := (encodedSized 16 3 47 0x10785406242615954760281037023388788814a450a62a4)
theorem p17_2 : PowerClaim 11 F R16 2 r17_2 := by
  exact mulStep 11 F R16 R16 r17_2 (encodedSized 16 3 46 0x1a00996511888862a9701630119a415226796348300540) R16 7 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 16 3 47 0xa3373455458714645037980742912090384054a89709708)
theorem p17_4 : PowerClaim 11 F R16 4 r17_4 := by
  exact mulStep 11 F r17_2 r17_2 r17_4 (encodedSized 16 3 46 0x170192756a84622661a8576309113475363087324216a3) R16 7 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 16 3 47 0x9100952062a368383781724a712569a5a911446413aa006)
theorem p17_5 : PowerClaim 11 F R16 5 r17_5 := by
  exact mulStep 11 F r17_4 R16 r17_5 (encodedSized 16 3 46 0xa0533a1a497702a8820093039076831324035931806410) R16 7 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 16 3 47 0x88870549a214aa8495309a59a3953978920747797791077)
theorem p17_10 : PowerClaim 11 F R16 10 r17_10 := by
  exact mulStep 11 F r17_5 r17_5 r17_10 (encodedSized 16 3 46 0x4257aa331429a7954525634798337791483566a296a364) R16 7 5 5 10 (by decide) p17_5 p17_5 (by decide)
theorem p17_11 : PowerClaim 11 F R16 11 R17 := by
  exact mulStep 11 F r17_10 R16 R17 (encodedSized 16 3 46 0x8a07560354a7784626a377273560876372335043332929) R16 7 10 1 11 (by decide) p17_10 u17 (by decide)
theorem frob17 : FrobClaim 11 F 17 R17 :=
  powerStepAt 11 F R16 R17 16 17 (by decide) frob16 p17_11
def R18 : Digits := (encodedSized 16 3 47 0x979857675a010020a1a3522762078140656731302475502)
theorem u18 : PowerClaim 11 F R17 1 R17 := powOneStep 11 _ _
def r18_2 : Digits := (encodedSized 16 3 47 0x78601a6899a3479939798a59456080771321137683a3926)
theorem p18_2 : PowerClaim 11 F R17 2 r18_2 := by
  exact mulStep 11 F R17 R17 r18_2 (encodedSized 16 3 46 0x4805a62178655a2512203536364566203069531121a053) R17 7 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 16 3 47 0x6823028540027a10872416345080aa22641025380444072)
theorem p18_4 : PowerClaim 11 F R17 4 r18_4 := by
  exact mulStep 11 F r18_2 r18_2 r18_4 (encodedSized 16 3 46 0x5440224237113a2952413683a3088157a6501779994a8a) R17 7 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 16 3 47 0x9432a3894403203506717a817605903555974aa7198332a)
theorem p18_5 : PowerClaim 11 F R17 5 r18_5 := by
  exact mulStep 11 F r18_4 R17 r18_5 (encodedSized 16 3 46 0xa7791325a95986431a47254741a4247073631a83882119) R17 7 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 16 3 47 0x16706221648886634473a7a52a899a12480291247023187)
theorem p18_10 : PowerClaim 11 F R17 10 r18_10 := by
  exact mulStep 11 F r18_5 r18_5 r18_10 (encodedSized 16 3 46 0x4113557a62a83a3a75a9457427595653538a1a03069356) R17 7 5 5 10 (by decide) p18_5 p18_5 (by decide)
theorem p18_11 : PowerClaim 11 F R17 11 R18 := by
  exact mulStep 11 F r18_10 R17 R18 (encodedSized 16 3 46 0x91a49143149320984651453836a9562a2a990a05406224) R17 7 10 1 11 (by decide) p18_10 u18 (by decide)
theorem frob18 : FrobClaim 11 F 18 R18 :=
  powerStepAt 11 F R17 R18 17 18 (by decide) frob17 p18_11
def R19 : Digits := (encodedSized 16 3 47 0x6745312158234488239424921007a826a16179319747a61)
theorem u19 : PowerClaim 11 F R18 1 R18 := powOneStep 11 _ _
def r19_2 : Digits := (encodedSized 16 3 47 0x25695820236964052283a572082178886aa0aaa5633a328)
theorem p19_2 : PowerClaim 11 F R18 2 r19_2 := by
  exact mulStep 11 F R18 R18 r19_2 (encodedSized 16 3 46 0x40340a1266a922096203020821951a60601a3194958114) R18 7 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 16 3 47 0x8908041416a967483926a0321474075692312a26289089a)
theorem p19_4 : PowerClaim 11 F R18 4 r19_4 := by
  exact mulStep 11 F r19_2 r19_2 r19_4 (encodedSized 16 3 46 0x4414a1501458194430904621386a46a0a0298a19356971) R18 7 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 16 3 47 0x57582130908a827826505478a1517396572977304643522)
theorem p19_5 : PowerClaim 11 F R18 5 r19_5 := by
  exact mulStep 11 F r19_4 R18 r19_5 (encodedSized 16 3 46 0x6397898a480256077284779926582484150269515a5054) R18 7 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 16 3 47 0x202731a934182791092326111297389464a744090007a29)
theorem p19_10 : PowerClaim 11 F R18 10 r19_10 := by
  exact mulStep 11 F r19_5 r19_5 r19_10 (encodedSized 16 3 46 0x3388a95a6611680291235484161930316947526244a115) R18 7 5 5 10 (by decide) p19_5 p19_5 (by decide)
theorem p19_11 : PowerClaim 11 F R18 11 R19 := by
  exact mulStep 11 F r19_10 R18 R19 (encodedSized 16 3 46 0x783779976050a669944668441648429797a84aa33a1295) R18 7 10 1 11 (by decide) p19_10 u19 (by decide)
theorem frob19 : FrobClaim 11 F 19 R19 :=
  powerStepAt 11 F R18 R19 18 19 (by decide) frob18 p19_11
def R20 : Digits := (encodedSized 16 3 47 0x897481979288733740107330708769270988a2a27a21aa4)
theorem u20 : PowerClaim 11 F R19 1 R19 := powOneStep 11 _ _
def r20_2 : Digits := (encodedSized 16 3 47 0xa500676a5600199908557a0438313837902306091157a92)
theorem p20_2 : PowerClaim 11 F R19 2 r20_2 := by
  exact mulStep 11 F R19 R19 r20_2 (encodedSized 16 3 46 0x36569593102677323882a6633938013a10919897871251) R19 7 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 16 3 47 0x7166617081865615089267258a387090972687a6aa5403a)
theorem p20_4 : PowerClaim 11 F R19 4 r20_4 := by
  exact mulStep 11 F r20_2 r20_2 r20_4 (encodedSized 16 3 46 0x1874a83710534218905815447764954470949aa3449346) R19 7 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 16 3 47 0x88581602982a6a468153092135aa482779a6153996a3972)
theorem p20_5 : PowerClaim 11 F R19 5 r20_5 := by
  exact mulStep 11 F r20_4 R19 r20_5 (encodedSized 16 3 46 0x9804668165a529607961192524619145859795237a2013) R19 7 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 16 3 47 0x73843a330946075608a7346149174266610755377096725)
theorem p20_10 : PowerClaim 11 F R19 10 r20_10 := by
  exact mulStep 11 F r20_5 r20_5 r20_10 (encodedSized 16 3 46 0x94124986275558873160777515a8464547662589a99641) R19 7 5 5 10 (by decide) p20_5 p20_5 (by decide)
theorem p20_11 : PowerClaim 11 F R19 11 R20 := by
  exact mulStep 11 F r20_10 R19 R20 (encodedSized 16 3 46 0x990637556952246aaaa8096226109437a34a11a920113a) R19 7 10 1 11 (by decide) p20_10 u20 (by decide)
theorem frob20 : FrobClaim 11 F 20 R20 :=
  powerStepAt 11 F R19 R20 19 20 (by decide) frob19 p20_11
def R21 : Digits := (encodedSized 16 3 47 0xaaaa730642a116a42a95868008861a7890a4324304694a8)
theorem u21 : PowerClaim 11 F R20 1 R20 := powOneStep 11 _ _
def r21_2 : Digits := (encodedSized 16 3 46 0x1296213346739273310a0a650a5a470439147761776322)
theorem p21_2 : PowerClaim 11 F R20 2 r21_2 := by
  exact mulStep 11 F R20 R20 r21_2 (encodedSized 16 3 46 0x99845a0005314388894599104769716818149255332688) R20 7 1 1 2 (by decide) u21 u21 (by decide)
def r21_4 : Digits := (encodedSized 16 3 47 0x55988a29188120647771aa6589807aa303802192a194478)
theorem p21_4 : PowerClaim 11 F R20 4 r21_4 := by
  exact mulStep 11 F r21_2 r21_2 r21_4 (encodedSized 16 3 44 0x1030537630517324a152579778a605a7755564798494) R20 7 2 2 4 (by decide) p21_2 p21_2 (by decide)
def r21_5 : Digits := (encodedSized 16 3 47 0x4a554a367526228712a424916865189456a9a9a21a360a9)
theorem p21_5 : PowerClaim 11 F R20 5 r21_5 := by
  exact mulStep 11 F r21_4 R20 r21_5 (encodedSized 16 3 46 0x7209925170900153a22718a8015866912836745115514a) R20 7 4 1 5 (by decide) p21_4 u21 (by decide)
def r21_10 : Digits := (encodedSized 16 3 47 0x56223105545a263019aa09749724801865660404818498a)
theorem p21_10 : PowerClaim 11 F R20 10 r21_10 := by
  exact mulStep 11 F r21_5 r21_5 r21_10 (encodedSized 16 3 46 0x553795801853173377345735414a81951600788702aa86) R20 7 5 5 10 (by decide) p21_5 p21_5 (by decide)
theorem p21_11 : PowerClaim 11 F R20 11 R21 := by
  exact mulStep 11 F r21_10 R20 R21 (encodedSized 16 3 46 0x7a9374739201663536909503600427a120749327020671) R20 7 10 1 11 (by decide) p21_10 u21 (by decide)
theorem frob21 : FrobClaim 11 F 21 R21 :=
  powerStepAt 11 F R20 R21 20 21 (by decide) frob20 p21_11
def R22 : Digits := (encodedSized 16 3 47 0x1037a721542425a349a2a092317aa876228234987624414)
theorem u22 : PowerClaim 11 F R21 1 R21 := powOneStep 11 _ _
def r22_2 : Digits := (encodedSized 16 3 47 0x654a370240418a901a335253921515760379a6203750191)
theorem p22_2 : PowerClaim 11 F R21 2 r22_2 := by
  exact mulStep 11 F R21 R21 r22_2 (encodedSized 16 3 46 0x1935361a53630032a489784852a8237a97418a2841a053) R21 7 1 1 2 (by decide) u22 u22 (by decide)
def r22_4 : Digits := (encodedSized 16 3 47 0x68511825a975a825412a11a1338a74662274679928a9995)
theorem p22_4 : PowerClaim 11 F R21 4 r22_4 := by
  exact mulStep 11 F r22_2 r22_2 r22_4 (encodedSized 16 3 46 0x340970024190798715066a440465a0a799047264664a14) R21 7 2 2 4 (by decide) p22_2 p22_2 (by decide)
def r22_5 : Digits := (encodedSized 16 3 47 0x6024448971632296a6613399349998581773557324718a1)
theorem p22_5 : PowerClaim 11 F R21 5 r22_5 := by
  exact mulStep 11 F r22_4 R21 r22_5 (encodedSized 16 3 46 0x5a0625923166756406126a525a58719196597558390555) R21 7 4 1 5 (by decide) p22_4 u22 (by decide)
def r22_10 : Digits := (encodedSized 16 3 47 0xa40955a13226613715054525725545414459808a79a4050)
theorem p22_10 : PowerClaim 11 F R21 10 r22_10 := by
  exact mulStep 11 F r22_5 r22_5 r22_10 (encodedSized 16 3 46 0x3a4900131912978638953262188919372a3a24208740aa) R21 7 5 5 10 (by decide) p22_5 p22_5 (by decide)
theorem p22_11 : PowerClaim 11 F R21 11 R22 := by
  exact mulStep 11 F r22_10 R21 R22 (encodedSized 16 3 46 0x146694740060548237431aa3922577433847877a1a9744) R21 7 10 1 11 (by decide) p22_10 u22 (by decide)
theorem frob22 : FrobClaim 11 F 22 R22 :=
  powerStepAt 11 F R21 R22 21 22 (by decide) frob21 p22_11
def R23 : Digits := (encodedSized 16 3 47 0xa2878a474668528aa6119753a6764717597a6477484a751)
theorem u23 : PowerClaim 11 F R22 1 R22 := powOneStep 11 _ _
def r23_2 : Digits := (encodedSized 16 3 47 0x298a6a789503946791466a895a2025900a38a83532522a5)
theorem p23_2 : PowerClaim 11 F R22 2 r23_2 := by
  exact mulStep 11 F R22 R22 r23_2 (encodedSized 16 3 46 0x17390006579699820151aaa63062aa83203aa115481720) R22 7 1 1 2 (by decide) u23 u23 (by decide)
def r23_4 : Digits := (encodedSized 16 3 47 0x72287110601a2a65a3493057a188a2a7210875a25965007)
theorem p23_4 : PowerClaim 11 F R22 4 r23_4 := by
  exact mulStep 11 F r23_2 r23_2 r23_4 (encodedSized 16 3 46 0x49182566a01836669093763074176000a0a995429a1694) R22 7 2 2 4 (by decide) p23_2 p23_2 (by decide)
def r23_5 : Digits := (encodedSized 16 3 46 0x95a366a86933975a73a5058a477a089aa698a284701026)
theorem p23_5 : PowerClaim 11 F R22 5 r23_5 := by
  exact mulStep 11 F r23_4 R22 r23_5 (encodedSized 16 3 46 0x775a8743036435351259290858825aa682944278607960) R22 7 4 1 5 (by decide) p23_4 u23 (by decide)
def r23_10 : Digits := (encodedSized 16 3 47 0x1a979235720472448127a5645231414733a81a738039910)
theorem p23_10 : PowerClaim 11 F R22 10 r23_10 := by
  exact mulStep 11 F r23_5 r23_5 r23_10 (encodedSized 16 3 44 0x4899613579640128266387766944611326442a8a7188) R22 7 5 5 10 (by decide) p23_5 p23_5 (by decide)
theorem p23_11 : PowerClaim 11 F R22 11 R23 := by
  exact mulStep 11 F r23_10 R22 R23 (encodedSized 16 3 46 0x16277a69027981149904654a030a406689a2433a01a691) R22 7 10 1 11 (by decide) p23_10 u23 (by decide)
theorem frob23 : FrobClaim 11 F 23 R23 :=
  powerStepAt 11 F R22 R23 22 23 (by decide) frob22 p23_11
def R24 : Digits := (encodedSized 16 3 47 0x51692249576779974259778363561052921484918589a3a)
theorem u24 : PowerClaim 11 F R23 1 R23 := powOneStep 11 _ _
def r24_2 : Digits := (encodedSized 16 3 47 0x39956170aa2877a5704a758285a8434102a455145a44806)
theorem p24_2 : PowerClaim 11 F R23 2 r24_2 := by
  exact mulStep 11 F R23 R23 r24_2 (encodedSized 16 3 46 0x1319969485662966119525a18087954885679885489785) R23 7 1 1 2 (by decide) u24 u24 (by decide)
def r24_4 : Digits := (encodedSized 16 3 47 0x318067691a434a177895258aa2636a2481723a130788376)
theorem p24_4 : PowerClaim 11 F R23 4 r24_4 := by
  exact mulStep 11 F r24_2 r24_2 r24_4 (encodedSized 16 3 46 0x9722324561a67549201627777a40727383144060478393) R23 7 2 2 4 (by decide) p24_2 p24_2 (by decide)
def r24_5 : Digits := (encodedSized 16 3 47 0x22626419840347549087526543057148189a9609a2357aa)
theorem p24_5 : PowerClaim 11 F R23 5 r24_5 := by
  exact mulStep 11 F r24_4 R23 r24_5 (encodedSized 16 3 46 0x8670228610087890458655908794166139256843386a54) R23 7 4 1 5 (by decide) p24_4 u24 (by decide)
def r24_10 : Digits := (encodedSized 16 3 47 0x6035557711145a606109389323438065252a19988231263)
theorem p24_10 : PowerClaim 11 F R23 10 r24_10 := by
  exact mulStep 11 F r24_5 r24_5 r24_10 (encodedSized 16 3 46 0x436511133a04305a91649814062565a818329573719492) R23 7 5 5 10 (by decide) p24_5 p24_5 (by decide)
theorem p24_11 : PowerClaim 11 F R23 11 R24 := by
  exact mulStep 11 F r24_10 R23 R24 (encodedSized 16 3 46 0x534a3134712303109991264179541567190641a5983957) R23 7 10 1 11 (by decide) p24_10 u24 (by decide)
theorem frob24 : FrobClaim 11 F 24 R24 :=
  powerStepAt 11 F R23 R24 23 24 (by decide) frob23 p24_11
def R25 : Digits := (encodedSized 16 3 47 0x31aa534692795305663a7115447041218949374a360a663)
theorem u25 : PowerClaim 11 F R24 1 R24 := powOneStep 11 _ _
def r25_2 : Digits := (encodedSized 16 3 47 0x89125237322098110a624a0929729a26736957476944513)
theorem p25_2 : PowerClaim 11 F R24 2 r25_2 := by
  exact mulStep 11 F R24 R24 r25_2 (encodedSized 16 3 46 0x39166306270395a5433a02333300665648162064565712) R24 7 1 1 2 (by decide) u25 u25 (by decide)
def r25_4 : Digits := (encodedSized 16 3 47 0x67138228443a363842950a123aa0140a693263760a86705)
theorem p25_4 : PowerClaim 11 F R24 4 r25_4 := by
  exact mulStep 11 F r25_2 r25_2 r25_4 (encodedSized 16 3 46 0x990661872a14198657785696859506495a731a31579367) R24 7 2 2 4 (by decide) p25_2 p25_2 (by decide)
def r25_5 : Digits := (encodedSized 16 3 47 0x4a54a2079947471a2074507040943479216741045868592)
theorem p25_5 : PowerClaim 11 F R24 5 r25_5 := by
  exact mulStep 11 F r25_4 R24 r25_5 (encodedSized 16 3 46 0x893408223a0a481a377508776217303512360331375067) R24 7 4 1 5 (by decide) p25_4 u25 (by decide)
def r25_10 : Digits := (encodedSized 16 3 45 0x8127936a8051655572a263308610979a40108179439a6)
theorem p25_10 : PowerClaim 11 F R24 10 r25_10 := by
  exact mulStep 11 F r25_5 r25_5 r25_10 (encodedSized 16 3 46 0x553a375115329409340036527942178505472847686912) R24 7 5 5 10 (by decide) p25_5 p25_5 (by decide)
theorem p25_11 : PowerClaim 11 F R24 11 R25 := by
  exact mulStep 11 F r25_10 R24 R25 (encodedSized 16 3 44 0x77863054481a400449455262a66a6558281970a87749) R24 7 10 1 11 (by decide) p25_10 u25 (by decide)
theorem frob25 : FrobClaim 11 F 25 R25 :=
  powerStepAt 11 F R24 R25 24 25 (by decide) frob24 p25_11
def R26 : Digits := (encodedSized 16 3 47 0x858a5932718652704a6722a3a46950810928520a41555a5)
theorem u26 : PowerClaim 11 F R25 1 R25 := powOneStep 11 _ _
def r26_2 : Digits := (encodedSized 16 3 47 0xa7048447441967773759366a28508a651a32a3275922201)
theorem p26_2 : PowerClaim 11 F R25 2 r26_2 := by
  exact mulStep 11 F R25 R25 r26_2 (encodedSized 16 3 46 0x93a01585299a0a31374a45a830153a73810343097a91a3) R25 7 1 1 2 (by decide) u26 u26 (by decide)
def r26_4 : Digits := (encodedSized 16 3 46 0x4244292635733735509361931065517878997302940275)
theorem p26_4 : PowerClaim 11 F R25 4 r26_4 := by
  exact mulStep 11 F r26_2 r26_2 r26_4 (encodedSized 16 3 46 0x143014357993784475230089693848758142369109a164) R25 7 2 2 4 (by decide) p26_2 p26_2 (by decide)
def r26_5 : Digits := (encodedSized 16 3 47 0xa7a207590431400878602a048911648971139354016a930)
theorem p26_5 : PowerClaim 11 F R25 5 r26_5 := by
  exact mulStep 11 F r26_4 R25 r26_5 (encodedSized 16 3 45 0x1603260a1302071a22682694113037840884970202787) R25 7 4 1 5 (by decide) p26_4 u26 (by decide)
def r26_10 : Digits := (encodedSized 16 3 47 0x582044627a81762320939587961035116a40904109aa161)
theorem p26_10 : PowerClaim 11 F R25 10 r26_10 := by
  exact mulStep 11 F r26_5 r26_5 r26_10 (encodedSized 16 3 46 0x1454251373305a7975739929a38503745408a33a342231) R25 7 5 5 10 (by decide) p26_5 p26_5 (by decide)
theorem p26_11 : PowerClaim 11 F R25 11 R26 := by
  exact mulStep 11 F r26_10 R25 R26 (encodedSized 16 3 46 0x422853489a893999438335478657661a6740a222798322) R25 7 10 1 11 (by decide) p26_10 u26 (by decide)
theorem frob26 : FrobClaim 11 F 26 R26 :=
  powerStepAt 11 F R25 R26 25 26 (by decide) frob25 p26_11
def R27 : Digits := (encodedSized 16 3 47 0x5582975340269319146a605499a7571a162648a1580a721)
theorem u27 : PowerClaim 11 F R26 1 R26 := powOneStep 11 _ _
def r27_2 : Digits := (encodedSized 16 3 47 0xa4a8819751016953522697336014471314973a584284685)
theorem p27_2 : PowerClaim 11 F R26 2 r27_2 := by
  exact mulStep 11 F R26 R26 r27_2 (encodedSized 16 3 46 0x904a283184a35855297940444399852012422610983112) R26 7 1 1 2 (by decide) u27 u27 (by decide)
def r27_4 : Digits := (encodedSized 16 3 47 0x2a4752a67601742459690845014118228947649a8579072)
theorem p27_4 : PowerClaim 11 F R26 4 r27_4 := by
  exact mulStep 11 F r27_2 r27_2 r27_4 (encodedSized 16 3 46 0x1a326264175a7238a46539062a55692885611145aa817a) R26 7 2 2 4 (by decide) p27_2 p27_2 (by decide)
def r27_5 : Digits := (encodedSized 16 3 47 0x34288514330890a1656101869414a0688a6201673161039)
theorem p27_5 : PowerClaim 11 F R26 5 r27_5 := by
  exact mulStep 11 F r27_4 R26 r27_5 (encodedSized 16 3 46 0x5495a81a7a93a192488265822179a7966284a5a937746a) R26 7 4 1 5 (by decide) p27_4 u27 (by decide)
def r27_10 : Digits := (encodedSized 16 3 47 0x5661459015993975238660055097498331903244979031a)
theorem p27_10 : PowerClaim 11 F R26 10 r27_10 := by
  exact mulStep 11 F r27_5 r27_5 r27_10 (encodedSized 16 3 46 0x9a47a6997450760722a9279943339669141a1949025266) R26 7 5 5 10 (by decide) p27_5 p27_5 (by decide)
theorem p27_11 : PowerClaim 11 F R26 11 R27 := by
  exact mulStep 11 F r27_10 R26 R27 (encodedSized 16 3 46 0x713764410a138285866608658a272564740a219697a206) R26 7 10 1 11 (by decide) p27_10 u27 (by decide)
theorem frob27 : FrobClaim 11 F 27 R27 :=
  powerStepAt 11 F R26 R27 26 27 (by decide) frob26 p27_11
def R28 : Digits := (encodedSized 16 3 47 0xaa660188470677785838649790a66664910249304849860)
theorem u28 : PowerClaim 11 F R27 1 R27 := powOneStep 11 _ _
def r28_2 : Digits := (encodedSized 16 3 47 0x2761638814754206257269a7a52572182699a0a65786a14)
theorem p28_2 : PowerClaim 11 F R27 2 r28_2 := by
  exact mulStep 11 F R27 R27 r28_2 (encodedSized 16 3 46 0x356556781620064142909006683664145609688574a8a3) R27 7 1 1 2 (by decide) u28 u28 (by decide)
def r28_4 : Digits := (encodedSized 16 3 47 0x3254931654295112356138041804969661070a356aa87a2)
theorem p28_4 : PowerClaim 11 F R27 4 r28_4 := by
  exact mulStep 11 F r28_2 r28_2 r28_4 (encodedSized 16 3 46 0x4148621943417a9620277358241542262aa7a034167108) R27 7 2 2 4 (by decide) p28_2 p28_2 (by decide)
def r28_5 : Digits := (encodedSized 16 3 47 0x619320a7351207694122a7076749a7265031794578327a8)
theorem p28_5 : PowerClaim 11 F R27 5 r28_5 := by
  exact mulStep 11 F r28_4 R27 r28_5 (encodedSized 16 3 46 0x49285a44855723100a76a3522702895894691086565306) R27 7 4 1 5 (by decide) p28_4 u28 (by decide)
def r28_10 : Digits := (encodedSized 16 3 47 0x74a0820a612867129a5001792008a404a875518999910a9)
theorem p28_10 : PowerClaim 11 F R27 10 r28_10 := by
  exact mulStep 11 F r28_5 r28_5 r28_10 (encodedSized 16 3 46 0x30828369a16a90720669107626839426390a2676835740) R27 7 5 5 10 (by decide) p28_5 p28_5 (by decide)
theorem p28_11 : PowerClaim 11 F R27 11 R28 := by
  exact mulStep 11 F r28_10 R27 R28 (encodedSized 16 3 46 0x23a43a07a479a35a8867a31a3716530a19998859a41352) R27 7 10 1 11 (by decide) p28_10 u28 (by decide)
theorem frob28 : FrobClaim 11 F 28 R28 :=
  powerStepAt 11 F R27 R28 27 28 (by decide) frob27 p28_11
def R29 : Digits := (encodedSized 16 3 47 0x522710981600547a306687537a008741247931a99207865)
theorem u29 : PowerClaim 11 F R28 1 R28 := powOneStep 11 _ _
def r29_2 : Digits := (encodedSized 16 3 47 0x7a093614859402a78426151024258547080590a68918999)
theorem p29_2 : PowerClaim 11 F R28 2 r29_2 := by
  exact mulStep 11 F R28 R28 r29_2 (encodedSized 16 3 46 0x190053385795aa1329a668022184480040454165889049) R28 7 1 1 2 (by decide) u29 u29 (by decide)
def r29_4 : Digits := (encodedSized 16 3 47 0x868a228579917703769463200617774574496a077458618)
theorem p29_4 : PowerClaim 11 F R28 4 r29_4 := by
  exact mulStep 11 F r29_2 r29_2 r29_4 (encodedSized 16 3 46 0x5a96400219485a62299031020503711a79a08958247634) R28 7 2 2 4 (by decide) p29_2 p29_2 (by decide)
def r29_5 : Digits := (encodedSized 16 3 47 0x94a9a6732702903879a1766862659499919a27156779047)
theorem p29_5 : PowerClaim 11 F R28 5 r29_5 := by
  exact mulStep 11 F r29_4 R28 r29_5 (encodedSized 16 3 46 0x3747429a365392323961855233665493145588a5015517) R28 7 4 1 5 (by decide) p29_4 u29 (by decide)
def r29_10 : Digits := (encodedSized 16 3 47 0x216a7190839986655143220511429a65459482752954722)
theorem p29_10 : PowerClaim 11 F R28 10 r29_10 := by
  exact mulStep 11 F r29_5 r29_5 r29_10 (encodedSized 16 3 46 0x416032a8058a68404a7a2484a219a803a30743224383a8) R28 7 5 5 10 (by decide) p29_5 p29_5 (by decide)
theorem p29_11 : PowerClaim 11 F R28 11 R29 := by
  exact mulStep 11 F r29_10 R28 R29 (encodedSized 16 3 46 0x951891056114177768131856a7a8727819737080536615) R28 7 10 1 11 (by decide) p29_10 u29 (by decide)
theorem frob29 : FrobClaim 11 F 29 R29 :=
  powerStepAt 11 F R28 R29 28 29 (by decide) frob28 p29_11
def R30 : Digits := (encodedSized 16 3 47 0x3128aa8339807383713661357617aa59886120976820277)
theorem u30 : PowerClaim 11 F R29 1 R29 := powOneStep 11 _ _
def r30_2 : Digits := (encodedSized 16 3 47 0x70a758a5248984162a13536a16384686410414769007042)
theorem p30_2 : PowerClaim 11 F R29 2 r30_2 := by
  exact mulStep 11 F R29 R29 r30_2 (encodedSized 16 3 46 0x381184911170a86121867569565216315a38799257a22a) R29 7 1 1 2 (by decide) u30 u30 (by decide)
def r30_4 : Digits := (encodedSized 16 3 47 0x966455501a596255684954116683a917633339557a79510)
theorem p30_4 : PowerClaim 11 F R29 4 r30_4 := by
  exact mulStep 11 F r30_2 r30_2 r30_4 (encodedSized 16 3 46 0x52471871611756000883247237029377a850a954782a87) R29 7 2 2 4 (by decide) p30_2 p30_2 (by decide)
def r30_5 : Digits := (encodedSized 16 3 47 0x124163633243381678752772aa556a232a2302646511877)
theorem p30_5 : PowerClaim 11 F R29 5 r30_5 := by
  exact mulStep 11 F r30_4 R29 r30_5 (encodedSized 16 3 46 0x108651547000086470958032801aa356717a58731a0237) R29 7 4 1 5 (by decide) p30_4 u30 (by decide)
def r30_10 : Digits := (encodedSized 16 3 47 0x2392a63aa89429718a61891a8316042927952a0a8137037)
theorem p30_10 : PowerClaim 11 F R29 10 r30_10 := by
  exact mulStep 11 F r30_5 r30_5 r30_10 (encodedSized 16 3 46 0x104a1a240143a487914957492140844a370a329a508492) R29 7 5 5 10 (by decide) p30_5 p30_5 (by decide)
theorem p30_11 : PowerClaim 11 F R29 11 R30 := by
  exact mulStep 11 F r30_10 R29 R30 (encodedSized 16 3 46 0xa145a1429386985695a44564549083a1958a3aa1932915) R29 7 10 1 11 (by decide) p30_10 u30 (by decide)
theorem frob30 : FrobClaim 11 F 30 R30 :=
  powerStepAt 11 F R29 R30 29 30 (by decide) frob29 p30_11
def R31 : Digits := (encodedSized 16 3 47 0x74336a17673214068a276317824249108a3a85144722592)
theorem u31 : PowerClaim 11 F R30 1 R30 := powOneStep 11 _ _
def r31_2 : Digits := (encodedSized 16 3 47 0x42a985997551a3a324229a8061717813141403999777419)
theorem p31_2 : PowerClaim 11 F R30 2 r31_2 := by
  exact mulStep 11 F R30 R30 r31_2 (encodedSized 16 3 46 0x936a010960a82213a138457614a95424513756aaa20014) R30 7 1 1 2 (by decide) u31 u31 (by decide)
def r31_4 : Digits := (encodedSized 16 3 47 0x3337560369647a68406784a1149900a143a7a7208206939)
theorem p31_4 : PowerClaim 11 F R30 4 r31_4 := by
  exact mulStep 11 F r31_2 r31_2 r31_4 (encodedSized 16 3 46 0x575a781421076269953543329990682a16470a37233035) R30 7 2 2 4 (by decide) p31_2 p31_2 (by decide)
def r31_5 : Digits := (encodedSized 16 3 45 0x2481a9397833a2394520910a00618648963443905115a)
theorem p31_5 : PowerClaim 11 F R30 5 r31_5 := by
  exact mulStep 11 F r31_4 R30 r31_5 (encodedSized 16 3 46 0x99975914938067080344064470a6a6a74744518264a532) R30 7 4 1 5 (by decide) p31_4 u31 (by decide)
def r31_10 : Digits := (encodedSized 16 3 46 0x577446a24107418909705614972674409a026658832838)
theorem p31_10 : PowerClaim 11 F R30 10 r31_10 := by
  exact mulStep 11 F r31_5 r31_5 r31_10 (encodedSized 16 3 42 0x40534824708876644a79a8481084277284a0708a37) R30 7 5 5 10 (by decide) p31_5 p31_5 (by decide)
theorem p31_11 : PowerClaim 11 F R30 11 R31 := by
  exact mulStep 11 F r31_10 R30 R31 (encodedSized 16 3 45 0x4aa7806398770a631766339a46953a6a181956931a161) R30 7 10 1 11 (by decide) p31_10 u31 (by decide)
theorem frob31 : FrobClaim 11 F 31 R31 :=
  powerStepAt 11 F R30 R31 30 31 (by decide) frob30 p31_11
def R32 : Digits := (encodedSized 16 3 47 0x3975251084913458519a03831824379a25228734606134a)
theorem u32 : PowerClaim 11 F R31 1 R31 := powOneStep 11 _ _
def r32_2 : Digits := (encodedSized 16 3 47 0x99746167710880672438905224877821801883503249459)
theorem p32_2 : PowerClaim 11 F R31 2 r32_2 := by
  exact mulStep 11 F R31 R31 r32_2 (encodedSized 16 3 46 0x53630046649750554a2899362704737951384414531495) R31 7 1 1 2 (by decide) u32 u32 (by decide)
def r32_4 : Digits := (encodedSized 16 3 47 0x9739407619a3452298838a470647061518512091351aa41)
theorem p32_4 : PowerClaim 11 F R31 4 r32_4 := by
  exact mulStep 11 F r32_2 r32_2 r32_4 (encodedSized 16 3 46 0x439562157103a839a0216623509a1a89a4690087252a08) R31 7 2 2 4 (by decide) p32_2 p32_2 (by decide)
def r32_5 : Digits := (encodedSized 16 3 47 0x732334a24a47297a487470413a189216261408101282654)
theorem p32_5 : PowerClaim 11 F R31 5 r32_5 := by
  exact mulStep 11 F r32_4 R31 r32_5 (encodedSized 16 3 46 0x8992674090781325629471794400703a95154802a21442) R31 7 4 1 5 (by decide) p32_4 u32 (by decide)
def r32_10 : Digits := (encodedSized 16 3 46 0xa02864376a174247a6331a111a32938065155364a3a675)
theorem p32_10 : PowerClaim 11 F R31 10 r32_10 := by
  exact mulStep 11 F r32_5 r32_5 r32_10 (encodedSized 16 3 46 0x5087113818a0745a023685856838494163278587293a00) R31 7 5 5 10 (by decide) p32_5 p32_5 (by decide)
theorem p32_11 : PowerClaim 11 F R31 11 R32 := by
  exact mulStep 11 F r32_10 R31 R32 (encodedSized 16 3 45 0x424603726743221626432433a19330922820a74028200) R31 7 10 1 11 (by decide) p32_10 u32 (by decide)
theorem frob32 : FrobClaim 11 F 32 R32 :=
  powerStepAt 11 F R31 R32 31 32 (by decide) frob31 p32_11
def R33 : Digits := (encodedSized 16 3 47 0x21520856760089a05941417166367267878130763540763)
theorem u33 : PowerClaim 11 F R32 1 R32 := powOneStep 11 _ _
def r33_2 : Digits := (encodedSized 16 3 47 0x843705491a919349995784356a31868a027312707851181)
theorem p33_2 : PowerClaim 11 F R32 2 r33_2 := by
  exact mulStep 11 F R32 R32 r33_2 (encodedSized 16 3 46 0x971365144aa7642a751884721a6716307322519a253950) R32 7 1 1 2 (by decide) u33 u33 (by decide)
def r33_4 : Digits := (encodedSized 16 3 47 0x908a63a2639035624876508959343082622197256695a05)
theorem p33_4 : PowerClaim 11 F R32 4 r33_4 := by
  exact mulStep 11 F r33_2 r33_2 r33_4 (encodedSized 16 3 46 0x96124a2406a22891a6488219227a124824261a46693554) R32 7 2 2 4 (by decide) p33_2 p33_2 (by decide)
def r33_5 : Digits := (encodedSized 16 3 47 0x93372571864299112461305301979521165494503229796)
theorem p33_5 : PowerClaim 11 F R32 5 r33_5 := by
  exact mulStep 11 F r33_4 R32 r33_5 (encodedSized 16 3 46 0x56138889457a67339730098a6404a332438a9724637200) R32 7 4 1 5 (by decide) p33_4 u33 (by decide)
def r33_10 : Digits := (encodedSized 16 3 47 0x4175911703382242629236028207a51294317557649a387)
theorem p33_10 : PowerClaim 11 F R32 10 r33_10 := by
  exact mulStep 11 F r33_5 r33_5 r33_10 (encodedSized 16 3 46 0x45040634398a653957113840a17366799191624a062894) R32 7 5 5 10 (by decide) p33_5 p33_5 (by decide)
theorem p33_11 : PowerClaim 11 F R32 11 R33 := by
  exact mulStep 11 F r33_10 R32 R33 (encodedSized 16 3 46 0x129673073031726952068558a30508247669041503440a) R32 7 10 1 11 (by decide) p33_10 u33 (by decide)
theorem frob33 : FrobClaim 11 F 33 R33 :=
  powerStepAt 11 F R32 R33 32 33 (by decide) frob32 p33_11
def R34 : Digits := (encodedSized 16 3 47 0x4329572844732823aa1a58631786a098720365005826079)
theorem u34 : PowerClaim 11 F R33 1 R33 := powOneStep 11 _ _
def r34_2 : Digits := (encodedSized 16 3 46 0x128a594494103a56a1a78842a19581099190376947438a)
theorem p34_2 : PowerClaim 11 F R33 2 r34_2 := by
  exact mulStep 11 F R33 R33 r34_2 (encodedSized 16 3 46 0x4a49766064aa023477a4315887775a328a675832097421) R33 7 1 1 2 (by decide) u34 u34 (by decide)
def r34_4 : Digits := (encodedSized 16 3 47 0x5079148255a64682903684a2553082939365378321333a4)
theorem p34_4 : PowerClaim 11 F R33 4 r34_4 := by
  exact mulStep 11 F r34_2 r34_2 r34_4 (encodedSized 16 3 44 0x101102920503607939449aa58463553947687a380663) R33 7 2 2 4 (by decide) p34_2 p34_2 (by decide)
def r34_5 : Digits := (encodedSized 16 3 47 0x73319a8574a1832a952229990623a487082432023909306)
theorem p34_5 : PowerClaim 11 F R33 5 r34_5 := by
  exact mulStep 11 F r34_4 R33 r34_5 (encodedSized 16 3 46 0xa90a457984297772257295586986771893111583709a85) R33 7 4 1 5 (by decide) p34_4 u34 (by decide)
def r34_10 : Digits := (encodedSized 16 3 47 0x665584a5902895687a180a54060a1631996a4561621a738)
theorem p34_10 : PowerClaim 11 F R33 10 r34_10 := by
  exact mulStep 11 F r34_5 r34_5 r34_10 (encodedSized 16 3 46 0x500637a993674600076149a106495999064764907833a5) R33 7 5 5 10 (by decide) p34_5 p34_5 (by decide)
theorem p34_11 : PowerClaim 11 F R33 11 R34 := by
  exact mulStep 11 F r34_10 R33 R34 (encodedSized 16 3 46 0x1343243a7616a4a420a0001854281365366041a4a69967) R33 7 10 1 11 (by decide) p34_10 u34 (by decide)
theorem frob34 : FrobClaim 11 F 34 R34 :=
  powerStepAt 11 F R33 R34 33 34 (by decide) frob33 p34_11
def R35 : Digits := (encodedSized 16 3 47 0x2395698130672759a2a69022982715134aa16a5a9a50989)
theorem u35 : PowerClaim 11 F R34 1 R34 := powOneStep 11 _ _
def r35_2 : Digits := (encodedSized 16 3 47 0x75659884a289022496a44aa000893052a10a87065877898)
theorem p35_2 : PowerClaim 11 F R34 2 r35_2 := by
  exact mulStep 11 F R34 R34 r35_2 (encodedSized 16 3 46 0x542755a678982706951576548619975a293560263a1434) R34 7 1 1 2 (by decide) u35 u35 (by decide)
def r35_4 : Digits := (encodedSized 16 3 47 0x156a370a0586198a4920432583794071196aa24505986a9)
theorem p35_4 : PowerClaim 11 F R34 4 r35_4 := by
  exact mulStep 11 F r35_2 r35_2 r35_4 (encodedSized 16 3 46 0x561875a7570707612098878808a9855757989019798190) R34 7 2 2 4 (by decide) p35_2 p35_2 (by decide)
def r35_5 : Digits := (encodedSized 16 3 47 0x96165082a16958206941405295675566a29456682249616)
theorem p35_5 : PowerClaim 11 F R34 5 r35_5 := by
  exact mulStep 11 F r35_4 R34 r35_5 (encodedSized 16 3 46 0x473848115280a0a6352928996611849a27652918493972) R34 7 4 1 5 (by decide) p35_4 u35 (by decide)
def r35_10 : Digits := (encodedSized 16 3 47 0x812196525450532232a633446a7860314829076546a2883)
theorem p35_10 : PowerClaim 11 F R34 10 r35_10 := by
  exact mulStep 11 F r35_5 r35_5 r35_10 (encodedSized 16 3 46 0x44684312819810657a85a5151098a51561431678259270) R34 7 5 5 10 (by decide) p35_5 p35_5 (by decide)
theorem p35_11 : PowerClaim 11 F R34 11 R35 := by
  exact mulStep 11 F r35_10 R34 R35 (encodedSized 16 3 46 0xaa658a60aa906654351784012a8a680a69853250767624) R34 7 10 1 11 (by decide) p35_10 u35 (by decide)
theorem frob35 : FrobClaim 11 F 35 R35 :=
  powerStepAt 11 F R34 R35 34 35 (by decide) frob34 p35_11
def R36 : Digits := (encodedSized 16 3 47 0x290a760a27855671931a7282a2a45441708608479246733)
theorem u36 : PowerClaim 11 F R35 1 R35 := powOneStep 11 _ _
def r36_2 : Digits := (encodedSized 16 3 47 0x1804009674455365874541980380a2490147710464a5958)
theorem p36_2 : PowerClaim 11 F R35 2 r36_2 := by
  exact mulStep 11 F R35 R35 r36_2 (encodedSized 16 3 46 0x47702a1772785a13a556798339a26026926427513a7434) R35 7 1 1 2 (by decide) u36 u36 (by decide)
def r36_4 : Digits := (encodedSized 16 3 47 0xa6a760956a6604341a20424aa12972696a1a2972a95562a)
theorem p36_4 : PowerClaim 11 F R35 4 r36_4 := by
  exact mulStep 11 F r36_2 r36_2 r36_4 (encodedSized 16 3 46 0x118925109216a574292145615375463330a99600577071) R35 7 2 2 4 (by decide) p36_2 p36_2 (by decide)
def r36_5 : Digits := (encodedSized 16 3 47 0x2463885a383166052a907567a526412713279aa56a72a00)
theorem p36_5 : PowerClaim 11 F R35 5 r36_5 := by
  exact mulStep 11 F r36_4 R35 r36_5 (encodedSized 16 3 46 0x96a00783a3479399196950129057a5689389a451161079) R35 7 4 1 5 (by decide) p36_4 u36 (by decide)
def r36_10 : Digits := (encodedSized 16 3 47 0x81281616562213313959739373897318429166068738517)
theorem p36_10 : PowerClaim 11 F R35 10 r36_10 := by
  exact mulStep 11 F r36_5 r36_5 r36_10 (encodedSized 16 3 46 0x4085740251a961183a7965481506661887173554640027) R35 7 5 5 10 (by decide) p36_5 p36_5 (by decide)
theorem p36_11 : PowerClaim 11 F R35 11 R36 := by
  exact mulStep 11 F r36_10 R35 R36 (encodedSized 16 3 46 0x56439782126238707a422152558320a830736735939386) R35 7 10 1 11 (by decide) p36_10 u36 (by decide)
theorem frob36 : FrobClaim 11 F 36 R36 :=
  powerStepAt 11 F R35 R36 35 36 (by decide) frob35 p36_11
def R37 : Digits := (encodedSized 16 3 47 0x965a0361a67273812963929a040334a104750a448972200)
theorem u37 : PowerClaim 11 F R36 1 R36 := powOneStep 11 _ _
def r37_2 : Digits := (encodedSized 16 3 47 0x96a4006a2544a1511387905049329955004074267373143)
theorem p37_2 : PowerClaim 11 F R36 2 r37_2 := by
  exact mulStep 11 F R36 R36 r37_2 (encodedSized 16 3 46 0x49239aa77911221462851a169030a348492146a1919045) R36 7 1 1 2 (by decide) u37 u37 (by decide)
def r37_4 : Digits := (encodedSized 16 3 46 0x37330a98a1554058a6691564a297794611859690071212)
theorem p37_4 : PowerClaim 11 F R36 4 r37_4 := by
  exact mulStep 11 F r37_2 r37_2 r37_4 (encodedSized 16 3 46 0x4434774494797a64343905307069a6656453252a996794) R36 7 2 2 4 (by decide) p37_2 p37_2 (by decide)
def r37_5 : Digits := (encodedSized 16 3 47 0x309a2420167a11264714a6812a921952a34528018962871)
theorem p37_5 : PowerClaim 11 F R36 5 r37_5 := by
  exact mulStep 11 F r37_4 R36 r37_5 (encodedSized 16 3 45 0x66894a684474064417a9831640200821719a8637a0526) R36 7 4 1 5 (by decide) p37_4 u37 (by decide)
def r37_10 : Digits := (encodedSized 16 3 47 0xa09968986683a0207452248470334148298401835047a66)
theorem p37_10 : PowerClaim 11 F R36 10 r37_10 := by
  exact mulStep 11 F r37_5 r37_5 r37_10 (encodedSized 16 3 46 0x985489a26536704a153109a37a839a11a70656a2224aa5) R36 7 5 5 10 (by decide) p37_5 p37_5 (by decide)
theorem p37_11 : PowerClaim 11 F R36 11 R37 := by
  exact mulStep 11 F r37_10 R36 R37 (encodedSized 16 3 46 0x9a569a35779a5a66a24060962302376208511a38248074) R36 7 10 1 11 (by decide) p37_10 u37 (by decide)
theorem frob37 : FrobClaim 11 F 37 R37 :=
  powerStepAt 11 F R36 R37 36 37 (by decide) frob36 p37_11
def R38 : Digits := (encodedSized 16 3 47 0xa03339181253091366a92a278251947546a198399a7a940)
theorem u38 : PowerClaim 11 F R37 1 R37 := powOneStep 11 _ _
def r38_2 : Digits := (encodedSized 16 3 46 0x7077435144857a168298a12319793833138641776aa922)
theorem p38_2 : PowerClaim 11 F R37 2 r38_2 := by
  exact mulStep 11 F R37 R37 r38_2 (encodedSized 16 3 46 0x44155aaa060a136154a002111427a4352603287a980472) R37 7 1 1 2 (by decide) u38 u38 (by decide)
def r38_4 : Digits := (encodedSized 16 3 47 0x4097062212a5077323577368981011657740a1960093810)
theorem p38_4 : PowerClaim 11 F R37 4 r38_4 := by
  exact mulStep 11 F r38_2 r38_2 r38_4 (encodedSized 16 3 44 0x526a77a68582939170054664905aa557502208154957) R37 7 2 2 4 (by decide) p38_2 p38_2 (by decide)
def r38_5 : Digits := (encodedSized 16 3 47 0x19a11196594960519230681913a1116429213068040788a)
theorem p38_5 : PowerClaim 11 F R37 5 r38_5 := by
  exact mulStep 11 F r38_4 R37 r38_5 (encodedSized 16 3 46 0x317203345522a84691294439690a27245a2136199aa00a) R37 7 4 1 5 (by decide) p38_4 u38 (by decide)
def r38_10 : Digits := (encodedSized 16 3 47 0x98484a300a97a148481106890a2521459110931a722a130)
theorem p38_10 : PowerClaim 11 F R37 10 r38_10 := by
  exact mulStep 11 F r38_5 r38_5 r38_10 (encodedSized 16 3 46 0x13474411603933504708a4333947547a6744a72aa5000a) R37 7 5 5 10 (by decide) p38_5 p38_5 (by decide)
theorem p38_11 : PowerClaim 11 F R37 11 R38 := by
  exact mulStep 11 F r38_10 R37 R38 (encodedSized 16 3 46 0x4092453a926166041112251262965390a0261a56171840) R37 7 10 1 11 (by decide) p38_10 u38 (by decide)
theorem frob38 : FrobClaim 11 F 38 R38 :=
  powerStepAt 11 F R37 R38 37 38 (by decide) frob37 p38_11
def R39 : Digits := (encodedSized 16 3 47 0xa61849778203159787380023413291935923090177748a7)
theorem u39 : PowerClaim 11 F R38 1 R38 := powOneStep 11 _ _
def r39_2 : Digits := (encodedSized 16 3 47 0x91435902a8023a359373a579a47a197723182470aa589a3)
theorem p39_2 : PowerClaim 11 F R38 2 r39_2 := by
  exact mulStep 11 F R38 R38 r39_2 (encodedSized 16 3 46 0x1724219666612a919458a8782935206a00371375468313) R38 7 1 1 2 (by decide) u39 u39 (by decide)
def r39_4 : Digits := (encodedSized 16 3 47 0x798590a0319684a346177431901487444445139a1729879)
theorem p39_4 : PowerClaim 11 F R38 4 r39_4 := by
  exact mulStep 11 F r39_2 r39_2 r39_4 (encodedSized 16 3 46 0x4201265699aa360211344949a7a3069034a4a238310220) R38 7 2 2 4 (by decide) p39_2 p39_2 (by decide)
def r39_5 : Digits := (encodedSized 16 3 47 0x5809737913a927525731364193099868946619730079901)
theorem p39_5 : PowerClaim 11 F R38 5 r39_5 := by
  exact mulStep 11 F r39_4 R38 r39_5 (encodedSized 16 3 46 0x4846444336494a02587825972a0945701714a266934351) R38 7 4 1 5 (by decide) p39_4 u39 (by decide)
def r39_10 : Digits := (encodedSized 16 3 47 0x271200454623970659618357a9227847274577a9a804828)
theorem p39_10 : PowerClaim 11 F R38 10 r39_10 := by
  exact mulStep 11 F r39_5 r39_5 r39_10 (encodedSized 16 3 46 0x32a381a739379121562363a30685905500573174417437) R38 7 5 5 10 (by decide) p39_5 p39_5 (by decide)
theorem p39_11 : PowerClaim 11 F R38 11 R39 := by
  exact mulStep 11 F r39_10 R38 R39 (encodedSized 16 3 46 0x916a0955a719572429129048088237775220a140183317) R38 7 10 1 11 (by decide) p39_10 u39 (by decide)
theorem frob39 : FrobClaim 11 F 39 R39 :=
  powerStepAt 11 F R38 R39 38 39 (by decide) frob38 p39_11
def R40 : Digits := (encodedSized 16 3 47 0x12284565332106791322457844a4a6a13174a593a596270)
theorem u40 : PowerClaim 11 F R39 1 R39 := powOneStep 11 _ _
def r40_2 : Digits := (encodedSized 16 3 47 0x50a5141642949482814a5452a9a525729a0273555055674)
theorem p40_2 : PowerClaim 11 F R39 2 r40_2 := by
  exact mulStep 11 F R39 R39 r40_2 (encodedSized 16 3 46 0x1623757382845158a9a92aa90752a7721649731957802a) R39 7 1 1 2 (by decide) u40 u40 (by decide)
def r40_4 : Digits := (encodedSized 16 3 47 0x8a053643a84016769797862018860592528683982a36219)
theorem p40_4 : PowerClaim 11 F R39 4 r40_4 := by
  exact mulStep 11 F r40_2 r40_2 r40_4 (encodedSized 16 3 46 0x3a3496406409a80a17326745618a77760898644a9516a4) R39 7 2 2 4 (by decide) p40_2 p40_2 (by decide)
def r40_5 : Digits := (encodedSized 16 3 47 0x8632375811020803650837790518577352a48a100379117)
theorem p40_5 : PowerClaim 11 F R39 5 r40_5 := by
  exact mulStep 11 F r40_4 R39 r40_5 (encodedSized 16 3 46 0x3464a000903962a175347a27648721208a34698893006a) R39 7 4 1 5 (by decide) p40_4 u40 (by decide)
def r40_10 : Digits := (encodedSized 16 3 47 0x33094693459609044697739a8580a299281063140157472)
theorem p40_10 : PowerClaim 11 F R39 10 r40_10 := by
  exact mulStep 11 F r40_5 r40_5 r40_10 (encodedSized 16 3 46 0x95304657046563658808971872aaaa642957a7a04a0328) R39 7 5 5 10 (by decide) p40_5 p40_5 (by decide)
theorem p40_11 : PowerClaim 11 F R39 11 R40 := by
  exact mulStep 11 F r40_10 R39 R40 (encodedSized 16 3 46 0x853828165a45333708299630a605833342777a48272128) R39 7 10 1 11 (by decide) p40_10 u40 (by decide)
theorem frob40 : FrobClaim 11 F 40 R40 :=
  powerStepAt 11 F R39 R40 39 40 (by decide) frob39 p40_11
def R41 : Digits := (encodedSized 16 3 46 0x3a7340aa575368509525651160344882a399851618a389)
theorem u41 : PowerClaim 11 F R40 1 R40 := powOneStep 11 _ _
def r41_2 : Digits := (encodedSized 16 3 47 0x3a3694aa70a176738955221558587757770387101105a86)
theorem p41_2 : PowerClaim 11 F R40 2 r41_2 := by
  exact mulStep 11 F R40 R40 r41_2 (encodedSized 16 3 46 0x100a1921a29a140a706641172226844675211915053616) R40 7 1 1 2 (by decide) u41 u41 (by decide)
def r41_4 : Digits := (encodedSized 16 3 47 0x9a9a8a03869189891002781889594134a39809a501a7557)
theorem p41_4 : PowerClaim 11 F R40 4 r41_4 := by
  exact mulStep 11 F r41_2 r41_2 r41_4 (encodedSized 16 3 46 0x92500633561379039637364577237113956142053a8874) R40 7 2 2 4 (by decide) p41_2 p41_2 (by decide)
def r41_5 : Digits := (encodedSized 16 3 47 0x480828898101577395914a096aa7574018282326a176605)
theorem p41_5 : PowerClaim 11 F R40 5 r41_5 := by
  exact mulStep 11 F r41_4 R40 r41_5 (encodedSized 16 3 46 0x93785881a6686426789544520999631713280255a23225) R40 7 4 1 5 (by decide) p41_4 u41 (by decide)
def r41_10 : Digits := (encodedSized 16 3 47 0x132a11803697604403a099200a3397170009a96396567a2)
theorem p41_10 : PowerClaim 11 F R40 10 r41_10 := by
  exact mulStep 11 F r41_5 r41_5 r41_10 (encodedSized 16 3 46 0x50284909997929772a5311aa0493aa1a1334566a973a2a) R40 7 5 5 10 (by decide) p41_5 p41_5 (by decide)
theorem p41_11 : PowerClaim 11 F R40 11 R41 := by
  exact mulStep 11 F r41_10 R40 R41 (encodedSized 16 3 46 0x119379371361951834a69277485659753a296902232109) R40 7 10 1 11 (by decide) p41_10 u41 (by decide)
theorem frob41 : FrobClaim 11 F 41 R41 :=
  powerStepAt 11 F R40 R41 40 41 (by decide) frob40 p41_11
def R42 : Digits := (encodedSized 16 3 47 0x42103442332882360434240198746792348820197630976)
theorem u42 : PowerClaim 11 F R41 1 R41 := powOneStep 11 _ _
def r42_2 : Digits := (encodedSized 16 3 47 0x3413724a600384333840306894033563606838470085824)
theorem p42_2 : PowerClaim 11 F R41 2 r42_2 := by
  exact mulStep 11 F R41 R41 r42_2 (encodedSized 16 3 44 0x927a466a9a65485aa6a9744109862a53493675193810) R41 7 1 1 2 (by decide) u42 u42 (by decide)
def r42_4 : Digits := (encodedSized 16 3 47 0x6503720a5171830219834090937a2530105360371525964)
theorem p42_4 : PowerClaim 11 F R41 4 r42_4 := by
  exact mulStep 11 F r42_2 r42_2 r42_4 (encodedSized 16 3 46 0x9a94a784927a1329528630197473415322920a8243994a) R41 7 2 2 4 (by decide) p42_2 p42_2 (by decide)
def r42_5 : Digits := (encodedSized 16 3 46 0x354747055484506424693425791423221122875453460a)
theorem p42_5 : PowerClaim 11 F R41 5 r42_5 := by
  exact mulStep 11 F r42_4 R41 r42_5 (encodedSized 16 3 45 0x7329810742782990a3a88177904245112642966065037) R41 7 4 1 5 (by decide) p42_4 u42 (by decide)
def r42_10 : Digits := (encodedSized 16 3 47 0x86401016305352073503795800a300963aa414412314aa2)
theorem p42_10 : PowerClaim 11 F R41 10 r42_10 := by
  exact mulStep 11 F r42_5 r42_5 r42_10 (encodedSized 16 3 44 0x95105849118355161673a25728aa35832531a4673971) R41 7 5 5 10 (by decide) p42_5 p42_5 (by decide)
theorem p42_11 : PowerClaim 11 F R41 11 R42 := by
  exact mulStep 11 F r42_10 R41 R42 (encodedSized 16 3 45 0x225947296907a05a4a192366a683131012a544642833a) R41 7 10 1 11 (by decide) p42_10 u42 (by decide)
theorem frob42 : FrobClaim 11 F 42 R42 :=
  powerStepAt 11 F R41 R42 41 42 (by decide) frob41 p42_11
def R43 : Digits := (encodedSized 16 3 47 0x35a512a24a43611257906230882131a864a446402093944)
theorem u43 : PowerClaim 11 F R42 1 R42 := powOneStep 11 _ _
def r43_2 : Digits := (encodedSized 16 3 47 0x4905065315563a941a166030025a3a87547107498a2a9a3)
theorem p43_2 : PowerClaim 11 F R42 2 r43_2 := by
  exact mulStep 11 F R42 R42 r43_2 (encodedSized 16 3 46 0x57a37607501379751337427228031a5a94a08281975830) R42 7 1 1 2 (by decide) u43 u43 (by decide)
def r43_4 : Digits := (encodedSized 16 3 47 0x474244162515a3936596930a82433453a7847318a42a863)
theorem p43_4 : PowerClaim 11 F R42 4 r43_4 := by
  exact mulStep 11 F r43_2 r43_2 r43_4 (encodedSized 16 3 46 0x58924806574626723093593208a6099541a41944781285) R42 7 2 2 4 (by decide) p43_2 p43_2 (by decide)
def r43_5 : Digits := (encodedSized 16 3 47 0x114a0149a5780902aa9a02a2487111576909137a0788793)
theorem p43_5 : PowerClaim 11 F R42 5 r43_5 := by
  exact mulStep 11 F r43_4 R42 r43_5 (encodedSized 16 3 46 0x55763a856676549522768a37a8446a8565a42692412a87) R42 7 4 1 5 (by decide) p43_4 u43 (by decide)
def r43_10 : Digits := (encodedSized 16 3 47 0x888129009a4315139586148056952738a14764132549881)
theorem p43_10 : PowerClaim 11 F R42 10 r43_10 := by
  exact mulStep 11 F r43_5 r43_5 r43_10 (encodedSized 16 3 46 0x19952476927022866392747671749a1250633a58515803) R42 7 5 5 10 (by decide) p43_5 p43_5 (by decide)
theorem p43_11 : PowerClaim 11 F R42 11 R43 := by
  exact mulStep 11 F r43_10 R42 R43 (encodedSized 16 3 46 0xa8a421a4a41765947140268359920656990952521694a9) R42 7 10 1 11 (by decide) p43_10 u43 (by decide)
theorem frob43 : FrobClaim 11 F 43 R43 :=
  powerStepAt 11 F R42 R43 42 43 (by decide) frob42 p43_11
def R44 : Digits := (encodedSized 16 3 47 0x52a96782833567572458a1189a6a916a6098134a29621a5)
theorem u44 : PowerClaim 11 F R43 1 R43 := powOneStep 11 _ _
def r44_2 : Digits := (encodedSized 16 3 47 0x8947a3321032319644361436441a64697000a5976785972)
theorem p44_2 : PowerClaim 11 F R43 2 r44_2 := by
  exact mulStep 11 F R43 R43 r44_2 (encodedSized 16 3 46 0x9543475042644982128214621401015077388037845068) R43 7 1 1 2 (by decide) u44 u44 (by decide)
def r44_4 : Digits := (encodedSized 16 3 47 0x854a08a2a3617886573107a22450161a3649879954a0631)
theorem p44_4 : PowerClaim 11 F R43 4 r44_4 := by
  exact mulStep 11 F r44_2 r44_2 r44_4 (encodedSized 16 3 46 0x99436680242135745685056671a603065550a331105068) R43 7 2 2 4 (by decide) p44_2 p44_2 (by decide)
def r44_5 : Digits := (encodedSized 16 3 47 0x6242136127730a92a74a676739a03433627573050536617)
theorem p44_5 : PowerClaim 11 F R43 5 r44_5 := by
  exact mulStep 11 F r44_4 R43 r44_5 (encodedSized 16 3 46 0x231760a563577659a994613555767850a0821623093293) R43 7 4 1 5 (by decide) p44_4 u44 (by decide)
def r44_10 : Digits := (encodedSized 16 3 47 0x8319934a24242412062a179775961286a420928a0816240)
theorem p44_10 : PowerClaim 11 F R43 10 r44_10 := by
  exact mulStep 11 F r44_5 r44_5 r44_10 (encodedSized 16 3 46 0x3124390433393a01500360947545a95712162023764556) R43 7 5 5 10 (by decide) p44_5 p44_5 (by decide)
theorem p44_11 : PowerClaim 11 F R43 11 R44 := by
  exact mulStep 11 F r44_10 R43 R44 (encodedSized 16 3 46 0x286869108144281a24434332a201a75414a41462487315) R43 7 10 1 11 (by decide) p44_10 u44 (by decide)
theorem frob44 : FrobClaim 11 F 44 R44 :=
  powerStepAt 11 F R43 R44 43 44 (by decide) frob43 p44_11
def R45 : Digits := (encodedSized 16 3 47 0x5761503759489a183135a31097116064522096033824401)
theorem u45 : PowerClaim 11 F R44 1 R44 := powOneStep 11 _ _
def r45_2 : Digits := (encodedSized 16 3 47 0x2402047783316a2124a3980742245285923966725a89010)
theorem p45_2 : PowerClaim 11 F R44 2 r45_2 := by
  exact mulStep 11 F R44 R44 r45_2 (encodedSized 16 3 46 0x3848040722600519699176902635066345a46204320498) R44 7 1 1 2 (by decide) u45 u45 (by decide)
def r45_4 : Digits := (encodedSized 16 3 47 0x13809120097756017712809031a85a36635018a3280982a)
theorem p45_4 : PowerClaim 11 F R44 4 r45_4 := by
  exact mulStep 11 F r45_2 r45_2 r45_4 (encodedSized 16 3 46 0x40652268916398969069a6238674a7348a7969472a365a) R44 7 2 2 4 (by decide) p45_2 p45_2 (by decide)
def r45_5 : Digits := (encodedSized 16 3 47 0x8991918160a0a0893542216062717932624945068839666)
theorem p45_5 : PowerClaim 11 F R44 5 r45_5 := by
  exact mulStep 11 F r45_4 R44 r45_5 (encodedSized 16 3 46 0x5867a35691022851649794026597202346590122872660) R44 7 4 1 5 (by decide) p45_4 u45 (by decide)
def r45_10 : Digits := (encodedSized 16 3 47 0x834657a96aa6a639a8a032795404199a86702a425596a42)
theorem p45_10 : PowerClaim 11 F R44 10 r45_10 := by
  exact mulStep 11 F r45_5 r45_5 r45_10 (encodedSized 16 3 46 0x997769908177a133a76a981953098423533845a608111a) R44 7 5 5 10 (by decide) p45_5 p45_5 (by decide)
theorem p45_11 : PowerClaim 11 F R44 11 R45 := by
  exact mulStep 11 F r45_10 R44 R45 (encodedSized 16 3 46 0x73592411051960155065582a1a11509a8a17383a5a5092) R44 7 10 1 11 (by decide) p45_10 u45 (by decide)
theorem frob45 : FrobClaim 11 F 45 R45 :=
  powerStepAt 11 F R44 R45 44 45 (by decide) frob44 p45_11
def R46 : Digits := (encodedSized 16 3 47 0x31a95691a25568254a32047165722789a72936638893a64)
theorem u46 : PowerClaim 11 F R45 1 R45 := powOneStep 11 _ _
def r46_2 : Digits := (encodedSized 16 3 47 0x440501679a636022401002657a530486307462598756588)
theorem p46_2 : PowerClaim 11 F R45 2 r46_2 := by
  exact mulStep 11 F R45 R45 r46_2 (encodedSized 16 3 46 0x337049a26028740785003446749747a610097793131497) R45 7 1 1 2 (by decide) u46 u46 (by decide)
def r46_4 : Digits := (encodedSized 16 3 47 0x7374a5a57281a23346863511104a01a1355530088a17304)
theorem p46_4 : PowerClaim 11 F R45 4 r46_4 := by
  exact mulStep 11 F r46_2 r46_2 r46_4 (encodedSized 16 3 46 0x51585467829aa599971346116203289641138625267486) R45 7 2 2 4 (by decide) p46_2 p46_2 (by decide)
def r46_5 : Digits := (encodedSized 16 3 47 0x150013611783a0a85259910662167579722265221094357)
theorem p46_5 : PowerClaim 11 F R45 5 r46_5 := by
  exact mulStep 11 F r46_4 R45 r46_5 (encodedSized 16 3 46 0x211a273188008099218612256124865a98a04630996973) R45 7 4 1 5 (by decide) p46_4 u46 (by decide)
def r46_10 : Digits := (encodedSized 16 3 47 0x38525102509447950464997a71417926150176364466211)
theorem p46_10 : PowerClaim 11 F R45 10 r46_10 := by
  exact mulStep 11 F r46_5 r46_5 r46_10 (encodedSized 16 3 46 0x164a8813a296011949952075052967857699603a28a897) R45 7 5 5 10 (by decide) p46_5 p46_5 (by decide)
theorem p46_11 : PowerClaim 11 F R45 11 R46 := by
  exact mulStep 11 F r46_10 R45 R46 (encodedSized 16 3 46 0x418024774a490575aa8493607173497819504987579773) R45 7 10 1 11 (by decide) p46_10 u46 (by decide)
theorem frob46 : FrobClaim 11 F 46 R46 :=
  powerStepAt 11 F R45 R46 45 46 (by decide) frob45 p46_11
def R47 : Digits := (Digits.leaf [0, 1])
theorem u47 : PowerClaim 11 F R46 1 R46 := powOneStep 11 _ _
def r47_2 : Digits := (encodedSized 16 3 47 0x283303388231767a650499901932a6099178885158507a3)
theorem p47_2 : PowerClaim 11 F R46 2 r47_2 := by
  exact mulStep 11 F R46 R46 r47_2 (encodedSized 16 3 46 0x93a5172673887a1a5981231139848574a8742114825419) R46 7 1 1 2 (by decide) u47 u47 (by decide)
def r47_4 : Digits := (encodedSized 16 3 47 0x1583034433958a3a40052439652031354a5aa5065655a93)
theorem p47_4 : PowerClaim 11 F R46 4 r47_4 := by
  exact mulStep 11 F r47_2 r47_2 r47_4 (encodedSized 16 3 46 0x4520356912015018a8055810a466318671146476546705) R46 7 2 2 4 (by decide) p47_2 p47_2 (by decide)
def r47_5 : Digits := (encodedSized 16 3 47 0xa6093496a567894279a98669940a6769550175493257203)
theorem p47_5 : PowerClaim 11 F R46 5 r47_5 := by
  exact mulStep 11 F r47_4 R46 r47_5 (encodedSized 16 3 46 0x34a6843a8775a85191486328748734563a807272667862) R46 7 4 1 5 (by decide) p47_4 u47 (by decide)
def r47_10 : Digits := (encodedSized 16 3 47 0x9477a3990a99786aa063a59830788054888008176091369)
theorem p47_10 : PowerClaim 11 F R46 10 r47_10 := by
  exact mulStep 11 F r47_5 r47_5 r47_10 (encodedSized 16 3 46 0x164344705014463234092003201a27126a68093aa40660) R46 7 5 5 10 (by decide) p47_5 p47_5 (by decide)
theorem p47_11 : PowerClaim 11 F R46 11 R47 := by
  exact mulStep 11 F r47_10 R46 R47 (encodedSized 16 3 46 0x5157371a4447820236a401281866265898118323116998) R46 7 10 1 11 (by decide) p47_10 u47 (by decide)
theorem frob47 : FrobClaim 11 F 47 R47 :=
  powerStepAt 11 F R46 R47 46 47 (by decide) frob46 p47_11
theorem coprime1 : FrobCoprime 11 F 1 := by
  refine ⟨coprimeStep 11 1 F R1 (encodedSized 16 1 12 0x1000000000a0) (encodedSized 16 3 47 0x87895273164aa085a50653760a1040a8647723406776331) (encoded 16 1 0x88099748691) (encoded 64 3 0x32082135116a065659b69b71f89771a69c69b45579b61e69c8ddaab96885f8258e1a698e07574ce40a201) (Digits.leaf []) frob1 (by decide) (by decide)⟩
theorem certified : (asPoly 11 F.flat).Monic ∧ Irreducible (asPoly 11 F.flat) ∧
    (asPoly 11 F.flat).natDegree = 47 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply certifyPackedFactor 11 F 47 (by decide) (by decide) (by decide) R47 frob47 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 23 at hle
  change d ∣ 47 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  interval_cases d <;> norm_num at *
end Factor58

namespace Factor59
def F : Digits := (encodedSized 64 2 21 0x170c3144d90659112547da79348334e)
def R0 : Digits := .leaf [0,1]
theorem frob0 : FrobClaim 41 F 0 R0 := rootStep 41 _
def R1 : Digits := (encodedSized 64 2 20 0x36448e7dc82139650605a52809f04d)
theorem u1 : PowerClaim 41 F R0 1 R0 := powOneStep 41 _ _
def r1_2 : Digits := (Digits.leaf [0, 0, 1])
theorem p1_2 : PowerClaim 41 F R0 2 r1_2 := by
  exact mulStep 41 F R0 R0 r1_2 (Digits.leaf []) R0 5 1 1 2 (by decide) u1 u1 (by decide)
def r1_4 : Digits := (Digits.leaf [0, 0, 0, 0, 1])
theorem p1_4 : PowerClaim 41 F R0 4 r1_4 := by
  exact mulStep 41 F r1_2 r1_2 r1_4 (Digits.leaf []) R0 5 2 2 4 (by decide) p1_2 p1_2 (by decide)
def r1_5 : Digits := (Digits.leaf [0, 0, 0, 0, 0, 1])
theorem p1_5 : PowerClaim 41 F R0 5 r1_5 := by
  exact mulStep 41 F r1_4 R0 r1_5 (Digits.leaf []) R0 5 4 1 5 (by decide) p1_4 u1 (by decide)
def r1_10 : Digits := (encodedSized 2 1 11 0x400)
theorem p1_10 : PowerClaim 41 F R0 10 r1_10 := by
  exact mulStep 41 F r1_5 r1_5 r1_10 (Digits.leaf []) R0 5 5 5 10 (by decide) p1_5 p1_5 (by decide)
def r1_20 : Digits := (encodedSized 64 2 20 0x35d755590a0415881528f2d65e671b)
theorem p1_20 : PowerClaim 41 F R0 20 r1_20 := by
  exact mulStep 41 F r1_10 r1_10 r1_20 (Digits.leaf [1]) R0 5 10 10 20 (by decide) p1_10 p1_10 (by decide)
def r1_40 : Digits := (encodedSized 64 2 20 0x9c4c135c9626443e615696796695b)
theorem p1_40 : PowerClaim 41 F R0 40 r1_40 := by
  exact mulStep 41 F r1_20 r1_20 r1_40 (encodedSized 64 2 19 0x5a057d07281a581274550775f6cf) R0 6 20 20 40 (by decide) p1_20 p1_20 (by decide)
theorem p1_41 : PowerClaim 41 F R0 41 R1 := by
  exact mulStep 41 F r1_40 R0 R1 (Digits.leaf [2]) R0 5 40 1 41 (by decide) p1_40 u1 (by decide)
theorem frob1 : FrobClaim 41 F 1 R1 :=
  powerStepAt 41 F R0 R1 0 1 (by decide) frob0 p1_41
def R2 : Digits := (encodedSized 64 2 20 0x68230e3538a131256109504f44d068)
theorem u2 : PowerClaim 41 F R1 1 R1 := powOneStep 41 _ _
def r2_2 : Digits := (encodedSized 64 2 20 0x66239b10840691628b7212df18109c)
theorem p2_2 : PowerClaim 41 F R1 2 r2_2 := by
  exact mulStep 41 F R1 R1 r2_2 (encodedSized 64 2 19 0x546745d7264154517e568d0e540d) R1 6 1 1 2 (by decide) u2 u2 (by decide)
def r2_4 : Digits := (encodedSized 64 2 20 0xa081619d02557dd72571f18395f402)
theorem p2_4 : PowerClaim 41 F R1 4 r2_4 := by
  exact mulStep 41 F r2_2 r2_2 r2_4 (encodedSized 64 2 19 0xa6982600123544052c39013034c9) R1 6 2 2 4 (by decide) p2_2 p2_2 (by decide)
def r2_5 : Digits := (encodedSized 64 2 20 0x51d8d05a26127971c0899621128844)
theorem p2_5 : PowerClaim 41 F R1 5 r2_5 := by
  exact mulStep 41 F r2_4 R1 r2_5 (encodedSized 64 2 19 0x1c5a77e24d398470b16371b5851d9) R1 6 4 1 5 (by decide) p2_4 u2 (by decide)
def r2_10 : Digits := (encodedSized 64 2 20 0xe54217049d56a231c5489d420f5e8)
theorem p2_10 : PowerClaim 41 F R1 10 r2_10 := by
  exact mulStep 41 F r2_5 r2_5 r2_10 (encodedSized 64 2 19 0x1f1478615db7d46e54613227c214a) R1 6 5 5 10 (by decide) p2_5 p2_5 (by decide)
def r2_20 : Digits := (encodedSized 64 2 20 0x14a05591924b0537a24812e27da5e0)
theorem p2_20 : PowerClaim 41 F R1 20 r2_20 := by
  exact mulStep 41 F r2_10 r2_10 r2_20 (encodedSized 64 2 19 0x92d84cc5cb61c42410664956345e) R1 6 10 10 20 (by decide) p2_10 p2_10 (by decide)
def r2_40 : Digits := (encodedSized 64 2 20 0x19e3e411fa0260f46308e79d50d648)
theorem p2_40 : PowerClaim 41 F R1 40 r2_40 := by
  exact mulStep 41 F r2_20 r2_20 r2_40 (encodedSized 64 2 19 0x193c550e9420916df1c86a18d75ce) R1 6 20 20 40 (by decide) p2_20 p2_20 (by decide)
theorem p2_41 : PowerClaim 41 F R1 41 R2 := by
  exact mulStep 41 F r2_40 R1 R2 (encodedSized 64 2 19 0x255571652080023e00817e29976dc) R1 6 40 1 41 (by decide) p2_40 u2 (by decide)
theorem frob2 : FrobClaim 41 F 2 R2 :=
  powerStepAt 41 F R1 R2 1 2 (by decide) frob1 p2_41
def R3 : Digits := (encodedSized 64 2 20 0x58c1078a8680253356193623910268)
theorem u3 : PowerClaim 41 F R2 1 R2 := powOneStep 41 _ _
def r3_2 : Digits := (encodedSized 64 2 20 0x6d85212d58481c6a2808c2252d7316)
theorem p3_2 : PowerClaim 41 F R2 2 r3_2 := by
  exact mulStep 41 F R2 R2 r3_2 (encodedSized 64 2 19 0x149249e554e5165492c79c5745953) R2 6 1 1 2 (by decide) u3 u3 (by decide)
def r3_4 : Digits := (encodedSized 64 2 19 0x1a2d18a23668c141e063588523790)
theorem p3_4 : PowerClaim 41 F R2 4 r3_4 := by
  exact mulStep 41 F r3_2 r3_2 r3_4 (encodedSized 64 2 19 0x207e35a619e3c29059a14a321c98a) R2 6 2 2 4 (by decide) p3_2 p3_2 (by decide)
def r3_5 : Digits := (encodedSized 64 2 20 0x8d27101cc6175c21453ce3cb6d9963)
theorem p3_5 : PowerClaim 41 F R2 5 r3_5 := by
  exact mulStep 41 F r3_4 R2 r3_5 (encodedSized 64 2 18 0x5187145d385498d9583822c984b) R2 6 4 1 5 (by decide) p3_4 u3 (by decide)
def r3_10 : Digits := (encodedSized 64 2 20 0x3cd387002a1f7e63946d92a321000e)
theorem p3_10 : PowerClaim 41 F R2 10 r3_10 := by
  exact mulStep 41 F r3_5 r3_5 r3_10 (encodedSized 64 2 19 0x241835c914e4218509a3992641799) R2 6 5 5 10 (by decide) p3_5 p3_5 (by decide)
def r3_20 : Digits := (encodedSized 64 2 20 0x50755965e7554270827c9a2285474e)
theorem p3_20 : PowerClaim 41 F R2 20 r3_20 := by
  exact mulStep 41 F r3_10 r3_10 r3_20 (encodedSized 64 2 19 0x148d989c55a3460dc82380b25454d) R2 6 10 10 20 (by decide) p3_10 p3_10 (by decide)
def r3_40 : Digits := (encodedSized 64 2 20 0x3669d411409d2148944033db3a0252)
theorem p3_40 : PowerClaim 41 F R2 40 r3_40 := by
  exact mulStep 41 F r3_20 r3_20 r3_40 (encodedSized 64 2 19 0x1f6c7843159685996244486057841) R2 6 20 20 40 (by decide) p3_20 p3_20 (by decide)
theorem p3_41 : PowerClaim 41 F R2 41 R3 := by
  exact mulStep 41 F r3_40 R2 R3 (encodedSized 64 2 19 0xa94898130a4493a30084c31d455f) R2 6 40 1 41 (by decide) p3_40 u3 (by decide)
theorem frob3 : FrobClaim 41 F 3 R3 :=
  powerStepAt 41 F R2 R3 2 3 (by decide) frob2 p3_41
def R4 : Digits := (encodedSized 64 2 20 0x6555917d485711670268c6135da1cc)
theorem u4 : PowerClaim 41 F R3 1 R3 := powOneStep 41 _ _
def r4_2 : Digits := (encodedSized 64 2 20 0x58d49a65d70889868224366116385d)
theorem p4_2 : PowerClaim 41 F R3 2 r4_2 := by
  exact mulStep 41 F R3 R3 r4_2 (encodedSized 64 2 19 0x213987679a81df4daa213c91a11e7) R3 6 1 1 2 (by decide) u4 u4 (by decide)
def r4_4 : Digits := (encodedSized 64 2 20 0x20290c0165849215464895871282e3)
theorem p4_4 : PowerClaim 41 F R3 4 r4_4 := by
  exact mulStep 41 F r4_2 r4_2 r4_4 (encodedSized 64 2 19 0x2144796214b16475e4a635c365228) R3 6 2 2 4 (by decide) p4_2 p4_2 (by decide)
def r4_5 : Digits := (encodedSized 64 2 20 0x8108d508440c80768a2e6a0734f594)
theorem p4_5 : PowerClaim 41 F R3 5 r4_5 := by
  exact mulStep 41 F r4_4 R3 r4_5 (encodedSized 64 2 19 0xc2417512a55488a74c818e418628) R3 6 4 1 5 (by decide) p4_4 u4 (by decide)
def r4_10 : Digits := (encodedSized 64 2 20 0xa0b65c0df50878d0537047d400d40f)
theorem p4_10 : PowerClaim 41 F R3 10 r4_10 := by
  exact mulStep 41 F r4_5 r4_5 r4_10 (encodedSized 64 2 19 0x286de00875858e0e72e885da275c7) R3 6 5 5 10 (by decide) p4_5 p4_5 (by decide)
def r4_20 : Digits := (encodedSized 64 2 20 0x2e331450f5e6a1840088a19248d7e6)
theorem p4_20 : PowerClaim 41 F R3 20 r4_20 := by
  exact mulStep 41 F r4_10 r4_10 r4_20 (encodedSized 64 2 19 0x181800a3542136134174db51925c) R3 6 10 10 20 (by decide) p4_10 p4_10 (by decide)
def r4_40 : Digits := (encodedSized 64 2 20 0x36734d15e1ca3461a12dc310140199)
theorem p4_40 : PowerClaim 41 F R3 40 r4_40 := by
  exact mulStep 41 F r4_20 r4_20 r4_40 (encodedSized 64 2 19 0x271a15590591605478143611cf662) R3 6 20 20 40 (by decide) p4_20 p4_20 (by decide)
theorem p4_41 : PowerClaim 41 F R3 41 R4 := by
  exact mulStep 41 F r4_40 R3 R4 (encodedSized 64 2 19 0x2844e5e519708191541065596410c) R3 6 40 1 41 (by decide) p4_40 u4 (by decide)
theorem frob4 : FrobClaim 41 F 4 R4 :=
  powerStepAt 41 F R3 R4 3 4 (by decide) frob3 p4_41
def R5 : Digits := (encodedSized 64 2 20 0x31d7c280e9e670264e0d33197e1958)
theorem u5 : PowerClaim 41 F R4 1 R4 := powOneStep 41 _ _
def r5_2 : Digits := (encodedSized 64 2 20 0x6d15079e501f11c8866487085dc11a)
theorem p5_2 : PowerClaim 41 F R4 2 r5_2 := by
  exact mulStep 41 F R4 R4 r5_2 (encodedSized 64 2 19 0xa8214a20217571d17046917812da) R4 6 1 1 2 (by decide) u5 u5 (by decide)
def r5_4 : Digits := (encodedSized 64 2 20 0x88e8d84017159d915f6909209a7601)
theorem p5_4 : PowerClaim 41 F R4 4 r5_4 := by
  exact mulStep 41 F r5_2 r5_2 r5_4 (encodedSized 64 2 19 0x205800247d512096600c5c3562290) R4 6 2 2 4 (by decide) p5_2 p5_2 (by decide)
def r5_5 : Digits := (encodedSized 64 2 20 0x8e38a26142612882d34656d070f426)
theorem p5_5 : PowerClaim 41 F R4 5 r5_5 := by
  exact mulStep 41 F r5_4 R4 r5_5 (encodedSized 64 2 19 0x1e4c08a631178d96168494929c644) R4 6 4 1 5 (by decide) p5_4 u5 (by decide)
def r5_10 : Digits := (encodedSized 64 2 20 0x2557a06651556a535948c7e6085948)
theorem p5_10 : PowerClaim 41 F R4 10 r5_10 := by
  exact mulStep 41 F r5_5 r5_5 r5_10 (encodedSized 64 2 19 0x241d948089a4e071424c965967443) R4 6 5 5 10 (by decide) p5_5 p5_5 (by decide)
def r5_20 : Digits := (encodedSized 64 2 20 0x9952a23c060b54d9a78511272451a4)
theorem p5_20 : PowerClaim 41 F R4 20 r5_20 := by
  exact mulStep 41 F r5_10 r5_10 r5_20 (encodedSized 64 2 19 0x2896766481091c20b3671db707a02) R4 6 10 10 20 (by decide) p5_10 p5_10 (by decide)
def r5_40 : Digits := (encodedSized 64 2 20 0x5121e449602479871540529b898a11)
theorem p5_40 : PowerClaim 41 F R4 40 r5_40 := by
  exact mulStep 41 F r5_20 r5_20 r5_40 (encodedSized 64 2 19 0x98217879c534c1d861625539b8d8) R4 6 20 20 40 (by decide) p5_20 p5_20 (by decide)
theorem p5_41 : PowerClaim 41 F R4 41 R5 := by
  exact mulStep 41 F r5_40 R4 R5 (encodedSized 64 2 19 0x87dd2e08a214121f5448469e44c7) R4 6 40 1 41 (by decide) p5_40 u5 (by decide)
theorem frob5 : FrobClaim 41 F 5 R5 :=
  powerStepAt 41 F R4 R5 4 5 (by decide) frob4 p5_41
def R6 : Digits := (encodedSized 64 2 20 0x94055a38d7a31d894b14e4901d9587)
theorem u6 : PowerClaim 41 F R5 1 R5 := powOneStep 41 _ _
def r6_2 : Digits := (encodedSized 64 2 20 0x56348c41a74088e39c6a859b1c815d)
theorem p6_2 : PowerClaim 41 F R5 2 r6_2 := by
  exact mulStep 41 F R5 R5 r6_2 (encodedSized 32 2 19 0x575f2396f9f5044bb2425b41) R5 6 1 1 2 (by decide) u6 u6 (by decide)
def r6_4 : Digits := (encodedSized 64 2 20 0x4f6a80e37c180a5d30994596ca083)
theorem p6_4 : PowerClaim 41 F R5 4 r6_4 := by
  exact mulStep 41 F r6_2 r6_2 r6_4 (encodedSized 64 2 19 0x1f70539266590228fa1a35235974d) R5 6 2 2 4 (by decide) p6_2 p6_2 (by decide)
def r6_5 : Digits := (encodedSized 64 2 20 0x888e24464241c03404c0807185218)
theorem p6_5 : PowerClaim 41 F R5 5 r6_5 := by
  exact mulStep 41 F r6_4 R5 r6_5 (encodedSized 64 2 19 0xc94870835a01a01ba0130c1900d5) R5 6 4 1 5 (by decide) p6_4 u6 (by decide)
def r6_10 : Digits := (encodedSized 64 2 20 0x1c39203924e658555c61299d51535b)
theorem p6_10 : PowerClaim 41 F R5 10 r6_10 := by
  exact mulStep 41 F r6_5 r6_5 r6_10 (encodedSized 64 2 19 0x409298270615300e9e7289186507) R5 6 5 5 10 (by decide) p6_5 p6_5 (by decide)
def r6_20 : Digits := (encodedSized 64 2 20 0x2de52655718fa208101cf94094a4d7)
theorem p6_20 : PowerClaim 41 F R5 20 r6_20 := by
  exact mulStep 41 F r6_10 r6_10 r6_20 (encodedSized 64 2 19 0x85d31a031770868e0ca90f64b31b) R5 6 10 10 20 (by decide) p6_10 p6_10 (by decide)
def r6_40 : Digits := (encodedSized 64 2 20 0x18e98c14a5122d959b0175070d224c)
theorem p6_40 : PowerClaim 41 F R5 40 r6_40 := by
  exact mulStep 41 F r6_20 r6_20 r6_40 (encodedSized 64 2 19 0x274cc5248e36e630a81a5da1c89e2) R5 6 20 20 40 (by decide) p6_20 p6_20 (by decide)
theorem p6_41 : PowerClaim 41 F R5 41 R6 := by
  exact mulStep 41 F r6_40 R5 R6 (encodedSized 64 2 19 0x1f1dd3a280a01825020e2412dc857) R5 6 40 1 41 (by decide) p6_40 u6 (by decide)
theorem frob6 : FrobClaim 41 F 6 R6 :=
  powerStepAt 41 F R5 R6 5 6 (by decide) frob5 p6_41
def R7 : Digits := (encodedSized 64 2 20 0x71e0d90952138c828a0a01903c68de)
theorem u7 : PowerClaim 41 F R6 1 R6 := powOneStep 41 _ _
def r7_2 : Digits := (encodedSized 64 2 20 0x9078c7300a1379505b4472c239a291)
theorem p7_2 : PowerClaim 41 F R6 2 r7_2 := by
  exact mulStep 41 F R6 R6 r7_2 (encodedSized 64 2 19 0x100c762592841511320e6488c150e) R6 6 1 1 2 (by decide) u7 u7 (by decide)
def r7_4 : Digits := (encodedSized 64 2 20 0x3d93c34e364419e2a00e738408b29b)
theorem p7_4 : PowerClaim 41 F R6 4 r7_4 := by
  exact mulStep 41 F r7_2 r7_2 r7_4 (encodedSized 64 2 19 0x192488a71864c258334991a41a507) R6 6 2 2 4 (by decide) p7_2 p7_2 (by decide)
def r7_5 : Digits := (encodedSized 64 2 20 0x3484c125306641008161d11b3d50df)
theorem p7_5 : PowerClaim 41 F R6 5 r7_5 := by
  exact mulStep 41 F r7_4 R6 r7_5 (encodedSized 64 2 19 0x1659fa0a4260c74c570e911115517) R6 6 4 1 5 (by decide) p7_4 u7 (by decide)
def r7_10 : Digits := (encodedSized 64 2 20 0x1820d260765f8246db4956a599c30f)
theorem p7_10 : PowerClaim 41 F R6 10 r7_10 := by
  exact mulStep 41 F r7_5 r7_5 r7_10 (encodedSized 64 2 19 0x56dd91435201245e94f06460a1c9) R6 6 5 5 10 (by decide) p7_5 p7_5 (by decide)
def r7_20 : Digits := (encodedSized 64 2 20 0x31210910958235b68a8d61de65b365)
theorem p7_20 : PowerClaim 41 F R6 20 r7_20 := by
  exact mulStep 41 F r7_10 r7_10 r7_20 (encodedSized 64 2 19 0x2401279c1e65ce21e28e3608c195f) R6 6 10 10 20 (by decide) p7_10 p7_10 (by decide)
def r7_40 : Digits := (encodedSized 64 2 19 0xd0d466808761a24a71d2661a4998)
theorem p7_40 : PowerClaim 41 F R6 40 r7_40 := by
  exact mulStep 41 F r7_20 r7_20 r7_40 (encodedSized 64 2 19 0x1521a59128422745778f49f103491) R6 6 20 20 40 (by decide) p7_20 p7_20 (by decide)
theorem p7_41 : PowerClaim 41 F R6 41 R7 := by
  exact mulStep 41 F r7_40 R6 R7 (encodedSized 64 2 18 0x78980302579061e8865df21b784) R6 6 40 1 41 (by decide) p7_40 u7 (by decide)
theorem frob7 : FrobClaim 41 F 7 R7 :=
  powerStepAt 41 F R6 R7 6 7 (by decide) frob6 p7_41
def R8 : Digits := (encodedSized 64 2 20 0x3c1564a0939b30c7d524d09b3e515c)
theorem u8 : PowerClaim 41 F R7 1 R7 := powOneStep 41 _ _
def r8_2 : Digits := (encodedSized 64 2 20 0x7d79d08823e15072d64e82d8560199)
theorem p8_2 : PowerClaim 41 F R7 2 r8_2 := by
  exact mulStep 41 F R7 R7 r8_2 (encodedSized 64 2 19 0x55e47db72295554e6187a72672c1) R7 6 1 1 2 (by decide) u8 u8 (by decide)
def r8_4 : Digits := (encodedSized 64 2 20 0x2522e84d27d53ce0c39c979a80c091)
theorem p8_4 : PowerClaim 41 F R7 4 r8_4 := by
  exact mulStep 41 F r8_2 r8_2 r8_4 (encodedSized 64 2 19 0x12527227151a1728854b65f240814) R7 6 2 2 4 (by decide) p8_2 p8_2 (by decide)
def r8_5 : Digits := (encodedSized 64 2 20 0x69d9a325b06055c28811d7d985e7a6)
theorem p8_5 : PowerClaim 41 F R7 5 r8_5 := by
  exact mulStep 41 F r8_4 R7 r8_5 (encodedSized 64 2 19 0x681e5dc3108184a65d36dd955856) R7 6 4 1 5 (by decide) p8_4 u8 (by decide)
def r8_10 : Digits := (encodedSized 64 2 20 0x69c7a36d27e601406864192888e945)
theorem p8_10 : PowerClaim 41 F R7 10 r8_10 := by
  exact mulStep 41 F r8_5 r8_5 r8_10 (encodedSized 64 2 19 0x1415259a71731c10530b8a449274c) R7 6 5 5 10 (by decide) p8_5 p8_5 (by decide)
def r8_20 : Digits := (encodedSized 64 2 20 0x35884d3086083a46921db6045e81d4)
theorem p8_20 : PowerClaim 41 F R7 20 r8_20 := by
  exact mulStep 41 F r8_10 r8_10 r8_20 (encodedSized 64 2 19 0x148d16d836045549478e7031e030f) R7 6 10 10 20 (by decide) p8_10 p8_10 (by decide)
def r8_40 : Digits := (encodedSized 64 2 20 0x7dc4d38e164954b11081b5e4763611)
theorem p8_40 : PowerClaim 41 F R7 40 r8_40 := by
  exact mulStep 41 F r8_20 r8_20 r8_40 (encodedSized 64 2 19 0x586848c4d145150a90c85a752801) R7 6 20 20 40 (by decide) p8_20 p8_20 (by decide)
theorem p8_41 : PowerClaim 41 F R7 41 R8 := by
  exact mulStep 41 F r8_40 R7 R8 (encodedSized 64 2 19 0x70405111ce5dd6619cb04b25140b) R7 6 40 1 41 (by decide) p8_40 u8 (by decide)
theorem frob8 : FrobClaim 41 F 8 R8 :=
  powerStepAt 41 F R7 R8 7 8 (by decide) frob7 p8_41
def R9 : Digits := (encodedSized 64 2 20 0x2816c01989a25c014f1c246505c003)
theorem u9 : PowerClaim 41 F R8 1 R8 := powOneStep 41 _ _
def r9_2 : Digits := (encodedSized 64 2 20 0x5181833282029e78c88272e590b7d7)
theorem p9_2 : PowerClaim 41 F R8 2 r9_2 := by
  exact mulStep 41 F R8 R8 r9_2 (encodedSized 64 2 19 0x140d4a2886814585b1a789f0db61c) R8 6 1 1 2 (by decide) u9 u9 (by decide)
def r9_4 : Digits := (encodedSized 64 2 20 0x9448808e41d84c63ce7ca4900e74de)
theorem p9_4 : PowerClaim 41 F R8 4 r9_4 := by
  exact mulStep 41 F r9_2 r9_2 r9_4 (encodedSized 64 2 19 0x1f2809d170d8d92263a408e0e2a15) R8 6 2 2 4 (by decide) p9_2 p9_2 (by decide)
def r9_5 : Digits := (encodedSized 64 2 20 0x6528e84a319f12835c49014f28739e)
theorem p9_5 : PowerClaim 41 F R8 5 r9_5 := by
  exact mulStep 41 F r9_4 R8 r9_5 (encodedSized 64 2 19 0x163941cf79344212815195882844b) R8 6 4 1 5 (by decide) p9_4 u9 (by decide)
def r9_10 : Digits := (encodedSized 64 2 20 0xa0509f98964a7478ca4808572d5780)
theorem p9_10 : PowerClaim 41 F R8 10 r9_10 := by
  exact mulStep 41 F r9_5 r9_5 r9_10 (encodedSized 64 2 19 0xa14a3146439c69d69620c01e1a23) R8 6 5 5 10 (by decide) p9_5 p9_5 (by decide)
def r9_20 : Digits := (encodedSized 64 2 20 0x62054d5a415e4834270d07d20470c7)
theorem p9_20 : PowerClaim 41 F R8 20 r9_20 := by
  exact mulStep 41 F r9_10 r9_10 r9_20 (encodedSized 64 2 19 0x10c705d8034c920a9558ca9537d4) R8 6 10 10 20 (by decide) p9_10 p9_10 (by decide)
def r9_40 : Digits := (encodedSized 64 2 20 0x7980000d15a57e159ca198082a621e)
theorem p9_40 : PowerClaim 41 F R8 40 r9_40 := by
  exact mulStep 41 F r9_20 r9_20 r9_40 (encodedSized 64 2 19 0x210a44564a7999248528960432d0) R8 6 20 20 40 (by decide) p9_20 p9_20 (by decide)
theorem p9_41 : PowerClaim 41 F R8 41 R9 := by
  exact mulStep 41 F r9_40 R8 R9 (encodedSized 64 2 19 0x2822079e24495645a5d9942a138ca) R8 6 40 1 41 (by decide) p9_40 u9 (by decide)
theorem frob9 : FrobClaim 41 F 9 R9 :=
  powerStepAt 41 F R8 R9 8 9 (by decide) frob8 p9_41
def R10 : Digits := (encodedSized 64 2 20 0x7440e07834cc04282711a8537045db)
theorem u10 : PowerClaim 41 F R9 1 R9 := powOneStep 41 _ _
def r10_2 : Digits := (encodedSized 64 2 20 0xa0d22891742456068750d1596435a2)
theorem p10_2 : PowerClaim 41 F R9 2 r10_2 := by
  exact mulStep 41 F R9 R9 r10_2 (encodedSized 64 2 19 0x122137964158843534401c6840787) R9 6 1 1 2 (by decide) u10 u10 (by decide)
def r10_4 : Digits := (encodedSized 64 2 20 0x5ca7641971c631a3172c76e225408a)
theorem p10_4 : PowerClaim 41 F R9 4 r10_4 := by
  exact mulStep 41 F r10_2 r10_2 r10_4 (encodedSized 64 2 19 0x170d7d5a1195304b3e39805ca063) R9 6 2 2 4 (by decide) p10_2 p10_2 (by decide)
def r10_5 : Digits := (encodedSized 64 2 20 0x91d6570d892428005739e845257999)
theorem p10_5 : PowerClaim 41 F R9 5 r10_5 := by
  exact mulStep 41 F r10_4 R9 r10_5 (encodedSized 64 2 19 0x199881cf69c39129795549d29c40f) R9 6 4 1 5 (by decide) p10_4 u10 (by decide)
def r10_10 : Digits := (encodedSized 64 2 20 0x8c62982e22515d33dc1c68226c6714)
theorem p10_10 : PowerClaim 41 F R9 10 r10_10 := by
  exact mulStep 41 F r10_5 r10_5 r10_10 (encodedSized 64 2 19 0x198c87a085c38d88121e60a76854b) R9 6 5 5 10 (by decide) p10_5 p10_5 (by decide)
def r10_20 : Digits := (encodedSized 64 2 20 0x4c7c18e43da91665a4da4c3341127)
theorem p10_20 : PowerClaim 41 F R9 20 r10_20 := by
  exact mulStep 41 F r10_10 r10_10 r10_20 (encodedSized 64 2 19 0x246e81a839e0402078129e30c4511) R9 6 10 10 20 (by decide) p10_10 p10_10 (by decide)
def r10_40 : Digits := (encodedSized 64 2 20 0x85d9452423d655f4512a750b1a5088)
theorem p10_40 : PowerClaim 41 F R9 40 r10_40 := by
  exact mulStep 41 F r10_20 r10_20 r10_40 (encodedSized 64 2 19 0x195310510fa1e69180b9672c011d) R9 6 20 20 40 (by decide) p10_20 p10_20 (by decide)
theorem p10_41 : PowerClaim 41 F R9 41 R10 := by
  exact mulStep 41 F r10_40 R9 R10 (encodedSized 64 2 19 0x25564e80d97587075d3360662360) R9 6 40 1 41 (by decide) p10_40 u10 (by decide)
theorem frob10 : FrobClaim 41 F 10 R10 :=
  powerStepAt 41 F R9 R10 9 10 (by decide) frob9 p10_41
def R11 : Digits := (encodedSized 64 2 20 0x8228979de3e09a441924831006178a)
theorem u11 : PowerClaim 41 F R10 1 R10 := powOneStep 41 _ _
def r11_2 : Digits := (encodedSized 64 2 20 0x51e91e14b51a8e6389515428723398)
theorem p11_2 : PowerClaim 41 F R10 2 r11_2 := by
  exact mulStep 41 F R10 R10 r11_2 (encodedSized 64 2 19 0x1535988d5ce2a580141c19b71e058) R10 6 1 1 2 (by decide) u11 u11 (by decide)
def r11_4 : Digits := (encodedSized 64 2 20 0x29a1409657e309b95488515295f612)
theorem p11_4 : PowerClaim 41 F R10 4 r11_4 := by
  exact mulStep 41 F r11_2 r11_2 r11_4 (encodedSized 64 2 19 0x1f10b2112831411a104980e2dc0e2) R10 6 2 2 4 (by decide) p11_2 p11_2 (by decide)
def r11_5 : Digits := (encodedSized 64 2 20 0x4e385a76878b9d160d8cc612601153)
theorem p11_5 : PowerClaim 41 F R10 5 r11_5 := by
  exact mulStep 41 F r11_4 R10 r11_5 (encodedSized 64 2 19 0x334218894a8da6c859d4283db707) R10 6 4 1 5 (by decide) p11_4 u11 (by decide)
def r11_10 : Digits := (encodedSized 64 2 20 0x8d72c13d769614f6cf7cd8c65d3463)
theorem p11_10 : PowerClaim 41 F R10 10 r11_10 := by
  exact mulStep 41 F r11_5 r11_5 r11_10 (encodedSized 64 2 19 0x21956995216a112527ca90b98b3e3) R10 6 5 5 10 (by decide) p11_5 p11_5 (by decide)
def r11_20 : Digits := (encodedSized 64 2 20 0x8d71282dd78404291762690a84a1d4)
theorem p11_20 : PowerClaim 41 F R10 20 r11_20 := by
  exact mulStep 41 F r11_10 r11_10 r11_20 (encodedSized 64 2 19 0x247016a484778831850c4e1340947) R10 6 10 10 20 (by decide) p11_10 p11_10 (by decide)
def r11_40 : Digits := (encodedSized 64 2 20 0x7a65c460a1440a55a610d6177c96e1)
theorem p11_40 : PowerClaim 41 F R10 40 r11_40 := by
  exact mulStep 41 F r11_20 r11_20 r11_40 (encodedSized 64 2 19 0x2470301188e8106415597d1427263) R10 6 20 20 40 (by decide) p11_20 p11_20 (by decide)
theorem p11_41 : PowerClaim 41 F R10 41 R11 := by
  exact mulStep 41 F r11_40 R10 R11 (encodedSized 64 2 19 0x96c40087140a1960145800395653) R10 6 40 1 41 (by decide) p11_40 u11 (by decide)
theorem frob11 : FrobClaim 41 F 11 R11 :=
  powerStepAt 41 F R10 R11 10 11 (by decide) frob10 p11_41
def R12 : Digits := (encodedSized 64 2 20 0x1e580a8a58cc4e524114b1e1766190)
theorem u12 : PowerClaim 41 F R11 1 R11 := powOneStep 41 _ _
def r12_2 : Digits := (encodedSized 64 2 20 0x8f0e53a529261a2a730c31771e168)
theorem p12_2 : PowerClaim 41 F R11 2 r12_2 := by
  exact mulStep 41 F R11 R11 r12_2 (encodedSized 64 2 19 0x287d061760224d65a001661543350) R11 6 1 1 2 (by decide) u12 u12 (by decide)
def r12_4 : Digits := (encodedSized 64 2 20 0x89260344a9d32e059a4a154e246984)
theorem p12_4 : PowerClaim 41 F R11 4 r12_4 := by
  exact mulStep 41 F r12_2 r12_2 r12_4 (encodedSized 64 2 19 0x47854872e44415cf55a09c7c30a0) R11 6 2 2 4 (by decide) p12_2 p12_2 (by decide)
def r12_5 : Digits := (encodedSized 64 2 20 0x9cb9d70ca94129481b5118cf21a419)
theorem p12_5 : PowerClaim 41 F R11 5 r12_5 := by
  exact mulStep 41 F r12_4 R11 r12_5 (encodedSized 64 2 19 0x1624b6c31145888048e66202e5644) R11 6 4 1 5 (by decide) p12_4 u12 (by decide)
def r12_10 : Digits := (encodedSized 64 2 19 0x811525d2423153961cf8566d79d2)
theorem p12_10 : PowerClaim 41 F R11 10 r12_10 := by
  exact mulStep 41 F r12_5 r12_5 r12_10 (encodedSized 64 2 19 0x42158949180db19c90b1c8113551) R11 6 5 5 10 (by decide) p12_5 p12_5 (by decide)
def r12_20 : Digits := (encodedSized 64 2 20 0x3c411c6d43cb1d51551dd7a82d624c)
theorem p12_20 : PowerClaim 41 F R11 20 r12_20 := by
  exact mulStep 41 F r12_10 r12_10 r12_20 (encodedSized 64 2 17 0x178e70276533883a18867cb7a2) R11 6 10 10 20 (by decide) p12_10 p12_10 (by decide)
def r12_40 : Digits := (encodedSized 64 2 20 0x9507070c79172a83cb6900031927c7)
theorem p12_40 : PowerClaim 41 F R11 40 r12_40 := by
  exact mulStep 41 F r12_20 r12_20 r12_40 (encodedSized 64 2 19 0x142e75d528a3c88c005d7946c8601) R11 6 20 20 40 (by decide) p12_20 p12_20 (by decide)
theorem p12_41 : PowerClaim 41 F R11 41 R12 := by
  exact mulStep 41 F r12_40 R11 R12 (encodedSized 64 2 19 0x246245dd3066c589a4856cd821567) R11 6 40 1 41 (by decide) p12_40 u12 (by decide)
theorem frob12 : FrobClaim 41 F 12 R12 :=
  powerStepAt 41 F R11 R12 11 12 (by decide) frob11 p12_41
def R13 : Digits := (encodedSized 64 2 20 0x21f5081607874616e76201c50cb0ce)
theorem u13 : PowerClaim 41 F R12 1 R12 := powOneStep 41 _ _
def r13_2 : Digits := (encodedSized 64 2 20 0x9095df76229461e8d55df447218a03)
theorem p13_2 : PowerClaim 41 F R12 2 r13_2 := by
  exact mulStep 41 F R12 R12 r13_2 (encodedSized 64 2 19 0x81c83533d90dd54f787a15816195) R12 6 1 1 2 (by decide) u13 u13 (by decide)
def r13_4 : Digits := (encodedSized 64 2 20 0x6ce60f5e539d99649e20f60694e822)
theorem p13_4 : PowerClaim 41 F R12 4 r13_4 := by
  exact mulStep 41 F r13_2 r13_2 r13_4 (encodedSized 64 2 19 0x1979778a6e78df3df4275203c75c7) R12 6 2 2 4 (by decide) p13_2 p13_2 (by decide)
def r13_5 : Digits := (encodedSized 64 2 20 0x8e35465d46c72254a25434885e758d)
theorem p13_5 : PowerClaim 41 F R12 5 r13_5 := by
  exact mulStep 41 F r13_4 R12 r13_5 (encodedSized 64 2 19 0x1970fa2502581b4c231220f291523) R12 6 4 1 5 (by decide) p13_4 u13 (by decide)
def r13_10 : Digits := (encodedSized 64 2 20 0x2e52435872c37ce0e0306527951862)
theorem p13_10 : PowerClaim 41 F R12 10 r13_10 := by
  exact mulStep 41 F r13_5 r13_5 r13_10 (encodedSized 64 2 19 0x241d19510819c255f0e175e1a3224) R12 6 5 5 10 (by decide) p13_5 p13_5 (by decide)
def r13_20 : Digits := (encodedSized 64 2 20 0x64da274008c170d6261917454d628a)
theorem p13_20 : PowerClaim 41 F R12 20 r13_20 := by
  exact mulStep 41 F r13_10 r13_10 r13_20 (encodedSized 64 2 19 0x2725b3d0114a1e35061b69084d1e3) R12 6 10 10 20 (by decide) p13_10 p13_10 (by decide)
def r13_40 : Digits := (encodedSized 64 2 20 0x94a68269a2535cf2488cc1802d594a)
theorem p13_40 : PowerClaim 41 F R12 40 r13_40 := by
  exact mulStep 41 F r13_20 r13_20 r13_40 (encodedSized 64 2 19 0xa04c54a69f500153248561565118) R12 6 20 20 40 (by decide) p13_20 p13_20 (by decide)
theorem p13_41 : PowerClaim 41 F R12 41 R13 := by
  exact mulStep 41 F r13_40 R12 R13 (encodedSized 64 2 19 0xd2502d455a19b7c57c194f2108dc) R12 6 40 1 41 (by decide) p13_40 u13 (by decide)
theorem frob13 : FrobClaim 41 F 13 R13 :=
  powerStepAt 41 F R12 R13 12 13 (by decide) frob12 p13_41
def R14 : Digits := (encodedSized 64 2 20 0x3558158986804df91378e1cea27881)
theorem u14 : PowerClaim 41 F R13 1 R13 := powOneStep 41 _ _
def r14_2 : Digits := (encodedSized 64 2 20 0xa2740e45e34c99d4683dd1e00285c6)
theorem p14_2 : PowerClaim 41 F R13 2 r14_2 := by
  exact mulStep 41 F R13 R13 r14_2 (encodedSized 64 2 19 0x174185c78dd55b30f09c51021c2e5) R13 6 1 1 2 (by decide) u14 u14 (by decide)
def r14_4 : Digits := (encodedSized 64 2 20 0x1157903dca099473117995a361c04a)
theorem p14_4 : PowerClaim 41 F R13 4 r14_4 := by
  exact mulStep 41 F r14_2 r14_2 r14_4 (encodedSized 64 2 19 0x14519018e85088e60c14478959a5) R13 6 2 2 4 (by decide) p14_2 p14_2 (by decide)
def r14_5 : Digits := (encodedSized 64 2 20 0x50018fa0d39f5ca0828c394698f941)
theorem p14_5 : PowerClaim 41 F R13 5 r14_5 := by
  exact mulStep 41 F r14_4 R13 r14_5 (encodedSized 64 2 19 0x202e17671c065b6df70c78a1018c7) R13 6 4 1 5 (by decide) p14_4 u14 (by decide)
def r14_10 : Digits := (encodedSized 64 2 20 0x3ce1272d97e47c04c921f0260e21e4)
theorem p14_10 : PowerClaim 41 F R13 10 r14_10 := by
  exact mulStep 41 F r14_5 r14_5 r14_10 (encodedSized 64 2 19 0x1f89796239a3664da4094cf854812) R13 6 5 5 10 (by decide) p14_5 p14_5 (by decide)
def r14_20 : Digits := (encodedSized 64 2 20 0x6e47659ca38e7db8df2c66a88c7693)
theorem p14_20 : PowerClaim 41 F R13 20 r14_20 := by
  exact mulStep 41 F r14_10 r14_10 r14_20 (encodedSized 64 2 19 0x1461344550d94f6050e6a116278d2) R13 6 10 10 20 (by decide) p14_10 p14_10 (by decide)
def r14_40 : Digits := (encodedSized 64 2 20 0x3dc6656090c04db49984f7e20da65f)
theorem p14_40 : PowerClaim 41 F R13 40 r14_40 := by
  exact mulStep 41 F r14_20 r14_20 r14_40 (encodedSized 64 2 19 0x205de0dc1e590555010e34b4c97c6) R13 6 20 20 40 (by decide) p14_20 p14_20 (by decide)
theorem p14_41 : PowerClaim 41 F R13 41 R14 := by
  exact mulStep 41 F r14_40 R13 R14 (encodedSized 64 2 19 0x268ce8112079c85d0a1139e61b31c) R13 6 40 1 41 (by decide) p14_40 u14 (by decide)
theorem frob14 : FrobClaim 41 F 14 R14 :=
  powerStepAt 41 F R13 R14 13 14 (by decide) frob13 p14_41
def R15 : Digits := (encodedSized 64 2 20 0x1552cf3927653218072d45228a0963)
theorem u15 : PowerClaim 41 F R14 1 R14 := powOneStep 41 _ _
def r15_2 : Digits := (encodedSized 64 2 20 0x3170d8a259c24c38209e50cb7d7491)
theorem p15_2 : PowerClaim 41 F R14 2 r15_2 := by
  exact mulStep 41 F R14 R14 r15_2 (encodedSized 64 2 19 0x594d9818c280c65209540b5e0362) R14 6 1 1 2 (by decide) u15 u15 (by decide)
def r15_4 : Digits := (encodedSized 64 2 20 0x6e196232058c2488cb254521792a19)
theorem p15_4 : PowerClaim 41 F R14 4 r15_4 := by
  exact mulStep 41 F r15_2 r15_2 r15_4 (encodedSized 64 2 19 0x151440da0da0a836252280a4de50d) R14 6 2 2 4 (by decide) p15_2 p15_2 (by decide)
def r15_5 : Digits := (encodedSized 64 2 20 0x2cc8047866de5c720f4cd5d57c5593)
theorem p15_5 : PowerClaim 41 F R14 5 r15_5 := by
  exact mulStep 41 F r15_4 R14 r15_5 (encodedSized 64 2 19 0x176181ce9daa000cb1901250da412) R14 6 4 1 5 (by decide) p15_4 u15 (by decide)
def r15_10 : Digits := (encodedSized 64 2 20 0x59258960c25718c6175c29251081da)
theorem p15_10 : PowerClaim 41 F R14 10 r15_10 := by
  exact mulStep 41 F r15_5 r15_5 r15_10 (encodedSized 64 2 19 0x2785e34325c1e05a565e1081d4715) R14 6 5 5 10 (by decide) p15_5 p15_5 (by decide)
def r15_20 : Digits := (encodedSized 64 2 20 0x35b05a85d3ca45e9d03272974101a2)
theorem p15_20 : PowerClaim 41 F R14 20 r15_20 := by
  exact mulStep 41 F r15_10 r15_10 r15_20 (encodedSized 64 2 19 0x218009cf0a118da04754201a0f1a8) R14 6 10 10 20 (by decide) p15_10 p15_10 (by decide)
def r15_40 : Digits := (encodedSized 64 2 20 0x81b08458084414850b94724c41294f)
theorem p15_40 : PowerClaim 41 F R14 40 r15_40 := by
  exact mulStep 41 F r15_20 r15_20 r15_40 (encodedSized 64 2 19 0x57467ce2dd5890e124b5c6660154) R14 6 20 20 40 (by decide) p15_20 p15_20 (by decide)
theorem p15_41 : PowerClaim 41 F R14 41 R15 := by
  exact mulStep 41 F r15_40 R14 R15 (encodedSized 64 2 19 0x68e09464129da05821d298060416) R14 6 40 1 41 (by decide) p15_40 u15 (by decide)
theorem frob15 : FrobClaim 41 F 15 R15 :=
  powerStepAt 41 F R14 R15 14 15 (by decide) frob14 p15_41
def R16 : Digits := (encodedSized 64 2 20 0x2848c79825475067e63046a36d07e1)
theorem u16 : PowerClaim 41 F R15 1 R15 := powOneStep 41 _ _
def r16_2 : Digits := (encodedSized 64 2 20 0x84040da009a44657e00163c1810797)
theorem p16_2 : PowerClaim 41 F R15 2 r16_2 := by
  exact mulStep 41 F R15 R15 r16_2 (encodedSized 64 2 19 0x1909f8e862408774f58b998320267) R15 6 1 1 2 (by decide) u16 u16 (by decide)
def r16_4 : Digits := (encodedSized 64 2 20 0x9653804448cb9051403d49103cd695)
theorem p16_4 : PowerClaim 41 F R15 4 r16_4 := by
  exact mulStep 41 F r16_2 r16_2 r16_4 (encodedSized 64 2 19 0x173224e88560471d06042a3002447) R15 6 2 2 4 (by decide) p16_2 p16_2 (by decide)
def r16_5 : Digits := (encodedSized 64 2 20 0x1d81024068494600d78a571d7689cf)
theorem p16_5 : PowerClaim 41 F R15 5 r16_5 := by
  exact mulStep 41 F r16_4 R15 r16_5 (encodedSized 64 2 19 0x1514139239605a74419c91359c9dc) R15 6 4 1 5 (by decide) p16_4 u16 (by decide)
def r16_10 : Digits := (encodedSized 64 2 20 0x41268289184342726824301d913423)
theorem p16_10 : PowerClaim 41 F R15 10 r16_10 := by
  exact mulStep 41 F r16_5 r16_5 r16_10 (encodedSized 64 2 19 0x87988d81e83c41130da7265832a5) R15 6 5 5 10 (by decide) p16_5 p16_5 (by decide)
def r16_20 : Digits := (encodedSized 64 2 20 0x5516e788a29215211c28565d85014b)
theorem p16_20 : PowerClaim 41 F R15 20 r16_20 := by
  exact mulStep 41 F r16_10 r16_10 r16_20 (encodedSized 64 2 19 0xa24544879085f4cf9d05c63252a2) R15 6 10 10 20 (by decide) p16_10 p16_10 (by decide)
def r16_40 : Digits := (encodedSized 64 2 20 0x9e509381e1110967c834f80d1947e5)
theorem p16_40 : PowerClaim 41 F R15 40 r16_40 := by
  exact mulStep 41 F r16_20 r16_20 r16_40 (encodedSized 64 2 19 0x1f2a185d48e0590a24c85897a70c6) R15 6 20 20 40 (by decide) p16_20 p16_20 (by decide)
theorem p16_41 : PowerClaim 41 F R15 41 R16 := by
  exact mulStep 41 F r16_40 R15 R16 (encodedSized 64 2 19 0x1f35d8dd4074d239e80990c994a0e) R15 6 40 1 41 (by decide) p16_40 u16 (by decide)
theorem frob16 : FrobClaim 41 F 16 R16 :=
  powerStepAt 41 F R15 R16 15 16 (by decide) frob15 p16_41
def R17 : Digits := (encodedSized 64 2 20 0x5140d93d81e27940491c329069d0a7)
theorem u17 : PowerClaim 41 F R16 1 R16 := powOneStep 41 _ _
def r17_2 : Digits := (encodedSized 64 2 20 0x663964e30950586969982840dc451)
theorem p17_2 : PowerClaim 41 F R16 2 r17_2 := by
  exact mulStep 41 F R16 R16 r17_2 (encodedSized 64 2 19 0x126df95f7c17cb8496e59c454b392) R16 6 1 1 2 (by decide) u17 u17 (by decide)
def r17_4 : Digits := (encodedSized 64 2 20 0x5156088152974d34c09a180d1e11ce)
theorem p17_4 : PowerClaim 41 F R16 4 r17_4 := by
  exact mulStep 41 F r17_2 r17_2 r17_4 (encodedSized 64 2 19 0x11e24c192430e75e95755350e045) R16 6 2 2 4 (by decide) p17_2 p17_2 (by decide)
def r17_5 : Digits := (encodedSized 64 2 19 0x1a4870d59557d80a00cf7c980f65c)
theorem p17_5 : PowerClaim 41 F R16 5 r17_5 := by
  exact mulStep 41 F r17_4 R16 r17_5 (encodedSized 64 2 19 0x245204144ce0808646d691389e39f) R16 6 4 1 5 (by decide) p17_4 u17 (by decide)
def r17_10 : Digits := (encodedSized 64 2 20 0x8826440cf61b15679719e217351693)
theorem p17_10 : PowerClaim 41 F R16 10 r17_10 := by
  exact mulStep 41 F r17_5 r17_5 r17_10 (encodedSized 64 2 17 0x141c69cb0621db3a57002c6528) R16 6 5 5 10 (by decide) p17_5 p17_5 (by decide)
def r17_20 : Digits := (encodedSized 64 2 20 0x84c66520415e6a51d669ba1c40c651)
theorem p17_20 : PowerClaim 41 F R16 20 r17_20 := by
  exact mulStep 41 F r17_10 r17_10 r17_20 (encodedSized 64 2 19 0x88cd6587cf94d2d105f6030a6847) R16 6 10 10 20 (by decide) p17_10 p17_10 (by decide)
def r17_40 : Digits := (encodedSized 64 2 20 0x79a41e99758818541d01a6164dc78d)
theorem p17_40 : PowerClaim 41 F R16 40 r17_40 := by
  exact mulStep 41 F r17_20 r17_20 r17_40 (encodedSized 64 2 19 0x176675541c511155780801b417408) R16 6 20 20 40 (by decide) p17_20 p17_20 (by decide)
theorem p17_41 : PowerClaim 41 F R16 41 R17 := by
  exact mulStep 41 F r17_40 R16 R17 (encodedSized 64 2 19 0xd40d8822e551128a1865a195a8d6) R16 6 40 1 41 (by decide) p17_40 u17 (by decide)
theorem frob17 : FrobClaim 41 F 17 R17 :=
  powerStepAt 41 F R16 R17 16 17 (by decide) frob16 p17_41
def R18 : Digits := (encodedSized 64 2 20 0x72266509e4959a23cf8030e1598909)
theorem u18 : PowerClaim 41 F R17 1 R17 := powOneStep 41 _ _
def r18_2 : Digits := (encodedSized 64 2 20 0xc484d992a16697368981462622708)
theorem p18_2 : PowerClaim 41 F R17 2 r18_2 := by
  exact mulStep 41 F R17 R17 r18_2 (encodedSized 64 2 19 0x1f3828181c68619c164d25f99581d) R17 6 1 1 2 (by decide) u18 u18 (by decide)
def r18_4 : Digits := (encodedSized 64 2 20 0x89c92141b44356164a95d8d61c3590)
theorem p18_4 : PowerClaim 41 F R17 4 r18_4 := by
  exact mulStep 41 F r18_2 r18_2 r18_4 (encodedSized 64 2 19 0x948c29b1824a124e99321d9de215) R17 6 2 2 4 (by decide) p18_2 p18_2 (by decide)
def r18_5 : Digits := (encodedSized 64 2 20 0x39c79c7543a770f5466cd89b6160d2)
theorem p18_5 : PowerClaim 41 F R17 5 r18_5 := by
  exact mulStep 41 F r18_4 R17 r18_5 (encodedSized 64 2 19 0x188e03632536c328e82661f54960e) R17 6 4 1 5 (by decide) p18_4 u18 (by decide)
def r18_10 : Digits := (encodedSized 64 2 20 0x42284209901d3d7a26810092791558)
theorem p18_10 : PowerClaim 41 F R17 10 r18_10 := by
  exact mulStep 41 F r18_5 r18_5 r18_10 (encodedSized 64 2 19 0x202de05d1da4c1964a2024660e2e7) R17 6 5 5 10 (by decide) p18_5 p18_5 (by decide)
def r18_20 : Digits := (encodedSized 64 2 20 0x7db19990014a1de144a20092924762)
theorem p18_20 : PowerClaim 41 F R17 20 r18_20 := by
  exact mulStep 41 F r18_10 r18_10 r18_20 (encodedSized 64 2 19 0xa7497a72559e06432187d350d9db) R17 6 10 10 20 (by decide) p18_10 p18_10 (by decide)
def r18_40 : Digits := (encodedSized 64 2 20 0x619566497a096c415f6158e6004507)
theorem p18_40 : PowerClaim 41 F R17 40 r18_40 := by
  exact mulStep 41 F r18_20 r18_20 r18_40 (encodedSized 64 2 19 0x1259730470681d68d9044d851ba03) R17 6 20 20 40 (by decide) p18_20 p18_20 (by decide)
theorem p18_41 : PowerClaim 41 F R17 41 R18 := by
  exact mulStep 41 F r18_40 R17 R18 (encodedSized 64 2 19 0x1d1282ce9409c75992994a832010d) R17 6 40 1 41 (by decide) p18_40 u18 (by decide)
theorem frob18 : FrobClaim 41 F 18 R18 :=
  powerStepAt 41 F R17 R18 17 18 (by decide) frob17 p18_41
def R19 : Digits := (encodedSized 64 2 20 0x75f3c99569867ca54228899030a201)
theorem u19 : PowerClaim 41 F R18 1 R18 := powOneStep 41 _ _
def r19_2 : Digits := (encodedSized 64 2 20 0x5d95c690545c3c49028998cb6e2086)
theorem p19_2 : PowerClaim 41 F R18 2 r19_2 := by
  exact mulStep 41 F R18 R18 r19_2 (encodedSized 64 2 19 0x50488113090a49e10466cc002294) R18 6 1 1 2 (by decide) u19 u19 (by decide)
def r19_4 : Digits := (encodedSized 64 2 20 0x29e0c08cf05d308a157ca44291b902)
theorem p19_4 : PowerClaim 41 F R18 4 r19_4 := by
  exact mulStep 41 F r19_2 r19_2 r19_4 (encodedSized 64 2 19 0x2580f38a1e61d484570745b7e8114) R18 6 2 2 4 (by decide) p19_2 p19_2 (by decide)
def r19_5 : Digits := (encodedSized 64 2 20 0x28e88951369c3c75e710460f0c9309)
theorem p19_5 : PowerClaim 41 F R18 5 r19_5 := by
  exact mulStep 41 F r19_4 R18 r19_5 (encodedSized 64 2 19 0x225cf9008e174b35655974050f45b) R18 6 4 1 5 (by decide) p19_4 u19 (by decide)
def r19_10 : Digits := (encodedSized 64 2 20 0x25430a9889d698918d1862e200b99c)
theorem p19_10 : PowerClaim 41 F R18 10 r19_10 := by
  exact mulStep 41 F r19_5 r19_5 r19_10 (encodedSized 64 2 19 0x125838c49a15d02e644959c84a824) R18 6 5 5 10 (by decide) p19_5 p19_5 (by decide)
def r19_20 : Digits := (encodedSized 64 2 20 0x36650959d1927d348f38c204890692)
theorem p19_20 : PowerClaim 41 F R18 20 r19_20 := by
  exact mulStep 41 F r19_10 r19_10 r19_20 (encodedSized 64 2 19 0x284ce2cb8595e331d780898826942) R18 6 10 10 20 (by decide) p19_10 p19_10 (by decide)
def r19_40 : Digits := (encodedSized 64 2 20 0x7018a74107cc21311a4ce0e3a154d8)
theorem p19_40 : PowerClaim 41 F R18 40 r19_40 := by
  exact mulStep 41 F r19_20 r19_20 r19_40 (encodedSized 64 2 19 0x570d2858813202138880981d5027) R18 6 20 20 40 (by decide) p19_20 p19_20 (by decide)
theorem p19_41 : PowerClaim 41 F R18 41 R19 := by
  exact mulStep 41 F r19_40 R18 R19 (encodedSized 64 2 19 0x55004020d28038616081676a665e) R18 6 40 1 41 (by decide) p19_40 u19 (by decide)
theorem frob19 : FrobClaim 41 F 19 R19 :=
  powerStepAt 41 F R18 R19 18 19 (by decide) frob18 p19_41
def R20 : Digits := (Digits.leaf [0, 1])
theorem u20 : PowerClaim 41 F R19 1 R19 := powOneStep 41 _ _
def r20_2 : Digits := (encodedSized 64 2 20 0x8256086119006c3a1634d5d7a1368e)
theorem p20_2 : PowerClaim 41 F R19 2 r20_2 := by
  exact mulStep 41 F R19 R19 r20_2 (encodedSized 64 2 19 0x155473922a67d76100d48d37423c2) R19 6 1 1 2 (by decide) u20 u20 (by decide)
def r20_4 : Digits := (encodedSized 64 2 20 0xa132ce8d47120225e77e718d9006db)
theorem p20_4 : PowerClaim 41 F R19 4 r20_4 := by
  exact mulStep 41 F r20_2 r20_2 r20_4 (encodedSized 64 2 19 0x284a39a825f05831764718698604f) R19 6 2 2 4 (by decide) p20_2 p20_2 (by decide)
def r20_5 : Digits := (encodedSized 64 2 20 0x7e381d62180f5a36423e26a231071f)
theorem p20_5 : PowerClaim 41 F R19 5 r20_5 := by
  exact mulStep 41 F r20_4 R19 r20_5 (encodedSized 64 2 19 0xc51954b4e425b38351b95338d19d) R19 6 4 1 5 (by decide) p20_4 u20 (by decide)
def r20_10 : Digits := (encodedSized 64 2 20 0x79c4260073dc80444b21d78b1d82a1)
theorem p20_10 : PowerClaim 41 F R19 10 r20_10 := by
  exact mulStep 41 F r20_5 r20_5 r20_10 (encodedSized 64 2 19 0x1268a8197e72660d91022c244b125) R19 6 5 5 10 (by decide) p20_5 p20_5 (by decide)
def r20_20 : Digits := (encodedSized 64 2 20 0x2247d136894530f8c758638b1595a8)
theorem p20_20 : PowerClaim 41 F R19 20 r20_20 := by
  exact mulStep 41 F r20_10 r20_10 r20_20 (encodedSized 64 2 19 0x273972933d565ca0e3146869a821f) R19 6 10 10 20 (by decide) p20_10 p20_10 (by decide)
def r20_40 : Digits := (encodedSized 64 2 20 0x65709b12141c4a639348f9a180f94a)
theorem p20_40 : PowerClaim 41 F R19 40 r20_40 := by
  exact mulStep 41 F r20_20 r20_20 r20_40 (encodedSized 32 2 19 0x5dd1d351dc695ec352f793ee) R19 6 20 20 40 (by decide) p20_20 p20_20 (by decide)
theorem p20_41 : PowerClaim 41 F R19 41 R20 := by
  exact mulStep 41 F r20_40 R19 R20 (encodedSized 64 2 19 0x1c0908451a700a60d3597447109de) R19 6 40 1 41 (by decide) p20_40 u20 (by decide)
theorem frob20 : FrobClaim 41 F 20 R20 :=
  powerStepAt 41 F R19 R20 19 20 (by decide) frob19 p20_41
theorem coprime1 : FrobCoprime 41 F 1 := by
  refine ⟨coprimeStep 41 1 F R1 (encodedSized 64 2 20 0x36448e7dc82139650605a52809f00d) (encodedSized 64 2 20 0x15e34b7003d90c95c69253a65d6811) (encoded 64 2 0x1854c44c9423a840b51484a7a4684) (encoded 64 3 0xc000000900088200a50900034000018001364900b141080000001000) (encoded 64 3 0x100b20554081d00028000008b008c4d0052000001800000143d21c0004) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 41 F 2 := by
  refine ⟨coprimeStep 41 2 F R2 (encodedSized 64 2 20 0x68230e3538a131256109504f44d028) (encodedSized 64 2 20 0x12680635e7e89d31572a882815f489) (encoded 64 2 0x162cf9c710149c1634626c314d24b) (encoded 16 3 0x3d00000000000b0000000000003000000000) (encoded 128 3 0x848900005106cb86273ead7af5e0152a4afdb9e433cc20027401e0670c2f0664585) frob2 (by decide) (by decide)⟩
theorem coprime4 : FrobCoprime 41 F 4 := by
  refine ⟨coprimeStep 41 4 F R4 (encodedSized 64 2 20 0x6555917d485711670268c6135da18c) (encodedSized 64 2 20 0x46452768c46304261579a119462916) (encoded 64 2 0xf45f8c37d721342405b8470a27ca) (encoded 32 2 0x600150000800000003d7000000000000000) (encoded 64 3 0xa51775dc1ce653dc01d9c009da00ca51c161800045428138b3a66c7003) frob4 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 41 F 5 := by
  refine ⟨coprimeStep 41 5 F R5 (encodedSized 64 2 20 0x31d7c280e9e670264e0d33197e1918) (encodedSized 64 2 20 0x30234a9943e890fa233997406ca627) (encoded 64 2 0x1579b8db68955511641772471a751) (encoded 64 3 0x18d50e3c61800c00000000240802400000000000000081c0000000000) (encoded 64 3 0x300000000001001776a0e150000d02a9cebb7dbc68a84001031eba7851) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 41 F 10 := by
  refine ⟨coprimeStep 41 10 F R10 (encodedSized 64 2 20 0x7440e07834cc04282711a85370459b) (encodedSized 64 2 20 0x90659a51c74b3916db11900b7a0268) (encoded 64 2 0x1380f94158e9d27187802273800e7) (encoded 128 3 0x30900000000048e853cb8004841859c002000822340100a0000000000000000000) (encoded 64 3 0x190005c11d20000000000c00000001408000003c0004ca81ef54eada38d) frob10 (by decide) (by decide)⟩
theorem certified : (asPoly 41 F.flat).Monic ∧ Irreducible (asPoly 41 F.flat) ∧
    (asPoly 41 F.flat).natDegree = 20 := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  apply certifyPackedFactor 41 F 20 (by decide) (by decide) (by decide) R20 frob20 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 10 at hle
  change d ∣ 20 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he4 : d = 4
  · subst d; exact coprime4
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he10 : d = 10
  · subst d; exact coprime10
  interval_cases d <;> norm_num at *
end Factor59

namespace Factor60
def F : Digits := (encodedSized 2 3 51 0x7076000070767)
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
def R6 : Digits := (encodedSized 2 3 50 0x3d8810002d994)
theorem frob6 : FrobClaim 2 F 6 R6 :=
  squareStep F R5 R6 (encodedSized 2 1 15 0x6ddc) 7 5 6 (by decide) frob5 (by decide)
def R7 : Digits := (encodedSized 2 3 49 0x1a83d2fd7114f)
theorem frob7 : FrobClaim 2 F 7 R7 :=
  squareStep F R6 R7 (encodedSized 2 3 49 0x1c772b92b9409) 7 6 7 (by decide) frob6 (by decide)
def R8 : Digits := (encodedSized 2 3 48 0xcb53736f00c5)
theorem frob8 : FrobClaim 2 F 8 R8 :=
  squareStep F R7 R8 (encodedSized 2 3 47 0x7707bd7e2e30) 7 7 8 (by decide) frob7 (by decide)
def R9 : Digits := (encodedSized 2 3 47 0x4da19f8633ba)
theorem frob9 : FrobClaim 2 F 9 R9 :=
  squareStep F R8 R9 (encodedSized 2 3 45 0x1db045417e75) 7 8 9 (by decide) frob8 (by decide)
def R10 : Digits := (encodedSized 2 3 49 0x1bb35386a5663)
theorem frob10 : FrobClaim 2 F 10 R10 :=
  squareStep F R9 R10 (encodedSized 2 3 43 0x6c0141552c1) 7 9 10 (by decide) frob9 (by decide)
def R11 : Digits := (encodedSized 2 3 48 0xdfa671b9c87e)
theorem frob11 : FrobClaim 2 F 11 R11 :=
  squareStep F R10 R11 (encodedSized 2 3 47 0x776bbb55c785) 7 10 11 (by decide) frob10 (by decide)
def R12 : Digits := (encodedSized 2 3 49 0x171b59d354497)
theorem frob12 : FrobClaim 2 F 12 R12 :=
  squareStep F R11 R12 (encodedSized 2 3 45 0x1ddb5860100d) 7 11 12 (by decide) frob11 (by decide)
def R13 : Digits := (encodedSized 2 3 49 0x19403ee68bf15)
theorem frob13 : FrobClaim 2 F 13 R13 :=
  squareStep F R12 R13 (encodedSized 2 3 47 0x6adb8e0ed200) 7 12 13 (by decide) frob12 (by decide)
def R14 : Digits := (encodedSized 2 3 49 0x191077b07fd19)
theorem frob14 : FrobClaim 2 F 14 R14 :=
  squareStep F R13 R14 (encodedSized 2 3 47 0x76c0b8b165d8) 7 13 14 (by decide) frob13 (by decide)
def R15 : Digits := (encodedSized 2 3 50 0x20a933a7a4f2f)
theorem frob15 : FrobClaim 2 F 15 R15 :=
  squareStep F R14 R15 (encodedSized 2 3 47 0x76c608a2dae2) 7 14 15 (by decide) frob14 (by decide)
def R16 : Digits := (encodedSized 2 3 48 0xb6fe780148e4)
theorem frob16 : FrobClaim 2 F 16 R16 :=
  squareStep F R15 R16 (encodedSized 2 3 49 0x1b768a2ab556b) 7 15 16 (by decide) frob15 (by decide)
def R17 : Digits := (encodedSized 2 3 47 0x5a01be5e1a00)
theorem frob17 : FrobClaim 2 F 17 R17 :=
  squareStep F R16 R17 (encodedSized 2 3 45 0x1aaaffae01b0) 7 16 17 (by decide) frob16 (by decide)
def R18 : Digits := (encodedSized 2 3 50 0x2fd217e9382dd)
theorem frob18 : FrobClaim 2 F 18 R18 :=
  squareStep F R17 R18 (encodedSized 2 3 43 0x6aad52c7fff) 7 17 18 (by decide) frob17 (by decide)
def R19 : Digits := (encodedSized 2 3 49 0x1ab1ffffe54e3)
theorem frob19 : FrobClaim 2 F 19 R19 :=
  squareStep F R18 R19 (encodedSized 2 3 49 0x1ab1ffffe3e26) 7 18 19 (by decide) frob18 (by decide)
def R20 : Digits := (encodedSized 2 3 49 0x1451333327625)
theorem frob20 : FrobClaim 2 F 20 R20 :=
  squareStep F R19 R20 (encodedSized 2 3 47 0x770666661160) 7 19 20 (by decide) frob19 (by decide)
def R21 : Digits := (encodedSized 2 3 49 0x11117b7b6a6b1)
theorem frob21 : FrobClaim 2 F 21 R21 :=
  squareStep F R20 R21 (encodedSized 2 3 47 0x6b07e7e78ce0) 7 20 21 (by decide) frob20 (by decide)
def R22 : Digits := (encodedSized 2 3 49 0x10017ccb6cda1)
theorem frob22 : FrobClaim 2 F 22 R22 :=
  squareStep F R21 R22 (encodedSized 2 3 47 0x6db12f5142e0) 7 21 22 (by decide) frob21 (by decide)
def R23 : Digits := (encodedSized 2 3 49 0x10117da7b6ca1)
theorem frob23 : FrobClaim 2 F 23 R23 :=
  squareStep F R22 R23 (encodedSized 2 3 47 0x6ddc9e13a2e0) 7 22 23 (by decide) frob22 (by decide)
def R24 : Digits := (encodedSized 2 3 50 0x36ee79e7a8978)
theorem frob24 : FrobClaim 2 F 24 R24 :=
  squareStep F R23 R24 (encodedSized 2 3 47 0x6ddcf3cf3cf3) 7 23 24 (by decide) frob23 (by decide)
def R25 : Digits := (encodedSized 2 3 45 0x1ddd85d8405c)
theorem frob25 : FrobClaim 2 F 25 R25 :=
  squareStep F R24 R25 (encodedSized 2 3 49 0x1ddd85d840584) 7 24 25 (by decide) frob24 (by decide)
def R26 : Digits := (encodedSized 2 3 49 0x1500142021152)
theorem frob26 : FrobClaim 2 F 26 R26 :=
  squareStep F R25 R26 (encodedSized 2 3 39 0x7006767076) 7 25 26 (by decide) frob25 (by decide)
def R27 : Digits := (encodedSized 2 3 50 0x2a003b1040284)
theorem frob27 : FrobClaim 2 F 27 R27 :=
  squareStep F R26 R27 (encodedSized 2 3 47 0x6b6c8b00e080) 7 26 27 (by decide) frob26 (by decide)
def R28 : Digits := (encodedSized 2 3 44 0x9afc50a83b9)
theorem frob28 : FrobClaim 2 F 28 R28 :=
  squareStep F R27 R28 (encodedSized 2 3 49 0x1adb22c03ee03) 7 27 28 (by decide) frob27 (by decide)
def R29 : Digits := (encodedSized 2 3 48 0x9af010a03330)
theorem frob29 : FrobClaim 2 F 29 R29 :=
  squareStep F R28 R29 (encodedSized 2 3 37 0x1b0027382b) 7 28 29 (by decide) frob28 (by decide)
def R30 : Digits := (encodedSized 2 3 47 0x7000b0b9b000)
theorem frob30 : FrobClaim 2 F 30 R30 :=
  squareStep F R29 R30 (encodedSized 2 3 45 0x1b0027258700) 7 29 30 (by decide) frob29 (by decide)
def R31 : Digits := (encodedSized 2 3 49 0x1213520010117)
theorem frob31 : FrobClaim 2 F 31 R31 :=
  squareStep F R30 R31 (encodedSized 2 3 43 0x70767001011) 7 30 31 (by decide) frob30 (by decide)
def R32 : Digits := (encodedSized 2 3 34 0x380010115)
theorem frob32 : FrobClaim 2 F 32 R32 :=
  squareStep F R31 R32 (encodedSized 2 3 47 0x6c6b80000000) 7 31 32 (by decide) frob31 (by decide)
def R33 : Digits := (encodedSized 2 3 50 0x242644006067e)
theorem frob33 : FrobClaim 2 F 33 R33 :=
  squareStep F R32 R33 (encodedSized 2 2 17 0x1c1d9) 7 32 33 (by decide) frob32 (by decide)
def R34 : Digits := (encodedSized 2 3 40 0xca00404500)
theorem frob34 : FrobClaim 2 F 34 R34 :=
  squareStep F R33 R34 (encodedSized 2 3 49 0x1b1ae001c1d9c) 7 33 34 (by decide) frob33 (by decide)
def R35 : Digits := (encodedSized 2 3 48 0xcac440014044)
theorem frob35 : FrobClaim 2 F 35 R35 :=
  squareStep F R34 R35 (encodedSized 2 2 29 0x1db02e2c) 7 34 35 (by decide) frob34 (by decide)
def R36 : Digits := (encodedSized 2 3 48 0xca01cac48a00)
theorem frob36 : FrobClaim 2 F 36 R36 :=
  squareStep F R35 R36 (encodedSized 2 3 45 0x1db033801db0) 7 35 36 (by decide) frob35 (by decide)
def R37 : Digits := (encodedSized 2 3 49 0x12d618a80a677)
theorem frob37 : FrobClaim 2 F 37 R37 :=
  squareStep F R36 R37 (encodedSized 2 3 45 0x1db02e2c58b1) 7 36 37 (by decide) frob36 (by decide)
def R38 : Digits := (encodedSized 2 3 50 0x2b7a2c589a18e)
theorem frob38 : FrobClaim 2 F 38 R38 :=
  squareStep F R37 R38 (encodedSized 2 3 47 0x6c762c58aba5) 7 37 38 (by decide) frob37 (by decide)
def R39 : Digits := (encodedSized 2 3 50 0x3ff6bd2a7a3d1)
theorem frob39 : FrobClaim 2 F 39 R39 :=
  squareStep F R38 R39 (encodedSized 2 3 49 0x1add8ed3aa857) 7 38 39 (by decide) frob38 (by decide)
def R40 : Digits := (encodedSized 2 3 44 0xed970cfcfcf)
theorem frob40 : FrobClaim 2 F 40 R40 :=
  squareStep F R39 R40 (encodedSized 2 3 49 0x1c6c2d0323002) 7 39 40 (by decide) frob39 (by decide)
def R41 : Digits := (encodedSized 2 3 48 0xbc2044c120a2)
theorem frob41 : FrobClaim 2 F 41 R41 :=
  squareStep F R40 R41 (encodedSized 2 3 37 0x1c00402f31) 7 40 41 (by decide) frob40 (by decide)
def R42 : Digits := (encodedSized 2 3 46 0x3b11bfa21514)
theorem frob42 : FrobClaim 2 F 42 R42 :=
  squareStep F R41 R42 (encodedSized 2 3 45 0x1ab02220c8b0) 7 41 42 (by decide) frob41 (by decide)
def R43 : Digits := (encodedSized 2 3 50 0x26845480bc150)
theorem frob43 : FrobClaim 2 F 43 R43 :=
  squareStep F R42 R43 (encodedSized 2 3 41 0x1c003034ec0) 7 42 43 (by decide) frob42 (by decide)
def R44 : Digits := (encodedSized 2 3 46 0x26da4e9037a4)
theorem frob44 : FrobClaim 2 F 44 R44 :=
  squareStep F R43 R44 (encodedSized 2 3 49 0x1b003b387000c) 7 43 44 (by decide) frob43 (by decide)
def R45 : Digits := (encodedSized 2 3 50 0x2fc940a09022e)
theorem frob45 : FrobClaim 2 F 45 R45 :=
  squareStep F R44 R45 (encodedSized 2 3 41 0x1b0051f8f92) 7 44 45 (by decide) frob44 (by decide)
def R46 : Digits := (encodedSized 2 3 48 0xc4cbeea80a0a)
theorem frob46 : FrobClaim 2 F 46 R46 :=
  squareStep F R45 R46 (encodedSized 2 3 49 0x1ab1f88899e32) 7 45 46 (by decide) frob45 (by decide)
def R47 : Digits := (encodedSized 2 3 47 0x7701ce017616)
theorem frob47 : FrobClaim 2 F 47 R47 :=
  squareStep F R46 R47 (encodedSized 2 3 45 0x1dac2e007706) 7 46 47 (by decide) frob46 (by decide)
def R48 : Digits := (encodedSized 2 3 48 0xed8171619d80)
theorem frob48 : FrobClaim 2 F 48 R48 :=
  squareStep F R47 R48 (encodedSized 2 3 43 0x70060677adc) 7 47 48 (by decide) frob47 (by decide)
def R49 : Digits := (encodedSized 2 3 33 0x1c1d9c000)
theorem frob49 : FrobClaim 2 F 49 R49 :=
  squareStep F R48 R49 (encodedSized 2 3 45 0x1c0040458000) 7 48 49 (by decide) frob48 (by decide)
def R50 : Digits := (Digits.leaf [0, 1])
theorem frob50 : FrobClaim 2 F 50 R50 :=
  squareStep F R49 R50 (encodedSized 2 1 15 0x7076) 7 49 50 (by decide) frob49 (by decide)
theorem coprime1 : FrobCoprime 2 F 1 := by
  refine ⟨coprimeStep 2 1 F R1 (Digits.leaf [0, 1, 1]) (encodedSized 2 3 49 0x17e9000017e91) (Digits.leaf [1]) (Digits.leaf [1]) (encoded 2 3 0xf8000000f800) frob1 (by decide) (by decide)⟩
theorem coprime2 : FrobCoprime 2 F 2 := by
  refine ⟨coprimeStep 2 2 F R2 (Digits.leaf [0, 1, 0, 0, 1]) (encodedSized 2 3 50 0x37cbdb6d81108) (Digits.leaf [1, 1, 0, 1]) (encoded 2 3 0x80600000e0f6f) (encoded 2 3 0xc01b6d800000) frob2 (by decide) (by decide)⟩
theorem coprime5 : FrobCoprime 2 F 5 := by
  refine ⟨coprimeStep 2 5 F R5 (encodedSized 2 3 33 0x100000002) (encodedSized 2 3 49 0x12133e00383b5) (encoded 2 2 0x60012135) (encoded 4 4 0x5000505000156961696150405415696569655511) (Digits.leaf []) frob5 (by decide) (by decide)⟩
theorem coprime10 : FrobCoprime 2 F 10 := by
  refine ⟨coprimeStep 2 10 F R10 (encodedSized 2 3 49 0x1bb35386a5661) (encodedSized 2 3 50 0x383ef92257f9d) (encoded 2 3 0xdd884f022c24) (encoded 2 1 0x800) (encoded 8 4 0x482914d36926ec2d12e392c963563b2369c96a4926ca053499252089011000000) frob10 (by decide) (by decide)⟩
theorem coprime25 : FrobCoprime 2 F 25 := by
  refine ⟨coprimeStep 2 25 F R25 (encodedSized 2 3 45 0x1ddd85d8405e) (encodedSized 2 3 49 0x1e7048bed06ac) (encoded 2 3 0x7e5ad579a23) (encoded 4 4 0x4040000000000000000140220000057d50100015) (encoded 8 4 0x522000000082494996da20109144a4a3210000000008009000000000001001000) frob25 (by decide) (by decide)⟩
theorem certified : (asPoly 2 F.flat).Monic ∧ Irreducible (asPoly 2 F.flat) ∧
    (asPoly 2 F.flat).natDegree = 50 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply certifyPackedFactor 2 F 50 (by decide) (by decide) (by decide) R50 frob50 (by rfl)
  intro d hpos hle hdiv
  change d ≤ 25 at hle
  change d ∣ 50 at hdiv
  by_cases he1 : d = 1
  · subst d; exact coprime1
  by_cases he2 : d = 2
  · subst d; exact coprime2
  by_cases he5 : d = 5
  · subst d; exact coprime5
  by_cases he10 : d = 10
  · subst d; exact coprime10
  by_cases he25 : d = 25
  · subst d; exact coprime25
  interval_cases d <;> norm_num at *
end Factor60
