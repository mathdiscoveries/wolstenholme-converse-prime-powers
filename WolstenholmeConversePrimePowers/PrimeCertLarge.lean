/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.PrimeCert

/-!
# The Wolstenholme prime `2124679`, kernel-checked

For `p = 2124679`: `w p ≡ 1 (mod p ^ 4)` and `w p ≢ 1 (mod p ^ 5)`, from the two residues
`∏_{1 ≤ k < p} k` and `∏_{1 ≤ k < p} (p + k)` modulo `p ^ 5` as in `PrimeCert`. Each product
(`2124678 = 31 · 68538` factors) is evaluated in the kernel as `31` chunks of `68538`
factors, one theorem per chunk (`decide +kernel` on `prodTreeMod`), and the chunk residues
are chained by `prodTreeMod_step`, whose arithmetic side conditions are closed by `norm_num`.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

theorem prime_2124679 : Nat.Prime 2124679 := by norm_num


/-! ### Chunks of `∏_{1 ≤ k < p} k` modulo `p ^ 5` (`p = 2124679`) -/

theorem pclA_c0 : prodTreeMod (2124679 ^ 5) 64 1 68538 =
    32783913109242646251928466705547 := by
  decide +kernel

theorem pclA_c1 : prodTreeMod (2124679 ^ 5) 64 68539 68538 =
    24396285037208433225998346468868 := by
  decide +kernel

theorem pclA_c2 : prodTreeMod (2124679 ^ 5) 64 137077 68538 =
    22051694029519940302657330980453 := by
  decide +kernel

theorem pclA_c3 : prodTreeMod (2124679 ^ 5) 64 205615 68538 =
    26224633383557271110256537498107 := by
  decide +kernel

theorem pclA_c4 : prodTreeMod (2124679 ^ 5) 64 274153 68538 =
    5470654850831823149732337193918 := by
  decide +kernel

theorem pclA_c5 : prodTreeMod (2124679 ^ 5) 64 342691 68538 =
    29911107671060156199881094136845 := by
  decide +kernel

theorem pclA_c6 : prodTreeMod (2124679 ^ 5) 64 411229 68538 =
    18373312448918281660739630893329 := by
  decide +kernel

theorem pclA_c7 : prodTreeMod (2124679 ^ 5) 64 479767 68538 =
    8399454237066589616242205838172 := by
  decide +kernel

theorem pclA_c8 : prodTreeMod (2124679 ^ 5) 64 548305 68538 =
    363848609721371279558754760561 := by
  decide +kernel

theorem pclA_c9 : prodTreeMod (2124679 ^ 5) 64 616843 68538 =
    17477601596836408783046375642811 := by
  decide +kernel

theorem pclA_c10 : prodTreeMod (2124679 ^ 5) 64 685381 68538 =
    30301089855307166481921183377179 := by
  decide +kernel

theorem pclA_c11 : prodTreeMod (2124679 ^ 5) 64 753919 68538 =
    11903914061779155084078148560025 := by
  decide +kernel

theorem pclA_c12 : prodTreeMod (2124679 ^ 5) 64 822457 68538 =
    9824365335438192463883351649878 := by
  decide +kernel

theorem pclA_c13 : prodTreeMod (2124679 ^ 5) 64 890995 68538 =
    4865627389781781009103629192846 := by
  decide +kernel

theorem pclA_c14 : prodTreeMod (2124679 ^ 5) 64 959533 68538 =
    24888594126519525809505842337700 := by
  decide +kernel

theorem pclA_c15 : prodTreeMod (2124679 ^ 5) 64 1028071 68538 =
    1224746722627397636093160208015 := by
  decide +kernel

theorem pclA_c16 : prodTreeMod (2124679 ^ 5) 64 1096609 68538 =
    8646328004785590959924452530055 := by
  decide +kernel

theorem pclA_c17 : prodTreeMod (2124679 ^ 5) 64 1165147 68538 =
    2990596440759933487971275138881 := by
  decide +kernel

theorem pclA_c18 : prodTreeMod (2124679 ^ 5) 64 1233685 68538 =
    3283710540629926848000779461692 := by
  decide +kernel

theorem pclA_c19 : prodTreeMod (2124679 ^ 5) 64 1302223 68538 =
    10905940664304467549204528860495 := by
  decide +kernel

theorem pclA_c20 : prodTreeMod (2124679 ^ 5) 64 1370761 68538 =
    42075056377894401399720493252386 := by
  decide +kernel

theorem pclA_c21 : prodTreeMod (2124679 ^ 5) 64 1439299 68538 =
    31098427467380622974665699412562 := by
  decide +kernel

theorem pclA_c22 : prodTreeMod (2124679 ^ 5) 64 1507837 68538 =
    7962113147098306408144445151251 := by
  decide +kernel

theorem pclA_c23 : prodTreeMod (2124679 ^ 5) 64 1576375 68538 =
    17123753128816270090550864999389 := by
  decide +kernel

theorem pclA_c24 : prodTreeMod (2124679 ^ 5) 64 1644913 68538 =
    39767677480967892258607209311769 := by
  decide +kernel

theorem pclA_c25 : prodTreeMod (2124679 ^ 5) 64 1713451 68538 =
    3626058662268632126230059207748 := by
  decide +kernel

theorem pclA_c26 : prodTreeMod (2124679 ^ 5) 64 1781989 68538 =
    8301751844494016801194114334478 := by
  decide +kernel

theorem pclA_c27 : prodTreeMod (2124679 ^ 5) 64 1850527 68538 =
    34848552562574088997793876733907 := by
  decide +kernel

theorem pclA_c28 : prodTreeMod (2124679 ^ 5) 64 1919065 68538 =
    9021825877930840569033799622300 := by
  decide +kernel

theorem pclA_c29 : prodTreeMod (2124679 ^ 5) 64 1987603 68538 =
    35313747923642470027134282437190 := by
  decide +kernel

theorem pclA_c30 : prodTreeMod (2124679 ^ 5) 64 2056141 68538 =
    18227277287033365771430518172902 := by
  decide +kernel

theorem pclA_s2 : prodTreeMod (2124679 ^ 5) 64 1 137076 =
    28160428243280038506055268665155 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_c0 pclA_c1 (by norm_num)

theorem pclA_s3 : prodTreeMod (2124679 ^ 5) 64 1 205614 =
    35976175464382310186948041175515 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s2 pclA_c2 (by norm_num)

theorem pclA_s4 : prodTreeMod (2124679 ^ 5) 64 1 274152 =
    26140032322363752081585955566175 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s3 pclA_c3 (by norm_num)

theorem pclA_s5 : prodTreeMod (2124679 ^ 5) 64 1 342690 =
    18009849223228722997702810576983 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s4 pclA_c4 (by norm_num)

theorem pclA_s6 : prodTreeMod (2124679 ^ 5) 64 1 411228 =
    1084721323455383554399795827657 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s5 pclA_c5 (by norm_num)

theorem pclA_s7 : prodTreeMod (2124679 ^ 5) 64 1 479766 =
    18167756511209298203592545929146 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s6 pclA_c6 (by norm_num)

theorem pclA_s8 : prodTreeMod (2124679 ^ 5) 64 1 548304 =
    11569735774640247150645929986018 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s7 pclA_c7 (by norm_num)

theorem pclA_s9 : prodTreeMod (2124679 ^ 5) 64 1 616842 =
    39606133807973522537132161600917 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s8 pclA_c8 (by norm_num)

theorem pclA_s10 : prodTreeMod (2124679 ^ 5) 64 1 685380 =
    36752268197134594575098196980750 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s9 pclA_c9 (by norm_num)

theorem pclA_s11 : prodTreeMod (2124679 ^ 5) 64 1 753918 =
    2289587488408513781135027864340 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s10 pclA_c10 (by norm_num)

theorem pclA_s12 : prodTreeMod (2124679 ^ 5) 64 1 822456 =
    21714376763327200244471070827717 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s11 pclA_c11 (by norm_num)

theorem pclA_s13 : prodTreeMod (2124679 ^ 5) 64 1 890994 =
    3217215225896175650910737778946 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s12 pclA_c12 (by norm_num)

theorem pclA_s14 : prodTreeMod (2124679 ^ 5) 64 1 959532 =
    41600400745853648000145979346966 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s13 pclA_c13 (by norm_num)

theorem pclA_s15 : prodTreeMod (2124679 ^ 5) 64 1 1028070 =
    30883855642644814298611880535189 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s14 pclA_c14 (by norm_num)

theorem pclA_s16 : prodTreeMod (2124679 ^ 5) 64 1 1096608 =
    35519403502996290014891305878027 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s15 pclA_c15 (by norm_num)

theorem pclA_s17 : prodTreeMod (2124679 ^ 5) 64 1 1165146 =
    41138322926717795226571138928411 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s16 pclA_c16 (by norm_num)

theorem pclA_s18 : prodTreeMod (2124679 ^ 5) 64 1 1233684 =
    8240920148264978012351051224422 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s17 pclA_c17 (by norm_num)

theorem pclA_s19 : prodTreeMod (2124679 ^ 5) 64 1 1302222 =
    39293935218052132942539717610118 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s18 pclA_c18 (by norm_num)

theorem pclA_s20 : prodTreeMod (2124679 ^ 5) 64 1 1370760 =
    14322046609754600052895682341980 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s19 pclA_c19 (by norm_num)

theorem pclA_s21 : prodTreeMod (2124679 ^ 5) 64 1 1439298 =
    29091141415169019537213893882207 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s20 pclA_c20 (by norm_num)

theorem pclA_s22 : prodTreeMod (2124679 ^ 5) 64 1 1507836 =
    13503892447085760616465479667522 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s21 pclA_c21 (by norm_num)

theorem pclA_s23 : prodTreeMod (2124679 ^ 5) 64 1 1576374 =
    12097388993727660274925686797162 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s22 pclA_c22 (by norm_num)

theorem pclA_s24 : prodTreeMod (2124679 ^ 5) 64 1 1644912 =
    13746871845889903947265057226967 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s23 pclA_c23 (by norm_num)

theorem pclA_s25 : prodTreeMod (2124679 ^ 5) 64 1 1713450 =
    26121897881046851668616837675832 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s24 pclA_c24 (by norm_num)

theorem pclA_s26 : prodTreeMod (2124679 ^ 5) 64 1 1781988 =
    13492527196499832330884493407726 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s25 pclA_c25 (by norm_num)

theorem pclA_s27 : prodTreeMod (2124679 ^ 5) 64 1 1850526 =
    26475990555239515713992738804933 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s26 pclA_c26 (by norm_num)

theorem pclA_s28 : prodTreeMod (2124679 ^ 5) 64 1 1919064 =
    14675293176409858138806042158289 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s27 pclA_c27 (by norm_num)

theorem pclA_s29 : prodTreeMod (2124679 ^ 5) 64 1 1987602 =
    27276738345175676041243815629454 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s28 pclA_c28 (by norm_num)

theorem pclA_s30 : prodTreeMod (2124679 ^ 5) 64 1 2056140 =
    18139972491934137841103516336063 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s29 pclA_c29 (by norm_num)


/-! ### Chunks of `∏_{1 ≤ k < p} (p + k)` modulo `p ^ 5` (`p = 2124679`) -/

theorem pclB_c0 : prodTreeMod (2124679 ^ 5) 64 2124680 68538 =
    4734595925348742718829722333223 := by
  decide +kernel

theorem pclB_c1 : prodTreeMod (2124679 ^ 5) 64 2193218 68538 =
    7956901783518288315238316783454 := by
  decide +kernel

theorem pclB_c2 : prodTreeMod (2124679 ^ 5) 64 2261756 68538 =
    13531295828585963873221603163866 := by
  decide +kernel

theorem pclB_c3 : prodTreeMod (2124679 ^ 5) 64 2330294 68538 =
    32567687577865659796577080858985 := by
  decide +kernel

theorem pclB_c4 : prodTreeMod (2124679 ^ 5) 64 2398832 68538 =
    443104410165114790113418851020 := by
  decide +kernel

theorem pclB_c5 : prodTreeMod (2124679 ^ 5) 64 2467370 68538 =
    36829204094861332900265752337748 := by
  decide +kernel

theorem pclB_c6 : prodTreeMod (2124679 ^ 5) 64 2535908 68538 =
    30798104493146967765051601204715 := by
  decide +kernel

theorem pclB_c7 : prodTreeMod (2124679 ^ 5) 64 2604446 68538 =
    12652959255224107923236464123841 := by
  decide +kernel

theorem pclB_c8 : prodTreeMod (2124679 ^ 5) 64 2672984 68538 =
    27345530969054530653516805246532 := by
  decide +kernel

theorem pclB_c9 : prodTreeMod (2124679 ^ 5) 64 2741522 68538 =
    29863676871078980036292180290434 := by
  decide +kernel

theorem pclB_c10 : prodTreeMod (2124679 ^ 5) 64 2810060 68538 =
    23753214652722296092196588317882 := by
  decide +kernel

theorem pclB_c11 : prodTreeMod (2124679 ^ 5) 64 2878598 68538 =
    33944017418947346780287180714277 := by
  decide +kernel

theorem pclB_c12 : prodTreeMod (2124679 ^ 5) 64 2947136 68538 =
    24549621963162083830694285376697 := by
  decide +kernel

theorem pclB_c13 : prodTreeMod (2124679 ^ 5) 64 3015674 68538 =
    10240606588247594757889511509129 := by
  decide +kernel

theorem pclB_c14 : prodTreeMod (2124679 ^ 5) 64 3084212 68538 =
    29088426011613776531182863865311 := by
  decide +kernel

theorem pclB_c15 : prodTreeMod (2124679 ^ 5) 64 3152750 68538 =
    7144452588647475709763701335658 := by
  decide +kernel

theorem pclB_c16 : prodTreeMod (2124679 ^ 5) 64 3221288 68538 =
    27973451709698711479503045386861 := by
  decide +kernel

theorem pclB_c17 : prodTreeMod (2124679 ^ 5) 64 3289826 68538 =
    4960300119117485768672962683673 := by
  decide +kernel

theorem pclB_c18 : prodTreeMod (2124679 ^ 5) 64 3358364 68538 =
    2189628685560461353627076825278 := by
  decide +kernel

theorem pclB_c19 : prodTreeMod (2124679 ^ 5) 64 3426902 68538 =
    31036106402921359065895183778480 := by
  decide +kernel

theorem pclB_c20 : prodTreeMod (2124679 ^ 5) 64 3495440 68538 =
    33720711381760326884786968095210 := by
  decide +kernel

theorem pclB_c21 : prodTreeMod (2124679 ^ 5) 64 3563978 68538 =
    31744707498475067497419954065238 := by
  decide +kernel

theorem pclB_c22 : prodTreeMod (2124679 ^ 5) 64 3632516 68538 =
    26224608143048285827579137199353 := by
  decide +kernel

theorem pclB_c23 : prodTreeMod (2124679 ^ 5) 64 3701054 68538 =
    23725510613522072762863691819120 := by
  decide +kernel

theorem pclB_c24 : prodTreeMod (2124679 ^ 5) 64 3769592 68538 =
    25553774820484424420192549307114 := by
  decide +kernel

theorem pclB_c25 : prodTreeMod (2124679 ^ 5) 64 3838130 68538 =
    28709960776927703315884047106975 := by
  decide +kernel

theorem pclB_c26 : prodTreeMod (2124679 ^ 5) 64 3906668 68538 =
    17968732497560386928076015053714 := by
  decide +kernel

theorem pclB_c27 : prodTreeMod (2124679 ^ 5) 64 3975206 68538 =
    42071158990551768800779422974697 := by
  decide +kernel

theorem pclB_c28 : prodTreeMod (2124679 ^ 5) 64 4043744 68538 =
    38391005018700333496719170299477 := by
  decide +kernel

theorem pclB_c29 : prodTreeMod (2124679 ^ 5) 64 4112282 68538 =
    15653254347120378501456626003688 := by
  decide +kernel

theorem pclB_c30 : prodTreeMod (2124679 ^ 5) 64 4180820 68538 =
    6992382254717759286235106936301 := by
  decide +kernel

theorem pclB_s2 : prodTreeMod (2124679 ^ 5) 64 2124680 137076 =
    29447825132316299872583855315769 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_c0 pclB_c1 (by norm_num)

theorem pclB_s3 : prodTreeMod (2124679 ^ 5) 64 2124680 205614 =
    20693400111994945361905147978005 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s2 pclB_c2 (by norm_num)

theorem pclB_s4 : prodTreeMod (2124679 ^ 5) 64 2124680 274152 =
    30015738375249778370113892172693 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s3 pclB_c3 (by norm_num)

theorem pclB_s5 : prodTreeMod (2124679 ^ 5) 64 2124680 342690 =
    36588493180070835636582770929456 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s4 pclB_c4 (by norm_num)

theorem pclB_s6 : prodTreeMod (2124679 ^ 5) 64 2124680 411228 =
    18320714457068955243472085070598 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s5 pclB_c5 (by norm_num)

theorem pclB_s7 : prodTreeMod (2124679 ^ 5) 64 2124680 479766 =
    14627748236585073530330491888396 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s6 pclB_c6 (by norm_num)

theorem pclB_s8 : prodTreeMod (2124679 ^ 5) 64 2124680 548304 =
    1832963426987303585213168555895 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s7 pclB_c7 (by norm_num)

theorem pclB_s9 : prodTreeMod (2124679 ^ 5) 64 2124680 616842 =
    36336205119740928616084134488083 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s8 pclB_c8 (by norm_num)

theorem pclB_s10 : prodTreeMod (2124679 ^ 5) 64 2124680 685380 =
    10024724627037124122340643231815 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s9 pclB_c9 (by norm_num)

theorem pclB_s11 : prodTreeMod (2124679 ^ 5) 64 2124680 753918 =
    36330737717341645524829440401501 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s10 pclB_c10 (by norm_num)

theorem pclB_s12 : prodTreeMod (2124679 ^ 5) 64 2124680 822456 =
    14936368110492697597394422545349 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s11 pclB_c11 (by norm_num)

theorem pclB_s13 : prodTreeMod (2124679 ^ 5) 64 2124680 890994 =
    11438470738968771690310518595234 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s12 pclB_c12 (by norm_num)

theorem pclB_s14 : prodTreeMod (2124679 ^ 5) 64 2124680 959532 =
    29550342635270983054033606784754 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s13 pclB_c13 (by norm_num)

theorem pclB_s15 : prodTreeMod (2124679 ^ 5) 64 2124680 1028070 =
    42398451080856625112591098463623 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s14 pclB_c14 (by norm_num)

theorem pclB_s16 : prodTreeMod (2124679 ^ 5) 64 2124680 1096608 =
    7028100401869177909679248637734 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s15 pclB_c15 (by norm_num)

theorem pclB_s17 : prodTreeMod (2124679 ^ 5) 64 2124680 1165146 =
    31971116397514285973982405107735 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s16 pclB_c16 (by norm_num)

theorem pclB_s18 : prodTreeMod (2124679 ^ 5) 64 2124680 1233684 =
    27796689953582197621267352478799 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s17 pclB_c17 (by norm_num)

theorem pclB_s19 : prodTreeMod (2124679 ^ 5) 64 2124680 1302222 =
    42403153937940891696301669717145 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s18 pclB_c18 (by norm_num)

theorem pclB_s20 : prodTreeMod (2124679 ^ 5) 64 2124680 1370760 =
    7496787354979731983468192734199 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s19 pclB_c19 (by norm_num)

theorem pclB_s21 : prodTreeMod (2124679 ^ 5) 64 2124680 1439298 =
    42970355267431086999864892974416 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s20 pclB_c20 (by norm_num)

theorem pclB_s22 : prodTreeMod (2124679 ^ 5) 64 2124680 1507836 =
    38690256299907693057878380772407 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s21 pclB_c21 (by norm_num)

theorem pclB_s23 : prodTreeMod (2124679 ^ 5) 64 2124680 1576374 =
    11941766509578239924755873295420 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s22 pclB_c22 (by norm_num)

theorem pclB_s24 : prodTreeMod (2124679 ^ 5) 64 2124680 1644912 =
    29977217307658479573125598036924 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s23 pclB_c23 (by norm_num)

theorem pclB_s25 : prodTreeMod (2124679 ^ 5) 64 2124680 1713450 =
    1839400110772062165526227691630 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s24 pclB_c24 (by norm_num)

theorem pclB_s26 : prodTreeMod (2124679 ^ 5) 64 2124680 1781988 =
    1136350038768825846334820990911 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s25 pclB_c25 (by norm_num)

theorem pclB_s27 : prodTreeMod (2124679 ^ 5) 64 2124680 1850526 =
    34134858274629778648336845835449 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s26 pclB_c26 (by norm_num)

theorem pclB_s28 : prodTreeMod (2124679 ^ 5) 64 2124680 1919064 =
    2158563809823210313322759060124 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s27 pclB_c27 (by norm_num)

theorem pclB_s29 : prodTreeMod (2124679 ^ 5) 64 2124680 1987602 =
    21656557091836016959620168284129 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s28 pclB_c28 (by norm_num)

theorem pclB_s30 : prodTreeMod (2124679 ^ 5) 64 2124680 2056140 =
    23434436916791205962385373644865 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s29 pclB_c29 (by norm_num)


/-- `∏_{1 ≤ k < p} k mod p ^ 5` for `p = 2124679`. -/
theorem res1_2124679 : prodTreeMod (2124679 ^ 5) 64 1 (2124679 - 1) =
    24620674631675752683628330993976 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclA_s30 pclA_c30 (by norm_num)

/-- `∏_{1 ≤ k < p} (p + k) mod p ^ 5` for `p = 2124679`. -/
theorem res2_2124679 : prodTreeMod (2124679 ^ 5) 64 (2124679 + 1) (2124679 - 1) =
    34816165614395017212486850536681 :=
  prodTreeMod_step (by norm_num) (by norm_num) pclB_s30 pclB_c30 (by norm_num)

/-- `2124679` is a Wolstenholme prime: `w 2124679 ≡ 1 (mod 2124679 ^ 4)`. -/
theorem w_2124679_modEq_one_pow_four : w 2124679 ≡ 1 [MOD 2124679 ^ 4] :=
  w_modEq_one_of_residues (by norm_num) (pow_dvd_pow 2124679 (by norm_num))
    (coprime_prod_prime_pow prime_2124679 4) res1_2124679 res2_2124679 (by norm_num)

/-- `w 2124679 ≢ 1 (mod 2124679 ^ 5)`. -/
theorem not_w_2124679_modEq_one_pow_five : ¬ w 2124679 ≡ 1 [MOD 2124679 ^ 5] :=
  not_w_modEq_one_of_residues (by norm_num) res1_2124679 res2_2124679 (by norm_num)

end WolstenholmeConversePrimePowers
