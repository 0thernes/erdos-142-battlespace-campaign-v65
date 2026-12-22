/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

TRACK 4 (`k = 26`, Stage 4 `D = 8, m = 27` Howell Lift, Family 0):
Pure-kernel Lean 4.36.0 verification of Z/27Z Howell closure, all 13 exact integer
`w = h * D9` duals, and ALL 59,049 Howell words!
Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

namespace Rankin60.Tier5K26Fam0

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def D9 : List Int := [-1, 9, -36, 84, -126, 126, -84, 36, -9, 1]

def convD9 (h : List Int) : List Int :=
  (List.range 26).map (fun i =>
    (List.range 17).foldl (fun acc j =>
      if j ≤ i && i < j + 10 then acc + h.getD j 0 * D9.getD (i - j) 0 else acc) 0)

def s26Val : Nat → Int
  | 0 => 500
  | 1 => 500
  | 2 => 0
  | 3 => (-104)
  | 4 => (-104)
  | 5 => (-31)
  | 6 => (-1)
  | 7 => 0
  | 8 => (-21)
  | 9 => (-71)
  | 10 => (-71)
  | 11 => (-4)
  | 12 => (-104)
  | 13 => (-104)
  | 14 => (-1)
  | 15 => 0
  | 16 => (-22)
  | 17 => 0
  | 18 => (-24)
  | 19 => (-24)
  | 20 => 1
  | 21 => (-104)
  | 22 => (-104)
  | 23 => (-1)
  | 24 => (-19)
  | 25 => (-2)
  | 26 => (-2)
  | _ => 0

def reduceMod27 (L : Nat) : List (List Nat × Nat) → List Nat → Bool
  | [], rem => rem.all (fun x => x == 0)
  | (row, pc) :: rest, rem =>
      let pv := row.getD pc 1
      let v := rem.getD pc 0
      if v % pv != 0 then false
      else
        let q := v / pv
        let rem' := (List.range L).map (fun c => (rem.getD c 0 + 27 * q - q * row.getD c 0) % 27)
        reduceMod27 L rest rem'

def checkHowellClosure27 (L : Nat) : List (List Nat × Nat × Nat) → Bool
  | [] => true
  | (row, _, ordR) :: rest =>
      let scaled := row.map (fun x => (ordR * x) % 27)
      reduceMod27 L (rest.map (fun t => (t.1, t.2.1))) scaled && checkHowellClosure27 L rest

def exactHowellCheck27 (colsZ basis : List (List Nat)) (orders : List Nat) : Bool :=
  (basis.length == orders.length) && (basis.length > 0) &&
  (let L := (basis.getD 0 []).length
   let pivCols := basis.map (fun row => (List.range L).find? (fun c => row.getD c 0 != 0) |>.getD L)
   let okPiv := (List.range basis.length).all (fun r =>
     let row := basis.getD r []
     let pc := pivCols.getD r L
     (row.length == L) && (pc < L) && (row.all (fun x => x < 27)) &&
     (let pv := row.getD pc 0; (pv > 0) && (27 % pv == 0) && (orders.getD r 0 == 27 / pv)))
   let okInc := (List.range (basis.length - 1)).all (fun r => pivCols.getD r L < pivCols.getD (r + 1) L)
   let rowsPiv := basis.zip pivCols
   let rowsFull := (basis.zip pivCols).zip orders |>.map (fun t => (t.1.1, t.1.2, t.2))
   let okClose := checkHowellClosure27 L rowsFull
   let okSpan := colsZ.all (fun col => reduceMod27 L rowsPiv (col.map (fun x => x % 27)))
   okPiv && okInc && okClose && okSpan)

def posIx : List Nat := [0, 3, 6, 9, 12, 15, 18, 21, 24]
def negIx : List Nat := [1, 4, 7, 10, 13, 16, 19, 22, 25, 2, 5, 8, 11, 14, 17, 20, 23]
def zIx   : List Nat := []
def baseH : List Nat := [0, 0, 0, 0, 18, 9, 0, 9, 18]
def basisH : List (List Nat) := [[1, 0, 0, 1, 3, 6, 10, 15, 21], [0, 1, 0, 6, 1, 21, 21, 10, 24], [0, 0, 1, 3, 6, 10, 15, 21, 1], [0, 0, 0, 9, 9, 9, 18, 18, 18]]
def ordersH : List Nat := [27, 27, 27, 3]
def hDuals : List (List Int) := [[(-33516), (-301644), (-1508220), (-5530140), (-15756795), (-35632467), (-65423423), (-98719335), (-121666545), (-119418585), (-95777253), (-64237437), (-36100020), (-16688340), (-6074820), (-1587364), (-228096)], [0, 0, 13923, 79547, 254196, 593604, 1119030, 1785366, 2470644, 2996924, 3182121, 2911905, 2210384, 1277856, 453492, 50388, 0], [0, 1167075, 10503675, 39770211, 77833899, 105645870, 113107390, 101358495, 78294807, 52832083, 31151835, 15875145, 6825585, 2363517, 595413, 83200, 0], [(-4356352), (-27659918), (-92110590), (-213868330), (-383366490), (-552078774), (-645736806), (-631500870), (-526347990), (-376610745), (-230777281), (-119840049), (-51657865), (-17972955), (-4901715), (-980343), (-108927)], [(-55062), (-396558), (-1586790), (-4630230), (-10920690), (-21859794), (-38159561), (-59019345), (-81544815), (-100954095), (-111743001), (-109608129), (-93553365), (-67232205), (-38205090), (-14956018), (-2677752)], [(-3867864), (-27678651), (-109864755), (-317251935), (-737792055), (-1447539093), (-2455309717), (-3644364465), (-4746340305), (-5398560090), (-5287998342), (-4337336718), (-2840696430), (-1408788810), (-535379130), (-144027026), (-21135114)], [0, 26208, 235872, 911840, 2283435, 4235715, 6094671, 6801399, 5913765, 3984045, 1994265, 664209, 110656, 0, 0, 0, 0], [(-235543), (-2119887), (-7658406), (-18289222), (-33855467), (-52165971), (-69352569), (-80983617), (-83644704), (-76448944), (-61690629), (-43607421), (-26558631), (-13528639), (-5466015), (-1570407), (-240768)], [(-9464546), (-65618514), (-249842970), (-681342090), (-1457154270), (-2497482702), (-3450703113), (-4007788785), (-4032376920), (-3570876760), (-2795917608), (-1925332632), (-1147772070), (-574937190), (-229324095), (-65264199), (-9945936)], [0, 9523332, 85709988, 338659040, 762331680, 1235077965, 1595734965, 1727124300, 1604657340, 1293636630, 904722390, 542913228, 272639692, 108818775, 30966975, 4719000, 0], [0, 25704, 231336, 1047200, 3255840, 7796880, 15016848, 23736537, 31164705, 34001253, 30387357, 21674367, 12297623, 5355675, 1620099, 256256, 0], [(-322322), (-2122848), (-7502040), (-18943496), (-38124684), (-64461384), (-94064256), (-120102840), (-134815473), (-132646787), (-113237631), (-82235439), (-49216365), (-23333805), (-8631225), (-2280513), (-330372)], [(-942172), (-8479548), (-27692595), (-58475403), (-95417527), (-130111839), (-154254386), (-162337890), (-153176166), (-129932374), (-98759661), (-66598389), (-39109785), (-19378385), (-7668180), (-2169908), (-329472)]]
def spDuals : List (List (Nat × Int)) := [[(0, 33516), (2, 2288000), (4, 115211250), (5, 15491840), (8, 465500)], [(1, 45760), (3, 18088), (6, 1616615), (7, 2802800), (8, 50388)], [(1, 12748164), (2, 199971200), (3, 26558675), (6, 391552), (8, 83200)], [(0, 4356352), (1, 14696500), (3, 282907625), (5, 11085360), (7, 2261000)], [(0, 55062), (2, 221375), (5, 1538240), (7, 55062000), (8, 9143750)], [(0, 3867864), (2, 19159000), (5, 594914320), (6, 3280777500), (8, 46189000)], [(1, 267520), (3, 2015520), (4, 1469650), (6, 652080), (7, 110656)], [(0, 235543), (1, 5893888), (4, 2590973), (6, 687401), (8, 596505)], [(0, 9464546), (2, 205480275), (3, 1601692400), (6, 21871850), (8, 24249225)], [(1, 89890900), (2, 923866944), (4, 38630800), (7, 11685817), (8, 4719000)], [(1, 109480), (3, 1341912), (5, 19569550), (7, 894608), (8, 256256)], [(0, 322322), (1, 772616), (4, 2080120), (6, 27995968), (8, 692835)], [(0, 942172), (1, 35363328), (2, 6331325), (6, 687401), (8, 795340)]]

def verifyDualsMatch : Bool :=
  (hDuals.length == spDuals.length) &&
  (List.range hDuals.length).all (fun idx =>
    let w := convD9 (hDuals.getD idx [])
    let okSigns := posIx.all (fun i => w.getD i 0 ≥ 0) &&
                   negIx.all (fun i => w.getD i 0 ≤ 0) &&
                   zIx.all (fun i => w.getD i 0 == 0) &&
                   (posIx.foldl (fun a i => a + w.getD i 0) 0 > 0)
    let sp := (List.range posIx.length).foldl (fun acc t =>
      let wt := w.getD (posIx.getD t 0) 0
      if wt > 0 then acc ++ [(t, wt)] else acc) []
    okSigns && (sp == spDuals.getD idx []))

def verifyHowellAndBase : Bool :=
  let vFn := fun i : Nat => if i % 3 == 0 then (1 : Int) else 0
  let jumps := (List.range 17).map (fun i =>
    (List.range 10).foldl (fun acc j => acc + D9.getD j 0 * vFn (i + j)) 0 / 81)
  let okDiv := (List.range 17).all (fun i =>
    (List.range 10).foldl (fun acc j => acc + D9.getD j 0 * vFn (i + j)) 0 % 81 == 0)
  let bp := (List.range 17).foldl (fun acc i =>
    let s := (List.range 9).foldl (fun a j => a + D9.getD j 0 * Int.ofNat (acc.getD (i + j) 0)) 0
    let nv := Int.toNat (((-jumps.getD i 0 - s) % 27 + 27) % 27)
    acc ++ [nv]) [0, 0, 0, 0, 0, 0, 0, 0, 0]
  let homH := (List.range 9).map (fun d => posIx.map (fun i => choose i d))
  okDiv && (baseH == posIx.map (fun i => bp.getD i 0)) &&
  exactHowellCheck27 homH basisH ordersH && (ordersH.foldl (· * ·) 1 == 59049)

theorem fam0_howell_and_duals :
    verifyHowellAndBase = true ∧ verifyDualsMatch = true := by
  decide +kernel

def killedWord (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Bool :=
  (33516 * s26Val x0 + 2288000 * s26Val x2 + 115211250 * s26Val x4 + 15491840 * s26Val x5 + 465500 * s26Val x8 ≤ 0) ||
  (45760 * s26Val x1 + 18088 * s26Val x3 + 1616615 * s26Val x6 + 2802800 * s26Val x7 + 50388 * s26Val x8 ≤ 0) ||
  (12748164 * s26Val x1 + 199971200 * s26Val x2 + 26558675 * s26Val x3 + 391552 * s26Val x6 + 83200 * s26Val x8 ≤ 0) ||
  (4356352 * s26Val x0 + 14696500 * s26Val x1 + 282907625 * s26Val x3 + 11085360 * s26Val x5 + 2261000 * s26Val x7 ≤ 0) ||
  (55062 * s26Val x0 + 221375 * s26Val x2 + 1538240 * s26Val x5 + 55062000 * s26Val x7 + 9143750 * s26Val x8 ≤ 0) ||
  (3867864 * s26Val x0 + 19159000 * s26Val x2 + 594914320 * s26Val x5 + 3280777500 * s26Val x6 + 46189000 * s26Val x8 ≤ 0) ||
  (267520 * s26Val x1 + 2015520 * s26Val x3 + 1469650 * s26Val x4 + 652080 * s26Val x6 + 110656 * s26Val x7 ≤ 0) ||
  (235543 * s26Val x0 + 5893888 * s26Val x1 + 2590973 * s26Val x4 + 687401 * s26Val x6 + 596505 * s26Val x8 ≤ 0) ||
  (9464546 * s26Val x0 + 205480275 * s26Val x2 + 1601692400 * s26Val x3 + 21871850 * s26Val x6 + 24249225 * s26Val x8 ≤ 0) ||
  (89890900 * s26Val x1 + 923866944 * s26Val x2 + 38630800 * s26Val x4 + 11685817 * s26Val x7 + 4719000 * s26Val x8 ≤ 0) ||
  (109480 * s26Val x1 + 1341912 * s26Val x3 + 19569550 * s26Val x5 + 894608 * s26Val x7 + 256256 * s26Val x8 ≤ 0) ||
  (322322 * s26Val x0 + 772616 * s26Val x1 + 2080120 * s26Val x4 + 27995968 * s26Val x6 + 692835 * s26Val x8 ≤ 0) ||
  (942172 * s26Val x0 + 35363328 * s26Val x1 + 6331325 * s26Val x2 + 687401 * s26Val x6 + 795340 * s26Val x8 ≤ 0)

def loop3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      killedWord ((x0 + c * 0) % 27) ((x1 + c * 0) % 27) ((x2 + c * 0) % 27) ((x3 + c * 9) % 27) ((x4 + c * 9) % 27) ((x5 + c * 9) % 27) ((x6 + c * 18) % 27) ((x7 + c * 18) % 27) ((x8 + c * 18) % 27) && loop3 x0 x1 x2 x3 x4 x5 x6 x7 x8 c

def loop2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      loop3 ((x0 + c * 0) % 27) ((x1 + c * 0) % 27) ((x2 + c * 1) % 27) ((x3 + c * 3) % 27) ((x4 + c * 6) % 27) ((x5 + c * 10) % 27) ((x6 + c * 15) % 27) ((x7 + c * 21) % 27) ((x8 + c * 1) % 27) 3 && loop2 x0 x1 x2 x3 x4 x5 x6 x7 x8 c

def loop1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      loop2 ((x0 + c * 0) % 27) ((x1 + c * 1) % 27) ((x2 + c * 0) % 27) ((x3 + c * 6) % 27) ((x4 + c * 1) % 27) ((x5 + c * 21) % 27) ((x6 + c * 21) % 27) ((x7 + c * 10) % 27) ((x8 + c * 24) % 27) 27 && loop1 x0 x1 x2 x3 x4 x5 x6 x7 x8 c

def checkC0Range (start cnt : Nat) : Bool :=
  let rec go (c : Nat) : Nat → Bool
    | 0 => true
    | rem + 1 =>
        loop1 ((0 + c * 1) % 27) ((0 + c * 0) % 27) ((0 + c * 0) % 27) ((0 + c * 1) % 27) ((18 + c * 3) % 27) ((9 + c * 6) % 27) ((0 + c * 10) % 27) ((9 + c * 15) % 27) ((18 + c * 21) % 27) 27 && go (c + 1) rem
  go start cnt

theorem fam0_words_part1 : checkC0Range 0 9 = true := by decide +kernel
theorem fam0_words_part2 : checkC0Range 9 9 = true := by decide +kernel
theorem fam0_words_part3 : checkC0Range 18 9 = true := by decide +kernel

theorem fam0_all_59049_words_certified :
    verifyHowellAndBase = true ∧ verifyDualsMatch = true ∧
    checkC0Range 0 9 = true ∧
    checkC0Range 9 9 = true ∧
    checkC0Range 18 9 = true :=
  ⟨fam0_howell_and_duals.1, fam0_howell_and_duals.2,
   fam0_words_part1, fam0_words_part2, fam0_words_part3⟩

end Rankin60.Tier5K26Fam0
