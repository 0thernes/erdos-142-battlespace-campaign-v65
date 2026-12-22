/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

TRACK 4 (`k = 26`, Stage 4 `D = 8, m = 27` Howell Lift, Family 1):
Pure-kernel Lean 4.36.0 verification of Z/27Z Howell closure, all 18 exact integer
`w = h * D9` duals, and ALL 59,049 Howell words!
Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

namespace Rankin60.Tier5K26Fam1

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

def posIx : List Nat := [2, 5, 8, 11, 14, 17, 20, 23]
def negIx : List Nat := [0, 3, 6, 9, 12, 15, 18, 21, 24, 1, 4, 7, 10, 13, 16, 19, 22, 25]
def zIx   : List Nat := []
def baseH : List Nat := [0, 0, 0, 18, 9, 0, 9, 18]
def basisH : List (List Nat) := [[1, 0, 0, 1, 3, 6, 10, 15], [0, 1, 0, 6, 1, 21, 21, 10], [0, 0, 1, 3, 6, 10, 15, 21], [0, 0, 0, 9, 9, 9, 18, 18]]
def ordersH : List Nat := [27, 27, 27, 3]
def hDuals : List (List Int) := [[0, 81, 577, 2277, 6525, 15015, 29007, 47619, 64779, 68967, 54423, 32837, 14877, 4617, 741, 0, 0], [2563974, 23075766, 88337270, 179681670, 257777205, 295356061, 286250679, 241267455, 178956921, 116868609, 66407913, 31941377, 12325950, 3419598, 512512, 0, 0], [233415, 2100735, 9385415, 28449135, 66755700, 129724980, 216570420, 316425780, 406718895, 456402375, 437303295, 341325127, 195706368, 63011520, 7001280, 0, 0], [0, 0, (-314925), (-2834325), (-12881325), (-40349925), (-97824375), (-192408975), (-313145393), (-421043337), (-453899160), (-363225720), (-205765560), (-90059112), (-29766568), (-6669000), (-741000)], [0, 0, (-205751), (-1304784), (-4336020), (-10035740), (-17902170), (-25580412), (-29528928), (-28288260), (-22837320), (-15535860), (-8757972), (-3927708), (-1274150), (-229500), 0], [0, 0, (-13650), (-89505), (-314145), (-785759), (-1561131), (-2593305), (-3691545), (-4549545), (-4849857), (-4414518), (-3333870), (-1967580), (-791452), (-143208), 0], [378000, 3402000, 15220784, 46267056, 106595280, 191265360, 249472080, 245952135, 193608415, 126048285, 68489685, 30712455, 10955871, 2821779, 401115, 0, 0], [0, 0, (-1867008), (-16803072), (-47291904), (-81655222), (-107335782), (-117009918), (-109917262), (-90396801), (-65219913), (-40912509), (-21859893), (-9589437), (-3227653), (-729729), (-81081)], [0, 0, 0, 87318, 785862, 2961070, 5693310, 7485975, 7608447, 6273243, 4245795, 2326945, 989865, 294741, 46189, 0, 0], [25704, 231336, 1047200, 3255840, 7796880, 15016848, 23736537, 31164705, 34001253, 30387357, 21674367, 12297623, 5355675, 1620099, 256256, 0, 0], [0, 668304, 3058640, 7398126, 12609630, 16968870, 19033398, 18284283, 15224979, 10985535, 6783975, 3488845, 1419093, 409617, 62985, 0, 0], [0, 0, (-8960), (-61335), (-229455), (-609675), (-1249875), (-1975545), (-2432625), (-2357901), (-1780389), (-1007920), (-403920), (-110160), (-22032), (-2448), 0], [0, 11016, 99144, 495720, 1817640, 4652120, 8673093, 12369357, 13773045, 11885445, 7805655, 3876015, 1474083, 396747, 58240, 0, 0], [0, 0, (-1001), (-6318), (-20826), (-47612), (-83358), (-115632), (-127116), (-113652), (-83853), (-51117), (-25605), (-10467), (-3323), (-729), (-81)], [373464, 3361176, 13210244, 29260836, 46286460, 57902372, 60050133, 52759773, 39584457, 25295985, 13622895, 6074835, 2158767, 554463, 78650, 0, 0], [0, 0, (-78650), (-554463), (-2158767), (-6074835), (-13622895), (-25295985), (-39584457), (-52759773), (-60050133), (-57902372), (-46286460), (-29260836), (-13210244), (-3361176), (-373464)], [10395, 93555, 425915, 1338435, 3261825, 6471465, 10731465, 15141825, 18333149, 18993861, 16555365, 11701085, 6205815, 2054052, 228228, 0, 0], [0, 0, (-974848), (-6002292), (-18926100), (-40904380), (-68161500), (-92608659), (-105344811), (-101396295), (-82400175), (-55764885), (-30670365), (-13098465), (-3912985), (-614400), 0]]
def spDuals : List (List (Nat × Int)) := [[(0, 152), (3, 24206), (4, 122892), (6, 2912), (7, 741)], [(0, 27041560), (1, 391943552), (2, 44618574), (6, 1062347), (7, 512512)], [(0, 1118260), (3, 6180928), (5, 678363840), (6, 260275015), (7, 7001280)], [(0, 314925), (2, 6124118), (4, 473227300), (5, 800846200), (7, 3578432)], [(0, 205751), (1, 700700), (3, 13848625), (5, 554268), (7, 791350)], [(0, 13650), (1, 34034), (4, 117572), (6, 3195192), (7, 497420)], [(0, 1789216), (2, 344424080), (3, 124533500), (5, 3545542), (7, 401115)], [(0, 1867008), (1, 104110006), (2, 60299008), (5, 728042), (7, 420992)], [(1, 968240), (2, 15519504), (3, 2057510), (6, 148960), (7, 46189)], [(0, 109480), (2, 1341912), (4, 19569550), (6, 894608), (7, 256256)], [(0, 2956096), (1, 2904720), (3, 411502), (6, 172480), (7, 62985)], [(0, 8960), (2, 371280), (3, 458150), (5, 583440), (6, 203840)], [(1, 800800), (2, 1604460), (4, 5039650), (5, 2858856), (7, 58240)], [(0, 1001), (1, 3542), (3, 82225), (5, 9867), (7, 322)], [(0, 3595636), (1, 38494456), (3, 1931540), (5, 807576), (7, 78650)], [(0, 78650), (2, 807576), (4, 1931540), (6, 38494456), (7, 3595636)], [(0, 41860), (2, 364021), (5, 2783690), (6, 10623470), (7, 228228)], [(0, 974848), (1, 4764760), (3, 3481940), (5, 4434144), (7, 1616615)]]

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
  let vFn := fun i : Nat => if i % 3 == 2 then (1 : Int) else 0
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

theorem fam1_howell_and_duals :
    verifyHowellAndBase = true ∧ verifyDualsMatch = true := by
  decide +kernel

def killedWord (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Bool :=
  (152 * s26Val x0 + 24206 * s26Val x3 + 122892 * s26Val x4 + 2912 * s26Val x6 + 741 * s26Val x7 ≤ 0) ||
  (27041560 * s26Val x0 + 391943552 * s26Val x1 + 44618574 * s26Val x2 + 1062347 * s26Val x6 + 512512 * s26Val x7 ≤ 0) ||
  (1118260 * s26Val x0 + 6180928 * s26Val x3 + 678363840 * s26Val x5 + 260275015 * s26Val x6 + 7001280 * s26Val x7 ≤ 0) ||
  (314925 * s26Val x0 + 6124118 * s26Val x2 + 473227300 * s26Val x4 + 800846200 * s26Val x5 + 3578432 * s26Val x7 ≤ 0) ||
  (205751 * s26Val x0 + 700700 * s26Val x1 + 13848625 * s26Val x3 + 554268 * s26Val x5 + 791350 * s26Val x7 ≤ 0) ||
  (13650 * s26Val x0 + 34034 * s26Val x1 + 117572 * s26Val x4 + 3195192 * s26Val x6 + 497420 * s26Val x7 ≤ 0) ||
  (1789216 * s26Val x0 + 344424080 * s26Val x2 + 124533500 * s26Val x3 + 3545542 * s26Val x5 + 401115 * s26Val x7 ≤ 0) ||
  (1867008 * s26Val x0 + 104110006 * s26Val x1 + 60299008 * s26Val x2 + 728042 * s26Val x5 + 420992 * s26Val x7 ≤ 0) ||
  (968240 * s26Val x1 + 15519504 * s26Val x2 + 2057510 * s26Val x3 + 148960 * s26Val x6 + 46189 * s26Val x7 ≤ 0) ||
  (109480 * s26Val x0 + 1341912 * s26Val x2 + 19569550 * s26Val x4 + 894608 * s26Val x6 + 256256 * s26Val x7 ≤ 0) ||
  (2956096 * s26Val x0 + 2904720 * s26Val x1 + 411502 * s26Val x3 + 172480 * s26Val x6 + 62985 * s26Val x7 ≤ 0) ||
  (8960 * s26Val x0 + 371280 * s26Val x2 + 458150 * s26Val x3 + 583440 * s26Val x5 + 203840 * s26Val x6 ≤ 0) ||
  (800800 * s26Val x1 + 1604460 * s26Val x2 + 5039650 * s26Val x4 + 2858856 * s26Val x5 + 58240 * s26Val x7 ≤ 0) ||
  (1001 * s26Val x0 + 3542 * s26Val x1 + 82225 * s26Val x3 + 9867 * s26Val x5 + 322 * s26Val x7 ≤ 0) ||
  (3595636 * s26Val x0 + 38494456 * s26Val x1 + 1931540 * s26Val x3 + 807576 * s26Val x5 + 78650 * s26Val x7 ≤ 0) ||
  (78650 * s26Val x0 + 807576 * s26Val x2 + 1931540 * s26Val x4 + 38494456 * s26Val x6 + 3595636 * s26Val x7 ≤ 0) ||
  (41860 * s26Val x0 + 364021 * s26Val x2 + 2783690 * s26Val x5 + 10623470 * s26Val x6 + 228228 * s26Val x7 ≤ 0) ||
  (974848 * s26Val x0 + 4764760 * s26Val x1 + 3481940 * s26Val x3 + 4434144 * s26Val x5 + 1616615 * s26Val x7 ≤ 0)

def loop3 (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      killedWord ((x0 + c * 0) % 27) ((x1 + c * 0) % 27) ((x2 + c * 0) % 27) ((x3 + c * 9) % 27) ((x4 + c * 9) % 27) ((x5 + c * 9) % 27) ((x6 + c * 18) % 27) ((x7 + c * 18) % 27) && loop3 x0 x1 x2 x3 x4 x5 x6 x7 c

def loop2 (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      loop3 ((x0 + c * 0) % 27) ((x1 + c * 0) % 27) ((x2 + c * 1) % 27) ((x3 + c * 3) % 27) ((x4 + c * 6) % 27) ((x5 + c * 10) % 27) ((x6 + c * 15) % 27) ((x7 + c * 21) % 27) 3 && loop2 x0 x1 x2 x3 x4 x5 x6 x7 c

def loop1 (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      loop2 ((x0 + c * 0) % 27) ((x1 + c * 1) % 27) ((x2 + c * 0) % 27) ((x3 + c * 6) % 27) ((x4 + c * 1) % 27) ((x5 + c * 21) % 27) ((x6 + c * 21) % 27) ((x7 + c * 10) % 27) 27 && loop1 x0 x1 x2 x3 x4 x5 x6 x7 c

def checkC0Range (start cnt : Nat) : Bool :=
  let rec go (c : Nat) : Nat → Bool
    | 0 => true
    | rem + 1 =>
        loop1 ((0 + c * 1) % 27) ((0 + c * 0) % 27) ((0 + c * 0) % 27) ((18 + c * 1) % 27) ((9 + c * 3) % 27) ((0 + c * 6) % 27) ((9 + c * 10) % 27) ((18 + c * 15) % 27) 27 && go (c + 1) rem
  go start cnt

theorem fam1_words_part1 : checkC0Range 0 9 = true := by decide +kernel
theorem fam1_words_part2 : checkC0Range 9 9 = true := by decide +kernel
theorem fam1_words_part3 : checkC0Range 18 9 = true := by decide +kernel

theorem fam1_all_59049_words_certified :
    verifyHowellAndBase = true ∧ verifyDualsMatch = true ∧
    checkC0Range 0 9 = true ∧
    checkC0Range 9 9 = true ∧
    checkC0Range 18 9 = true :=
  ⟨fam1_howell_and_duals.1, fam1_howell_and_duals.2,
   fam1_words_part1, fam1_words_part2, fam1_words_part3⟩

end Rankin60.Tier5K26Fam1
