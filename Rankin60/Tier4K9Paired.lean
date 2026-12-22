/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

TRACK 2A (`k = 9`, Tier 4, M14):
3-Strip Paired Quartic Lift (`A_9 = 1481/368640 > (1/16)^2 = 1/256`, `ρ_4 = √A_9 ≈ 0.06338351`),
proving `C_9 < 8.351681 < 8.362285` (ZachL111 `tier-four-lifts`) purely in the Lean 4.36.0 kernel!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import Rankin60.RatLog

namespace Rankin60.Tier4K9Paired

open QRat

def D5 : List Int := [-1, 5, -10, 10, -5, 1]

def convD5 (k : Nat) (lam : List Int) : List Int :=
  (List.range k).map (fun i =>
    (List.range lam.length).foldl (fun acc r =>
      if r ≤ i && i < r + 6 then acc + lam.getD r 0 * D5.getD (i - r) 0 else acc) 0)

def checkFarkasD5 (k : Nat) (lam bScaled loScaled hiScaled : List Int) : Bool :=
  (lam.length == bScaled.length) && (lam.length + 5 ≤ k) &&
  (let w := convD5 k lam
   let lhs := (List.range k).foldl (fun acc i =>
     let wi := w.getD i 0
     acc + wi * (if wi > 0 then hiScaled.getD i 0 else loScaled.getD i 0)) 0
   let rhs := (List.range lam.length).foldl (fun acc r =>
     acc + lam.getD r 0 * bScaled.getD r 0) 0
   let hasPos := w.any (fun x => x > 0)
   (hasPos && lhs ≤ rhs) || (lhs < rhs))

/-- Exact mathematical floor division `⌊num / den⌋` toward `-∞` (for `den > 0`). -/
def floorDiv (num den : Int) : Int :=
  Int.fdiv num den

/-- Exact mathematical ceiling division `⌈num / den⌉` toward `+∞` (for `den > 0`). -/
def ceilDiv (num den : Int) : Int :=
  -Int.fdiv (-num) den

inductive ZNode where
  | leaf (lam : List Int)
  | branch (lo hi : Int) (kids : List ZNode)

inductive YCert where
  | singleOpen (lam : List Int)
  | zTree (root : ZNode)

def checkZNodeAux (k : Nat) (den : Int) (uLo uHi : List Int) (zPref : List Int) : ZNode → Bool
  | ZNode.leaf lam =>
      checkFarkasD5 k lam (zPref.map (fun z => z * den)) uLo uHi
  | ZNode.branch lo hi kids =>
      let r := zPref.length
      if r + 5 ≥ k then false else
      let (zMn, zMx) := (List.range 6).foldl (fun st j =>
        let c := D5.getD j 0
        let loj := uLo.getD (r + j) 0
        let hij := uHi.getD (r + j) 0
        if c > 0 then (st.1 + c * loj, st.2 + c * hij)
        else (st.1 + c * hij, st.2 + c * loj)) ((0 : Int), (0 : Int))
      let loReq := floorDiv zMn den + 1
      let hiReq := ceilDiv zMx den - 1
      (lo ≤ loReq) && (hiReq ≤ hi) &&
      (Int.ofNat kids.length == hi - lo + 1) &&
      (let rec goKids (zv : Int) : List ZNode → Bool
         | [] => true
         | nd :: rest => checkZNodeAux k den uLo uHi (zPref ++ [zv]) nd && goKids (zv + 1) rest
       goKids lo kids)

def checkYCert (k : Nat) (den : Int) (uLo uHi : List Int) : YCert → Bool
  | YCert.singleOpen lam =>
      (lam.length + 5 == k) &&
      (let w := convD5 k lam
       let vMin := (List.range k).foldl (fun acc i =>
         let wi := w.getD i 0
         acc + wi * (if wi > 0 then uLo.getD i 0 else uHi.getD i 0)) 0
       let vMax := (List.range k).foldl (fun acc i =>
         let wi := w.getD i 0
         acc + wi * (if wi > 0 then uHi.getD i 0 else uLo.getD i 0)) 0
       let sLo := w.any (fun x => x < 0)
       let sHi := w.any (fun x => x > 0)
       let mLo := if sLo then floorDiv vMin den + 1 else ceilDiv vMin den
       let mHi := if sHi then ceilDiv vMax den - 1 else floorDiv vMax den
       mLo > mHi)
  | YCert.zTree root =>
      checkZNodeAux k den uLo uHi [] root

inductive K9Entry where
  | tFarkas (lam : List Int)
  | uAll2 (jCerts : List YCert)
  | uSplit4 (lam2 : List Int) (jCerts : List YCert)

def k9HiPositions (mask : Nat) : List Nat :=
  (List.range 9).filter (fun i => ((mask >>> i) &&& 1) == 1)

def checkK9UListAux (hiPos : List Nat) (skipPos4 : Option Nat) : Nat → Nat → List YCert → Bool
  | 0, _, rem => rem.isEmpty
  | fuel + 1, jMask, rem =>
      let skipped := match skipPos4 with
        | none => false
        | some idx4 => ((jMask >>> idx4) &&& 1) == 1
      if skipped then checkK9UListAux hiPos skipPos4 fuel (jMask + 1) rem
      else match rem with
        | [] => false
        | cert :: rest =>
            let uLo := (List.range 9).map (fun i =>
              match hiPos.idxOf? i with
              | none => (0 : Int)
              | some t => if ((jMask >>> t) &&& 1) == 1 then 47 else 31)
            let uHi := (List.range 9).map (fun i =>
              match hiPos.idxOf? i with
              | none => (15 : Int)
              | some t => if ((jMask >>> t) &&& 1) == 1 then 48 else 32)
            checkYCert 9 256 uLo uHi cert && checkK9UListAux hiPos skipPos4 fuel (jMask + 1) rest

def checkK9UList (hiPos : List Nat) (skipPos4 : Option Nat) (jCerts : List YCert) : Bool :=
  checkK9UListAux hiPos skipPos4 (1 <<< hiPos.length) 0 jCerts

def k9BT : List Int := [1440, -1440, 1440, -1440]

def checkK9Entry (mask : Nat) (entry : K9Entry) : Bool :=
  let loT := (List.range 9).map (fun i => if ((mask >>> i) &&& 1) == 1 then (90 : Int) else 0)
  let hiT := (List.range 9).map (fun i => if ((mask >>> i) &&& 1) == 1 then (160 : Int) else 90)
  match entry with
  | K9Entry.tFarkas lam => checkFarkasD5 9 lam k9BT loT hiT
  | K9Entry.uAll2 jCerts => checkK9UList (k9HiPositions mask) none jCerts
  | K9Entry.uSplit4 lam2 jCerts =>
      let hiPos := k9HiPositions mask
      match hiPos.idxOf? 4 with
      | none => false
      | some idx4 =>
          let loT2 := (List.range 9).map (fun i => if i == 4 then (99 : Int) else loT.getD i 0)
          checkFarkasD5 9 lam2 k9BT loT2 hiT && checkK9UList hiPos (some idx4) jCerts

def checkK9Range (start : Nat) : List K9Entry → Bool
  | [] => true
  | e :: rest => checkK9Entry start e && checkK9Range (start + 1) rest

def k9Chunk0 : List K9Entry := [
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-1) (-1) [ZNode.leaf [2, 1]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]]])],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0]],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 1 1 [ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.branch 1 1 [ZNode.leaf [(-2), (-5), (-4)]], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) 0 [ZNode.branch 1 1 [ZNode.leaf [(-1), (-3), (-2)]], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-1)]], ZNode.branch (-1) (-1) [ZNode.branch 1 2 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [1, 1, 1]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 2 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [1, 2, 2]]]])],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 1 1 [ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2), (-2), (-1)]]], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 1 1 [ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-3), (-3), (-1)]]], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) 0 [ZNode.branch 1 1 [ZNode.leaf [(-2), (-4), (-3)]], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.leaf [(-2), (-1)]], ZNode.branch (-1) 0 [ZNode.branch 1 1 [ZNode.leaf [(-2), (-4), (-3)]], ZNode.leaf [1, 1]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 2 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [1, 2, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 2 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [1, 2, 1]]]])],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 1, 0, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [2, 1, 0, 0],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [1, 2]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 2]]])],
  K9Entry.uAll2 [YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 1 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]], ZNode.branch (-2) (-2) [ZNode.leaf [1, 1]]])],
  K9Entry.uAll2 [YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [2, 1]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2), (-2), (-1)]]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 2]]]), YCert.singleOpen [(-1), 0, 0, 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [(-1), (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2), (-2), (-1)]]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2), (-2), (-1)]]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 1, 0, 0],
  K9Entry.tFarkas [4, 3, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]])],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-3)]]])],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), (-1), (-1), 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)]
]
def k9Chunk1 : List K9Entry := [
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 1, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)]
]
def k9Chunk2 : List K9Entry := [
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-2), (-2), (-1)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.leaf [(-2), (-1)]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.branch 0 1 [ZNode.leaf [3, 4, 2], ZNode.leaf [0, 1, 1]]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-2), (-2), (-1)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.leaf [(-2), (-1)]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.branch 0 1 [ZNode.leaf [3, 4, 2], ZNode.leaf [0, 1, 1]]]])],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-2), (-2), (-1)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-79), (-100), (-42)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-2), (-2), (-1)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-3), (-4), (-2)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [1, 3, 2]]]]), YCert.zTree (ZNode.branch 1 2 [ZNode.branch (-2) (-1) [ZNode.leaf [(-1), (-1)], ZNode.branch 1 1 [ZNode.leaf [0, 1, 1]]], ZNode.branch (-2) (-1) [ZNode.branch 1 1 [ZNode.leaf [0, (-2), (-1)]], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [2, 5, 4]]]]), YCert.zTree (ZNode.branch 1 2 [ZNode.branch (-2) (-1) [ZNode.leaf [(-1), (-1)], ZNode.branch 1 1 [ZNode.leaf [0, 2, 1]]], ZNode.branch (-2) (-1) [ZNode.branch 1 1 [ZNode.leaf [0, (-2), (-1)]], ZNode.leaf [1, 1]]])],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]]])],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0]],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [0, 1, 2, 1]]], ZNode.leaf [1, 2]], ZNode.branch (-1) 0 [ZNode.leaf [2, 1], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 1 1 [ZNode.leaf [1, 2, 2]]], ZNode.branch (-1) 0 [ZNode.leaf [2, 1], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [0, 1, 2, 1]]], ZNode.leaf [1, 2]], ZNode.branch (-1) 0 [ZNode.leaf [2, 1], ZNode.leaf [1, 1]]])],
  K9Entry.tFarkas [6, 5, 3, 1],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-1)]], ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 1]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-1)]], ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [2, 3, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]])],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 1]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [2, 3, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [2, 3, 2]]]])],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 1, 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [2, 1, 0, 0],
  K9Entry.uAll2 [YCert.singleOpen [0, 0, (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 2]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [1, 2]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 1 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]], ZNode.branch (-2) (-2) [ZNode.leaf [1, 1]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0]],
  K9Entry.uAll2 [YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-4), (-3)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 2]]]), YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [2, 4, 3]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-5), (-4)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-5), (-4)]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-7), (-15), (-3)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 3, 2]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [15, 13, 6, 1],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [0, (-2), (-1), 0],
  K9Entry.tFarkas [0, (-2), (-1), 0],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [1, 2, 2, 1]]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), (-1), (-1)]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.leaf [1, 3, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.leaf [1, 2, 1]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), (-1), (-1)], YCert.singleOpen [0, (-1), (-1), (-1)]],
  K9Entry.uSplit4 [(-1), (-2), 0, 0] [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [2, 4, 1]]]]), YCert.singleOpen [(-1), (-1), 1, 1], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [12, 25, 5]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [2, 4, 1]]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0]
]
def k9Chunk3 : List K9Entry := [
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 1, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-3), (-4)],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.tFarkas [(-1), (-6), (-13), (-15)],
  K9Entry.tFarkas [(-1), (-6), (-13), (-15)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0]
]
def k9Chunk4 : List K9Entry := [
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [(-1), (-3), (-5), (-6)],
  K9Entry.tFarkas [(-1), (-3), (-5), (-6)],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 1, 0, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.uAll2 [YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 2]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 2]]])],
  K9Entry.uAll2 [YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 1 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]], ZNode.branch (-2) (-2) [ZNode.leaf [1, 1]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 1 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]], ZNode.branch (-2) (-2) [ZNode.leaf [1, 1]]])],
  K9Entry.uAll2 [YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 2]]]), YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [1, 2]]]), YCert.singleOpen [(-1), 0, 0, 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 1, 0, 0],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]])],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-3)]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-3)]]])],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), (-1), (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [1, 2, 1]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [1, 2, 2, 1]]]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), (-1), (-1), 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [1, 2, 1]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [1, 2, 1]]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)]
]
def k9Chunk5 : List K9Entry := [
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, 0, (-1), (-1)],
  K9Entry.tFarkas [0, 0, (-1), (-1)],
  K9Entry.tFarkas [0, 0, (-1), (-1)],
  K9Entry.tFarkas [0, 0, (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, 0, (-1), (-1)],
  K9Entry.tFarkas [0, 0, (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, 0, (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)]
]
def k9Chunk6 : List K9Entry := [
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-2), (-2), (-1)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.leaf [(-2), (-1)]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.branch 0 1 [ZNode.leaf [3, 4, 2], ZNode.leaf [0, 1, 1]]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-2), (-2), (-1)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.leaf [(-2), (-1)]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.branch 0 1 [ZNode.leaf [3, 4, 2], ZNode.leaf [0, 1, 1]]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)]],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-2), (-2), (-1)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-79), (-100), (-42)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-2), (-2), (-1)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-1)], ZNode.branch 0 1 [ZNode.leaf [(-79), (-100), (-42)], ZNode.leaf [0, 1, 1]]], ZNode.branch (-1) 0 [ZNode.leaf [(-1), (-2)], ZNode.leaf [1, 1]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.uAll2 [YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [1, 3, 2]]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [2, 5, 4]]]]), YCert.zTree (ZNode.branch 1 2 [ZNode.branch (-2) (-1) [ZNode.leaf [(-1), (-1)], ZNode.branch 1 1 [ZNode.leaf [0, 2, 1]]], ZNode.branch (-2) (-1) [ZNode.branch 1 1 [ZNode.leaf [0, (-2), (-1)]], ZNode.leaf [1, 1]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [1, 3, 2]]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 0 1 [ZNode.leaf [0, (-1), (-1)], ZNode.leaf [2, 5, 4]]]]), YCert.zTree (ZNode.branch 1 2 [ZNode.branch (-2) (-1) [ZNode.leaf [(-1), (-1)], ZNode.branch 1 1 [ZNode.leaf [0, 2, 1]]], ZNode.branch (-2) (-1) [ZNode.branch 1 1 [ZNode.leaf [0, (-2), (-1)]], ZNode.leaf [1, 1]]])],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-2), (-1)]]])],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 1 1 [ZNode.leaf [(-1), (-2), (-1)]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0]],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.tFarkas [2, 3, 2, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [0, 1, 2, 1]]], ZNode.leaf [1, 2]], ZNode.branch (-1) 0 [ZNode.leaf [2, 1], ZNode.leaf [1, 1]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) 0 [ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [0, 1, 2, 1]]], ZNode.leaf [1, 2]], ZNode.branch (-1) 0 [ZNode.leaf [2, 1], ZNode.leaf [1, 1]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)]],
  K9Entry.tFarkas [6, 5, 3, 1],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-1)]], ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 1]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 0 1 [ZNode.branch (-1) (-1) [ZNode.leaf [(-1), (-1)]], ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 1]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 1]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 1]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 1, 0, 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [2, 1, 0, 0],
  K9Entry.uAll2 [YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [1, 2]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), (-1), (-1)], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0]],
  K9Entry.uAll2 [YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-4), (-3)]]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [2, 4, 3]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-4), (-3)]]]]), YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [2, 4, 3]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-5), (-4)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-5), (-4)]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-7), (-15), (-3)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 3, 2]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-5), (-4)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-2), (-5), (-4)]]]]), YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.leaf [(-1), (-2)]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [(-7), (-15), (-3)]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 3, 2]]]]), YCert.zTree (ZNode.branch 2 2 [ZNode.branch (-2) (-2) [ZNode.branch 2 2 [ZNode.leaf [1, 2, 2]]]]), YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, (-1), (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [1, 1, 0, 0],
  K9Entry.tFarkas [15, 13, 6, 1],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), (-1), 0],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [1, 2, 2, 1]]]]]), YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.leaf [1, 3, 3, 1]]]]]), YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, 0, (-1)]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.leaf [1, 3, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.leaf [1, 2, 1]]]]), YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.leaf [1, 3, 2]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch (-1) (-1) [ZNode.branch 1 1 [ZNode.leaf [1, 2, 1]]]]), YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [(-1), (-1), 0, 0], YCert.zTree (ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [(-1), (-2)]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [2, 4, 1]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.branch (-1) (-1) [ZNode.leaf [(-2), (-5), (-5), (-2)]]]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 1, 1], YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.branch (-1) (-1) [ZNode.leaf [(-2), (-5), (-5), (-2)]]]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, 0, (-1)]],
  K9Entry.uAll2 [YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [12, 25, 5]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [2, 4, 1]]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [12, 25, 5]]]]), YCert.zTree (ZNode.branch 1 1 [ZNode.branch 0 0 [ZNode.branch 0 0 [ZNode.leaf [2, 4, 1]]]]), YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [0, 0, (-1), 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, (-1), 0, 0], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [0, 0, 0, (-1)], YCert.singleOpen [(-1), 0, 0, 0], YCert.singleOpen [(-1), 0, 0, 0]],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0]
]
def k9Chunk7 : List K9Entry := [
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, 0, (-1), (-2)],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, (-1), (-2)],
  K9Entry.tFarkas [0, 0, (-1), (-2)],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [1, 1, 1, 0],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 1, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-1), (-1)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [0, (-1), (-2), (-2)],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [0, (-2), (-3), (-2)],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [1, 0, 0, 0],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [0, (-2), (-2), (-1)],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [1, 2, 2, 0],
  K9Entry.tFarkas [0, 0, 0, (-1)],
  K9Entry.tFarkas [0, 0, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [2, 2, 1, 0],
  K9Entry.tFarkas [0, (-1), 0, 0],
  K9Entry.tFarkas [0, (-1), 0, 0]
]

theorem k9_chunks_0_to_3 :
    k9Chunk0.length = 64 ∧ checkK9Range 0 k9Chunk0 = true ∧
    k9Chunk1.length = 64 ∧ checkK9Range 64 k9Chunk1 = true ∧
    k9Chunk2.length = 64 ∧ checkK9Range 128 k9Chunk2 = true ∧
    k9Chunk3.length = 64 ∧ checkK9Range 192 k9Chunk3 = true := by
  decide +kernel

theorem k9_chunks_4_to_7 :
    k9Chunk4.length = 64 ∧ checkK9Range 256 k9Chunk4 = true ∧
    k9Chunk5.length = 64 ∧ checkK9Range 320 k9Chunk5 = true ∧
    k9Chunk6.length = 64 ∧ checkK9Range 384 k9Chunk6 = true ∧
    k9Chunk7.length = 64 ∧ checkK9Range 448 k9Chunk7 = true := by
  decide +kernel

theorem k9_paired_quartic_certified :
    ((frac 1 16 *ᵣ frac 15 256 +ᵣ (frac 11 160 -ᵣ frac 1 16) *ᵣ frac 1 256 +ᵣ
      (frac 1 9 -ᵣ frac 11 160) *ᵣ frac 2 256) ≈ᵣ frac 1481 368640) ∧
    (frac 1 256 <ᵣ frac 1481 368640) ∧
    (checkK9Range 0 k9Chunk0 = true ∧ checkK9Range 448 k9Chunk7 = true) ∧
    (ofNat 1024 *ᵣ log2Hi 12 (frac 30 23) *ᵣ log2Hi 12 (frac 1080 367) *ᵣ log2Hi 12 (frac 368640 1481)
      <ᵣ QRat.pow (frac 8351681 1000000) 4) ∧
    (frac 8351681 1000000 <ᵣ frac 8362285 1000000) := by
  have hc1 := k9_chunks_0_to_3
  have hc2 := k9_chunks_4_to_7
  have hnum :
      ((frac 1 16 *ᵣ frac 15 256 +ᵣ (frac 11 160 -ᵣ frac 1 16) *ᵣ frac 1 256 +ᵣ
        (frac 1 9 -ᵣ frac 11 160) *ᵣ frac 2 256) ≈ᵣ frac 1481 368640) ∧
      (frac 1 256 <ᵣ frac 1481 368640) ∧
      (ofNat 1024 *ᵣ log2Hi 12 (frac 30 23) *ᵣ log2Hi 12 (frac 1080 367) *ᵣ log2Hi 12 (frac 368640 1481)
        <ᵣ QRat.pow (frac 8351681 1000000) 4) ∧
      (frac 8351681 1000000 <ᵣ frac 8362285 1000000) := by
    decide +kernel
  exact ⟨hnum.1, hnum.2.1, ⟨hc1.2.1, hc2.2.2.2.2.2.2.2⟩, hnum.2.2.1, hnum.2.2.2⟩

end Rankin60.Tier4K9Paired
