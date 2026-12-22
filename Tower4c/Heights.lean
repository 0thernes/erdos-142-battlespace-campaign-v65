import Tower4c.BinTree
import Tower4c.HeightsOrd
import Tower4c.HeightsOth
import Tower4c.HeightsMin

namespace Tower4c

def RATE    : Int := 12288
def COUNT   : Nat := 16384
def DEPTH   : Nat := 14
def SCALE   : Int := 1000000000000000000000000
def MU_DEN  : Int := 10000000000000
def MU_NUM  : Int := 5805185281168
def LAM_NUM : Int := 5805185276900

def heightsOrd : SumTree := HeightsOrd.tree
def heightsOth : SumTree := HeightsOth.tree
def heightsMin : SumTree := HeightsMin.tree

/-- Kernel-proves sizes == 16384, bounds 0 <= h <= SCALE/100, exact internal subtree sums
    for all three SumTrees, and exact pointwise heightsMin == min heightsOrd heightsOth. -/
def checkHeightsValid : Bool :=
  heightsOrd.size == COUNT && heightsOth.size == COUNT && heightsMin.size == COUNT
  && heightsOrd.allLeaves (fun v => 0 ≤ v && v ≤ SCALE / 100)
  && heightsOth.allLeaves (fun v => 0 ≤ v && v ≤ SCALE / 100)
  && heightsOrd.checkSums && heightsOth.checkSums && heightsMin.checkSums
  && SumTree.isPointwiseMin heightsOrd heightsOth heightsMin

theorem heights_valid : checkHeightsValid = true := by decide +kernel

structure BinRow where
  idx : Nat
  ch  : Nat
  gi  : Int
  ui  : Int
  ia  : Nat
  na  : Int
  da  : Int
  ib  : Nat
  nb  : Int
  db  : Int
  ic  : Nat
  nc  : Int
  dc  : Int
  id_ : Nat
  nd  : Int
  dd  : Int

def areaLB (t : SumTree) (ix : Nat) (n d : Int) : Int :=
  let (pref, v) := SumTree.prefAndVal DEPTH t ix 0
  pref + (v * n) / d

def areaUB (t : SumTree) (ix : Nat) (n d : Int) : Int :=
  let (pref, v) := SumTree.prefAndVal DEPTH t ix 0
  pref + (v * n + d - 1) / d

def checkRow (r : BinRow) : Bool :=
  let hi := if r.idx < COUNT then (SumTree.prefAndVal DEPTH heightsOrd r.idx 0).2
            else (SumTree.prefAndVal DEPTH heightsOth (r.idx - COUNT) 0).2
  let t := match r.ch with | 0 => heightsOrd | 1 => heightsOth | _ => heightsMin
  let dDiff := areaLB t r.ib r.nb r.db - areaUB t r.ia r.na r.da
  let rDiff := areaLB t r.id_ r.nd r.dd - areaUB t r.ic r.nc r.dc
  let dirLB := if dDiff > 0 then dDiff else 0
  let refLB := if rDiff > 0 then rDiff else 0
  let incLB := 2 * dirLB + refLB
  let lhs := MU_DEN * (4 * RATE * r.gi + incLB)
  let rhs := (4 * RATE) * ((MU_NUM - LAM_NUM) * r.ui + MU_NUM * hi)
  lhs > rhs

def checkChunk (rows : BinTree BinRow) : Bool :=
  rows.all checkRow

end Tower4c
