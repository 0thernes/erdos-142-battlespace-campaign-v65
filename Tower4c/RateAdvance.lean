import Tower4c.Rat
import Tower4c.Heights
import Tower4c.Bins4

namespace RateAdvance
open Tower4c Tower4c.Q

def oldRate : Q := mkPos 362824080073 625000000000
def mu : Q := mkPos 580518528116805469013 1000000000000000000000
def limitingRatio : Q := mkPos 215265656373667726966128400641374719 370816168558799850190950000000000000

theorem exact_rate_chain :
    (lt oldRate mu && lt mu limitingRatio &&
    lt limitingRatio (mu + mkPos 2 1000000000000000000000)) = true := by decide +kernel

def checkAdvanceConversion : Bool :=
  let (lo, hi) := logInterval24 (inv mu)
  let (lo2, hi2) := logInterval24 (ofNat 2)
  let cLo := mkPos 25053318842698251791 10000000000000000000
  let cHi := mkPos 25053318842698251792 10000000000000000000
  let oldLo := mkPos 25053318842698468792 10000000000000000000
  let oldHi := mkPos 25053318842698468793 10000000000000000000
  let (oldLogLo, oldLogHi) := logInterval24 (inv oldRate)
  lt (sq cLo) (ofNat 8 * lo / hi2) &&
  lt (ofNat 8 * hi / lo2) (sq cHi) &&
  lt (sq oldLo) (ofNat 8 * oldLogLo / hi2) &&
  lt (ofNat 8 * oldLogHi / lo2) (sq oldHi) &&
  lt cHi oldLo

theorem exact_rate_conversion : checkAdvanceConversion = true := by decide +kernel

#print axioms exact_rate_chain
#print axioms exact_rate_conversion

end RateAdvance

namespace RateAdvance

open Tower4c

def MU_DEN_NEW : Int := 1000000000000000000000
def MU_NUM_NEW : Int := 580518528116805469013
def LAM_NUM_NEW : Int := 580518527690000000000

def checkRowNew (r : BinRow) : Bool :=
  let hi := if r.idx < COUNT then (SumTree.prefAndVal DEPTH heightsOrd r.idx 0).2
            else (SumTree.prefAndVal DEPTH heightsOth (r.idx - COUNT) 0).2
  let t := match r.ch with | 0 => heightsOrd | 1 => heightsOth | _ => heightsMin
  let dDiff := areaLB t r.ib r.nb r.db - areaUB t r.ia r.na r.da
  let rDiff := areaLB t r.id_ r.nd r.dd - areaUB t r.ic r.nc r.dc
  let dirLB := max dDiff 0
  let refLB := max rDiff 0
  let incLB := 2 * dirLB + refLB
  let lhs := MU_DEN_NEW * (4 * RATE * r.gi + incLB)
  let rhs := (4 * RATE) * ((MU_NUM_NEW - LAM_NUM_NEW) * r.ui + MU_NUM_NEW * hi)
  lhs > rhs

def checkChunkNew (rows : BinTree BinRow) : Bool :=
  (rows.size == 4096) && rows.all checkRowNew
end RateAdvance

namespace RateAdvance
open Tower4c

def subtree {a : Type} : Nat → Nat → BinTree a → BinTree a
  | 0, _, tree => tree
  | _+1, _, .leaf v => .leaf v
  | d+1, k, .node l r => if k < 2^d then subtree d k l else subtree d (k-2^d) r

def checkSlice (tree : BinTree BinRow) (k : Nat) : Bool :=
  let s := subtree 4 k tree
  s.size == 256 && s.all checkRowNew
end RateAdvance

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace RateAdvance
theorem bins4_slice0_advance : checkSlice Tower4c.Bins4.chunk 0 = true := by decide +kernel
#print axioms bins4_slice0_advance
end RateAdvance
